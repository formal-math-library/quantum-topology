import Canon.Lemmas.Quantum.NLTS.Depth.Cone
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Max

/-!
# A variance bound for the output of a shallow circuit

Let the state `U|0⟩` be measured on a set of output qubits. If `U†` has a light cone of width `K`,
then a function of the outcome that changes by at most one when one bit is flipped has variance at
most `n K²`, `n` being the number of output qubits, whatever the number of the other qubits. So
two sets of outcomes of mass `μ` each are at distance at most `K √(2n/μ)`.

The proof writes the variance as the mass of `U†(F U|0⟩)` away from `|0⟩` and bounds that mass by
the sum over the qubits of the projectors on `|1⟩`: carried by `U`, each of them annihilates
`U|0⟩` and can only see the change of `F` on the outputs in its cone.
-/

namespace Quantum.NLTS

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The mass that a state gives to a set of outcomes on the output qubits `v`. -/
noncomputable def outMass (ψ : QubitSpace ι) (v : κ ↪ ι) (A : Finset (κ → ZMod 2)) : ℝ :=
  ∑ x with (fun j ↦ x (v j)) ∈ A, ‖ψ.ofLp x‖ ^ 2

/-- The operator that multiplies the coefficient at each bit string by a number. -/
noncomputable def diagOp (a : (ι → ZMod 2) → ℂ) : Op ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal a)

lemma diagOp_apply (a : (ι → ZMod 2) → ℂ) (φ : QubitSpace ι) (x : ι → ZMod 2) :
    (diagOp a φ).ofLp x = a x * φ.ofLp x := by
  simp [diagOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

lemma norm_apply_le_of_diag {a : (ι → ZMod 2) → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ x, ‖a x‖ ≤ c) (φ : QubitSpace ι) : ‖diagOp a φ‖ ≤ c * ‖φ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [diagOp_apply, norm_mul, mul_pow]
  gcongr
  exact ha x

/-- A diagonal operator that ignores the bits in `S` commutes with the operators supported on
`S`. -/
lemma commute_diagOp {S : Finset ι} {T : Op ι} (hT : SupportedOn S T) {a : (ι → ZMod 2) → ℂ}
    (ha : ∀ x y, (∀ i, i ∉ S → x i = y i) → a x = a y) : Commute T (diagOp a) := by
  obtain ⟨A, rfl⟩ := hT
  change localOp S A * diagOp a = diagOp a * localOp S A
  simp only [localOp, diagOp, ← map_mul]
  congr 1
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs with h
  · rw [ha x y h]; ring
  · simp

lemma norm_unitary_apply (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (φ : QubitSpace ι) :
    ‖(U : Op ι) φ‖ = ‖φ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary U.2 φ

/-- The coefficient of `U†(a U|0⟩)` at `|0⟩` is the average of `a`. -/
lemma apply_zero_eq_mean (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (a : (ι → ZMod 2) → ℝ) :
    (star (U : Op ι) (diagOp (fun x ↦ (a x : ℂ)) ((U : Op ι) (EuclideanSpace.single 0 1)))).ofLp 0 =
      ((∑ x, a x * ‖((U : Op ι) (EuclideanSpace.single 0 1)).ofLp x‖ ^ 2 : ℝ) : ℂ) := by
  set ψ := (U : Op ι) (EuclideanSpace.single 0 1) with hψ
  have : inner ℂ (EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ))
      (star (U : Op ι) (diagOp (fun x ↦ (a x : ℂ)) ψ)) =
      inner ℂ ψ (diagOp (fun x ↦ (a x : ℂ)) ψ) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at this
  rw [this]
  simp only [PiLp.inner_apply, diagOp_apply, RCLike.inner_apply]
  push_cast
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← Complex.mul_conj']
  ring

omit [DecidableEq κ] in
/-- **Variance of a Lipschitz function of the output of a shallow circuit.** -/
theorem variance_le (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) {K : ℕ} (hU : HasCone U K)
    (v : κ ↪ ι) (F : (κ → ZMod 2) → ℝ)
    (hF : ∀ a b, |F a - F b| ≤ (hammingDist a b : ℝ)) :
    ∃ m : ℝ, ∑ x, (F (fun j ↦ x (v j)) - m) ^ 2 *
        ‖((U : Op ι) (EuclideanSpace.single 0 1)).ofLp x‖ ^ 2 ≤
      Fintype.card κ * (K : ℝ) ^ 2 := by
  obtain ⟨R, hR, hR', hRc⟩ := hU
  set e₀ : QubitSpace ι := EuclideanSpace.single 0 1 with he₀
  set ψ := (U : Op ι) e₀ with hψ
  have hψ₁ : ∑ x, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, norm_unitary_apply, he₀, PiLp.norm_single]
    simp
  set f : (ι → ZMod 2) → ℝ := fun x ↦ F fun j ↦ x (v j) with hf
  set Fψ := diagOp (fun x ↦ (f x : ℂ)) ψ with hFψ
  set φ := star (U : Op ι) Fψ with hφ
  set m := ∑ x, f x * ‖ψ.ofLp x‖ ^ 2 with hm
  refine ⟨m, ?_⟩
  have hφ0 : φ.ofLp 0 = (m : ℂ) := apply_zero_eq_mean U f
  have hφn : ∑ y, ‖φ.ofLp y‖ ^ 2 = ∑ x, f x ^ 2 * ‖ψ.ofLp x‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, hφ,
      ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem U.2),
      EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun x _ ↦ by rw [hFψ, diagOp_apply, norm_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hvar : ∑ x, (f x - m) ^ 2 * ‖ψ.ofLp x‖ ^ 2 = ∑ y ∈ univ.erase 0, ‖φ.ofLp y‖ ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ _), hφn, hφ0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [sub_sq, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum,
      hψ₁]
    rw [show ∑ x, f x * (m * ‖ψ.ofLp x‖ ^ 2) = m * m by
      rw [hm, mul_sum]; exact sum_congr rfl fun x _ ↦ by ring]
    ring
  set num : ι → Op ι := fun i ↦ diagOp fun x : ι → ZMod 2 ↦ if x i = 0 then 0 else 1 with hnum
  -- Each qubit contributes at most the square of the number of outputs in its cone.
  have hqubit : ∀ i, ‖num i φ‖ ≤ (univ.filter fun j ↦ v j ∈ R i).card := by
    intro i
    set S := R i with hS
    set T : Op ι := (U : Op ι) * num i * star (U : Op ι) with hT
    have hTS : SupportedOn S T := by
      have hsup : SupportedOn {i} (num i) := by
        rw [supportedOn_iff]
        simp only [hnum, diagOp, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply]
        refine ⟨fun x y hxy ↦ ?_, fun x y t ht ↦ ?_⟩
        · rw [if_neg]
          rintro rfl
          exact hxy fun _ _ ↦ rfl
        · simp [ht i (mem_singleton_self i)]
      simpa [hS, hT] using hRc {i} _ hsup
    have hTψ : T ψ = 0 := by
      have h₀ : num i e₀ = 0 := by
        ext x
        rw [hnum, diagOp_apply, he₀, PiLp.single_apply]
        by_cases hx : x = 0 <;> simp [hx]
      have hUU : star (U : Op ι) ψ = e₀ := by
        rw [hψ, ← ContinuousLinearMap.comp_apply]
        exact DFunLike.congr_fun (Unitary.star_mul_self_of_mem U.2) e₀
      simp only [hT, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hUU, h₀, map_zero]
    set g : (ι → ZMod 2) → ℝ := fun x ↦ f fun q ↦ if q ∈ S then 0 else x q with hg
    set r : (ι → ZMod 2) → ℝ := fun x ↦ f x - g x with hr
    have hr_le : ∀ x, |r x| ≤ (univ.filter fun j ↦ v j ∈ S).card := fun x ↦ by
      refine (hF _ _).trans (Nat.cast_le.2 (card_le_card fun j ↦ ?_))
      simp only [mem_filter, mem_univ, true_and]
      intro h
      by_contra hj
      simp [hj] at h
    have hsplit : Fψ = diagOp (fun x ↦ (g x : ℂ)) ψ + diagOp (fun x ↦ (r x : ℂ)) ψ := by
      ext x
      simp only [hFψ, PiLp.add_apply, diagOp_apply, hr]
      push_cast
      ring
    have hTF : T Fψ = T (diagOp (fun x ↦ (r x : ℂ)) ψ) := by
      rw [hsplit, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        (commute_diagOp hTS (a := fun x ↦ (g x : ℂ)) fun x y hxy ↦ ?_).eq,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hTψ, map_zero, zero_add]
      simp only [hg]
      have hq : (fun q ↦ if q ∈ S then 0 else x q) = fun q ↦ if q ∈ S then 0 else y q := by
        funext q
        split_ifs with hq
        · rfl
        · exact hxy q hq
      rw [hq]
    have hnorm_num : ∀ φ' : QubitSpace ι, ‖num i φ'‖ ≤ ‖φ'‖ := fun φ' ↦ by
      simpa [hnum] using norm_apply_le_of_diag zero_le_one
        (fun x : ι → ZMod 2 ↦ show ‖(if x i = 0 then (0 : ℂ) else 1)‖ ≤ 1 by
          split_ifs <;> simp) φ'
    calc ‖num i φ‖ = ‖T Fψ‖ := by
          simp only [hT, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          rw [norm_unitary_apply]
      _ = ‖num i (star (U : Op ι) (diagOp (fun x ↦ (r x : ℂ)) ψ))‖ := by
          rw [hTF]
          simp only [hT, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          rw [norm_unitary_apply]
      _ ≤ ‖diagOp (fun x ↦ (r x : ℂ)) ψ‖ := by
          refine (hnorm_num _).trans (le_of_eq ?_)
          exact ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem U.2) _
      _ ≤ _ := by
          have hb := norm_apply_le_of_diag (c := ((univ.filter fun j ↦ v j ∈ S).card : ℝ))
            (a := fun x ↦ (r x : ℂ)) (Nat.cast_nonneg _)
            (fun x ↦ by rw [Complex.norm_real]; exact hr_le x) ψ
          have hψn : ‖ψ‖ = 1 := by
            rw [hψ, norm_unitary_apply, he₀, PiLp.norm_single]; simp
          rwa [hψn, mul_one] at hb
  have hcover : ∑ y ∈ univ.erase 0, ‖φ.ofLp y‖ ^ 2 ≤ ∑ i, ‖num i φ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, hnum, diagOp_apply]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun y hy ↦ ?_) 
      (sum_le_univ_sum_of_nonneg fun y ↦ sum_nonneg fun i _ ↦ sq_nonneg _)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_erase hy)
    refine le_trans (le_of_eq ?_) (single_le_sum (fun q _ ↦ sq_nonneg _) (mem_univ i))
    rw [if_neg (by simpa using hi), one_mul]
  have hcount : ∑ i, ((univ.filter fun j ↦ v j ∈ R i).card : ℝ) ≤ Fintype.card κ * (K : ℝ) := by
    calc ∑ i, ((univ.filter fun j ↦ v j ∈ R i).card : ℝ)
        = ∑ j, ((univ.filter fun i ↦ v j ∈ R i).card : ℝ) := by
          simp only [card_filter, Nat.cast_sum]; exact sum_comm
      _ ≤ ∑ _j : κ, (K : ℝ) := sum_le_sum fun j _ ↦ by exact_mod_cast hR' (v j)
      _ = _ := by simp
  rw [show ∑ x, (F (fun j ↦ x (v j)) - m) ^ 2 * ‖ψ.ofLp x‖ ^ 2 =
    ∑ x, (f x - m) ^ 2 * ‖ψ.ofLp x‖ ^ 2 from rfl, hvar]
  calc ∑ y ∈ univ.erase 0, ‖φ.ofLp y‖ ^ 2 ≤ ∑ i, ‖num i φ‖ ^ 2 := hcover
    _ ≤ ∑ i, (K : ℝ) * (univ.filter fun j ↦ v j ∈ R i).card := sum_le_sum fun i _ ↦ by
        have hK : ((univ.filter fun j ↦ v j ∈ R i).card : ℝ) ≤ K := by
          refine Nat.cast_le.2 (le_trans ?_ (hR i))
          exact card_le_card_of_injOn v (fun j hj ↦ (mem_filter.1 hj).2) v.injective.injOn
        nlinarith [hqubit i, norm_nonneg (num i φ)]
    _ ≤ (K : ℝ) * (Fintype.card κ * (K : ℝ)) := by
        rw [← mul_sum]; gcongr
    _ = _ := by ring

omit [DecidableEq κ] in
/-- Two sets of outcomes of mass at least `μ` of a circuit of width `K` are close. -/
theorem wellSpread_dist_le (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) {K : ℕ}
    (hU : HasCone U K) (v : κ ↪ ι) {A B : Finset (κ → ZMod 2)} {μ : ℝ} {u : ℕ} (hμ : 0 ≤ μ)
    (hA : μ ≤ outMass ((U : Op ι) (EuclideanSpace.single 0 1)) v A)
    (hB : μ ≤ outMass ((U : Op ι) (EuclideanSpace.single 0 1)) v B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, u ≤ hammingDist a b) :
    μ * (u : ℝ) ^ 2 ≤ 2 * Fintype.card κ * (K : ℝ) ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [outMass] at hA
    simp only [notMem_empty, filter_false, sum_empty] at hA
    rw [le_antisymm hA hμ, zero_mul]
    positivity
  set Fn : (κ → ZMod 2) → ℕ := fun b ↦ min u (A.inf' hne fun a ↦ hammingDist a b) with hFn
  have one_side : ∀ a b, Fn a ≤ Fn b + hammingDist a b := fun a b ↦ by
    obtain ⟨c, hc, hc'⟩ := exists_mem_eq_inf' hne fun c ↦ hammingDist c b
    have h₁ : A.inf' hne (fun c ↦ hammingDist c a) ≤ hammingDist c a :=
      inf'_le (fun c ↦ hammingDist c a) hc
    have h₂ := hammingDist_triangle c b a
    rw [hammingDist_comm b a] at h₂
    simp only [hFn, hc']
    omega
  have hlip : ∀ a b, |(Fn a : ℝ) - Fn b| ≤ (hammingDist a b : ℝ) := fun a b ↦ by
    rw [abs_le]
    have e₁ : (Fn a : ℝ) ≤ Fn b + hammingDist a b := by exact_mod_cast one_side a b
    have e₂ : (Fn b : ℝ) ≤ Fn a + hammingDist b a := by exact_mod_cast one_side b a
    rw [hammingDist_comm b a] at e₂
    constructor <;> linarith
  obtain ⟨m, hm⟩ := variance_le U hU v (fun a ↦ (Fn a : ℝ)) hlip
  set ψ := (U : Op ι) (EuclideanSpace.single 0 1) with hψ
  set p : (ι → ZMod 2) → (κ → ZMod 2) := fun x j ↦ x (v j) with hp
  have onA : ∀ a ∈ A, Fn a = 0 := fun a ha ↦ by
    refine Nat.eq_zero_of_le_zero ((min_le_right _ _).trans ?_)
    exact (inf'_le (fun c ↦ hammingDist c a) ha).trans (hammingDist_self a).le
  have onB : ∀ b ∈ B, Fn b = u := fun b hb ↦
    min_eq_left (le_inf' hne _ fun a ha ↦ hAB a ha b hb)
  have part : ∀ (C : Finset (κ → ZMod 2)) (c : ℝ), (∀ a ∈ C, (Fn a : ℝ) = c) →
      (c - m) ^ 2 * outMass ψ v C = ∑ x with p x ∈ C, ((Fn (p x) : ℝ) - m) ^ 2 * ‖ψ.ofLp x‖ ^ 2 :=
    fun C c hC ↦ by
      rw [outMass, mul_sum]
      exact sum_congr rfl fun x hx ↦ by rw [hC _ (mem_filter.1 hx).2]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hdisj : Disjoint (univ.filter fun x ↦ p x ∈ A) (univ.filter fun x ↦ p x ∈ B) := by
    rw [Finset.disjoint_filter]
    intro x _ hxA hxB
    have := hAB _ hxA _ hxB
    rw [hammingDist_self] at this
    omega
  have htwo : (0 - m) ^ 2 * outMass ψ v A + ((u : ℝ) - m) ^ 2 * outMass ψ v B ≤
      Fintype.card κ * (K : ℝ) ^ 2 := by
    rw [part A 0 fun a ha ↦ by simp [onA a ha], part B u fun b hb ↦ by rw [onB b hb],
      ← sum_union hdisj]
    exact (sum_le_univ_sum_of_nonneg fun x ↦ by positivity).trans hm
  have h₁ : (0 - m) ^ 2 * μ ≤ (0 - m) ^ 2 * outMass ψ v A := by gcongr
  have h₂ : ((u : ℝ) - m) ^ 2 * μ ≤ ((u : ℝ) - m) ^ 2 * outMass ψ v B := by gcongr
  nlinarith [mul_nonneg hμ (sq_nonneg ((u : ℝ) - 2 * m))]

end Quantum.NLTS
