/-
Integrable modules in category `𝒪` over the Yangian of a semisimple Lie algebra.
-/
import Canon.Lemmas.Checks.YangianWeightShift
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.YangianWord.ColourBound

/-!
# Integrable modules in category `𝒪`

Gautam and Toledano Laredo work with the modules over a Yangian that are direct sums of
finite-dimensional weight spaces, whose weights lie below finitely many of them, and in which the
weights `μ - n α_i` stop for every weight `μ`.  For a semisimple Lie algebra these are the
finite-dimensional modules.

Weights can be moved to dominant ones by simple reflections.  A dominant weight below `λ` is no
longer than `λ`, and as the form is positive definite there are only finitely many such weights.

## Main results

* `QuantumGroup.Yangian.IntegrableModule.finiteDimensional_iff`
-/

noncomputable section

namespace QuantumGroup.Yangian.IntegrableModule

open Checks.YangianWeightShift

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]

/-- A power of `x^±_{j,0}` shifts the weights by a multiple of `± α_j`. -/
theorem pow_x_mem_weightSpace {μ : I → ℂ} {v : V} (hv : v ∈ weightSpace C ħ V μ) (s : Bool) (j : I)
    (n : ℕ) : (xOp C ħ V s j 0 ^ n) v ∈
      weightSpace C ħ V fun i => μ i + sgn s * n * C.cartan i j := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    have h := x_smul_mem_weightSpace ih s j 0
    rw [pow_succ', Module.End.mul_apply]
    have he : (fun i => μ i + sgn s * ((n + 1 : ℕ) : ℂ) * C.cartan i j) =
        fun i => μ i + sgn s * n * C.cartan i j + sgn s * C.cartan i j := by
      funext i
      push_cast
      ring
    rw [he]
    exact h

/-- The commutator of the operators `x^+_{i,0}` and `x^-_{i,0}`. -/
theorem raise_mul_lower (i : I) : xOp C ħ V true i 0 * xOp C ħ V false i 0 =
    xOp C ħ V false i 0 * xOp C ħ V true i 0 + xiOp C ħ V i 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.xPlus_xMinus (C := C) (ħ := ħ) i 0 0)
  rw [Ring.lie_def, map_sub, map_mul, map_mul] at h
  simp only [xOp, xiOp, ← map_mul, ← map_add]
  exact congrArg _ (sub_eq_iff_eq_add'.mp h)

/-- The commutator of the operators `ξ_{i,0}` and `x^±_{i,0}`. -/
theorem cartan_mul_x (s : Bool) (i : I) : xiOp C ħ V i 0 * xOp C ħ V s i 0 =
    xOp C ħ V s i 0 * xiOp C ħ V i 0 + (sgn s * (2 * C.d i)) • xOp C ħ V s i 0 := by
  have h := xi_zero_mul_x (C := C) (ħ := ħ) s i i 0
  simp only [xOp, xiOp, ← map_mul, ← map_add, ← map_smul]
  rw [h, CartanDatum.pairing, C.cartan_diag]
  congr 3
  push_cast
  ring

/-- A weight takes an integer value on the coroot `α_i^∨` if `x^±_{i,0}` are nilpotent on its
weight space and on those above it. -/
theorem exists_int {μ : I → ℂ} {v : V} (hv : v ∈ weightSpace C ħ V μ) (h0 : v ≠ 0) (i : I)
    (hE : ∃ n, (xOp C ħ V true i 0 ^ n) v = 0)
    (hF : ∀ m, ∃ n, (xOp C ħ V false i 0 ^ n) ((xOp C ħ V true i 0 ^ m) v) = 0) :
    ∃ n : ℤ, μ i = n := by
  classical
  set E := xOp C ħ V true i 0
  set F := xOp C ħ V false i 0
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hE = p + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hE
    rw [h] at this
    exact h0 (by simpa using this)
  set w := (E ^ p) v
  have hw0 : w ≠ 0 := Nat.find_min hE (by omega)
  have hEw : E w = 0 := by
    have := Nat.find_spec hE
    rwa [hp, pow_succ', Module.End.mul_apply] at this
  obtain ⟨j, hj⟩ : ∃ j, Nat.find (hF p) = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec (hF p)
    rw [h] at this
    exact hw0 (by simpa using this)
  have hFj : (F ^ j) w ≠ 0 := Nat.find_min (hF p) (by omega)
  have hFw : (F ^ (j + 1)) w = 0 := by rw [← hj]; exact Nat.find_spec (hF p)
  have hweight := mem_weightSpace_iff.1 (pow_x_mem_weightSpace hv true i p) i
  have h := YangianWord.pow_raise_lower_apply (E := F) (F := E) (H := -xiOp C ħ V i 0)
    (d := (C.d i : ℂ)) (l := -(μ i + 2 * p)) (v := w) ?_ ?_ ?_ j
  · rw [hEw, map_zero, hFw, map_zero, zero_add, eq_comm, smul_eq_zero, or_iff_left hFj] at h
    have hj0 : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast j.succ_ne_zero
    have h' := ((mul_eq_zero.1 h).resolve_right hd |> mul_eq_zero.1).resolve_left hj0
    refine ⟨j - 2 * p, ?_⟩
    push_cast
    linear_combination -h'
  · rw [raise_mul_lower]; abel
  · have h := cartan_mul_x (C := C) (ħ := ħ) (V := V) false i
    rw [neg_mul, h, mul_neg]
    simp only [sgn, Bool.false_eq_true, if_false, F]
    module
  · have h2 : xiOp C ħ V i 0 w = ((C.d i : ℂ) * (μ i + 2 * p)) • w := by
      refine hweight.trans ?_
      congr 2
      rw [C.cartan_diag]
      simp only [sgn, if_true]
      push_cast
      ring
    rw [LinearMap.neg_apply, h2, ← neg_smul]
    congr 1
    ring

/-- **Reflection.** If `μ` is a weight with `⟨μ, α_i^∨⟩ = -k ≤ 0`, then so is `μ + k α_i`, when
`x^-_{i,0}` is nilpotent on the weight space. -/
theorem weightSpace_reflection_ne_bot {μ : I → ℂ} {i : I} {k : ℕ} (hk : μ i = -(k : ℂ))
    (hμ : weightSpace C ħ V μ ≠ ⊥)
    (hF : ∀ v ∈ weightSpace C ħ V μ, ∃ n, (xOp C ħ V false i 0 ^ n) v = 0) :
    weightSpace C ħ V (fun j => μ j + k * C.cartan j i) ≠ ⊥ := by
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  obtain ⟨n, hn⟩ := hF v hv
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hmem := pow_x_mem_weightSpace hv true i k
  simp only [sgn, if_true, one_mul] at hmem
  refine (Submodule.ne_bot_iff _).2 ⟨_, hmem, fun h => h0 ?_⟩
  refine YangianWord.eq_zero_of_pow_apply_eq_zero (H := xiOp C ħ V i 0) hd (raise_mul_lower i) ?_ ?_
    n hn (k := k) ?_ le_rfl h
  · simpa [sgn] using cartan_mul_x (C := C) (ħ := ħ) (V := V) true i
  · rw [cartan_mul_x false i]
    simp only [sgn, Bool.false_eq_true, if_false]
    module
  · refine (mem_weightSpace_iff.1 hv i).trans ?_
    rw [hk]
    congr 1
    ring

section FiniteType

variable [Fintype I]

/-- The elements of the root lattice by which a weight lies below finitely many given ones have
bounded height. -/
theorem exists_height_le (hC : C.IsFiniteType) (L : Finset (I → ℂ)) (μ : I → ℂ) :
    ∃ m : ℕ, ∀ l ∈ L, ∀ β, (∀ i, l i = μ i + C.toWeight β i) → ∑ j, β j ≤ m := by
  have h (l : I → ℂ) : ∃ m : ℕ, ∀ β, (∀ i, l i = μ i + C.toWeight β i) → ∑ j, β j ≤ m := by
    by_cases h : ∃ β, ∀ i, l i = μ i + C.toWeight β i
    · obtain ⟨γ, hγ⟩ := h
      refine ⟨(∑ j, γ j).toNat, fun β hβ => ?_⟩
      have he : β = γ := hC.toWeight_injective <| funext fun i => by
        exact_mod_cast add_left_cancel ((hβ i).symm.trans (hγ i))
      rw [he]
      exact Int.self_le_toNat _
    · exact ⟨0, fun β hβ => absurd ⟨β, hβ⟩ h⟩
  choose f hf using h
  exact ⟨L.sup f, fun l hl β hβ => (hf l β hβ).trans (by exact_mod_cast Finset.le_sup hl)⟩

variable {L : Finset (I → ℂ)}
  (hL : ∀ μ, weightSpace C ħ V μ ≠ ⊥ → ∃ l ∈ L, ∃ β, 0 ≤ β ∧ ∀ i, l i = μ i + C.toWeight β i)

include hL

/-- If the weights lie below finitely many given ones, `x^+_{i,0}` is locally nilpotent. -/
theorem exists_pow_raise_eq_zero (hC : C.IsFiniteType) {μ : I → ℂ} {v : V}
    (hv : v ∈ weightSpace C ħ V μ) (i : I) : ∃ n, (xOp C ħ V true i 0 ^ n) v = 0 := by
  classical
  obtain ⟨m, hm⟩ := exists_height_le hC L μ
  refine ⟨m + 1, by_contra fun h => ?_⟩
  obtain ⟨l, hl, β, hβ0, hβ⟩ := hL _ ((Submodule.ne_bot_iff _).2
    ⟨_, pow_x_mem_weightSpace hv true i (m + 1), h⟩)
  have := hm l hl (β + (m + 1 : ℤ) • Pi.single i 1) fun k => by
    rw [hβ k, CartanDatum.toWeight_add, CartanDatum.toWeight_smul, CartanDatum.toWeight_single]
    simp only [sgn, if_true, Pi.add_apply, Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul]
    push_cast
    ring
  have h0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hβ0 j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_pi_single', Finset.mem_univ, if_true] at this h0
  omega

variable (hstr : ∀ μ, weightSpace C ħ V μ ≠ ⊥ → ∀ i, ∃ N : ℕ, ∀ n ≥ N,
  weightSpace C ħ V (fun j => μ j - n * C.cartan j i) = ⊥)

omit hL [Fintype I] in
include hstr in
/-- If the weights `μ - n α_i` stop for each weight `μ`, then `x^-_{i,0}` is locally nilpotent. -/
theorem exists_pow_lower_eq_zero {μ : I → ℂ} {v : V} (hv : v ∈ weightSpace C ħ V μ) (i : I) :
    ∃ n, (xOp C ħ V false i 0 ^ n) v = 0 := by
  by_cases h0 : v = 0
  · exact ⟨0, by simpa using h0⟩
  obtain ⟨N, hN⟩ := hstr μ ((Submodule.ne_bot_iff _).2 ⟨v, hv, h0⟩) i
  have h := pow_x_mem_weightSpace hv false i N
  have he : (fun j => μ j + sgn false * N * C.cartan j i) = fun j => μ j - N * C.cartan j i := by
    funext j
    simp only [sgn, Bool.false_eq_true, if_false]
    ring
  rw [he, hN N le_rfl] at h
  exact ⟨N, (Submodule.mem_bot ℂ).1 h⟩

include hstr

/-- **Every weight is at most as long as one of the given weights above it.** -/
theorem exists_defect_nonneg (hC : C.IsFiniteType) (m : ℕ) : ∀ μ : I → ℂ,
    (∀ l ∈ L, ∀ β, (∀ i, l i = μ i + C.toWeight β i) → ∑ j, β j ≤ m) →
      weightSpace C ħ V μ ≠ ⊥ → ∃ l β : I → ℤ, (fun i => (l i : ℂ)) ∈ L ∧ 0 ≤ C.defect l β ∧
        μ = fun i => ((l i - C.toWeight β i : ℤ) : ℂ) := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro μ hm hμ
    have hint : ∀ i, ∃ n : ℤ, μ i = n := fun i => by
      obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      exact exists_int hv h0 i (exists_pow_raise_eq_zero hL hC hv i) fun k =>
        exists_pow_lower_eq_zero hstr (pow_x_mem_weightSpace hv true i k) i
    choose n hn using hint
    obtain ⟨l, hl, β, hβ0, hβ⟩ := hL μ hμ
    by_cases hdom : ∀ i, 0 ≤ n i
    · have hl' : l = fun i => (((n + C.toWeight β) i : ℤ) : ℂ) := by
        funext i
        rw [hβ, hn, Pi.add_apply]
        push_cast
        rfl
      refine ⟨n + C.toWeight β, β, hl' ▸ hl, ?_, by simp [funext hn]⟩
      rw [CartanDatum.defect, CartanDatum.form_add_right]
      have h1 := C.form_nonneg hβ0 (x := n) hdom
      have h2 := hC.rootNorm_nonneg β
      simp only [CartanDatum.rootNorm] at h2 ⊢
      omega
    · push Not at hdom
      obtain ⟨i, hi⟩ := hdom
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hi.le)
      have hμk : μ i = -(k : ℂ) := by
        rw [hn, ← neg_neg (n i), hk]
        push_cast
        rfl
      have hne := weightSpace_reflection_ne_bot hμk hμ fun v hv =>
        exists_pow_lower_eq_zero hstr hv i
      set ν : I → ℂ := fun j => μ j + k * C.cartan j i
      have hν : ∀ l ∈ L, ∀ β, (∀ i, l i = ν i + C.toWeight β i) → ∑ j, β j + k ≤ m :=
        fun l hl β hβ => by
          have := hm l hl (β + (k : ℤ) • Pi.single i 1) fun p => by
            rw [hβ p, CartanDatum.toWeight_add, CartanDatum.toWeight_smul,
              CartanDatum.toWeight_single]
            simp only [ν, Pi.add_apply, Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul]
            push_cast
            ring
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true, mul_one] using this
      have hkm : k ≤ m := by
        obtain ⟨l, hl, β, hβ0, hβ⟩ := hL ν hne
        have h := hν l hl β hβ
        have h0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hβ0 j
        omega
      obtain ⟨l, β, hl, hd, he⟩ := ih (m - k) (by omega) ν
        (fun l hl β hβ => by have := hν l hl β hβ; omega) hne
      have hνi : l i - C.toWeight β i = k := by
        have h1 := congrFun he i
        simp only [ν, hμk, C.cartan_diag] at h1
        have h2 : ((l i - C.toWeight β i : ℤ) : ℂ) = ((k : ℤ) : ℂ) := by
          rw [← h1]
          push_cast
          ring
        exact_mod_cast h2
      refine ⟨l, β + (l i - C.toWeight β i) • Pi.single i 1, hl, ?_, ?_⟩
      · rwa [C.defect_reflect]
      · funext j
        have h1 := congrFun he j
        simp only [ν] at h1
        rw [hνi, CartanDatum.toWeight_add, CartanDatum.toWeight_smul, CartanDatum.toWeight_single]
        simp only [Pi.add_apply, Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul]
        push_cast at h1 ⊢
        linear_combination h1

/-- An integrable module in category `𝒪` has finitely many weights. -/
theorem finite_weights (hC : C.IsFiniteType) : {μ | weightSpace C ħ V μ ≠ ⊥}.Finite := by
  have hinj : Function.Injective fun (l : I → ℤ) i => (l i : ℂ) := fun l l' h =>
    funext fun i => Int.cast_injective (congrFun h i)
  refine ((L.finite_toSet.preimage hinj.injOn).biUnion (t := fun l : I → ℤ =>
    (fun (β : I → ℤ) i => ((l i - C.toWeight β i : ℤ) : ℂ)) '' {β | 0 ≤ C.defect l β})
      fun l _ => Set.Finite.image _ ?_).subset fun μ hμ => ?_
  · refine (hC.finite_setOf_rootNorm_le l 0).subset fun β hβ => ?_
    have h : 0 ≤ 2 * C.form β l - C.rootNorm β := hβ
    change C.rootNorm β ≤ 2 * C.form β l + 0
    omega
  · obtain ⟨m, hm⟩ := exists_height_le hC L μ
    obtain ⟨l, β, hl, hd, rfl⟩ := exists_defect_nonneg hL hstr hC m μ hm hμ
    exact Set.mem_biUnion hl ⟨β, hd, rfl⟩

end FiniteType

/-- A finite-dimensional module has finitely many weights. -/
theorem finite_weights_of_finiteDimensional [Finite I] [FiniteDimensional ℂ V] :
    {μ | weightSpace C ħ V μ ≠ ⊥}.Finite := by
  refine (Set.Finite.pi' fun i => ((xiOp C ħ V i 0).finite_hasEigenvalue).preimage
    (f := fun a : ℂ => (C.d i : ℂ) * a) ?_).subset fun μ hμ i => ?_
  · exact (mul_right_injective₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne')).injOn
  · obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (mem_weightSpace_iff.1 hv i), h0⟩

/-- **The integrable modules in category `𝒪` are the finite-dimensional ones**, over the Yangian of
a semisimple Lie algebra: the direct sums of finite-dimensional weight spaces, the weights being
below finitely many elements, such that for each weight `μ` and each `i` only finitely many of the
`μ - n α_i` are weights. -/
theorem finiteDimensional_iff [Fintype I] (hC : C.IsFiniteType) : FiniteDimensional ℂ V ↔
    (⨆ μ, weightSpace C ħ V μ = ⊤ ∧ ∀ μ, FiniteDimensional ℂ (weightSpace C ħ V μ)) ∧
    (∃ L : Finset (I → ℂ), ∀ μ, weightSpace C ħ V μ ≠ ⊥ →
      ∃ l ∈ L, ∃ β, 0 ≤ β ∧ ∀ i, l i = μ i + C.toWeight β i) ∧
    ∀ μ, weightSpace C ħ V μ ≠ ⊥ → ∀ i, ∃ N : ℕ, ∀ n ≥ N,
      weightSpace C ħ V (fun j => μ j - n * C.cartan j i) = ⊥ := by
  refine ⟨fun _ => ?_, fun ⟨⟨htop, hfin⟩, ⟨L, hL⟩, hstr⟩ => ?_⟩
  · have hS := finite_weights_of_finiteDimensional (C := C) (ħ := ħ) (V := V)
    refine ⟨⟨top_le_iff.1 ((GTL.iSup_weightSpace_eq_top C ħ V).ge.trans
      (iSup_le fun μ => le_iSup (weightSpace C ħ V) _)), fun μ => inferInstance⟩,
      ⟨hS.toFinset, fun μ hμ => ⟨μ, hS.mem_toFinset.2 hμ, 0, le_rfl, fun i => ?_⟩⟩, fun μ _ i => ?_⟩
    · simp [CartanDatum.toWeight_zero]
    · have hinj : Function.Injective fun (n : ℕ) j => μ j - n * (C.cartan j i : ℂ) :=
        fun n m h => by simpa [C.cartan_diag] using congrFun h i
      obtain ⟨N, hN⟩ := (hS.preimage hinj.injOn).bddAbove
      exact ⟨N + 1, fun n hn => not_not.1 fun h => absurd (hN h) (by omega)⟩
  · have hS := finite_weights hL hstr hC
    have hsup : ⨆ μ : hS.toFinset, weightSpace C ħ V μ = ⊤ := by
      rw [← htop]
      refine le_antisymm (iSup_le fun μ => le_iSup _ (μ : I → ℂ)) (iSup_le fun μ => ?_)
      by_cases h : weightSpace C ħ V μ = ⊥
      · rw [h]
        exact bot_le
      · exact le_iSup (fun μ : hS.toFinset => weightSpace C ħ V μ)
          ⟨μ, hS.mem_toFinset.2 h⟩
    have := Submodule.finite_iSup fun μ : hS.toFinset => weightSpace C ħ V μ
    rw [hsup] at this
    exact Module.Finite.equiv Submodule.topEquiv

end QuantumGroup.Yangian.IntegrableModule

end
