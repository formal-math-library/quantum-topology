import Canon.Lemmas.Quantum.NLTS.Depth.Energy
import Canon.Quantum.StabilizerHamiltonian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# No low-energy trivial states from a clustered family of codes

A family of sparse CSS codes of arbitrarily large length, of rate at least a quarter and with
clustered approximate codewords, gives stabilizer Hamiltonians whose states of low energy need
logarithmic depth, and local Hamiltonians without low-energy trivial states.
-/

namespace Quantum.NLTS

open Finset

/-- The circuit depth of a state is attained. -/
lemma exists_preparable_of_circuitDepth_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} {d : ℕ} (h : circuitDepth ρ ≤ d) :
    ∃ d' ≤ d, IsPreparableInDepth d' ρ := by
  by_contra! hno
  have h' : (↑(d + 1) : ℕ∞) ≤ circuitDepth ρ :=
    le_iInf₂ fun d' hd' ↦ Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun hle ↦ hno d' hle hd'))
  exact absurd (Nat.cast_le.1 (h'.trans h)) (Nat.not_succ_le_self d)

/-- An `x`-string is supported on every set outside which its pattern vanishes. -/
lemma supportedOn_pauliXString_of_vanish {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (c : ι → ZMod 2) (hc : ∀ i, i ∉ S → c i = 0) : SupportedOn S (pauliXString c) := by
  rw [supportedOn_iff]
  simp only [pauliXString, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  refine ⟨fun x y hxy ↦ if_neg fun h ↦ hxy fun i hi ↦ ?_, fun x y t _ ↦ ?_⟩
  · rw [h, Pi.add_apply, hc i hi, add_zero]
  · exact if_congr ⟨fun h ↦ add_right_cancel (h.trans (add_right_comm y t c)),
      fun h ↦ by rw [h, add_right_comm]⟩ rfl rfl

/-- Half the difference of the identity and a Hermitian involution is positive, and so is its
complement. -/
lemma isPositive_half_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {g : E →L[ℂ] E} (hs : star g = g) (h2 : g * g = 1) :
    ((2⁻¹ : ℂ) • (1 - g)).IsPositive ∧ (1 - (2⁻¹ : ℂ) • (1 - g)).IsPositive := by
  have proj : ∀ P : E →L[ℂ] E, star P = P → P * P = P → P.IsPositive := fun P h h' ↦ by
    have := ContinuousLinearMap.isPositive_adjoint_comp_self P
    rwa [← ContinuousLinearMap.star_eq_adjoint, h, ← ContinuousLinearMap.mul_def, h'] at this
  have e : 1 - (2⁻¹ : ℂ) • (1 - g) = (2⁻¹ : ℂ) • (1 + g) := by module
  rw [e]
  refine ⟨proj _ ?_ ?_, proj _ ?_ ?_⟩
  · simp [star_smul, hs]
  · rw [smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, h2, one_mul, one_mul, mul_one]; module
  · simp [star_smul, hs]
  · rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, h2, one_mul, one_mul, mul_one]; module

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ)

/-- The terms of a sparse code give a stabilizer Hamiltonian: the uniform superposition over the
row space of the `X` checks is fixed by all of them. -/
lemma isStabilizerHamiltonian_hamiltonian {k : ℕ} (hX : ∀ i, hammingNorm (C.HX i) ≤ k)
    (hZ : ∀ i, hammingNorm (C.HZ i) ≤ k) :
    IsStabilizerHamiltonian k (mX + mZ) C.hamiltonian := by
  classical
  set g : Fin mX ⊕ Fin mZ → _ :=
    Sum.elim (fun i ↦ pauliXString (C.HX i)) (fun i ↦ pauliZString (C.HZ i)) with hg
  have hzero : ∀ i j, C.HX i ⬝ᵥ C.HZ j = 0 := fun i j ↦ by
    simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun C.orthogonal i) j
  set L : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range C.HX) with hL
  have hLZ : ∀ x ∈ L, ∀ j, C.HZ j ⬝ᵥ x = 0 := fun x hx j ↦ by
    refine Submodule.span_induction ?_ (dotProduct_zero _) (fun u v _ _ hu hv ↦ ?_)
      (fun c u _ hu ↦ ?_) hx
    · rintro _ ⟨i, rfl⟩; rw [dotProduct_comm]; exact hzero i j
    · rw [dotProduct_add, hu, hv, add_zero]
    · rw [dotProduct_smul, hu, smul_zero]
  set ψ : QubitSpace (Fin n) := WithLp.toLp 2 fun x ↦ if x ∈ L then 1 else 0 with hψ
  refine ⟨g ∘ finSumFinEquiv.symm, fun t ↦ ?_, fun s t ↦ ?_, ⟨ψ, fun h ↦ ?_, fun t ↦ ?_⟩, ?_⟩
  · rcases h : finSumFinEquiv.symm t with i | i
    · exact ⟨C.HX i, hX i, Or.inl (by simp [hg, h])⟩
    · exact ⟨C.HZ i, hZ i, Or.inr (by simp [hg, h])⟩
  · simp only [hg, Function.comp_apply]
    rcases finSumFinEquiv.symm s with i | i <;> rcases finSumFinEquiv.symm t with j | j
    · exact commute_pauliXString _ _
    · exact commute_pauliXString_pauliZString (hzero i j)
    · exact (commute_pauliXString_pauliZString (hzero j i)).symm
    · exact commute_pauliZString _ _
  · simpa [hψ] using congrArg (fun v : QubitSpace (Fin n) ↦ v.ofLp 0) h
  · simp only [hg, Function.comp_apply]
    rcases finSumFinEquiv.symm t with i | i <;> ext x
    · rw [Sum.elim_inl, pauliXString_apply, hψ]
      refine if_congr ⟨fun h ↦ ?_, fun h ↦ L.add_mem h (Submodule.subset_span ⟨i, rfl⟩)⟩ rfl rfl
      have := L.add_mem h (Submodule.subset_span (s := Set.range C.HX) ⟨i, rfl⟩)
      rwa [add_assoc, ZModModule.add_self, add_zero] at this
    · rw [Sum.elim_inr, pauliZString_apply, hψ]
      by_cases hx : x ∈ L <;> simp [hx, hLZ x]
  · rw [CSSCode.hamiltonian, ← finSumFinEquiv.symm.sum_comp]
    refine sum_congr rfl fun t _ ↦ ?_
    rcases h : finSumFinEquiv.symm t with i | i <;> simp [CSSCode.term, hg, h]

/-- A stabilizer Hamiltonian with one zero term added is a local Hamiltonian with least eigenvalue
zero. -/
lemma localHamiltonian_of_stabilizer {k m : ℕ}
    {H : QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n)} (h : IsStabilizerHamiltonian k m H) :
    IsQubitLocalHamiltonian k (m + 1) H ∧
      IsLeast {μ : ℝ | Module.End.HasEigenvalue H.toLinearMap (μ : ℂ)} 0 := by
  obtain ⟨g, hg, -, ⟨ψ, hψ, hfix⟩, rfl⟩ := h
  have hterm : ∀ j, ((2⁻¹ : ℂ) • (1 - g j)).IsPositive ∧
      (1 - (2⁻¹ : ℂ) • (1 - g j)).IsPositive ∧
      ∃ S : Finset (Fin n), S.card ≤ k ∧ SupportedOn S ((2⁻¹ : ℂ) • (1 - g j)) := fun j ↦ by
    obtain ⟨c, hck, hc⟩ := hg j
    have hsupp : SupportedOn (univ.filter fun i ↦ c i ≠ 0) (g j) := by
      rcases hc with hc | hc <;> rw [hc]
      · exact supportedOn_pauliXString_of_vanish _ c fun i hi ↦ by simpa using hi
      · exact supportedOn_pauliZString _ c fun i hi ↦ by simpa using hi
    have hpos : ((2⁻¹ : ℂ) • (1 - g j)).IsPositive ∧ (1 - (2⁻¹ : ℂ) • (1 - g j)).IsPositive := by
      rcases hc with hc | hc <;> rw [hc]
      · exact isPositive_half_sub (star_pauliXString c) (pauliXString_mul_self c)
      · exact isPositive_half_sub (star_pauliZString c) (pauliZString_mul_self c)
    exact ⟨hpos.1, hpos.2, _, hck, ((supportedOn_one _).sub hsupp).smul _⟩
  have hzero : SupportedOn (∅ : Finset (Fin n))
      (0 : QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n)) :=
    (supportedOn_empty_iff _).2 ⟨0, by ext v i; simp⟩
  refine ⟨⟨Fin.snoc (fun j ↦ (2⁻¹ : ℂ) • (1 - g j)) 0,
    fun j ↦ ?_, ?_⟩, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Fin.snoc_last, sub_zero]
      exact ⟨ContinuousLinearMap.isPositive_zero, ContinuousLinearMap.isPositive_one,
        ∅, by simp, hzero⟩
    · rw [Fin.snoc_castSucc]
      exact hterm i
  · simp [Fin.sum_univ_castSucc]
  · refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hψ⟩
    simp [hfix]
  · intro μ hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have hpos :=
      (ContinuousLinearMap.isPositive_sum univ fun j _ ↦ (hterm j).1).re_inner_nonneg_right
      v
    have hv' : (∑ j, (2⁻¹ : ℂ) • (1 - g j)) v = (μ : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv
    rw [hv', inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K] at hpos
    have hvn : 0 < ‖v‖ ^ 2 := by positivity
    simp [← Complex.ofReal_pow] at hpos
    nlinarith

/-- The shape of a clustered good family of codes. -/
def ClusteredFamily (w : ℕ) (c₁ c₂ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ (mX mZ : ℕ) (C : CSSCode n mX mZ), C.IsSparse w ∧
    4 * (mX + mZ) ≤ 3 * n ∧
    (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
      ∃ u, (hammingNorm (x + Matrix.vecMul u C.HZ) : ℝ) ≤ c₁ * hammingNorm (C.HX.mulVec x)) ∧
    (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
      ∃ u, (hammingNorm (x + Matrix.vecMul u C.HX) : ℝ) ≤ c₁ * hammingNorm (C.HZ.mulVec x))

/-- A clustered family gives stabilizer Hamiltonians with a logarithmic depth bound at low
energy. -/
theorem depth_log_of_family {w : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hfam : ClusteredFamily w c₁ c₂) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∃ (N : Set ℕ) (m : ℕ → ℕ)
        (H : ∀ n : ℕ, EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)),
        N.Infinite ∧ (∀ n ∈ N, 0 < n) ∧
        (∀ n ∈ N, IsStabilizerHamiltonian (max w 1) (m n) (H n)) ∧
        (∀ n ∈ N, m n ≤ n) ∧
        ∀ n ∈ N, ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
          energy (H n) ρ ≤ ε * n → ∀ d : ℕ, circuitDepth ρ ≤ d → c * Real.log n ≤ d := by
  classical
  obtain ⟨ε, K, hε, hK, hbound⟩ := exists_depth_bound hc₁ hc₂
  set P : ℕ → Prop := fun n ↦ K ^ 2 ≤ n ∧ ∃ (mX mZ : ℕ) (C : CSSCode n mX mZ), C.IsSparse w ∧
    4 * (mX + mZ) ≤ 3 * n ∧
    (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
      ∃ u, (hammingNorm (x + Matrix.vecMul u C.HZ) : ℝ) ≤ c₁ * hammingNorm (C.HX.mulVec x)) ∧
    (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
      ∃ u, (hammingNorm (x + Matrix.vecMul u C.HX) : ℝ) ≤ c₁ * hammingNorm (C.HZ.mulVec x))
    with hP
  have data : ∀ n, ∃ (m : ℕ)
      (H : EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)),
      P n → IsStabilizerHamiltonian (max w 1) m H ∧ m ≤ n ∧
        ∀ (d : ℕ) (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ), IsPreparableInDepth d ρ →
          energy H ρ ≤ ε * n → (n : ℝ) ≤ K * (4 : ℝ) ^ d := fun n ↦ by
    by_cases hn : P n
    · obtain ⟨-, mX, mZ, C, hs, hr, hclX, hclZ⟩ := id hn
      exact ⟨mX + mZ, C.hamiltonian, fun _ ↦
        ⟨isStabilizerHamiltonian_hamiltonian C (fun i ↦ (hs.rowX i).trans (le_max_left _ _))
          (fun i ↦ (hs.rowZ i).trans (le_max_left _ _)), by omega,
          hbound C hr hclX hclZ⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hn⟩
  choose m H hdata using data
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨ε, 1 / (2 * Real.log 4), hε, by positivity, {n | P n}, m, H, ?_, fun n hn ↦ ?_,
    fun n hn ↦ (hdata n hn).1, fun n hn ↦ (hdata n hn).2.1, fun n hn ρ hE d hd ↦ ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun b ↦ ?_
    obtain ⟨n, hn, mX, mZ, C, hC⟩ := hfam (max (b + 1) ⌈K ^ 2⌉₊)
    refine ⟨n, ⟨?_, mX, mZ, C, hC⟩, by omega⟩
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  · have : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn.1
    exact_mod_cast this
  · obtain ⟨d', hd', hprep⟩ := exists_preparable_of_circuitDepth_le hd
    have h := (hdata n hn).2.2 d' ρ hprep hE
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn.1
    have h₁ : Real.log n ≤ Real.log K + d' * Real.log 4 := by
      have := Real.log_le_log hn0 h
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    have h₂ : 2 * Real.log K ≤ Real.log n := by
      have := Real.log_le_log (by positivity) hn.1
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have h₃ : Real.log n ≤ 2 * Real.log 4 * d' := by linarith
    calc 1 / (2 * Real.log 4) * Real.log n ≤ d' := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
      _ ≤ d := by exact_mod_cast hd'

/-- A clustered family gives local Hamiltonians without low-energy trivial states. -/
theorem nlts_of_family {w : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hfam : ClusteredFamily w c₁ c₂) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ (N : Set ℕ) (m : ℕ → ℕ)
        (H : ∀ n : ℕ, EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)),
        N.Infinite ∧ (∀ n ∈ N, 0 < n) ∧
        (∀ n ∈ N, 1 ≤ m n ∧ IsQubitLocalHamiltonian (max w 1) (m n) (H n)) ∧
        ∀ D : ℕ, ∃ n₀ : ℕ, ∀ n ∈ N, n₀ ≤ n →
          ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ, IsPreparableInDepth D ρ →
            ∃ lam : ℝ,
              IsLeast {μ : ℝ | Module.End.HasEigenvalue (H n).toLinearMap (μ : ℂ)} lam ∧
              lam + ε * m n < energy (H n) ρ := by
  obtain ⟨ε, c, hε, hc, N, m, H, hinf, hpos, hstab, hm, hdepth⟩ :=
    depth_log_of_family hc₁ hc₂ hfam
  refine ⟨ε / 2, by positivity, N, fun n ↦ m n + 1, H, hinf, hpos,
    fun n hn ↦ ⟨Nat.le_add_left 1 (m n), (localHamiltonian_of_stabilizer (hstab n hn)).1⟩,
    fun D ↦ ?_⟩
  refine ⟨⌈Real.exp ((D + 1) / c)⌉₊, fun n hn hn₀ ρ hρ ↦
    ⟨0, (localHamiltonian_of_stabilizer (hstab n hn)).2, ?_⟩⟩
  rw [zero_add]
  by_contra! hle
  have hE : energy (H n) ρ ≤ ε * n := by
    refine hle.trans ?_
    have h₁ : ((m n + 1 : ℕ) : ℝ) ≤ 2 * n := by
      have := hm n hn
      have := hpos n hn
      exact_mod_cast (by omega : m n + 1 ≤ 2 * n)
    calc ε / 2 * ((m n + 1 : ℕ) : ℝ) ≤ ε / 2 * (2 * n) := by gcongr
      _ = ε * n := by ring
  have h₂ := hdepth n hn ρ hE D (iInf₂_le D hρ)
  have h₃ : ((D : ℝ) + 1) / c ≤ Real.log n := by
    rw [← Real.log_exp (((D : ℝ) + 1) / c)]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hn₀))
  rw [div_le_iff₀ hc] at h₃
  linarith

end Quantum.NLTS
