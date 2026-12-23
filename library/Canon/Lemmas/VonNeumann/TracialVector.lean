import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cyclic balanced vectors of a von Neumann algebra

Let `P` be a von Neumann algebra on a Hilbert space `K` and `Ω` a vector of `K` that is cyclic for
`P` (the vectors `x Ω` are dense) and balanced (`‖x⋆ Ω‖ = ‖x Ω‖` on `P`), for example a cyclic
vector whose vector functional is tracial on `P`. This file develops, without the modular
conjugation, the part of the theory of the standard form that is needed for subfactors:

* `TracialVector.ofVector`: the operator `x Ω ↦ x η` of a bounded vector `η`, in the commutant;
* `TracialVector.rmul`: right multiplication `x Ω ↦ x m Ω` by an element `m` of `P`;
* `TracialVector.IsCyclic.commutant`, `TracialVector.IsBalanced.commutant`: the vector `Ω` is
  again cyclic and balanced for the commutant;
* `TracialVector.exists_mem_apply_eq`: the commutation theorem, in the form that every operator
  of the commutant takes at `Ω` the value of some element of `P`;
* `TracialVector.IsBoundedVector.exists_mem_apply_eq`: bounded vectors are of the form `m Ω`.
-/

open scoped InnerProductSpace

namespace TracialVector

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The vector `Ω` is cyclic for `P`: the vectors `x Ω` with `x` in `P` are dense. -/
def IsCyclic (P : VonNeumannAlgebra K) (Ω : K) : Prop :=
  Dense {v : K | ∃ x ∈ P, x Ω = v}

/-- The vector `Ω` is balanced for `P`: `x` and its adjoint have the same norm at `Ω`. -/
def IsBalanced (P : VonNeumannAlgebra K) (Ω : K) : Prop :=
  ∀ x ∈ P, ‖star x Ω‖ = ‖x Ω‖

/-- The vector functional of `Ω` is tracial on `P`. -/
def IsTracial (P : VonNeumannAlgebra K) (Ω : K) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ

/-- The vector `η` is bounded for `P` relative to `Ω`: `‖x η‖ ≤ C ‖x Ω‖` on `P`. -/
def IsBoundedVector (P : VonNeumannAlgebra K) (Ω η : K) : Prop :=
  ∃ C : ℝ, ∀ x ∈ P, ‖x η‖ ≤ C * ‖x Ω‖

/-- Evaluation at a vector as a linear map on the operators of `P`. -/
noncomputable def evalAt (P : VonNeumannAlgebra K) (η : K) : P.toStarSubalgebra →ₗ[ℂ] K :=
  ((ContinuousLinearMap.apply ℂ K η : (K →L[ℂ] K) →L[ℂ] K) : (K →L[ℂ] K) →ₗ[ℂ] K) ∘ₗ
    P.toStarSubalgebra.subtype.toLinearMap

/-- Evaluation at `η` sends an operator `x` of `P` to `x η`. -/
@[simp]
theorem evalAt_apply (P : VonNeumannAlgebra K) (η : K) (x : P.toStarSubalgebra) :
    evalAt P η x = (x : K →L[ℂ] K) η := rfl

/-- For a cyclic vector `Ω`, evaluation at `Ω` has dense range on `P`. -/
theorem IsCyclic.denseRange {P : VonNeumannAlgebra K} {Ω : K} (h : IsCyclic P Ω) :
    DenseRange (evalAt P Ω) := by
  refine h.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Two bounded operators that agree on the vectors `x Ω`, `x ∈ P`, of a cyclic vector agree. -/
theorem IsCyclic.ext {P : VonNeumannAlgebra K} {Ω : K} (h : IsCyclic P Ω) {S T : K →L[ℂ] K}
    (hST : ∀ x ∈ P, S (x Ω) = T (x Ω)) : S = T := by
  have : (S : K → K) = T := by
    refine Continuous.ext_on h S.continuous T.continuous ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hST x hx
  exact DFunLike.coe_injective this

/-- A tracial vector is balanced: `‖x⋆ Ω‖ = ‖x Ω‖` for `x` in `P`. -/
theorem IsTracial.isBalanced {P : VonNeumannAlgebra K} {Ω : K} (h : IsTracial P Ω) :
    IsBalanced P Ω := by
  intro x hx
  have h1 : ‖star x Ω‖ ^ 2 = ‖x Ω‖ ^ 2 := by
    have e1 : ⟪star x Ω, star x Ω⟫_ℂ = ⟪Ω, (x * star x) Ω⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have e2 : ⟪x Ω, x Ω⟫_ℂ = ⟪Ω, (star x * x) Ω⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have e3 := h x hx (star x) (star_mem hx)
    have e4 : ⟪star x Ω, star x Ω⟫_ℂ = ⟪x Ω, x Ω⟫_ℂ := by rw [e1, e2, e3]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e4
    exact_mod_cast e4
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- The operator `x Ω ↦ x η` attached to a bounded vector `η`. -/
noncomputable def ofVector (P : VonNeumannAlgebra K) (Ω η : K) : K →L[ℂ] K :=
  (evalAt P η).extendOfNorm (evalAt P Ω)

section ofVector

variable {P : VonNeumannAlgebra K} {Ω η : K}

/-- The operator of a bounded vector `η` sends `x Ω` to `x η` for `x` in `P`. -/
theorem ofVector_apply (hcyc : IsCyclic P Ω) (hη : IsBoundedVector P Ω η) {x : K →L[ℂ] K}
    (hx : x ∈ P) : ofVector P Ω η (x Ω) = x η := by
  obtain ⟨C, hC⟩ := hη
  exact LinearMap.extendOfNorm_eq (f := evalAt P η) (e := evalAt P Ω) hcyc.denseRange
    ⟨C, fun y => hC y y.2⟩ ⟨x, hx⟩

/-- The operator of a bounded vector `η` sends `Ω` to `η`. -/
theorem ofVector_self (hcyc : IsCyclic P Ω) (hη : IsBoundedVector P Ω η) :
    ofVector P Ω η Ω = η := by
  simpa using ofVector_apply hcyc hη (one_mem P)

/-- The operator of a bounded vector lies in the commutant of `P`. -/
theorem ofVector_mem_commutant (hcyc : IsCyclic P Ω) (hη : IsBoundedVector P Ω η) :
    ofVector P Ω η ∈ P.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  refine hcyc.ext fun x hx => ?_
  have h1 : (g * ofVector P Ω η) (x Ω) = (g * x) η := by
    rw [mul_apply_eq_comp, ofVector_apply hcyc hη hx, mul_apply_eq_comp]
  have h2 : (ofVector P Ω η * g) (x Ω) = (g * x) η :=
    ofVector_apply hcyc hη (mul_mem hg hx)
  rw [h1, h2]

end ofVector


/-! ### Right multiplications and the commutation theorem -/

section rmul

variable {P : VonNeumannAlgebra K} {Ω : K}

/-- For a balanced vector, `m Ω` is a bounded vector for every `m` in `P`. -/
theorem IsBalanced.isBoundedVector (hbal : IsBalanced P Ω) {m : K →L[ℂ] K} (hm : m ∈ P) :
    IsBoundedVector P Ω (m Ω) := by
  refine ⟨‖m‖, fun x hx => ?_⟩
  have h1 : x (m Ω) = star (star m * star x) Ω := by
    rw [star_mul, star_star, star_star, mul_apply_eq_comp]
  have h2 : ‖star (star m * star x) Ω‖ = ‖(star m * star x) Ω‖ :=
    hbal _ (mul_mem (star_mem hm) (star_mem hx))
  rw [h1, h2, mul_apply_eq_comp]
  calc ‖star m (star x Ω)‖ ≤ ‖star m‖ * ‖star x Ω‖ := (star m).le_opNorm _
    _ = ‖m‖ * ‖x Ω‖ := by rw [hbal x hx, norm_star m]

/-- Right multiplication by `m`: the operator `x Ω ↦ x m Ω`. -/
noncomputable def rmul (P : VonNeumannAlgebra K) (Ω : K) (m : K →L[ℂ] K) : K →L[ℂ] K :=
  ofVector P Ω (m Ω)

/-- Right multiplication by `m` sends `x Ω` to `x m Ω` for `x` in `P`. -/
theorem rmul_apply (hcyc : IsCyclic P Ω) (hbal : IsBalanced P Ω) {m x : K →L[ℂ] K}
    (hm : m ∈ P) (hx : x ∈ P) : rmul P Ω m (x Ω) = x (m Ω) :=
  ofVector_apply hcyc (hbal.isBoundedVector hm) hx

/-- Right multiplication by `m` sends `Ω` to `m Ω`. -/
theorem rmul_self (hcyc : IsCyclic P Ω) (hbal : IsBalanced P Ω) {m : K →L[ℂ] K}
    (hm : m ∈ P) : rmul P Ω m Ω = m Ω :=
  ofVector_self hcyc (hbal.isBoundedVector hm)

/-- Right multiplication by an element of `P` lies in the commutant of `P`. -/
theorem rmul_mem_commutant (hcyc : IsCyclic P Ω) (hbal : IsBalanced P Ω) {m : K →L[ℂ] K}
    (hm : m ∈ P) : rmul P Ω m ∈ P.commutant :=
  ofVector_mem_commutant hcyc (hbal.isBoundedVector hm)

/-- A cyclic balanced vector for `P` is cyclic for the commutant of `P`. -/
theorem IsCyclic.commutant (hcyc : IsCyclic P Ω) (hbal : IsBalanced P Ω) :
    IsCyclic P.commutant Ω := by
  refine hcyc.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨rmul P Ω x, rmul_mem_commutant hcyc hbal hx, rmul_self hcyc hbal hx⟩

/-- A cyclic vector for `P` is separating for the commutant of `P`. -/
theorem IsCyclic.eq_zero_of_apply_eq_zero (hcyc : IsCyclic P Ω) {r : K →L[ℂ] K}
    (hr : r ∈ P.commutant) (h : r Ω = 0) : r = 0 := by
  refine hcyc.ext fun x hx => ?_
  have := VonNeumannAlgebra.mem_commutant_iff.mp hr x hx
  have h2 : r (x Ω) = x (r Ω) := by
    rw [← mul_apply_eq_comp, ← this, mul_apply_eq_comp]
  rw [h2, h, map_zero, zero_apply]

/-- Two operators of the commutant with the same value at a cyclic vector are equal. -/
theorem IsCyclic.eq_of_apply_eq (hcyc : IsCyclic P Ω) {r s : K →L[ℂ] K}
    (hr : r ∈ P.commutant) (hs : s ∈ P.commutant) (h : r Ω = s Ω) : r = s := by
  have := hcyc.eq_zero_of_apply_eq_zero (sub_mem hr hs) (by simp [h])
  exact sub_eq_zero.mp this

/-- A cyclic balanced vector for `P` is balanced for the commutant of `P`. -/
theorem IsBalanced.commutant (hcyc : IsCyclic P Ω) (hbal : IsBalanced P Ω) :
    IsBalanced P.commutant Ω := by
  have key : ∀ r ∈ P.commutant, ‖star r Ω‖ ≤ ‖r Ω‖ := by
    intro r hr
    have h1 : ∀ v : K, ‖⟪star r Ω, v⟫_ℂ‖ ≤ ‖v‖ * ‖r Ω‖ := by
      intro v
      have hd : Dense {v : K | ∃ x ∈ P, x Ω = v} := hcyc
      refine hd.induction (P := fun v => ‖⟪star r Ω, v⟫_ℂ‖ ≤ ‖v‖ * ‖r Ω‖) ?_
        (isClosed_le (by fun_prop) (by fun_prop)) v
      rintro _ ⟨y, hy, rfl⟩
      have e1 : ⟪star r Ω, y Ω⟫_ℂ = ⟪star y Ω, r Ω⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
          ← mul_apply_eq_comp, ← mul_apply_eq_comp,
          VonNeumannAlgebra.mem_commutant_iff.mp hr y hy]
      rw [e1]
      calc ‖⟪star y Ω, r Ω⟫_ℂ‖ ≤ ‖star y Ω‖ * ‖r Ω‖ := norm_inner_le_norm _ _
        _ = ‖y Ω‖ * ‖r Ω‖ := by rw [hbal y hy]
    have h2 := h1 (star r Ω)
    rw [inner_self_eq_norm_sq_to_K] at h2
    have h3 : ‖star r Ω‖ * ‖star r Ω‖ ≤ ‖star r Ω‖ * ‖r Ω‖ := by
      have : ‖((‖star r Ω‖ : ℂ)) ^ 2‖ = ‖star r Ω‖ * ‖star r Ω‖ := by
        rw [norm_pow, Complex.norm_real, norm_norm, sq]
      rw [← this]
      exact h2
    by_cases h0 : ‖star r Ω‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  intro r hr
  refine le_antisymm (key r hr) ?_
  have := key (star r) (star_mem hr)
  rwa [star_star] at this

/-- **Commutation theorem.** For a cyclic balanced vector `Ω` of a von Neumann algebra `P`, every
operator `r` of the commutant has the same value at `Ω` as some element of `P`. -/
theorem exists_mem_apply_eq (hcyc : IsCyclic P Ω) (hbal : IsBalanced P Ω) {r : K →L[ℂ] K}
    (hr : r ∈ P.commutant) : ∃ m ∈ P, m Ω = r Ω := by
  have hcyc' := hcyc.commutant hbal
  have hbal' := IsBalanced.commutant hcyc hbal
  refine ⟨rmul P.commutant Ω r, ?_, rmul_self hcyc' hbal' hr⟩
  have := rmul_mem_commutant hcyc' hbal' hr
  rwa [VonNeumannAlgebra.commutant_commutant] at this

/-- Bounded vectors of a cyclic balanced vector come from the algebra. -/
theorem IsBoundedVector.exists_mem_apply_eq (hcyc : IsCyclic P Ω) (hbal : IsBalanced P Ω)
    {η : K} (hη : IsBoundedVector P Ω η) : ∃ m ∈ P, m Ω = η := by
  obtain ⟨m, hm, h⟩ := TracialVector.exists_mem_apply_eq hcyc hbal
    (ofVector_mem_commutant hcyc hη)
  exact ⟨m, hm, by rw [h, ofVector_self hcyc hη]⟩

end rmul

end TracialVector
