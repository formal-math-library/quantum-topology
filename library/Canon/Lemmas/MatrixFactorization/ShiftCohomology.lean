import Canon.MatrixFactorization.CohomologyFunctor
import Canon.MatrixFactorization.Operations
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The cohomology of shifted graded factorizations

For variables of degree `2`, the shift `⟨1⟩` of a graded factorization exchanges the cohomology
of the two parities, and the grading shift `{k}` moves the cohomology up by `k` degrees: explicit
linear equivalences, which take the class of a cocycle to the class of the same cocycle.
-/

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The reduced differential of `M⟨1⟩` is the negative of that of `M`. -/
theorem dBar_shift (M : GradedFactorization ι n w) : M.shift.dBar = -M.dBar :=
  reduce_neg M.basis M.basis M.d

/-- The part of parity `ε` of `M⟨1⟩` is the part of parity `ε + 1` of `M`. -/
theorem homogeneousPart_shift (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) :
    M.shift.homogeneousPart ε j = M.homogeneousPart (ε + 1) j := by
  have e : {g | M.shift.parity g = ε ∧ M.shift.deg g = j}
      = {g | M.parity g = ε + 1 ∧ M.deg g = j} := by
    ext g
    show M.parity g + 1 = ε ∧ M.deg g = j ↔ M.parity g = ε + 1 ∧ M.deg g = j
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    constructor
    · rintro ⟨h1, h3⟩
      exact ⟨by rw [← h1, add_assoc, h2, add_zero], h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨by rw [h1, add_assoc, h2, add_zero], h3⟩
  show Finsupp.supported ℚ ℚ _ = Finsupp.supported ℚ ℚ _
  rw [e]

/-- The part of degree `j` of `M{k}` is the part of degree `j - k` of `M`. -/
theorem homogeneousPart_gradingShift (M : GradedFactorization ι n w) (k : ℤ) (ε : ZMod 2)
    (j : ℤ) : (M.gradingShift k).homogeneousPart ε j = M.homogeneousPart ε (j - k) := by
  have e : {g | (M.gradingShift k).parity g = ε ∧ (M.gradingShift k).deg g = j}
      = {g | M.parity g = ε ∧ M.deg g = j - k} := by
    ext g
    show M.parity g = ε ∧ M.deg g + k = j ↔ M.parity g = ε ∧ M.deg g = j - k
    constructor
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by omega⟩
  show Finsupp.supported ℚ ℚ _ = Finsupp.supported ℚ ℚ _
  rw [e]

/-- Two quotients of cocycles by coboundaries, for differentials with the same kernel and the same
range and for the same homogeneous part, are the same. -/
noncomputable def cocycleQuotientEquiv {V : Type} [AddCommGroup V] [Module ℚ V]
    {δ δ' : V →ₗ[ℚ] V} {H H' : Submodule ℚ V} (hk : LinearMap.ker δ = LinearMap.ker δ')
    (hr : LinearMap.range δ = LinearMap.range δ') (hH : H = H') :
    (↥(LinearMap.ker δ ⊓ H) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ ⊓ H)) ≃ₗ[ℚ]
      (↥(LinearMap.ker δ' ⊓ H') ⧸ (LinearMap.range δ').submoduleOf (LinearMap.ker δ' ⊓ H')) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by rw [hk, hH]))
    (by
      subst hH
      ext ⟨x, hx⟩
      simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨y, hy, hy', e⟩
        have : y = x := congrArg Subtype.val e
        subst this
        rwa [← hr]
      · intro h
        exact ⟨x, by rwa [hk], by rwa [hr], rfl⟩)

/-- The cohomology of `M⟨1⟩` in parity `ε` is the cohomology of `M` in parity `ε + 1`. -/
noncomputable def cohomologyShiftEquiv (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) :
    M.shift.cohomology ε j ≃ₗ[ℚ] M.cohomology (ε + 1) j :=
  cocycleQuotientEquiv (V := M.Gen →₀ ℚ) (δ := M.shift.dBar) (δ' := M.dBar)
    (by rw [dBar_shift]; exact LinearMap.ker_neg _)
    (by rw [dBar_shift]; exact LinearMap.range_neg _) (homogeneousPart_shift M ε j)

/-- The cohomology of `M{k}` in degree `j` is the cohomology of `M` in degree `j - k`. -/
noncomputable def cohomologyGradingShiftEquiv (M : GradedFactorization ι n w) (k : ℤ)
    (ε : ZMod 2) (j : ℤ) : (M.gradingShift k).cohomology ε j ≃ₗ[ℚ] M.cohomology ε (j - k) :=
  cocycleQuotientEquiv (V := M.Gen →₀ ℚ) (δ := (M.gradingShift k).dBar) (δ' := M.dBar) rfl rfl
    (homogeneousPart_gradingShift M k ε j)

end GradedFactorization

end MatrixFactorization
