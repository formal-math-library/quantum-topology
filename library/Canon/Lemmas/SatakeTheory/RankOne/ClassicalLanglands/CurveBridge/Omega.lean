import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Lattices
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega.Presheaf
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Place

/-!
# The canonical bundle of a smooth projective curve

Its generic fibre is the module of differentials of the function field, and the lattice at a place
consists of the forms regular there.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.CurveBridge

open _root_.ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

variable [AlgebraicGeometry.IsIntegral X]

omit [AlgebraicGeometry.IsIntegral X] in
/-- Around every point there is an affine open whose differentials have a basis of one element. -/
theorem exists_omegaChart (x : X) : ∃ (U : X.Opens) (_ : x ∈ U), IsAffineOpen U ∧
    letI := (constants f U).toAlgebra
    Nonempty (Basis Unit Γ(X, U) Ω[Γ(X, U)⁄k]) := by
  obtain ⟨U, hU, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f U).toAlgebra
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := Γ(X, U))
  have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := Γ(X, U)) 1
  exact ⟨U, hx, hU, ⟨Module.basisUnique Unit (Module.finrank_eq_of_rank_eq (n := 1) h)⟩⟩

end SatakeTheory.RankOne.ClassicalLanglands.CurveBridge
