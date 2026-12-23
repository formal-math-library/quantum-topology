import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.TwistSpace
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TwoCharts

/-!
# Two opens with coordinates

A smooth projective curve over an algebraically closed field of characteristic zero is the union of
two affine opens with coordinates, and their intersection has a coordinate and a rational point.

## Main results

* `SatakeTheory.exists_rationalPoint_subset`: rational points in opens.
* `SatakeTheory.exists_two_isCoordinate`: the two opens.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}

/-- Non-empty opens of a scheme of finite type have a rational point. -/
theorem exists_rationalPoint_subset [LocallyOfFiniteType X.hom] {U : X.left.Opens}
    (hU : Nonempty U) :
    ∃ x : testScheme (CommAlgCat.of k k) ⟶ X, Set.range x.left ⊆ (U : Set X.left) := by
  let : U.toScheme.Over (Spec (CommRingCat.of k)) := ⟨U.ι ≫ X.hom⟩
  have : LocallyOfFiniteType (BeilinsonDrinfeldGrassmannian.toBase k U.toScheme) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  obtain ⟨p⟩ := hU
  obtain ⟨q, hq, -⟩ :=
    BeilinsonDrinfeldGrassmannian.exists_rationalPoint_specializes (X := U.toScheme) (k := k) p
  refine ⟨Over.homMk (q ≫ U.ι) ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans (hq.trans (by simp [testScheme]))
  · rintro _ ⟨y, rfl⟩
    exact (q y).2

variable [CharZero k] [IsSmoothProjectiveCurve X.hom]

variable (X) in
/-- **The curve is the union of two affine opens with coordinates.** -/
theorem exists_two_isCoordinate :
    ∃ (V₁ V₂ : X.left.Opens) (s₁ : Γ(X.left, V₁)) (s₂ : Γ(X.left, V₂)) (s₁₂ : Γ(X.left, V₁ ⊓ V₂))
      (x : testScheme (CommAlgCat.of k k) ⟶ X), V₁ ⊔ V₂ = ⊤ ∧ IsAffineOpen V₁ ∧ IsAffineOpen V₂ ∧
        IsAffineOpen (V₁ ⊓ V₂) ∧ IsCoordinate X.hom s₁ ∧ IsCoordinate X.hom s₂ ∧
          IsCoordinate X.hom s₁₂ ∧ Set.range x.left ⊆ (V₁ ⊓ V₂ : X.left.Opens) := by
  have := CurveBridge.isIntegral X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨y⟩ : Nonempty (closedPoints X.left) :=
    (dense_iff_closure_eq.2 (closure_closedPoints (X := X.left))).nonempty.to_subtype
  obtain ⟨V₁, V₂, -, -, n, -, -, h₁, h₂, h, hV, -, -, -, -, -, -, hc, -⟩ :=
    RankOne.LanglandsSpectral.CurveClasses.exists_twoCharts y
  have key {U : X.left.Opens} (c : DerivedGeometry.CoordinateSystem k Γ(X.left, U) (Fin 1)) :
      IsCoordinate X.hom (c.coord 0) := ⟨c.basis, c.basis_apply 0⟩
  obtain ⟨c₁⟩ := hc V₁ (by simp)
  obtain ⟨c₂⟩ := hc V₂ (by simp)
  obtain ⟨c⟩ := hc (V₁ ⊓ V₂) (by simp)
  obtain ⟨x, hx⟩ := exists_rationalPoint_subset n
  exact ⟨V₁, V₂, _, _, _, x, hV, h₁, h₂, h, key c₁, key c₂, key c, hx⟩

end SatakeTheory
