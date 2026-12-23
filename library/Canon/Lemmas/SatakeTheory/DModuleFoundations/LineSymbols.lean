import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Canon.Lemmas.SatakeTheory.DModuleFoundations.CotangentVectors

/-!
# The cotangent bundle of the projective line

Where two coordinates satisfy `x y = 1`, the symbols `ξ` and `η` of their derivations are related by
`η = -x² ξ`. So the cotangent bundle of the projective line is glued from two planes by
`y = 1 / x` and `η = -x² ξ`.

## Main results

* `ClassicalLanglands.restrictSymbols_of_mul_eq_one`: the change of coordinate.
* `ClassicalLanglands.restrictSymbols_lineField`: the gluing over the projective line.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry AlgebraicGeometry.projectiveLine CategoryTheory DerivedGeometry
  HomogeneousLocalization TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing MvPolynomial.gradedAlgebra

section General

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U V W : X.left.Opens}

theorem exists_coordinateSystem_of_eq_basicOpen (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {g : Γ(X.left, U)} (e : W = X.left.basicOpen g)
    (h : W ≤ U) : ∃ d : CoordinateSystem k Γ(X.left, W) (Fin n),
      ∀ i, d.coord i = restrictSections X h (c.coord i) := by
  subst e
  exact ⟨basicOpenCoordinates X hU g c, fun _ => rfl⟩

theorem vectorFieldApply_deriv_coord (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (i : Fin n) :
    vectorFieldApply ((vectorFieldsEquivDerivation hU).symm (c.deriv i)) (c.coord i) = 1 := by
  have h := DFunLike.congr_fun ((vectorFieldsEquivDerivation hU).apply_symm_apply (c.deriv i))
    (c.coord i)
  exact h.trans ((c.deriv_coord i i).trans (if_pos rfl))

theorem vectorFieldApply_restrictVectorField (h : W ≤ U) (θ : vectorFields X U) (a : Γ(X.left, U)) :
    vectorFieldApply (restrictVectorField h θ) (restrictSections X h a) =
      restrictSections X h (vectorFieldApply θ a) :=
  (θ.1.2.1 ⟨U, le_rfl⟩ ⟨W, h⟩ h a).symm

/-- **Change of coordinate**: where `x y = 1` the symbols `ξ` and `η` of the derivations of the
coordinates `x` and `y` are related by `η = -x² ξ`. -/
theorem restrictSymbols_of_mul_eq_one (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) (h₁ : W ≤ U) (h₂ : W ≤ V)
    (hW : W = X.left.basicOpen (c.coord 0)) {y : Γ(X.left, V)}
    (hxy : restrictSections X h₁ (c.coord 0) * restrictSections X h₂ y = 1)
    {θ : vectorFields X U} {ψ : vectorFields X V} (hθ : vectorFieldApply θ (c.coord 0) = 1)
    (hψ : vectorFieldApply ψ y = 1) :
    restrictSymbols X h₂ (vectorSymbol X V ψ) =
      functionSymbol X W (-restrictSections X h₁ (c.coord 0) ^ 2) *
        restrictSymbols X h₁ (vectorSymbol X U θ) := by
  have hd := exists_coordinateSystem_of_eq_basicOpen (W := W) hU c (g := c.coord 0) hW h₁
  obtain ⟨d, hd⟩ := hd
  have key : vectorSymbol X W (restrictVectorField h₂ ψ) =
      functionSymbol X W (-d.coord 0 ^ 2) * vectorSymbol X W (restrictVectorField h₁ θ) :=
    vectorSymbol_of_mul_eq_one (hW ▸ hU.basicOpen _) d (y := restrictSections X h₂ y)
      (by rw [hd, hxy])
      (by rw [hd, vectorFieldApply_restrictVectorField, hθ, map_one])
      (by rw [vectorFieldApply_restrictVectorField, hψ, map_one])
  exact (restrictSymbols_vectorSymbol h₂ ψ).trans (key.trans (congrArg₂ (· * ·)
    (congrArg (fun a => functionSymbol X W (-a ^ 2)) (hd 0))
      (restrictSymbols_vectorSymbol h₁ θ).symm))

end General

variable (k : Type u) [Field k]

/-- The chart of the projective line where a homogeneous coordinate does not vanish. -/
abbrev lineChart (j : Fin 2) : (projectiveLine k).left.Opens :=
  Proj.basicOpen (grading 1 k) (MvPolynomial.X j)

theorem isAffineOpen_lineChart (j : Fin 2) : IsAffineOpen (lineChart k j) :=
  (projectiveSpaceChartData 1 k).isAffineOpen_chart j

/-- The functions on a chart of the projective line are the polynomials in the ratio of the
homogeneous coordinates. -/
def lineChartFunctions (j : Fin 2) :
    MvPolynomial (Fin 1) k ≃ₐ[k] Γ((projectiveLine k).left, lineChart k j) :=
  AlgEquiv.ofRingEquiv (f := (chartEquiv k j).trans (Proj.basicOpenIsoAway (grading 1 k)
    (MvPolynomial.X j) (coordinate_mem 1 k j) one_pos).commRingCatIsoToRingEquiv) fun a =>
      (congrArg (Proj.awayToSection (grading 1 k) (MvPolynomial.X j)).hom
        (MvPolynomial.eval₂Hom_C _ _ a)).trans (baseHom_projectiveSpaceToBase 1 k j a).symm

/-- The coordinate on a chart of the projective line. -/
def lineCoordinate (j : Fin 2) :
    CoordinateSystem k Γ((projectiveLine k).left, lineChart k j) (Fin 1) :=
  .ofMvPolynomial (lineChartFunctions k j)

theorem lineCoordinate_coord (j : Fin 2) (i : Fin 1) :
    (lineCoordinate k j).coord i = coordinateRatio 1 k j (j + 1) :=
  congrArg (Proj.awayToSection (grading 1 k) (MvPolynomial.X j)).hom
    (MvPolynomial.eval₂Hom_X' _ _ i)

/-- The derivation of the coordinate on a chart of the projective line, as a vector field. -/
def lineField (j : Fin 2) : vectorFields (projectiveLine k) (lineChart k j) :=
  (vectorFieldsEquivDerivation (isAffineOpen_lineChart k j)).symm ((lineCoordinate k j).deriv 0)

theorem restrict_lineCoordinate_mul :
    restrictSections (projectiveLine k) (inf_le_left : lineChart k 0 ⊓ lineChart k 1 ≤ _)
        ((lineCoordinate k 0).coord 0) *
      restrictSections (projectiveLine k) (inf_le_right : lineChart k 0 ⊓ lineChart k 1 ≤ _)
        ((lineCoordinate k 1).coord 0) = 1 := by
  rw [lineCoordinate_coord, lineCoordinate_coord]
  refine (coordinateRatio_mul 1 k 0 1 0).trans ?_
  exact (congrArg _ ((projectiveSpaceChartData 1 k).ratio_self (0 : Fin 2))).trans (map_one _)

/-- **The cotangent bundle of the projective line**: with the coordinates `x` and `y` on the charts
and the symbols `ξ` and `η` of their derivations, the two planes are glued by `y = 1 / x` and
`η = -x² ξ`. -/
theorem restrictSymbols_lineField :
    restrictSymbols (projectiveLine k) (inf_le_right : lineChart k 0 ⊓ lineChart k 1 ≤ _)
        (vectorSymbol (projectiveLine k) _ (lineField k 1)) =
      functionSymbol (projectiveLine k) _ (-restrictSections (projectiveLine k)
          (inf_le_left : lineChart k 0 ⊓ lineChart k 1 ≤ _) ((lineCoordinate k 0).coord 0) ^ 2) *
        restrictSymbols (projectiveLine k) (inf_le_left : lineChart k 0 ⊓ lineChart k 1 ≤ _)
          (vectorSymbol (projectiveLine k) _ (lineField k 0)) := by
  refine restrictSymbols_of_mul_eq_one (isAffineOpen_lineChart k 0) (lineCoordinate k 0)
    inf_le_left inf_le_right ?_ (restrict_lineCoordinate_mul k)
      (vectorFieldApply_deriv_coord (isAffineOpen_lineChart k 0) _ 0)
        (vectorFieldApply_deriv_coord (isAffineOpen_lineChart k 1) _ 0)
  rw [lineCoordinate_coord]
  exact (basicOpen_coordinateRatio 1 k 0 1).symm

end ClassicalLanglands
