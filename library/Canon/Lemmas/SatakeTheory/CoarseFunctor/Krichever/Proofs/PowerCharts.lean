import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TuplesCover

/-!
# Charts of the powers of a curve

The tuples of points of a scheme, as the points of a power, have entries, and the tuples with
entries in given opens are a chart of all tuples.

## Main definitions

* `SatakeTheory.CoarseFunctor.tupleEntry`: the entries of a tuple.
* `SatakeTheory.CoarseFunctor.powerChart`: the tuples with entries in given opens.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  AlgebraicGeometry.BeilinsonDrinfeld
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack)
open ClassicalLanglands hiding schemePrestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {b : ℕ}

variable (X) in
/-- Tuples as points of the power. -/
def tuplesPowerIso (ι : Type u) [Finite ι] :
    tuplesDeRham X ι ≅ (schemeDeRham k).obj (power X ι) :=
  @asIso _ _ _ _ (tuplesToPower X ι) (isIso_of_isIso_points (isIso_points_tuplesToPower X ι))

/-- An entry of a tuple, as a point of the curve. -/
def tupleEntry (a : Fin (b + 1)) : tuplesDeRham X (Labels.{u} b) ⟶ (schemePrestack X).deRham :=
  (tuplesPowerIso X (Labels.{u} b)).hom ≫ (schemeDeRham k).map (coord (𝟙 _) ⟨a⟩)

/-- The entries of the tuples on a diagonal. -/
theorem tuplesDiagonal_tupleEntry {c : ℕ} (φ : Labels.{u} b → Labels.{u} c) (a : Fin (b + 1)) :
    tuplesDiagonal X φ ≫ tupleEntry a = tupleEntry (φ ⟨a⟩).down := by
  have h := (coord_comp (powerMap X φ) (𝟙 _) ⟨a⟩).symm.trans
    ((congrArg (coord · _) ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      (coord_comp_powerMap φ (𝟙 _) ⟨a⟩))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tuplesToPower_naturality X φ)).trans
    ((Category.assoc _ _ _).trans (congrArg (tuplesToPower X _ ≫ ·) ?_)))
  exact ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ h)

/-- The points of a power with entries in given opens. -/
def powerOpen (U : Fin (b + 1) → X.left.Opens) : (power X (Labels.{u} b)).left.Opens :=
  ⨅ a, (coord (𝟙 (power X (Labels.{u} b))) ⟨a⟩).left ⁻¹ᵁ U a

/-- The tuples with entries in given opens, as a part of all tuples. -/
def powerChart (U : Fin (b + 1) → X.left.Opens) :
    (schemePrestack (openOver (powerOpen U))).deRham ⟶ tuplesDeRham X (Labels.{u} b) :=
  openDeRham (powerOpen U) ≫ (tuplesPowerIso X (Labels.{u} b)).inv

end SatakeTheory.CoarseFunctor

end
