import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.DivisorSurjective
import Canon.MainEquivalence.GluedAtlas

/-!
# Torus bundles glued by points of the torus

Points of a torus over the overlap of two charts of a curve glue torus bundles with frames. To
change the bundle at a point of the curve that lies on the second chart only, we multiply the point
of the torus by a cocharacter of a coordinate there.

We also name the functions that span the cohomology of the lines of the positive roots, and the
number by which the dimensions of this cohomology exceed those of the global sections. The latter
varies linearly with the torus bundle, by the theorem of Riemann and Roch.

## Main definitions

* `LanglandsStatement.TorusFrame.ofPoint`: the frame of the bundle glued by a point of the torus.
* `LanglandsStatement.TorusFrame.IsSpanning`: functions that span the cohomology.
* `LanglandsStatement.TorusFrame.excess`: the difference of the dimensions.
* `SatakeTheory.MainEquivalence.IsChartCoordinate`: coordinates at a point of the second chart.
* `SatakeTheory.MainEquivalence.movePoint`: points of the torus times cocharacters of a coordinate.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra Module
  SatakeTheory.MainEquivalence TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section OfPoint

variable (P : BorelTorus k H Λ) (C : TwoChartCover X.hom)
  (γ : Multiplicative Λ →* C.toTwoChartCurve.A)

/-- Points of the torus glue torus bundles. -/
theorem exists_sections : ∃ (F : SchemeTorsor P.torusGroup X)
    (s₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ F.tot)
    (s₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ F.tot),
    s₀ ≫ F.proj = C.ι₀ ∧ s₁ ≫ F.proj = C.ι₁ ∧
      algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s₁ =
        CartesianMonoidalCategory.lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ s₀)
          (algHomEquivSpec (AddMonoidAlgebra.lift k _ Λ γ)) ≫ F.act :=
  SchemeTorsor.exists_transition C.isPullback_ι
    (BunUnipotent.isOpenPair_chartι C.isAffineOpen₀ C.isAffineOpen₁ C.sup_eq_top) _

/-- **The torus bundle glued by a point of the torus**, with its frame. -/
def ofPoint : TorusFrame (exists_sections P C γ).choose where
  cover := C
  sect₀ := (exists_sections P C γ).choose_spec.choose
  sect₁ := (exists_sections P C γ).choose_spec.choose_spec.choose
  point := γ
  sect₀_proj := (exists_sections P C γ).choose_spec.choose_spec.choose_spec.1
  sect₁_proj := (exists_sections P C γ).choose_spec.choose_spec.choose_spec.2.1
  transition := (exists_sections P C γ).choose_spec.choose_spec.choose_spec.2.2

end OfPoint

variable {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)
  {ι Y : Type u} [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- Functions on the overlap for positive roots that span the first cohomology of their lines. -/
structure IsSpanning {n : ℕ} (i : Fin n → ι) (f : Fin n → w.curve.A) : Prop where
  root_mem (t : Fin n) : D.P.root (i t) ∈ P.positiveRoots
  span_sup_coboundaries (j : ι) (hj : D.P.root j ∈ P.positiveRoots) :
    Submodule.span k (f '' {t | i t = j}) ⊔ w.coboundaries (D.P.root j) = ⊤

/-- The dimensions of the first cohomology of the lines of the positive roots, minus those of their
global sections. -/
def excess : ℤ :=
  ∑ᶠ (j : ι) (_ : D.P.root j ∈ P.positiveRoots),
    ((finrank k (w.curve.A ⧸ w.coboundaries (D.P.root j)) : ℤ) -
      finrank k (LinearMap.ker (BunUnipotent.lineDifference (CommAlgCat.ofHom w.curve.i₀)
        (CommAlgCat.ofHom w.curve.i₁) (w.point (ofAdd (D.P.root j))))))

end LanglandsStatement.TorusFrame

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

/-- **A coordinate at a point off the first chart**, as a function on the overlap without zeros and
poles at the other points off this chart. -/
structure IsChartCoordinate (C : TwoChartCover X.hom) (t : X.left.presheaf.stalk (ratPointImage x))
    (τ : C.toTwoChartCurve.Aˣ) : Prop where
  notMem : ratPointImage x ∉ C.U₀
  eq_ofGerm : FunctionField.ofOverlap C (1 ⊗ₜ (τ : C.toTwoChartCurve.A)) = FunctionField.ofGerm t
  ord_eq_zero {y : Place k (FunctionField X)}
    (hy : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring)
    (hy' : y ≠ FunctionField.place x) :
    ord y (FunctionField.ofOverlap C (1 ⊗ₜ (τ : C.toTwoChartCurve.A))) = 0

/-- **A point of a torus changed by a cocharacter** `κ` of a unit. -/
def movePoint {A Λ : Type*} [CommRing A] [AddCommGroup Λ] (γ : Multiplicative Λ →* A) (τ : Aˣ)
    (κ : Λ →+ ℤ) : Multiplicative Λ →* A :=
  γ * (Units.coeHom A).comp ((zpowersHom _ τ).comp (AddMonoidHom.toMultiplicative κ))

end SatakeTheory.MainEquivalence

end
