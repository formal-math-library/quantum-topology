import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ResidueForm

/-!
# Residue forms of covectors at the points of a curve

A covector of the stack of bundles has a residue form at every point of the curve, also at a moving
one, in a frame of the bundle on the disc around it.  In an open set over which the bundle has a
section there are frames at all points: the section is expanded in the coordinate.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscCover.Glued.ofFrame`: a torsor with a frame on the disc.
* `SatakeTheory.CoarseFunctor.pointForm`: the residue form at a point.
* `SatakeTheory.CoarseFunctor.IsDiscExpansion`: functions on an open set as power series at a point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace DiscCover

variable {Y : Over (Spec (CommRingCat.of k))} (C : DiscCover Y)
  (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) {σ : C.disc ⟶ E.tot}
  (hσ : σ ≫ E.proj = C.discι)

/-- A frame on the disc restricts to one of the restriction to the open, on the punctured disc. -/
def puncturedFrame : C.punctured ⟶ (E.pullback C.offι).tot :=
  (E.isPullback_pullbackFst C.offι).lift (C.toDisc ≫ σ) C.toOff
    (by rw [Category.assoc, hσ, C.isPullback.w])

theorem puncturedFrame_proj : C.puncturedFrame E hσ ≫ (E.pullback C.offι).proj = C.toOff :=
  IsPullback.lift_snd _ _ _ _

/-- A torsor with a frame on the disc is glued from its restrictions. -/
def Glued.ofFrame : C.Glued (E.pullback C.offι) (C.puncturedFrame E hσ) where
  torsor := E
  off := .ofPullback E C.offι
  frame := σ
  frame_proj := hσ
  comp_off := IsPullback.lift_fst _ _ _ _

end DiscCover

/-- The parameters in the Laurent series. -/
def laurentConst (R : CommAlgCat.{u} k) : R ⟶ CommAlgCat.of k (R : Type u)⸨X⸩ :=
  CommAlgCat.ofHom ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
    (IsScalarTower.toAlgHom k R (R : Type u)⟦X⟧))

variable {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s)

section PointForm

variable {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- The punctured disc lies over the parameters. -/
theorem pointCover_puncι_snd : 𝟙 (puncturedDiscOver k R) ≫ testHom (laurentConst R) =
    (pointCover hx hV hs).puncι ≫ snd X (testScheme R) := by
  rw [DiscCover.puncι, (pointCover hx hV hs).isPullback.w, Category.assoc, pointCover_discι_snd]
  exact (Category.id_comp _).trans (algHomEquivSpec_comp _ _)

variable [Algebra.FinitePresentation k H]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {σ : discOver k R ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))

/-- **The residue form of a covector at a point of the curve**, in a frame on the disc around it. -/
def pointForm : tangentSpace k H (R : Type u)⸨X⸩ →+ R :=
  DiscCover.residueForm (C := pointCover hx hV hs) (laurentConst R) (𝟙 _)
    (pointCover_puncι_snd hV hs hx) (.ofFrame _ E hσ) (DiscCover.puncturedFrame_proj _ E hσ) ξ

/-- The residue form is linear over the parameters. -/
theorem pointForm_smul (a : R) (v : tangentSpace k H (R : Type u)⸨X⸩) :
    pointForm hV hs hx hσ ξ ((laurentConst R).hom a • v) = a * pointForm hV hs hx hσ ξ v :=
  DiscCover.residueForm_smul (C := pointCover hx hV hs) (laurentConst R) (𝟙 _)
    (pointCover_puncι_snd hV hs hx) (.ofFrame _ E hσ) (DiscCover.puncturedFrame_proj _ E hσ) ξ a v

end PointForm

/-- The expansion, at a point with values in `R`, of the functions on an open set of the curve over
`A`. -/
def IsDiscExpansion {A B : CommAlgCat.{u} k} (f : A ⟶ B) {x : testScheme B ⟶ X}
    {R : CommAlgCat.{u} k} (q : B ⟶ R) (hq : ⊤ ≤ (testHom q ≫ x).left ⁻¹ᵁ V)
    (τ : B ⟶ CommAlgCat.of k (R : Type u)⟦X⟧) : Prop :=
  testHom τ ≫ lift x (testHom f) = (pointCover hq hV hs).discι ≫ X ◁ testHom (f ≫ q)

end SatakeTheory.CoarseFunctor

end
