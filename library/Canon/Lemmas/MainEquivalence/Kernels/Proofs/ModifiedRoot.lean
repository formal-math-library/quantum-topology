import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SliceMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.CoveredWindow
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.RootCover

/-!
# The bundles that loops make of a bundle, with canonical roots

Let a bundle on a curve have a section over the disc at a rational point `x` and a square root of a
line.  A point of the affine Grassmannian at `x` changes the bundle into another one.  Where it has
a chart with spinors, its relative determinant has a canonical square root, and so the new bundle
has a square root of the line, too.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions

* `SatakeTheory.MainEquivalence.canonicalFibre`: the charted points with their canonical roots.
* `SatakeTheory.MainEquivalence.canonicalLoops`: their loops.
* `SatakeTheory.MainEquivalence.modifiedChain`: the change of the bundle, with
  `SatakeTheory.MainEquivalence.nonempty_modifiedChain_hom`.
* `SatakeTheory.MainEquivalence.modifiedRoot`: the new bundle with its root.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj fiberProductFst
  fiberProductSnd prodLift restrictPointsι)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory

namespace OpenWindow.NaturalClass

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {P : ClassicalPrestack k} (c : NaturalClass H P)
  (h : ∀ a, ∃ g, loopTorsorClass k H (P.p.obj a) g = c.cls a)

/-- The bundle of a point after the framed one. -/
def framedAt (a : P.obj) : FramedChain k H 1 :=
  ⟨P.p.obj a, fun _ => (h a).choose⟩

/-- The map of the bundles of a map of points. -/
def framedHom {a b : P.obj} (f : a ⟶ b) : FramedChain.Hom (c.framedAt h a) (c.framedAt h b) where
  base := P.p.map f
  isArc _ := by
    have e := mem_range_of_map_loopTorsorClass
      ((congrArg _ (h a).choose_spec).trans ((c.map_cls f).trans (h b).choose_spec.symm))
    rwa [mul_one] at e

/-- **Points with classes of loops as bundles after a framed one.** -/
def framed : P.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory where
  obj := c.framedAt h
  map f := c.framedHom h f
  map_id a := FramedChain.Hom.ext (P.p.map_id a)
  map_comp f g := FramedChain.Hom.ext (P.p.map_comp f g)
  w := rfl

end OpenWindow.NaturalClass

namespace MainEquivalence

section Canonical

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The chains with roots of the charted points of the affine Grassmannian. -/
def chartedRoots : (chartedFibre 𝒜 F x hH).obj ⥤ RootedChainPoint.{u, u + 1} k H X where
  obj a := a.obj.obj.obj.point
  map f := f.hom.hom.hom.hom

/-- **The points of the affine Grassmannian with their canonical roots**: the charted points with
an isomorphism from the canonical root. -/
abbrev canonicalFibre : ClassicalPrestack k :=
  elementsPrestack (chartedFibre 𝒜 F x hH)
    (canonicalRoots hH (spinorRootChain hH 𝒜 F) (chartedRoots hH 𝒜 F x) fun a => a.property)

/-- These points among all points with roots. -/
abbrev canonicalFibreι : (canonicalFibre hH 𝒜 F x).toBasedCategory ⥤ᵇ
    (grassmannianGerbeAt (H := H) x).toBasedCategory :=
  (elementsProj _ _).comp (restrictPointsι _ _ (isChartedAt.map hH))

variable {x} [Algebra.FinitePresentation k H]
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **The loops of the points of the affine Grassmannian**, up to arcs. -/
def canonicalLoops :
    (canonicalFibre hH 𝒜 F x).toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory :=
  (elementsProj _ _).comp ((chartedClass hH 𝒜 F ht).framed
    (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht))

end Canonical

section Modified

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- **The bundle can be changed by every point of the affine Grassmannian.** -/
theorem exists_modifiedChain :
    ∃ R : ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory ⥤ᵇ
        (sliceTotal (firstBundle L _ x) b).toBasedCategory,
      Nonempty (R.comp (prodLift (sliceMap (firstBundle L _ x) b)
        (toGrassmannianFibre hG σ hH hL)) ⟶ prodLift (fiberProductSnd _ _)
          ((fiberProductFst _ _).comp (canonicalFibreι hH 𝒜 F (x ⟨e 0⟩)))) :=
  (isPointEquivalence_slice hG σ hH hL).exists_lift _

/-- **The change of a bundle** with a section on the disc by a point of the affine Grassmannian. -/
def modifiedChain : ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory ⥤ᵇ
    (sliceTotal (firstBundle L _ x) b).toBasedCategory :=
  (exists_modifiedChain hH 𝒜 F hG σ hL).choose

/-- Its components are the given ones. -/
theorem nonempty_modifiedChain_hom : Nonempty ((modifiedChain hH 𝒜 F hG σ hL).comp
    (prodLift (sliceMap (firstBundle L _ x) b) (toGrassmannianFibre hG σ hH hL)) ⟶
      prodLift (fiberProductSnd _ _)
        ((fiberProductFst _ _).comp (canonicalFibreι hH 𝒜 F (x ⟨e 0⟩)))) :=
  (exists_modifiedChain hH 𝒜 F hG σ hL).choose_spec

/-- **The bundle that a point of the affine Grassmannian makes of a bundle**, with its root. -/
def modifiedRoot : ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L).toBasedCategory :=
  (modifiedChain hH 𝒜 F hG σ hL).comp ((elementsProj _ _).comp (lastBundle L _ x))

end Modified

end MainEquivalence

end SatakeTheory

end
