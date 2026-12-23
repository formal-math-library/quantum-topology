import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.LocusPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.OpenLocus.UnitLocus
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.OpenSubfunctor.Proofs.Universal

/-!
# Universal maps restrict to loci of invertibility

Let the points of a functor `X` map universally to a derived stack `F` and let a function on `F`
restrict to a function on `X`.  Then the points of `X` at which the function is invertible map
universally to the part of `F` where it is.

## Main definitions and results

* `DerivedGeometry.FunctionLocus.locusMap`: the restricted map.
* `DerivedGeometry.FunctionLocus.isUniversalMapTo_locusMap`: it is universal.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.FunctionLocus

open _root_.DerivedGeometry _root_.DerivedGeometry.FunctionLocus

variable {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u} {a : ∀ R, X.obj R → R}
  (ha : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : X.obj R), f.hom (a R x) = a S (X.map f x))
  {F : Over (animatedAlgebras k)} (η : (ClassicalPrestack.ofFunctor X).animatedPoints ⟶ F)
  {r : ∀ x : F.left _⦋0⦌, pointRing (animatedAlgebras.piZero k) F.hom x}
  (e : ∀ t : X.Elements,
    pointRing (animatedAlgebras.piZero k) F.hom (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.1)

include ha in
/-- At the points of the subfunctor the function is invertible. -/
theorem mem_unitLocus
    (hre : ∀ t, (e t).hom.hom (r (η.left.app (op ⦋0⦌) (nerveEquiv.symm t))) = a t.1 t.2)
    (s : (locus a ha).Elements) :
    η.left.app (op ⦋0⦌) (nerveEquiv.symm ((locusPoints a ha).obj s)) ∈
      unitLocus (animatedAlgebras.piZero k) F.hom r := by
  change IsUnit (r _)
  have h : IsUnit ((e _).hom.hom (r (η.left.app _ (nerveEquiv.symm ((locusPoints a ha).obj s))))) :=
    (hre _).symm ▸ s.2.2
  have h' := h.map (e ((locusPoints a ha).obj s)).inv.hom
  exact (congrArg IsUnit (congrArg (fun m => m.hom (r (η.left.app _
    (nerveEquiv.symm ((locusPoints a ha).obj s))))) (e _).hom_inv_id)).mp h'

variable (hre : ∀ t, (e t).hom.hom (r (η.left.app (op ⦋0⦌) (nerveEquiv.symm t))) = a t.1 t.2)

/-- The restricted map. -/
abbrev locusMap : (ClassicalPrestack.ofFunctor (locus a ha)).animatedPoints ⟶
    Over.mk ((InfinityCat.fullSubcomplex F.left
      (unitLocus (animatedAlgebras.piZero k) F.hom r)).ι ≫ F.hom) :=
  OpenSubfunctor.restrictMap η (mem_unitLocus ha η e hre)

/-- The restricted map into the points, on the nerve. -/
theorem locusMap_ι :
    (locusMap ha η e hre).left ≫ (InfinityCat.fullSubcomplex F.left
        (unitLocus (animatedAlgebras.piZero k) F.hom r)).ι =
      nerveMap (locusPoints a ha) ≫ η.left :=
  OpenSubfunctor.restrictMap_ι η (mem_unitLocus ha η e hre)

variable [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (he : ∀ {t t' : X.Elements} (f : t ⟶ t'),
    pointMap (animatedAlgebras.piZero k) F.hom ((nerve.edgeMk f).map η.left) ≫ (e t').hom =
      (e t).hom ≫ f.1)

include hT he in
/-- **The restricted map is universal.** -/
theorem isUniversalMapTo_locusMap (hη : IsUniversalMapTo IsDerivedStack η)
    (hr : IsNaturalElement (animatedAlgebras.piZero k) F.hom r) :
    IsUniversalMapTo IsDerivedStack (locusMap ha η e hre) := by
  refine OpenSubfunctor.isUniversalMapTo_restrictMap η _ hT e he (hasEtaleLocalisations a ha)
    (fun t z h hz => ?_) hη (fun x y d hx => hr.mem_unitLocus_of_edge d hx)
    (isDerivedStack_unitLocus hη.2.1 hr)
  refine (OpenSubfunctor.existsUnique_factor _
    ((e t).inv ≫ pointMap (animatedAlgebras.piZero k) F.hom h) ?_).exists
  change IsUnit (a _ _)
  rw [← ha]
  have hu : IsUnit ((pointMap (animatedAlgebras.piZero k) F.hom h).hom
      ((e t).inv.hom (a t.1 t.2))) := by
    have he' : (e t).inv.hom (a t.1 t.2) = r (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) :=
      (congrArg (e t).inv.hom (hre t).symm).trans
        (congrArg (fun m => m.hom (r _)) (e t).hom_inv_id)
    rw [he', hr h]
    exact hz
  exact hu

end SatakeTheory.RankOne.DerivedGeometry.FunctionLocus

end
