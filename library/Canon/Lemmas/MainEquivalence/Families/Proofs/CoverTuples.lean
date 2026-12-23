import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedValues
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverBundles
import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleTuples
import Canon.Lemmas.MainEquivalence.Kernels.LoopActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ShiftedValues

/-!
# Bundles with the points of a cover

Over a cover with an ordered set of points of the curve there are bundles with these points.  Maps
of the cover over the base that permute the points permute them on the bundles, too.

## Main results

* `SatakeTheory.MainEquivalence.coverTuple_tuplePart`: the points.
* `SatakeTheory.MainEquivalence.moveFirst_coverTuple`: the permutations.
* `SatakeTheory.MainEquivalence.coverFirst_bundlePart`: the first bundles of pairs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd deRhamMap)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open SatakeTheory.OneLabel (based_ext prod_ext)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Maps to tuples of points are determined by the tuples. -/
theorem ext_pointsStack {ι : Type u} {Y : ClassicalPrestack k}
    {F G : Y.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory} (h : ∀ y, F.obj y = G.obj y) :
    F = G := by
  have : (pointsStack X ι).p.Faithful := inferInstanceAs (CategoryOfElements.π _).Faithful
  refine based_ext (CategoryTheory.Functor.ext h fun a b m =>
    (pointsStack X ι).p.map_injective ?_)
  have h₁ := Functor.congr_hom F.w m
  have h₂ := Functor.congr_hom G.w m
  rw [Functor.comp_map] at h₁ h₂
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine h₁.trans ?_
  refine Eq.trans ?_ (congrArg (fun g => _ ≫ g ≫ _) h₂.symm)
  simp

/-- Tuples of points over an affine scheme. -/
theorem deRhamMap_pointsOver {R : CommAlgCat.{u} k} {κ : Type u}
    (z : κ → ((algSpec (.of k)).obj (op R) ⟶ X)) :
    deRhamMap (pointsOver z) ≫ stackTuples X κ =
      pointsToScheme (𝟙 _) ≫ _root_.MainEquivalence.tupleMap z := by
  have h : (toSpec R).comp (_root_.MainEquivalence.schemeTuple z) = pointsOver z :=
    ofFunctorMap_comp_eq (by
      ext A f
      exact funext fun i => congrArg (· ≫ z i) (Category.comp_id ((algSpec (.of k)).map f.op)))
  have h' : pointsToScheme (𝟙 ((algSpec (.of k)).obj (op R))) = deRhamMap (toSpec R) :=
    (congrArg (deRhamMap (toSpec R) ≫ ·) ((Prestack.schemeDeRham k).map_id _)).trans
      (Category.comp_id _)
  have h₁ := (congrArg deRhamMap h).symm.trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm
  exact (congrArg (· ≫ stackTuples X κ) h₁).trans ((Category.assoc _ _ _).trans
    (congrArg (· ≫ _root_.MainEquivalence.tupleMap z) h').symm)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {m : ℕ} {z : Fin m → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {b : Equiv.Perm (Fin m) → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  {hφ : ∀ σ, (b σ).comp φ = φ}

/-- The bundles over a cover, without the points. -/
theorem coverTuple_bundlePart :
    deRhamMap (coverTuple L φ z) ≫ Tori.bundlePart X (squareRootGerbe L) _ =
      deRhamMap (fiberProductSnd φ (rootBase L S)) ≫ deRhamMap (rootOver L) :=
  (Tori.prodLift_bundlePart _ _).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm

/-- Their points. -/
theorem coverTuple_tuplePart :
    deRhamMap (coverTuple L φ z) ≫ Tori.tuplePart (squareRootGerbe L) _ =
      deRhamMap (fiberProductFst φ (rootBase L S)) ≫ pointsToScheme (𝟙 _) ≫
        _root_.MainEquivalence.tupleMap fun i : ULift.{u} (Fin m) => z i.down := by
  refine (Tori.prodLift_tuplePart _ _).trans (Eq.trans ?_ (congrArg
    (deRhamMap (fiberProductFst φ (rootBase L S)) ≫ ·) (deRhamMap_pointsOver _)))
  exact (congrArg (· ≫ _) (LanglandsTheory.deRhamMap_comp_eq _ _).symm).trans (Category.assoc _ _ _)

/-- **The permutations of the points of a cover.** -/
theorem moveFirst_coverTuple
    (hz : ∀ σ j, (algSpec (.of k)).map (affineMap (b σ)).op ≫ z j = z (σ j))
    (σ : Equiv.Perm (Fin m)) :
    deRhamMap (moveFirst (rootBase L S) (hφ σ)) ≫ deRhamMap (coverTuple L φ z) =
      deRhamMap (coverTuple L φ z) ≫ ModuleSlots.permutePoints m L σ := by
  refine (LanglandsTheory.deRhamMap_comp_eq _ _).trans ((congrArg deRhamMap (prod_ext ?_ ?_)).trans
    (LanglandsTheory.deRhamMap_comp_eq _ _).symm)
  · rfl
  · refine ext_pointsStack fun y => ?_
    exact pointsOver_obj_of_permute (z := fun i : ULift.{u} (Fin m) => z i.down)
      (s := ULift.map σ) (fun i => hz σ i.down) ((fiberProductFst φ (rootBase L S)).obj y)

variable {U : Over (Spec (CommRingCat.of k))} {p : U ⟶ (algSpec (.of k)).obj (op S)} {w : U ⟶ X}

/-- Maps of the cover over the base are seen at the first bundle. -/
theorem deRhamMap_moveFirst_coverFirst
    {a : (affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory} (h : a.comp φ = φ) :
    deRhamMap (moveFirst (pairsToBase (p := p) (v := w) L) h) ≫ deRhamMap (coverFirst L φ) =
      deRhamMap (coverFirst L φ) ≫ deRhamMap (moveFirst (rootBase L S) h) :=
  deRhamMap_moveFirst_pairOfEq _ h

/-- The first bundles of pairs over a cover. -/
theorem coverFirst_bundlePart :
    deRhamMap ((coverFirst (p := p) (v := w) L φ).comp (coverTuple L φ z)) ≫
        Tori.bundlePart X (squareRootGerbe L) _ =
      deRhamMap (fiberProductSnd φ (pairsToBase (p := p) (v := w) L)) ≫
        deRhamMap (fiberProductFst _ _) ≫ deRhamMap (rootOver L) := by
  have h : (coverFirst (p := p) (v := w) L φ).comp (fiberProductSnd φ (rootBase L S)) =
      (fiberProductSnd φ (pairsToBase L)).comp (fiberProductFst _ _) := pairOfEq_comp_snd _
  rw [← LanglandsTheory.deRhamMap_comp_eq, Category.assoc, coverTuple_bundlePart, ← Category.assoc,
    LanglandsTheory.deRhamMap_comp_eq, h, ← LanglandsTheory.deRhamMap_comp_eq, Category.assoc]

end SatakeTheory.MainEquivalence

end
