import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinMaps
import Canon.Lemmas.MainEquivalence.NilpotentCone.Proofs.SectionsAtPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.SplitUnit
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PointParts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint

/-!
# Sections over a curve and a contractible prestack

Let `S` be a prestack that is contractible over all algebras, and `X` a smooth projective curve.  A
section over `S × X_dR` of a vector bundle is determined at a point of the curve.  So the functions
on `S × X_dR` are the elements of the ground field.

## Main results

* `SatakeTheory.MainEquivalence.eq_of_colourPullback_pointSection`: sections of vector bundles.
* `SatakeTheory.MainEquivalence.exists_eq_smul_of_isPointwiseEquivalence`: functions.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
  AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  SatakeTheory.CoarseFunctor SatakeTheory.Tori Simplicial Opposite

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Inverse images of vector bundles. -/
theorem toSkeleton_mem_bundleClasses {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    (f : Y ⟶ Z) {A : sheafColours Z} (hA : toSkeleton A ∈ bundleClasses Z) :
    toSkeleton ((LanglandsSpectral.colourPullback f).obj A) ∈ bundleClasses Y :=
  (toSkeleton_colourPullback f A).symm ▸ pullbackClass_mem_bundleClasses f hA

/-- The projection from a product with a contractible factor. -/
theorem isPointwiseEquivalence_prodSnd {k : Type u} [Field k] {S : Prestack k}
    (hS : IsPointwiseEquivalence (toPoint S)) (D : Prestack k) :
    IsPointwiseEquivalence (prod.snd S D) := by
  have : IsIso (prod.snd (point k) D) := ⟨prod.lift (toPoint D) (𝟙 D),
    prod.hom_ext (toPoint_ext _ _)
      (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
    prod.lift_snd _ _⟩
  have h := (hS.prodMap D).comp (isPointwiseEquivalence_of_isIso (prod.snd (point k) D))
  rwa [prod.map_snd, Category.comp_id] at h

variable {k : Type u} [Field k] [CharZero k] {S : Prestack k}
  (hS : IsPointwiseEquivalence (toPoint S))

include hS

/-- A contractible prestack has an initial dg point over the ground field. -/
theorem exists_isStronglyInitial_of_isPointwiseEquivalence :
    ∃ w : (dgPoints S : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w ∧
      (dgPoints.algebra S).app _ w = algebraVertex (resolvedObj k (.of k k)) := by
  have h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (toPoint S)) :=
    hS.rlp_monomorphisms S.property
  have := h (Limits.initial.to (point k).points) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Limits.initial.to S.points) (Limits.initial.to (point k).points)
    (Hom.points (toPoint S)) (𝟙 _) := ⟨Limits.initial.hom_ext _ _⟩
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌))
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (.of k k)))
  exact Tori.exists_dgPoint_of_isStronglyInitial
    ((isEquivalence_points_of_isPointwiseEquivalence hS).isStronglyInitial_of_app
      (hx.symm ▸ isStronglyInitial_ofAlgebraFunctor_ground k)) hx

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})

/-- **Sections over a curve** of a vector bundle are determined at a point of the curve. -/
theorem eq_of_colourPullback_pointSection {E : sheafColours (prod S (tuplesDeRham X PUnit.{u + 1}))}
    (hE : toSkeleton E ∈ bundleClasses _) {s s' : 𝟙_ _ ⟶ E}
    (h : (LanglandsSpectral.colourPullback (pointSection S z)).map s =
      (LanglandsSpectral.colourPullback (pointSection S z)).map s') : s = s' := by
  have := quasicategory_dgAlgebra k
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  obtain ⟨w, hw, hw'⟩ := exists_isStronglyInitial_of_isPointwiseEquivalence hS
  let T := toSheafColours (prod S (tuplesDeRham X PUnit.{u + 1}))
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k)
    (prod S (tuplesDeRham X PUnit.{u + 1}))
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso E
  let e' : T.obj (Tori.unitSheaf _) ≅ 𝟙_ _ := e
  let j : T.obj ((tensorClass (toSkeleton E)).obj (Tori.unitSheaf _)) ≅ E :=
    (i.app (Tori.unitSheaf _)).symm ≪≫ whiskerRightIso e' E ≪≫ λ_ E
  obtain ⟨f, hf⟩ := T.map_surjective (e'.hom ≫ s ≫ j.inv)
  obtain ⟨f', hf'⟩ := T.map_surjective (e'.hom ≫ s' ≫ j.inv)
  have key : f = f' := eq_of_tuple hw (fun a n hn => ?_) hE z (connectiveHo_unitSheaf _) ?_
  · rw [← cancel_epi e'.hom, ← cancel_mono j.inv, Category.assoc, Category.assoc, ← hf, ← hf', key]
  · rcases hn.lt_or_gt with hn | hn
    · exact connectiveHo_unitSheaf _ _ a n hn
    · exact homologyVanishes_structureSheaf hw' a hn
  · have h₁ := colourPullback_map_toSheafColours (CoarseFunctor.atPoint S z) f
    have h₂ := colourPullback_map_toSheafColours (CoarseFunctor.atPoint S z) f'
    refine (toSheafColours S).map_injective (h₁.symm.trans (Eq.trans ?_ h₂))
    rw [hf, hf', Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (fun g => _ ≫ g ≫ _) h

attribute [local instance] preadditiveColours linearColours linear_pullbackColourMap

/-- **Functions on a curve** over a contractible prestack are constant. -/
theorem exists_eq_smul_of_isPointwiseEquivalence [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (s : 𝟙_ (ColoursQCoh hm (prod S (tuplesDeRham X PUnit.{u + 1}))) ⟶ 𝟙_ _) :
    ∃ c : k, s = c • 𝟙 _ := by
  obtain ⟨z⟩ := nonempty_tuplePoint (k := k) X PUnit.{u + 1}
  have := isEquivalence_pullbackColourMap hm _ (isEquivalence_points_of_isPointwiseEquivalence hS)
  let P := pullbackColourMap hm (pointSection S z)
  let F := pullbackColourMap hm (toPoint S)
  let G := CoarseFunctor.toColours hm (point k) ⋙ F
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso hm (point k)
  let e : G.obj (unitObject (point k)) ≅ P.obj (𝟙_ _) :=
    F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso P
  obtain ⟨f, hf⟩ := G.map_surjective (e.hom ≫ P.map s ≫ e.inv)
  obtain ⟨c, rfl⟩ := exists_eq_smul_unitObject f
  refine ⟨c, eq_of_colourPullback_pointSection hS z (one_mem (bundleClasses _)) ?_⟩
  change P.map s = P.map (c • 𝟙 _)
  rw [P.map_smul, P.map_id, ← cancel_epi e.hom, ← cancel_mono e.inv, Category.assoc, ← hf,
    G.map_smul, G.map_id]
  simp

end SatakeTheory.MainEquivalence

end
