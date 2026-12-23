import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.ExteriorSums
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadValues

/-!
# Classes of exterior products

The power of a classifying stack `pt/G` is a classifying stack of every group with the points of the
power of `G`.  The class of a sheaf of an exterior product of representations is the product of the
classes of its factors, on the power as on the prestack spread over the power of the curve.

## Main results

* `MainEquivalence.isClassifyingStack_power`
* `MainEquivalence.eq_prod_of_isRepresentationClass`
* `MainEquivalence.pullbackClass_spreadValues`
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory SatakeTheory SSet
  AlgebraicGeometry
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)

noncomputable section

namespace MainEquivalence

variable {k A K : Type u} [Field k] [CharZero k] [CommRing A] [HopfAlgebra k A] [CommRing K]
  [HopfAlgebra k K] {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}

/-- **The power of a classifying stack** is the classifying stack of every group with the points of
the power. -/
theorem isClassifyingStack_power (hη : IsClassifyingStack k A η) {m : ℕ}
    (e : affineGroupFunctor k K ≅ powerGroup k A m) :
    IsClassifyingStack k K (Z := prestackPower BG m)
      (animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingMap η m) := by
  obtain ⟨K₀, _, _, e₀, h⟩ := exists_isClassifyingStack_power hη m
  have hc {G G' G'' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G ⟶ G') (ψ : G' ⟶ G'') :
      animatedPointsMap (classifyingHom φ) ≫ animatedPointsMap (classifyingHom ψ) =
        animatedPointsMap (classifyingHom (φ ≫ ψ)) := Over.OverMorphism.ext rfl
  let j : classifyingPoints k K ≅ classifyingPoints k K₀ :=
    { hom := animatedPointsMap (classifyingHom (e ≪≫ e₀.symm).hom)
      inv := animatedPointsMap (classifyingHom (e ≪≫ e₀.symm).inv)
      hom_inv_id := by rw [hc, Iso.hom_inv_id]; exact Over.OverMorphism.ext rfl
      inv_hom_id := by rw [hc, Iso.inv_hom_id]; exact Over.OverMorphism.ext rfl }
  have hj : animatedPointsMap (classifyingHom e.hom) =
      j.hom ≫ animatedPointsMap (classifyingHom e₀.hom) := by
    rw [hc, Iso.trans_hom, Iso.symm_hom, Category.assoc, e₀.inv_hom_id, Category.comp_id]
  refine ⟨h.1, h.2.1, fun W hW hP => ?_⟩
  rw [hj, Category.assoc]
  have : IsIso j.hom := j.isIso_hom
  exact (isLocalAlong_of_isIso hW j.hom).comp (h.2.2 W hW hP)

/-- Isomorphic representations have the same class. -/
theorem eq_of_isRepresentationClass {Z : Prestack k} {η : classifyingPoints k K ⟶ Z.obj}
    (hη : IsClassifyingStack k K η) {V V' : FDComod.{u, u} k K} (i : V ≅ V') {c c' : SheafClasses Z}
    (h : IsRepresentationClass η (degreeZero V) c)
    (h' : IsRepresentationClass η (degreeZero V') c') : c = c' := by
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k K) ⟶ (Prestack.dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (TrivialTorsors.toBase k K)) η.left s :=
    exists_isResolvedLift (Over.w η)
  obtain ⟨Φ, x, hΦ, hx⟩ := exists_representationFunctor hη hs
  exact (h.unique hη ⟨s, x V, hs, rfl, hx V⟩).trans ((Prestack.sheafClass_eq_iff.2
    ⟨eqToIso (hΦ V).symm ≪≫ Φ.mapIso i ≪≫ eqToIso (hΦ V')⟩).trans
      (IsRepresentationClass.unique hη ⟨s, x V', hs, rfl, hx V'⟩ h'))

variable (hη : IsClassifyingStack k A η) {n : ℕ}
  {e : affineGroupFunctor k K ≅ powerGroup k A (n + 1)} {p : Fin (n + 1) → (A →ₐc[k] K)}
  (hp : ∀ (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k K R) i,
    (e.hom.app R).hom g i = pointsPrecomp (p i) R g)
  {U : Fin (n + 1) → FDComod.{u, u} k A} {c : Fin (n + 1) → SheafClasses BG}
  (hc : ∀ i, IsRepresentationClass η (degreeZero (U i)) (c i))
  {f : SheafClasses (prestackPower BG (n + 1))}
  (hf : IsRepresentationClass (Z := prestackPower BG (n + 1))
    (animatedPointsMap (classifyingHom e.hom) ≫ powerClassifyingMap η (n + 1))
    (degreeZero (exteriorProduct p U)) f)

include hη hp hc hf

/-- **The class of an exterior product** is the product of the classes of its factors. -/
theorem eq_prod_of_isRepresentationClass :
    f = ∏ i, pullbackClass (ObjectProperty.homMk (powerEval BG (n + 1) i)) (c i) := by
  have hK := isClassifyingStack_power hη e
  obtain ⟨χ, hχ, hmul⟩ := exists_representationClass hK
  exact (IsRepresentationClass.unique hK hf (hχ _)).trans ((map_foldr_ofFn
    (fun i => eq_of_isRepresentationClass hK i (hχ _) (hχ _)) hmul _).trans
      (Finset.prod_congr rfl fun i _ => IsRepresentationClass.unique hK (hχ _)
        ((hc i).pullbackClass (isInducedClassifyingMap_powerEval η e hp i))))

/-- On the prestack spread over the power of a curve it is the product of the classes at the
labels. -/
theorem pullbackClass_spreadValues (X : Over (Spec (CommRingCat.of k))) :
    pullbackClass (spreadValues X BG n) f =
      ∏ i, pullbackClass (Tori.entryValue X BG ⟨i⟩) (c i) := by
  rw [eq_prod_of_isRepresentationClass hη hp hc hf, map_prod]
  refine Finset.prod_congr rfl fun i _ => (Prestack.pullbackClass_pullbackClass _ _ _).trans ?_
  exact congrArg (pullbackClass · (c i)) (ObjectProperty.hom_ext _ (powerLift_powerEval _ i))

end MainEquivalence

end
