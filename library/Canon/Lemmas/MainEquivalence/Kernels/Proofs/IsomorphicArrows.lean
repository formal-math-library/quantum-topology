import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreProductColours
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts

/-!
# Universal arrows that become isomorphisms

Universal arrows are isomorphisms after a functor together with those they correspond to: along
isomorphisms, along a square and for crystals on fibre products.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.isIso_map_iff`: universal arrows from isomorphic
  objects.
* `SatakeTheory.MainEquivalence.isIso_map_of_pairLift`: universal arrows on fibre products.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory Opposite
open DerivedGeometry.ClassicalPrestack SatakeTheory.HeckeKernel
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable pullbackClass sheafPullback qcohHo)
open InfinityCat.Operators (underlyingToColoursIso)

/-- Universal arrows from isomorphic objects are isomorphisms after the same functors. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.isIso_map_iff {C D E : Type*} [Category* C]
    [Category* D] [Category* E] {G : D ⥤ C} {M M' : C} {N N' : D} {η : M ⟶ G.obj N}
    {η' : M' ⟶ G.obj N'} (hη : G.IsUniversalArrowTo η) (hη' : G.IsUniversalArrowTo η') (i : M ≅ M')
    (K : C ⥤ E) : IsIso (K.map η) ↔ IsIso (K.map η') := by
  obtain ⟨a, ha⟩ := (hη _).2 (i.hom ≫ η')
  obtain ⟨b, hb⟩ := (hη' _).2 (i.inv ≫ η)
  dsimp only at ha hb
  have hab : a ≫ b = 𝟙 _ := (hη _).1 (by simp [reassoc_of% ha, hb])
  have hba : b ≫ a = 𝟙 _ := (hη' _).1 (by simp [reassoc_of% hb, ha])
  have : IsIso a := ⟨b, hab, hba⟩
  have e' := congrArg K.map ha
  rw [K.map_comp, K.map_comp] at e'
  rw [← isIso_comp_left_iff (K.map i.hom), ← e', isIso_comp_right_iff]

/-- Universal arrows on both sides of a square. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.isIso_map_of_square {C D F V Q Z : Type*}
    [Category* C] [Category* D] [Category* F] [Category* V] [Category* Q] [Category* Z]
    {p : D ⥤ C} {f : C ⥤ F} {s : Q ⥤ F} {q : D ⥤ Q} {Φ : F ⥤ V} [Φ.IsEquivalence] {a : C ⥤ V}
    {b : Q ⥤ V} (i : p ⋙ f ≅ q ⋙ s) (ha : a = f ⋙ Φ) (hb : b = s ⋙ Φ) {M : C} {N : D}
    {η : M ⟶ p.obj N} (hη : s.IsUniversalArrowTo (N := q.obj N) (f.map η ≫ i.hom.app N)) {M' : V}
    {N' : Q} {η' : M' ⟶ b.obj N'} (hη' : b.IsUniversalArrowTo η') (e : a.obj M ≅ M') {T : V ⥤ Z}
    (hT : IsIso (T.map (a.map η))) : IsIso (T.map η') := by
  subst ha hb
  have h := (Functor.IsUniversalArrowTo.map_equivalence_iff (K := Φ) (U := 𝟭 Q)
    (Functor.leftUnitor (s ⋙ Φ)).symm _).2 hη
  refine (h.isIso_map_iff hη' e T).1 ?_
  have h₁ : IsIso (T.map (Φ.map (f.map η))) := hT
  simp only [Functor.map_comp]
  infer_instance

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {V P Q S Z : ClassicalPrestack k}
  {A : V.toBasedCategory ⥤ᵇ P.toBasedCategory} {B : V.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {p : P.toBasedCategory ⥤ᵇ S.toBasedCategory} {q : Q.toBasedCategory ⥤ᵇ S.toBasedCategory}
  {θ : A.comp p ⟶ B.comp q}

/-- On prestacks that are a fibre product over reduced algebras, universal arrows are isomorphisms
where they are so on the first factor. -/
theorem isIso_map_of_pairLift
    (hθ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (pairLift A B θ) R)).IsEquivalence)
    (hp : IsUniversallyLeftAdjointable (deRhamMap p)) {M : sheafColours P.deRham}
    {N : sheafColours S.deRham} {η : M ⟶ (colourPullback (deRhamMap p)).obj N}
    (hη : (colourPullback (deRhamMap p)).IsUniversalArrowTo η) {M' : sheafColours V.deRham}
    {N' : sheafColours Q.deRham} {η' : M' ⟶ (colourPullback (deRhamMap B)).obj N'}
    (hη' : (colourPullback (deRhamMap B)).IsUniversalArrowTo η')
    (hM : toSkeleton M' = pullbackClass (deRhamMap A) (toSkeleton M))
    {T : Z.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hT : IsIso ((colourPullback (deRhamMap (T.comp A))).map η)) :
    IsIso ((colourPullback (deRhamMap T)).map η') := by
  obtain ⟨i, hi⟩ := exists_fibreProductColours q hp
  have := Tori.isEquivalence_colourPullback
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ hθ)
  obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (hM.trans (Tori.toSkeleton_colourPullback (deRhamMap A) M).symm)
  exact Functor.IsUniversalArrowTo.isIso_map_of_square i
    (Φ := colourPullback (deRhamMap (pairLift A B θ)))
    (colourPullback_deRhamMap_comp (pairLift A B θ) (fiberProductFst p q))
    (colourPullback_deRhamMap_comp (pairLift A B θ) (fiberProductSnd p q)) (hi hη) hη' e.symm
    ((NatIso.isIso_map_iff (eqToIso (colourPullback_deRhamMap_comp T A)) η).1 hT)

/-- An arrow of crystals that is an isomorphism on some points is one on what goes there. -/
theorem isIso_map_of_restrictPoints {k : Type u} [Field k] [CharZero k]
    {Y S W : ClassicalPrestack k} {P : ObjectProperty Y.obj}
    {hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b}
    {F : Y.toBasedCategory ⥤ᵇ S.toBasedCategory} {M : qcohHo.obj (op Y.deRham)}
    {N : qcohHo.obj (op S.deRham)} {ζ : M ⟶ (sheafPullback (deRhamMap F)).obj N}
    (hi : IsIso ((sheafPullback (deRhamMap (restrictPointsι Y P hP))).map ζ))
    {T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hT : ∀ w, P (T.obj w)) :
    IsIso ((colourPullback (deRhamMap T)).map ((toSheafColours _).map ζ ≫
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap F))).inv.app N)) := by
  refine (NatIso.isIso_map_iff (eqToIso (colourPullback_deRhamMap_comp
    (restrictPointsLift (hP := hP) T hT) (restrictPointsι Y P hP))) _).2 ?_
  let q := colourPullback (deRhamMap (restrictPointsι Y P hP))
  have h : IsIso (q.map ((toSheafColours _).map ζ)) := by
    rw [colourPullback_map_toSheafColours]
    exact Functor.map_isIso _ _
  let e := (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap F))).symm.app N
  have h' := (congrArg IsIso (q.map_comp ((toSheafColours _).map ζ) e.hom)).mpr
    (IsIso.comp_isIso' h (q.mapIso e).isIso_hom)
  exact (Functor.mapIso (colourPullback (deRhamMap (restrictPointsLift (hP := hP) T hT)))
    (@asIso _ _ _ _ _ h')).isIso_hom

end SatakeTheory.MainEquivalence

end
