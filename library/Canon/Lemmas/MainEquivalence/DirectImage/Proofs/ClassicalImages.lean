import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FreeAffine
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.ImageFunctor
import Canon.Lemmas.MainEquivalence.Separated.Proofs.FunctionMaps
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ChartPoints

/-!
# Direct images from the affine prestacks of classical points

A point of a prestack in groupoids that maps to `Y` gives an affine prestack over `Y`.  The direct
images of the structure sheaves of these affine prestacks form a functor to the sheaves on `Y`, and
functions act on them.  A map of points whose map of algebras is free gives a coproduct.

## Main definitions and results

* `SatakeTheory.MainEquivalence.sliceFunctions`: functions on the affine prestack of a point.
* `SatakeTheory.MainEquivalence.exists_classicalImages`: the functor.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CategoryTheory.Adjunction

variable {A B B' : Type*} [Category* A] [Category* B] [Category* B'] {F : A ⥤ B} {F' : A ⥤ B'}
  {S : B ⥤ A} {S' : B' ⥤ A} (adj : F ⊣ S) (adj' : F' ⊣ S') {H : B ⥤ B'} (α : F' ⟶ F ⋙ H)
  [MonoidalCategory B] [MonoidalCategory B'] [H.Monoidal]

/-- **Maps of images of the unit carry endomorphisms of the unit** to their images. -/
theorem map_comp_unitImageMap (b : End (𝟙_ B)) : S.map b ≫ adj.unitImageMap adj' α =
    adj.unitImageMap adj' α ≫ S'.map (ε H ≫ H.map b ≫ η H) := by
  refine (adj'.homEquiv _ _).symm.injective ?_
  rw [adj'.homEquiv_naturality_right_symm, unitImageMap, homEquiv_symm_comp_imageMap, imageMap,
    Equiv.symm_apply_apply, adj.homEquiv_counit]
  have h : F.map (S.map b) ≫ adj.counit.app (𝟙_ B) = adj.counit.app (𝟙_ B) ≫ b :=
    adj.counit.naturality b
  simp [h]

end CategoryTheory.Adjunction

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  linearColours

section

variable {k : Type u} [CommRing k] {Y : Prestack k} {P : ClassicalPrestack k}
  (η : P.animatedPoints ⟶ Y.obj)

/-- The universal point of the affine prestack of the image of a classical point. -/
abbrev initialPoint (A : P.obj) : DiscretePoint (pointSlice Y (imagePoint η A)).proj :=
  ⟨pointSlice.identityPoint Y (imagePoint η A), P.p.obj A,
    (congrArg (Y.proj.app _) (pointSlice.toBase_identityPoint Y _)).trans (hom_app_imagePoint η A)⟩

/-- The universal point is initial. -/
theorem isStronglyInitial_initialPoint (A : P.obj) : IsStronglyInitial (initialPoint η A).pt :=
  HomInitial.isStronglyInitial_identity (imagePoint η A)

end

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k} {P : ClassicalPrestack k}
  (η : P.animatedPoints ⟶ Y.obj)

/-- Functions on the affine prestack of the image of a classical point. -/
abbrev sliceFunctions (A : P.obj) :
    P.p.obj A ≃ₐ[k] End (𝟙_ (ColoursQCoh hm (pointSlice Y (imagePoint η A)))) :=
  functionsAt hm (initialPoint η A) (isStronglyInitial_initialPoint η A)

/-- Functions are pulled back along the maps of classical points. -/
theorem mapUnit_sliceFunctions {A B : P.obj} (m : A ⟶ B)
    {h : pointSlice Y (imagePoint η B) ⟶ pointSlice Y (imagePoint η A)}
    (hh : LiesOverEdge h (imageEdge η m).edge) (a : P.p.obj A) :
    mapUnit (pullbackColourMap hm h) (sliceFunctions hm η A a) =
      sliceFunctions hm η B ((P.p.map m).hom a) := by
  obtain ⟨ε, hε⟩ := hh
  exact mapUnit_functionsAt_of_edge hm h (isStronglyInitial_initialPoint η A)
    (isStronglyInitial_initialPoint η B) (x := initialPoint η A) (x' := initialPoint η B) (ε := ε)
    ((congrArg (Y.proj.app _) hε).trans (hom_app_imageEdge η m)) a

variable {hm} {G : ∀ A : P.obj, ColoursQCoh hm (pointSlice Y (imagePoint η A)) ⥤ ColoursQCoh hm Y}
  (adj : ∀ A, pullbackColourMap hm (pointSlice.toBase Y (imagePoint η A)) ⊣ G A)

include adj in
/-- **Direct images of the structure sheaves of classical points** are a functor to sheaves on which
functions act.  Maps to free algebras give coproducts. -/
theorem exists_imageColours : ∃ (D : P.obj ⥤ ColoursQCoh hm Y)
    (i : ∀ A, D.obj A ≅ (G A).obj (𝟙_ _)),
    (∀ {A B : P.obj} (m : A ⟶ B) (a : P.p.obj A),
      (i A).symm.conj ((G A).map (sliceFunctions hm η A a)) ≫ D.map m =
        D.map m ≫ (i B).symm.conj ((G B).map (sliceFunctions hm η B ((P.p.map m).hom a)))) ∧
    ∀ {A B : P.obj} (m : A ⟶ B) {Λ : Type u} [PreservesColimitsOfShape (Discrete Λ) (G A)]
      {t : Λ → P.p.obj B} (_ : Function.Bijective fun c : Λ →₀ P.p.obj A =>
        c.sum fun l a => (P.p.map m).hom a * t l),
      Nonempty (IsColimit (Cofan.mk (D.obj B) fun l =>
        D.map m ≫ (i B).symm.conj ((G B).map (sliceFunctions hm η B (t l))))) := by
  obtain ⟨D, i, hD⟩ := exists_imageFunctor η.left adj
  have key {A B : P.obj} (m : A ⟶ B) : ∃ (h : pointSlice Y (imagePoint η B) ⟶
      pointSlice Y (imagePoint η A)) (w : h ≫ pointSlice.toBase Y _ = pointSlice.toBase Y _),
      LiesOverEdge h (imageEdge η m).edge ∧
        D.map m = (i A).hom ≫ directImageMap (adj A) (adj B) h w ≫ (i B).inv := by
    obtain ⟨h, w, hh⟩ := exists_sliceMap (imageEdge η m)
    refine ⟨h, w, liesOverEdge_of_app_eq _ hh, ?_⟩
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hD m h w hh
  refine ⟨D, i, fun {A B} m a => ?_, fun {A B} m Λ _ t ht => ?_⟩
  · obtain ⟨h, w, hh, e⟩ := key m
    have h₁ : (G A).map (sliceFunctions hm η A a) ≫ directImageMap (adj A) (adj B) h w =
        directImageMap (adj A) (adj B) h w ≫
          (G B).map (sliceFunctions hm η B ((P.p.map m).hom a)) :=
      ((adj A).map_comp_unitImageMap (adj B) (pullbackColourMapOfEq hm w).hom _).trans
        (congrArg (_ ≫ (G B).map ·) (mapUnit_sliceFunctions hm η m hh a))
    simp [e, Iso.conj_apply, reassoc_of% h₁]
  · obtain ⟨h, w, hh, e⟩ := key m
    have h₁ : Function.Bijective fun c : Λ →₀ End (𝟙_ (ColoursQCoh hm (pointSlice Y
        (imagePoint η A)))) => c.sum fun l b => pulledFunction (pullbackColourMap hm h) b ≫
          sliceFunctions hm η B (t l) := by
      let E := Finsupp.mapRange.addEquiv (ι := Λ) (sliceFunctions hm η A).toAddEquiv
      refine (Function.Bijective.of_comp_iff _ E.bijective).1
        ((congrArg Function.Bijective (funext fun c => ?_)).mpr
          ((sliceFunctions hm η B).bijective.comp ht))
      refine (Finsupp.sum_mapRange_index (hf := map_zero (sliceFunctions hm η A))
        (h := fun l b => pulledFunction (pullbackColourMap hm h) b ≫ sliceFunctions hm η B (t l))
          fun l => ?_).trans ((Finset.sum_congr rfl fun l _ => ?_).trans
            (map_sum (sliceFunctions hm η B) _ _).symm)
      · exact (congrArg (· ≫ _) (map_zero (mapUnit (pullbackColourMap hm h)))).trans zero_comp
      · refine (congrArg (· ≫ _) (mapUnit_sliceFunctions hm η m hh (c l))).trans ?_
        exact (map_mul (sliceFunctions hm η B) (t l) _).symm.trans
          (congrArg (sliceFunctions hm η B) (mul_comm _ _))
    obtain ⟨c⟩ := nonempty_isColimit_directImage w (isStronglyInitial_initialPoint η A)
      (initialPoint η A).over (isStronglyInitial_initialPoint η B) (initialPoint η B).over (adj A)
      (adj B) h₁
    exact ⟨((IsColimit.precomposeHomEquiv (Discrete.natIso fun _ : Discrete Λ => i A) _).symm
      c).ofIsoColimit (Cocone.ext (i B).symm fun l => by simp [e, Iso.conj_apply])⟩

end

/-- **Direct images of the structure sheaves of classical points** are a functor. -/
theorem exists_classicalImages {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    (hY : HasAffineDiagonal Y.proj) {P : ClassicalPrestack k} (η : P.animatedPoints ⟶ Y.obj) :
    ∃ (D : P.obj ⥤ StableHomotopy (isStableCategory_qcoh Y)) (α : ∀ A, P.p.obj A →* End (D.obj A)),
      (∀ {A B : P.obj} (m : A ⟶ B) (a : P.p.obj A),
        α A a ≫ D.map m = D.map m ≫ α B ((P.p.map m).hom a)) ∧
      (∀ {A B : P.obj} (m : A ⟶ B) {Λ : Type u} {t : Λ → P.p.obj B},
        (Function.Bijective fun c : Λ →₀ P.p.obj A => c.sum fun l a => (P.p.map m).hom a * t l) →
          Nonempty (IsColimit (Cofan.mk (D.obj B) fun l => D.map m ≫ α B (t l)))) ∧
      ∀ A : P.obj, ∃ (Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y (imagePoint η A))) ⥤
          StableHomotopy (isStableCategory_qcoh Y))
        (_ : hoPull (pointSlice.toBase Y (imagePoint η A)) ⊣ Q)
        (u : Q.obj (unitObject _) ≅ D.obj A), ∀ a, Q.map ((functionValues (initialPoint η A)
          (isStronglyInitial_initialPoint η A)).symm a) ≫ u.hom = u.hom ≫ α A a := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hA (A : P.obj) : IsAffineMorphism (Hom.points (pointSlice.toBase Y (imagePoint η A))) :=
    (isAffineMorphism_pathReplacement_iff _).1 (isAffineMorphism_pathReplacement_proj _
      (isEquivalence_toAnimated k) hY ⟨_, isStronglyInitial_initialPoint η A⟩)
  have (A : P.obj) : (pullbackColourMap hm (pointSlice.toBase Y (imagePoint η A))).IsLeftAdjoint :=
    isLeftAdjoint_pullbackColourMap_of_isStronglyInitial hY _ (isStronglyInitial_initialPoint η A)
  let G (A : P.obj) := (pullbackColourMap hm (pointSlice.toBase Y (imagePoint η A))).rightAdjoint
  let adj (A : P.obj) : pullbackColourMap hm (pointSlice.toBase Y (imagePoint η A)) ⊣ G A :=
    Adjunction.ofIsLeftAdjoint _
  obtain ⟨D, i, h₁, h₂⟩ := exists_imageColours η adj
  let E := (toColours hm Y).inv
  let α (A : P.obj) : P.p.obj A →* End (E.obj (D.obj A)) := (E.mapEnd _).comp
    ((i A).symm.conj.toMonoidHom.comp (((G A).mapEnd _).comp
      (sliceFunctions hm η A : _ →* End (𝟙_ (ColoursQCoh hm _)))))
  refine ⟨D ⋙ E, α, fun m a => ?_, fun {A B} m Λ t ht => ?_, fun A => ?_⟩
  · exact (E.map_comp _ _).symm.trans ((congrArg E.map (h₁ m a)).trans (E.map_comp _ _))
  · have := preservesCoproducts_affinePushforward
      (pointSlice.leftFibrations_points Y _) (hA A) (adj A) Λ
    obtain ⟨c⟩ := h₂ m ht
    exact ⟨(isColimitCofanMkObjOfIsColimit E _ _ c).ofIsoColimit
      (Cofan.ext (Iso.refl _) fun l => (Category.comp_id _).trans (E.map_comp _ _))⟩
  · let K := toColours hm (pointSlice Y (imagePoint η A))
    let j : (toColours hm Y ⋙ pullbackColourMap hm (pointSlice.toBase Y (imagePoint η A))) ⋙ K.inv ≅
        hoPull (pointSlice.toBase Y (imagePoint η A)) :=
      Functor.isoWhiskerRight (toColoursPull hm _).symm K.inv ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ K.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
    refine ⟨K ⋙ G A ⋙ E, (((toColours hm Y).asEquivalence.toAdjunction.comp (adj A)).comp
      K.asEquivalence.symm.toAdjunction).ofNatIsoLeft j,
        E.mapIso ((G A).mapIso (unitColour hm _) ≪≫ (i A).symm), fun a => ?_⟩
    let φ := (functionValues (initialPoint η A) (isStronglyInitial_initialPoint η A)).symm a
    have h : K.map φ ≫ (unitColour hm _).hom = (unitColour hm _).hom ≫ sliceFunctions hm η A a :=
      ((unitColour hm _).hom_inv_id_assoc (K.map φ ≫ (unitColour hm _).hom)).symm
    have h' : (G A).map (K.map φ) ≫ (G A).map (unitColour hm _).hom ≫ (i A).inv =
        ((G A).map (unitColour hm _).hom ≫ (i A).inv) ≫
          (i A).hom ≫ (G A).map (sliceFunctions hm η A a) ≫ (i A).inv := by
      rw [← (G A).map_comp_assoc, h]
      simp
    exact (E.map_comp _ _).symm.trans ((congrArg E.map h').trans (E.map_comp _ _))

end SatakeTheory.MainEquivalence
