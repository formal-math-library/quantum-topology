import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal
import Canon.Lemmas.LanglandsSpectral.CF.Proofs.JointlyConservative
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SeveralSigns
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose

/-!
# Crystals negated by the signs above and below a morphism

Let a morphism of prestacks in groupoids take the involutions of the points above to those below.
Under a point the maps from it are a cover, above and below, of the points with elements of a
functor.  Then the crystals that the involutions negate are near the point those on the points of
its algebra, above as below.  So universal arrows between them are isomorphisms.

## Main definitions and results

* `SatakeTheory.sliceElements`: the maps from a point, as elements of a functor.
* `SatakeTheory.IsSignSlice`: they are a cover for several involutions.
* `SatakeTheory.isKeptUniversal_elements`: universal arrows on the points with elements.
* `SatakeTheory.IsSignSlice.isIso_of_isUniversalArrowTo`: universal arrows near a point.
* `SatakeTheory.isIso_of_isUniversalArrowTo_of_slices`: universal arrows between negated crystals.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (sheafPullback qcohHo)
open SatakeTheory.Hecke (elementsPullback)

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [CommRing k] {Q D : ClassicalPrestack k}

/-- The maps from a point, as the images of an element there. -/
def sliceElements (G : Q.obj ⥤ Type u) {w : Q.obj} (g : G.obj w) :
    (sliceBase w).toBasedCategory ⥤ᵇ (elementsPrestack Q G).toBasedCategory where
  toFunctor := CategoryOfElements.map (coyonedaEquiv.symm g)
  w := rfl

/-- The maps from a point go to those from its image. -/
def sliceImage (F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory) (w : Q.obj) :
    (sliceBase w).toBasedCategory ⥤ᵇ (sliceBase (F.obj w)).toBasedCategory where
  toFunctor :=
    { obj c := ⟨F.obj c.1, F.map c.2⟩
      map φ := CategoryOfElements.homMk _ _ (F.map φ.1)
        ((F.map_comp _ _).symm.trans (congrArg F.map φ.2))
      map_id c := CategoryOfElements.ext _ _ _ (F.map_id c.1)
      map_comp φ ψ := CategoryOfElements.ext _ _ _ (F.map_comp φ.1 ψ.1) }
  w := congrArg (CategoryOfElements.π (coyoneda.obj (op w)) ⋙ ·) F.w

end

variable {k : Type u} [Field k] {Q D : ClassicalPrestack k}

/-- **The maps from a point are a cover** of the points with elements of a functor, for several
involutions that do nothing on the elements. -/
structure IsSignSlice {I : Type} (β : I → Q.baseCenter) (G : Q.obj ⥤ Type u) {w : Q.obj}
    (g : G.obj w) : Prop where
  map_eq (i : I) (y : Q.obj) (t : G.obj y) : G.map ((β i).1.app y) t = t
  exists_isSignCover : ∃ E s,
    IsSignCover (fun i => elementsCentre (β i) G (map_eq i)) E (sliceElements G g) s

/-- The square of a morphism with its pullback to the points with elements. -/
theorem deRhamMap_elementsPullback_comp (F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory)
    (G : D.obj ⥤ Type u) :
    deRhamMap (elementsProj Q (F.toFunctor ⋙ G)) ≫ deRhamMap F =
      deRhamMap (elementsPullback F G) ≫ deRhamMap (elementsProj D G) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

variable [CharZero k]

attribute [local instance] preadditiveCrystals

/-- **Universal arrows stay universal** on the points with elements. -/
theorem isKeptUniversal_elements {F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory}
    (hF : Prestack.IsUniversallyLeftAdjointable (deRhamMap F)) {M : qcohHo.obj (op Q.deRham)}
    {N : qcohHo.obj (op D.deRham)} {η : M ⟶ (sheafPullback (deRhamMap F)).obj N}
    (hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η) (G : D.obj ⥤ Type u) :
    Prestack.IsKeptUniversal (deRhamMap_elementsPullback_comp F G) η :=
  isKeptUniversal_of_isPullback_right hF
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj D G))
    (isPullback_points_deRhamMap (t := elementsProj Q (F.toFunctor ⋙ G))
      (a := elementsPullback F G) (InfinityCat.isPullback_nerve_elementsBaseMap F.toFunctor G)
      (deRhamMap_elementsPullback_comp F G)) (deRhamMap_elementsPullback_comp F G) hη

omit [CharZero k] in
/-- Under a point the prestack is the points of its algebra, whatever the map there. -/
theorem isPointwiseEquivalence_deRhamMap_sliceBase {S : ClassicalPrestack k} (z : S.obj)
    {R : CommAlgCat.{u} k}
    (H : (sliceBase z).toBasedCategory ⥤ᵇ (ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    (hH : IsIso (ClassicalPrestack.valueAt H (⟨z, 𝟙 z⟩ : (coyoneda.obj (op z)).Elements) :
      R ⟶ S.p.obj z)) : Prestack.IsPointwiseEquivalence (deRhamMap H) := by
  let s : (sliceBase z).obj := (⟨z, 𝟙 z⟩ : (coyoneda.obj (op z)).Elements)
  have hs : ∀ t : (sliceBase z).obj, Nonempty (s ⟶ t) ∧ Subsingleton (s ⟶ t) := fun t =>
    ⟨⟨CategoryOfElements.homMk _ _ t.2 (Category.id_comp _)⟩, ⟨fun f g =>
      CategoryOfElements.ext _ _ _ (((Category.id_comp _).symm.trans f.2).trans
        (g.2.symm.trans (Category.id_comp _)))⟩⟩
  refine (isPointwiseEquivalence_deRhamMap_pointsTo (Z := sliceBase z) s
    fun t _ => hs t).of_comp_left ?_
  change Prestack.IsPointwiseEquivalence
    (deRhamMap ((pointsTo (Z := sliceBase z) s).comp H))
  rw [pointsTo_comp_eq]
  let e : R ≅ S.p.obj z := @asIso _ _ _ _ _ hH
  change Prestack.IsPointwiseEquivalence ((functorDeRham k).map (coyoneda.map e.hom.op))
  refine Prestack.isPointwiseEquivalence_of_rlp ?_
  have : IsIso (Prestack.Hom.points ((functorDeRham k).map (coyoneda.map e.hom.op))) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map
      ((functorDeRham k).map (coyoneda.map e.hom.op))))
  exact MorphismProperty.rlp_of_isIso _ _

/-- The points under a point and under its image have the same crystals. -/
theorem isEquivalence_hoPullback_sliceImage (F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory)
    (w : Q.obj) : (hoPullback (sliceImage F w)).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (hoPullback (sliceToPoints (F.obj w))).IsEquivalence :=
    (isPointwiseEquivalence_deRhamMap_sliceToPoints (F.obj w)).isEquivalence_qcohHo_map
  have h : (hoPullback ((sliceImage F w).comp (sliceToPoints (F.obj w)))).IsEquivalence :=
    (isPointwiseEquivalence_deRhamMap_sliceBase w _ (inferInstanceAs
      (IsIso (D.p.map (F.map (𝟙 w)) ≫ eqToHom (F.w_obj w))))).isEquivalence_qcohHo_map
  rw [← hoPullback_comp] at h
  exact Functor.isEquivalence_of_comp_left (hoPullback (sliceToPoints (F.obj w))) _

/-- Isomorphisms are seen on the points with elements when every point has one. -/
theorem isIso_of_forall_elements {A B : qcohHo.obj (op Q.deRham)} (f : A ⟶ B)
    {Φ : Q.obj → Q.obj ⥤ Type u} (g : ∀ w, (Φ w).obj w)
    (hf : ∀ w, IsIso ((sheafPullback (deRhamMap (elementsProj Q (Φ w)))).map f)) : IsIso f := by
  have := Prestack.quasicategory_qcoh (deRham Q)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective A
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective B
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq f
  refine (isInvertibleEdge_iff_isIso_class c).1 (isInvertibleEdge_of_forall_dmodPullback
    (fun w : Q.obj => elementsProj Q (Φ w))
    (fun w _ p => ⟨w, (⟨w, g w⟩ : (Φ w).Elements), w, 𝟙 w, ⟨𝟙 w⟩, ?_⟩) c fun w => ?_)
  · rw [Q.p.map_id]
    exact ⟨RingHom.Smooth.id _, p, rfl⟩
  · have := Prestack.quasicategory_qcoh (deRham (elementsPrestack Q (Φ w)))
    exact (isInvertibleEdge_iff_isIso_class _).2 (hf w)

/-- Universal arrows between parts that the functor makes equivalent are isomorphisms. -/
theorem isIso_of_isUniversalArrowTo_of_parts {A B : Type*} [Category* A] [Category* B] {G : B ⥤ A}
    {P : ObjectProperty A} {S : ObjectProperty B} (h : ∀ N : S.FullSubcategory, P (G.obj N.obj))
    [(P.lift (S.ι ⋙ G) h).IsEquivalence] {M : A} (hM : P M) {N : B} (hN : S N) {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) : IsIso η :=
  isIso_of_isUniversalArrowTo_of_lift (S.ι ⋙ G) P h hM (N := ⟨N, hN⟩) (η := η) fun W =>
    (hη W.obj).comp (S.fullyFaithfulι.homEquiv (X := ⟨N, hN⟩) (Y := W)).bijective

variable {I J : Type} [Finite I] [Finite J] {β : I → Q.baseCenter} {γ : J → D.baseCenter}
  {F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory} {w : Q.obj} {G' : Q.obj ⥤ Type u} {g' : G'.obj w}
  {G : D.obj ⥤ Type u} {g : G.obj (F.obj w)}

/-- **Universal arrows between negated crystals near a point** and its image are isomorphisms. -/
theorem IsSignSlice.isIso_of_isUniversalArrowTo (h' : IsSignSlice β G' g') (h : IsSignSlice γ G g)
    {R : HoCrystals (elementsPrestack D G) ⥤ HoCrystals (elementsPrestack Q G')}
    (hR : R ⋙ hoPullback (sliceElements G' g') =
      hoPullback (sliceElements G g) ⋙ hoPullback (sliceImage F w))
    (hR' : ∀ K, (∀ j, negatedCrystals (hoCentre _ (elementsCentre (γ j) G (h.map_eq j))) K) →
      ∀ i, negatedCrystals (hoCentre _ (elementsCentre (β i) G' (h'.map_eq i))) (R.obj K))
    {M : HoCrystals (elementsPrestack Q G')}
    (hM : ∀ i, negatedCrystals (hoCentre _ (elementsCentre (β i) G' (h'.map_eq i))) M)
    {N : HoCrystals (elementsPrestack D G)}
    (hN : ∀ j, negatedCrystals (hoCentre _ (elementsCentre (γ j) G (h.map_eq j))) N)
    {η : M ⟶ R.obj N} (hη : R.IsUniversalArrowTo η) : IsIso η := by
  have := Prestack.quasicategory_qcoh (elementsPrestack Q G').deRham
  have := Prestack.quasicategory_qcoh (elementsPrestack D G).deRham
  obtain ⟨hβ, E, s, hE⟩ := h'
  obtain ⟨hγ, E', s', hE'⟩ := h
  let P : ObjectProperty (HoCrystals (elementsPrestack Q G')) := fun K =>
    ∀ i, negatedCrystals (hoCentre _ (elementsCentre (β i) _ (hβ i))) K
  let S : ObjectProperty (HoCrystals (elementsPrestack D G)) := fun K =>
    ∀ j, negatedCrystals (hoCentre _ (elementsCentre (γ j) _ (hγ j))) K
  have hE₁ := hE.isEquivalence
  have hE₂ := hE'.isEquivalence
  have := isEquivalence_hoPullback_sliceImage F w
  have : (P.lift (S.ι ⋙ R) fun K => hR' K.obj K.property).IsEquivalence := by
    have h : (P.lift (S.ι ⋙ R) (fun K => hR' K.obj K.property) ⋙ P.ι ⋙
        hoPullback (sliceElements G' g')).IsEquivalence := by
      have e : P.lift (S.ι ⋙ R) (fun K => hR' K.obj K.property) ⋙ P.ι ⋙
          hoPullback (sliceElements G' g') =
          (S.ι ⋙ hoPullback (sliceElements G g)) ⋙ hoPullback (sliceImage F w) :=
        congrArg (S.ι ⋙ ·) hR
      rw [e]
      exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hE₂ this
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ _ hE₁ h
  exact isIso_of_isUniversalArrowTo_of_parts (P := P) (S := S) (fun K => hR' K.obj K.property) hM hN
    hη

variable (hF : Prestack.IsUniversallyLeftAdjointable (deRhamMap F)) {f : I → J}
  (hf : ∀ i y, F.map ((β i).1.app y) = (γ (f i)).1.app (F.obj y))
  {M : qcohHo.obj (op Q.deRham)} (hM : ∀ i, negatedCrystals (Q.hoCentre (β i)) M)
  {N : qcohHo.obj (op D.deRham)} (hN : ∀ j, negatedCrystals (D.hoCentre (γ j)) N)
  {η : M ⟶ (sheafPullback (deRhamMap F)).obj N}
  (hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η)

include hF hf hM hN hη

/-- **Universal arrows between crystals that the involutions negate**, above and below, are
isomorphisms. -/
theorem isIso_of_isUniversalArrowTo_of_slices
    (h : ∀ w : Q.obj, ∃ (G : D.obj ⥤ Type u) (g : G.obj (F.obj w)),
      IsSignSlice β (F.toFunctor ⋙ G) g ∧ IsSignSlice γ G g) : IsIso η := by
  have := Prestack.quasicategory_qcoh Q.deRham
  have := Prestack.quasicategory_qcoh D.deRham
  choose G g hQ hD using h
  refine isIso_of_forall_elements η (Φ := fun w => F.toFunctor ⋙ G w) g fun w => ?_
  have := Prestack.quasicategory_qcoh (elementsPrestack Q (F.toFunctor ⋙ G w)).deRham
  have := Prestack.quasicategory_qcoh (elementsPrestack D (G w)).deRham
  refine (isIso_comp_right_iff _ (eqToHom (CategoryTheory.Functor.congr_obj
    (Prestack.sheafPullback_square (deRhamMap_elementsPullback_comp F (G w))) N))).1
      ((hQ w).isIso_of_isUniversalArrowTo (hD w)
        (R := hoPullback (elementsPullback F (G w))) ?_ (fun K hK i => ?_)
        (fun i => negatedCrystals_hoPullback _ (fun _ => rfl) (hM i))
        (fun j => negatedCrystals_hoPullback _ (fun _ => rfl) (hN j))
        (isKeptUniversal_elements hF hη (G w)))
  · exact (hoPullback_comp (sliceElements (F.toFunctor ⋙ G w) _) (elementsPullback F (G w))).trans
      (hoPullback_comp (sliceImage F w) (sliceElements (G w) (g w))).symm
  · exact negatedCrystals_hoPullback (elementsPullback F (G w))
      (β := elementsCentre (β i) _ ((hQ w).map_eq i))
      (γ := elementsCentre (γ (f i)) _ ((hD w).map_eq (f i)))
      (fun y => CategoryOfElements.ext _ _ _ (hf i y.1)) (hK (f i))

end SatakeTheory

end
