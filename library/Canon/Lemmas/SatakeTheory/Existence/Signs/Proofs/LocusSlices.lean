import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SignSlices
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SeenPurity

/-!
# Negated crystals supported on a locus above and below a morphism

Let a morphism of prestacks in groupoids take the involutions of the points above to those below.
Under a point of a cut-out locus above, let the maps from it be a cover of the points of the locus
with elements of a functor, and the maps from its image one of the points below.  Then a universal
arrow from a crystal that is supported on the locus and negated by the involutions to such a crystal
below is an isomorphism on the locus.

## Main definitions and results

* `SatakeTheory.elementsMap`: a map of functors on the points with elements.
* `SatakeTheory.isIso_map_restrictPointsι_of_slices`: universal arrows on the locus.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (sheafPullback qcohHo)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory.Hecke (elementsPullback)

noncomputable section

namespace SatakeTheory

section Elements

variable {k : Type u} [CommRing k] {Q : ClassicalPrestack k} {G' G : Q.obj ⥤ Type u} (c : G' ⟶ G)

/-- A map of functors, on the points with elements. -/
def elementsMap :
    (elementsPrestack Q G').toBasedCategory ⥤ᵇ (elementsPrestack Q G).toBasedCategory where
  toFunctor := CategoryOfElements.map c
  w := rfl

/-- The maps from a point go to those of the image of an element there. -/
theorem sliceElements_comp_elementsMap {w : Q.obj} (g : G'.obj w) :
    (sliceElements G' g).comp (elementsMap c) = sliceElements G (c.app w g) :=
  congrArg (elementsMap (Q := Q)) ((Equiv.eq_symm_apply _).2 ((coyonedaEquiv_comp _ c).trans
    (congrArg (c.app w) (coyonedaEquiv.apply_symm_apply g))))

/-- A map of functors that is onto on a locus covers the points there with elements. -/
theorem coversLocus_elementsMap {S : Set Q.obj} (hS : ∀ y, G'.obj y → y ∈ S)
    (hc : ∀ y ∈ S, Function.Surjective (c.app y)) : CoversLocus (elementsMap c) {a | a.1 ∈ S} where
  mem b _ := hS b.1 b.2
  exists_smooth a ha _ p := by
    obtain ⟨y, t⟩ := a
    obtain ⟨t', rfl⟩ := hc y ha t
    have h : Q.p.map (𝟙 y) = 𝟙 _ := Q.p.map_id y
    exact ⟨⟨y, t'⟩, 𝟙 _, h.symm ▸ RingHom.Smooth.id _, p, h.symm ▸ rfl⟩

/-- An injective map of functors is fully faithful on the points with elements. -/
theorem bijective_map_elementsMap (hc : ∀ y, Function.Injective (c.app y))
    (a b : (elementsPrestack Q G').obj) : Function.Bijective ((elementsMap c).map : (a ⟶ b) → _) :=
  ⟨fun _ _ h => CategoryOfElements.ext _ _ _ (congrArg Subtype.val h :), fun φ =>
    ⟨CategoryOfElements.homMk a b φ.1 (hc _ ((NatTrans.naturality_apply c φ.1 a.2).trans φ.2)),
      CategoryOfElements.ext _ _ _ rfl⟩⟩

end Elements

/-- Isomorphisms after a functor, up to an isomorphism of the target. -/
theorem isIso_comp_map {A B C : Type*} [Category* A] [Category* B] [Category* C] {P : A ⥤ B}
    {E : B ⥤ C} {M N : A} {f : M ⟶ N} {Z : B} (e : P.obj N ≅ Z)
    (h : IsIso (E.map (P.map f ≫ e.hom))) : IsIso ((P ⋙ E).map f) :=
  (isIso_comp_right_iff _ (E.mapIso e).hom).1 (E.map_comp (P.map f) e.hom ▸ h)

/-- Isomorphisms on the points with elements stay so after a morphism. -/
theorem isIso_map_elementsProj_comp {k : Type u} [Field k] [CharZero k] {Q D : ClassicalPrestack k}
    (F : D.toBasedCategory ⥤ᵇ Q.toBasedCategory) (G : Q.obj ⥤ Type u)
    {M N : qcohHo.obj (op Q.deRham)} (f : M ⟶ N)
    (hf : IsIso ((sheafPullback (deRhamMap (elementsProj Q G))).map f)) :
    IsIso ((sheafPullback (deRhamMap (elementsProj D (F.toFunctor ⋙ G)))).map
      ((sheafPullback (deRhamMap F)).map f)) :=
  (congrArg (fun T => IsIso (T.map f)) (Prestack.sheafPullback_square
    (deRhamMap_elementsPullback_comp F G))).mpr
      (Functor.map_isIso (sheafPullback (deRhamMap (elementsPullback F G))) _)

attribute [local instance] preadditiveCrystals

variable {k : Type u} [Field k] [CharZero k] {Q D : ClassicalPrestack k} {I J : Type} [Finite I]
  [Finite J] {β : I → Q.baseCenter} {γ : J → D.baseCenter}
  {F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory}
  (hF : Prestack.IsUniversallyLeftAdjointable (deRhamMap F)) {f : I → J}
  (hf : ∀ i y, F.map ((β i).1.app y) = (γ (f i)).1.app (F.obj y)) {S O : Set Q.obj}
  (hcut : CutOut Q S O) {M : qcohHo.obj (op Q.deRham)}
  (hM : ∀ i, negatedCrystals (Q.hoCentre (β i)) M) (hM' : M.as.as ∈ zeroCrystals Q O)
  {N : qcohHo.obj (op D.deRham)} (hN : ∀ j, negatedCrystals (D.hoCentre (γ j)) N)
  {η : M ⟶ (sheafPullback (deRhamMap F)).obj N}
  (hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η)

include hF hf hcut hM hM' hN hη

/-- Universal arrows from supported crystals, on the points of the locus near a point. -/
theorem isIso_map_elementsProj_of_slices {w : Q.obj} {G' : Q.obj ⥤ Type u} {G : D.obj ⥤ Type u}
    (c : G' ⟶ F.toFunctor ⋙ G) {g : G'.obj w} (hS : ∀ y, G'.obj y → y ∈ S)
    (hc : ∀ y ∈ S, Function.Bijective (c.app y)) (h' : IsSignSlice β G' g)
    (h : IsSignSlice γ G (c.app w g)) : IsIso ((hoPullback (elementsProj Q G')).map η) := by
  have := Prestack.quasicategory_qcoh Q.deRham
  have := Prestack.quasicategory_qcoh D.deRham
  have := Prestack.quasicategory_qcoh (elementsPrestack Q G').deRham
  have := Prestack.quasicategory_qcoh (elementsPrestack Q (F.toFunctor ⋙ G)).deRham
  have := Prestack.quasicategory_qcoh (elementsPrestack D G).deRham
  obtain ⟨e, hu⟩ : ∃ e : (hoPullback (elementsProj Q (F.toFunctor ⋙ G))).obj
      ((sheafPullback (deRhamMap F)).obj N) ≅
        (hoPullback (elementsPullback F G)).obj ((hoPullback (elementsProj D G)).obj N),
      (hoPullback (elementsPullback F G)).IsUniversalArrowTo
        ((hoPullback (elementsProj Q (F.toFunctor ⋙ G))).map η ≫ e.hom) :=
    ⟨eqToIso (CategoryTheory.Functor.congr_obj
      (Prestack.sheafPullback_square (deRhamMap_elementsPullback_comp F G)) N),
      isKeptUniversal_elements hF hη G⟩
  have hl : CoversLocus (elementsMap c) {a | a.1 ∈ S} :=
    coversLocus_elementsMap c hS fun y hy => (hc y hy).2
  have hb := bijective_map_elementsMap c fun y a b e => (hc y (hS y a)).1 e
  have hu' : (hoPullback (elementsPullback F G) ⋙ hoPullback (elementsMap c)).IsUniversalArrowTo
      ((hoPullback (elementsMap c)).map
        ((hoPullback (elementsProj Q (F.toFunctor ⋙ G))).map η ≫ e.hom)) := fun K =>
    (congrArg Function.Bijective (funext fun _ => Functor.map_comp _ _ _)).mp
      ((hl.bijective_hoPullback_map (fun a b _ => hb a b) (hcut.preimage (elementsProj Q _))
        (hoPullback_mem_zeroCrystals hM')).comp (hu K))
  have hβ (i : I) (y : Q.obj) (t : G.obj (F.obj y)) :
      (F.toFunctor ⋙ G).map ((β i).1.app y) t = t :=
    (congrArg (fun m => G.map m t) (hf i y)).trans (h.map_eq (f i) _ t)
  have hβ' {K} (i : I) (hK : negatedCrystals (hoCentre _ (elementsCentre (β i) _ (hβ i))) K) :
      negatedCrystals (hoCentre _ (elementsCentre (β i) _ (h'.map_eq i)))
        ((hoPullback (elementsMap c)).obj K) :=
    negatedCrystals_hoPullback (elementsMap c) (β := elementsCentre (β i) _ (h'.map_eq i))
      (γ := elementsCentre (β i) _ (hβ i)) (fun _ => CategoryOfElements.ext _ _ _ rfl) hK
  have := h'.isIso_of_isUniversalArrowTo h (R := hoPullback (elementsPullback F G) ⋙
    hoPullback (elementsMap c)) ?_ (fun K hK i => hβ' i (negatedCrystals_hoPullback
      (elementsPullback F G) (β := elementsCentre (β i) _ (hβ i))
      (γ := elementsCentre (γ (f i)) _ (h.map_eq (f i)))
      (fun y => CategoryOfElements.ext _ _ _ (hf i y.1)) (hK (f i))))
    (fun i => hβ' i (negatedCrystals_hoPullback _ (fun _ => rfl) (hM i)))
    (fun j => negatedCrystals_hoPullback _ (fun _ => rfl) (hN j)) hu'
  · rw [show hoPullback (elementsProj Q G') = _ from
      (hoPullback_comp (elementsMap c) (elementsProj Q (F.toFunctor ⋙ G))).symm]
    exact isIso_comp_map e this
  · refine (congrArg (hoPullback (elementsPullback F G) ⋙ ·)
      ((hoPullback_comp (sliceElements G' g) (elementsMap c)).trans
        (congrArg hoPullback (sliceElements_comp_elementsMap c g)))).trans ?_
    exact (hoPullback_comp (sliceElements (F.toFunctor ⋙ G) _) (elementsPullback F G)).trans
      (hoPullback_comp (sliceImage F w) (sliceElements G (c.app w g))).symm

/-- **Universal arrows from supported crystals are isomorphisms on the locus**, when the involutions
negate the crystals above and below. -/
theorem isIso_map_restrictPointsι_of_slices (hS : ∀ {a b : Q.obj}, (a ⟶ b) → a ∈ S → b ∈ S)
    (h : ∀ w ∈ S, ∃ (G' : Q.obj ⥤ Type u) (G : D.obj ⥤ Type u) (c : G' ⟶ F.toFunctor ⋙ G)
      (g : G'.obj w), (∀ y, G'.obj y → y ∈ S) ∧ (∀ y ∈ S, Function.Bijective (c.app y)) ∧
        IsSignSlice β G' g ∧ IsSignSlice γ G (c.app w g)) :
    IsIso ((hoPullback (restrictPointsι Q (· ∈ S) hS)).map η) := by
  have e (w : (restrictPoints Q (· ∈ S) hS).obj) :
      ∃ (Φ : (restrictPoints Q (· ∈ S) hS).obj ⥤ Type u) (_ : Φ.obj w), IsIso
        ((sheafPullback (deRhamMap (elementsProj _ Φ))).map
          ((sheafPullback (deRhamMap (restrictPointsι Q (· ∈ S) hS))).map η)) := by
    obtain ⟨G', G, c, g, h₁, h₂, h₃, h₄⟩ := h w.obj w.property
    exact ⟨_, g, isIso_map_elementsProj_comp (restrictPointsι Q (· ∈ S) hS) G' η
      (isIso_map_elementsProj_of_slices hF hf hcut hM hM' hN hη c h₁ h₂ h₃ h₄)⟩
  choose Φ g hΦ using e
  exact isIso_of_forall_elements _ g hΦ

end SatakeTheory

end
