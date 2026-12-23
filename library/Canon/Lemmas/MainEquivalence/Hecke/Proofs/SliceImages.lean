import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.LocusSlices

/-!
# Universal arrows at a point that carries the crystal over its image

Let a morphism of prestacks in groupoids take the involutions of the points above to those below,
and let a crystal above vanish at the points with a map from the image of a point `w` that does not
come from `w`.  Then a universal arrow from this crystal to one below is an isomorphism near `w`,
when the involutions negate both.

## Main results

* `SatakeTheory.MainEquivalence.isIso_map_elementsProj_of_range`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (sheafPullback qcohHo)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory.Hecke (elementsPullback)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A map of functors covers the points with elements of its image. -/
theorem coversLocus_range {k : Type u} [CommRing k] {Q : ClassicalPrestack k}
    {G' G : Q.obj ⥤ Type u} (c : G' ⟶ G) :
    CoversLocus (elementsMap c) {a | a.2 ∈ Set.range (c.app a.1)} where
  mem b _ := ⟨b.2, rfl⟩
  exists_smooth a ha _ p := by
    obtain ⟨y, t⟩ := a
    obtain ⟨t', h⟩ : ∃ t', c.app y t' = t := ha
    subst h
    have h : Q.p.map (𝟙 y) = 𝟙 _ := Q.p.map_id y
    exact ⟨⟨y, t'⟩, 𝟙 _, h.symm ▸ RingHom.Smooth.id _, p, h.symm ▸ rfl⟩

attribute [local instance] preadditiveCrystals

variable {k : Type u} [Field k] [CharZero k] {Q D : ClassicalPrestack k} {I J : Type} [Finite I]
  [Finite J] {β : I → Q.baseCenter} {γ : J → D.baseCenter}
  {F : Q.toBasedCategory ⥤ᵇ D.toBasedCategory}
  (hF : Prestack.IsUniversallyLeftAdjointable (deRhamMap F)) {f : I → J}
  (hf : ∀ i y, F.map ((β i).1.app y) = (γ (f i)).1.app (F.obj y))
  {M : qcohHo.obj (op Q.deRham)} (hM : ∀ i, negatedCrystals (Q.hoCentre (β i)) M)
  {N : qcohHo.obj (op D.deRham)} (hN : ∀ j, negatedCrystals (D.hoCentre (γ j)) N)
  {η : M ⟶ (sheafPullback (deRhamMap F)).obj N}
  (hη : (sheafPullback (deRhamMap F)).IsUniversalArrowTo η)

include hF hf hM hN hη

/-- **Universal arrows near a point that carries the crystal** over its image. -/
theorem isIso_map_elementsProj_of_range {w : Q.obj} {G' : Q.obj ⥤ Type u} {G : D.obj ⥤ Type u}
    (c : G' ⟶ F.toFunctor ⋙ G) (hc : ∀ y, Function.Injective (c.app y)) {g : G'.obj w}
    (h' : IsSignSlice β G' g) (h : IsSignSlice γ G (c.app w g))
    {O : Set (elementsPrestack Q (F.toFunctor ⋙ G)).obj}
    (hcut : CutOut (elementsPrestack Q (F.toFunctor ⋙ G)) {a | a.2 ∈ Set.range (c.app a.1)} O)
    (hM' : ((hoPullback (elementsProj Q (F.toFunctor ⋙ G))).obj M).as.as ∈ zeroCrystals _ O) :
    IsIso ((hoPullback (elementsProj Q G')).map η) := by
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
  have hu' : (hoPullback (elementsPullback F G) ⋙ hoPullback (elementsMap c)).IsUniversalArrowTo
      ((hoPullback (elementsMap c)).map
        ((hoPullback (elementsProj Q (F.toFunctor ⋙ G))).map η ≫ e.hom)) := fun K =>
    (congrArg Function.Bijective (funext fun _ => Functor.map_comp _ _ _)).mp
      (((coversLocus_range c).bijective_hoPullback_map
        (fun a b _ => bijective_map_elementsMap c hc a b) hcut hM').comp (hu K))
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

end SatakeTheory.MainEquivalence

end
