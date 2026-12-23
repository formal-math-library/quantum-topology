import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.CommaNerve

/-!
# Compact objects along isomorphisms

An isomorphism of simplicial sets induces isomorphisms of comma objects, so it carries compact
objects to compact objects.  It also carries weakly small mapping spaces to weakly small
mapping spaces.

## Main results

* `SSet.commaMap`: the map of comma objects induced by a map of simplicial sets.
* `SSet.IsCardinalCompact.app_of_iso`: an isomorphism carries compact objects to compact objects.
* `SSet.exists_isColimitCocone_of_iso`, `SSet.exists_small_isWeakEquivalence_homSpace_of_iso`,
  `SSet.exists_generators_of_iso`: an isomorphism carries along small colimits, small mapping
  spaces and a small set of compact generators.
-/

universe w u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

variable {E F K X Y : SSet.{u}}

/-- Postcomposition with `f : X ⟶ Y` commutes with evaluation at an end of an arrow. -/
theorem eHomWhiskerLeft_evVertex (f : X ⟶ Y) (i : Fin 2) :
    eHomWhiskerLeft SSet Δ[1] f ≫ Y.evVertex i =
      X.evVertex i ≫ eHomWhiskerLeft SSet Δ[0] f :=
  eHom_whisker_exchange SSet _ f

/-- Postcomposition with `f : X ⟶ Y` commutes with the identification of a simplicial set with
its maps out of the point. -/
theorem toEHomStdSimplexZero_comp_eHomWhiskerLeft (f : X ⟶ Y) :
    X.toEHomStdSimplexZero ≫ eHomWhiskerLeft SSet Δ[0] f = f ≫ Y.toEHomStdSimplexZero := by
  rw [toEHomStdSimplexZero_eq_curry_snd, toEHomStdSimplexZero_eq_curry_snd]
  change curry (snd _ _) ≫ (ihom Δ[0]).map f = f ≫ curry (snd _ _)
  rw [← curry_natural_left, whiskerLeft_snd, ← curry_natural_right]

/-- The map of comma objects `p ↓ q ⟶ (p ≫ f) ↓ (q ≫ f)` induced by `f : X ⟶ Y`. -/
noncomputable def commaMap (f : X ⟶ Y) (p : E ⟶ X) (q : F ⟶ X) :
    comma p q ⟶ comma (p ≫ f) (q ≫ f) :=
  pullback.map _ _ _ _ (eHomWhiskerLeft SSet Δ[1] f) (𝟙 (E ⊗ F))
    (eHomWhiskerLeft SSet Δ[0] f ⊗ₘ eHomWhiskerLeft SSet Δ[0] f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
          lift_fst, lift_snd, eHomWhiskerLeft_evVertex])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, Category.id_comp, tensorHom_fst, tensorHom_snd,
          tensorHom_fst_assoc, tensorHom_snd_assoc,
          toEHomStdSimplexZero_comp_eHomWhiskerLeft])

/-- The map of comma objects lies over the product of the two sources. -/
theorem commaMap_toProd (f : X ⟶ Y) (p : E ⟶ X) (q : F ⟶ X) :
    commaMap f p q ≫ comma.toProd (p ≫ f) (q ≫ f) = comma.toProd p q :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

instance isIso_commaMap (f : X ⟶ Y) [IsIso f] (p : E ⟶ X) (q : F ⟶ X) :
    IsIso (commaMap f p q) := by
  unfold commaMap
  have : IsIso (eHomWhiskerLeft SSet Δ[1] f) := (inferInstance : IsIso ((ihom Δ[1]).map f))
  have : IsIso (eHomWhiskerLeft SSet Δ[0] f) := (inferInstance : IsIso ((ihom Δ[0]).map f))
  have : IsIso (𝟙 (E ⊗ F)) := inferInstance
  have : IsIso (eHomWhiskerLeft SSet Δ[0] f ⊗ₘ eHomWhiskerLeft SSet Δ[0] f) := inferInstance
  apply pullback.map_isIso

/-- The legs of the image of a cocone, as one homotopy, are the legs followed by the map. -/
theorem coconeHomotopy_coconeSpaceMap (f : X ⟶ Y) {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    coconeHomotopy ((coconeSpaceMap f p).app _ c) = coconeHomotopy c ≫ f := by
  have e : uncurry (yonedaEquiv.symm (coconeLegs ((coconeSpaceMap f p).app _ c))) =
      uncurry (yonedaEquiv.symm (coconeLegs c)) ≫ (ihom Δ[1]).map f :=
    (congrArg (fun z => uncurry (yonedaEquiv.symm z)) (coconeLegs_coconeSpaceMap f p c)).trans
      ((congrArg uncurry (yonedaEquiv_symm_comp _ _).symm).trans (uncurry_natural_right _ _))
  refine (congrArg (fun t => (Δ[1] : SSet.{u}) ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ t)
    ≫ (ihom.ev Δ[1]).app Y) e).trans ?_
  refine Eq.trans (congrArg (· ≫ _) ((congrArg ((Δ[1] : SSet.{u}) ◁ ·)
    (Category.assoc _ _ _).symm).trans (MonoidalCategory.whiskerLeft_comp _ _ _))) ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (ihom.ev_naturality _ f)).trans (Category.assoc _ _ _).symm)

/-- A weak equivalence composed with isomorphisms on both sides is a weak equivalence. -/
theorem IsWeakEquivalence.of_iso_comp_iso {X' Y' : SSet.{u}} {f : X ⟶ Y}
    (h : IsWeakEquivalence f) (i : X' ≅ X) (j : Y ≅ Y') :
    IsWeakEquivalence (i.hom ≫ f ≫ j.hom) := by
  intro L _
  obtain ⟨h₁, h₂⟩ := h L
  refine ⟨fun g => ?_, fun a b hab => ?_⟩
  · obtain ⟨k, hk⟩ := h₁ (i.inv ≫ g)
    refine ⟨j.inv ≫ k, ?_⟩
    have := eqvGen_homotopy_precomp i.hom hk
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using this
  · have e := eqvGen_homotopy_precomp i.inv hab
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at e
    have e' := eqvGen_homotopy_precomp j.inv (h₂ _ _ e)
    simpa only [Iso.inv_hom_id_assoc] using e'

/-- Base changes of the projection of a comma object along an isomorphism are weak equivalences
together. -/
theorem isWeakEquivalence_fst_comma_of_iso {G : SSet.{u}} (f : X ⟶ Y) [IsIso f] {a : E ⟶ X}
    {q : F ⟶ X} {a' : E ⟶ Y} {q' : F ⟶ Y} (ha : a ≫ f = a') (hq : q ≫ f = q') (ι : G ⟶ E ⊗ F)
    (h : IsWeakEquivalence (pullback.fst (comma.toProd a q) ι)) :
    IsWeakEquivalence (pullback.fst (comma.toProd a' q') ι) := by
  subst ha hq
  let i := asIso (commaMap f a q)
  let m := pullback.map (comma.toProd a q) ι (comma.toProd (a ≫ f) (q ≫ f)) ι i.hom (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (commaMap_toProd f a q).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsIso m := pullback.map_isIso ..
  have hm : (asIso m).symm.hom ≫ pullback.fst (comma.toProd a q) ι ≫ i.hom = pullback.fst _ _ := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (pullback.lift_fst _ _ _).symm
  exact hm ▸ h.of_iso_comp_iso (asIso m).symm i

/-- An isomorphism carries compact objects to compact objects. -/
theorem IsCardinalCompact.app_of_iso {κ : Cardinal.{w}} {x : X _⦋0⦌}
    (h : IsCardinalCompact.{w} κ x) (e : X ≅ Y) : IsCardinalCompact.{w} κ (e.hom.app _ x) := by
  intro K hK p c hfil hcol
  refine isWeakEquivalence_fst_comma_of_iso e.hom (const_comp x e.hom) ?_ _
    (h K hK (p ≫ e.inv) ((coconeSpaceMap e.inv p).app _ c) hfil
      ((isHomInitial_iff_of_iso (asIso (coconeSpaceMap e.inv p)) c).2 hcol))
  rw [coconeHomotopy_coconeSpaceMap, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- A simplicial set isomorphic to one in which small diagrams have colimits has them. -/
theorem exists_isColimitCocone_of_iso (e : X ≅ Y)
    (h : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X),
      ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c)
    (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ Y) :
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c := by
  obtain ⟨c, hc⟩ := h K hK (p ≫ e.inv)
  have hp : (p ≫ e.inv) ≫ e.hom = p := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  rw [← hp]
  exact ⟨_, (isHomInitial_iff_of_iso (asIso (coconeSpaceMap e.hom (p ≫ e.inv))) c).2 hc⟩

/-- A simplicial set isomorphic to one with small mapping spaces has small mapping spaces. -/
theorem exists_small_isWeakEquivalence_homSpace_of_iso (e : X ≅ Y)
    (h : ∀ a b : X _⦋0⦌, ∃ (Z : SSet.{u}) (_ : ∀ n, Small.{w} (Z.obj n)) (f : Z ⟶ homSpace X a b),
      IsWeakEquivalence f) (a b : Y _⦋0⦌) :
    ∃ (Z : SSet.{u}) (_ : ∀ n, Small.{w} (Z.obj n)) (f : Z ⟶ homSpace Y a b),
      IsWeakEquivalence f := by
  obtain ⟨a, rfl⟩ : ∃ a', e.hom.app _ a' = a :=
    ⟨e.inv.app _ a, by simp only [Iso.inv_hom_id_app_apply]⟩
  obtain ⟨b, rfl⟩ : ∃ b', e.hom.app _ b' = b :=
    ⟨e.inv.app _ b, by simp only [Iso.inv_hom_id_app_apply]⟩
  obtain ⟨Z, hZ, f, hf⟩ := h a b
  exact ⟨Z, hZ, 𝟙 Z ≫ f ≫ homSpaceCongrHom e.hom a b,
    hf.of_iso_comp_iso (Iso.refl Z) (asIso (homSpaceCongrHom e.hom a b))⟩

/-- An isomorphism carries a small set of compact objects that generates under filtered colimits
to such a set. -/
theorem exists_generators_of_iso {κ : Cardinal.{w}} (e : X ≅ Y)
    (h : ∃ S : Set (X _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, IsCardinalCompact.{w} κ s) ∧
      ∀ x : X _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
        (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w} κ K ∧
          (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ IsColimitCocone c ∧ coconeApex c = x) :
    ∃ S : Set (Y _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, IsCardinalCompact.{w} κ s) ∧
      ∀ x : Y _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ Y)
        (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w} κ K ∧
          (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ IsColimitCocone c ∧ coconeApex c = x := by
  obtain ⟨S, hS, hcomp, hgen⟩ := h
  refine ⟨(fun s => e.hom.app _ s) '' S,
    @small_of_surjective _ _ hS _ Set.imageFactorization_surjective, ?_, fun x => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (hcomp s hs).app_of_iso e
  · obtain ⟨K, hK, p, c, hfil, hp, hc, hx⟩ := hgen (e.inv.app _ x)
    refine ⟨K, hK, p ≫ e.hom, (coconeSpaceMap e.hom p).app _ c, hfil,
      fun k => ⟨_, hp k, rfl⟩, (isHomInitial_iff_of_iso (asIso (coconeSpaceMap e.hom p)) c).2 hc,
      ?_⟩
    rw [coconeApex_coconeSpaceMap, hx, Iso.inv_hom_id_app_apply]

end SSet
