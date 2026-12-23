import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjuncts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportComp
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport

/-!
# Composition of sections with equivalences over the base

Naturally equivalent maps of families compose with sections to naturally equivalent maps, so an
equivalence of families gives one of their sections.  Transport along an isomorphism of functors is
an equivalence of the base changes of a family.

## Main results

* `SatakeTheory.SectionFamily.areNaturallyEquivalent_fibreMap_map`
* `SatakeTheory.SectionFamily.isEquivalence_fibreMap_map`
* `SatakeTheory.IsTransportOf.isEquivalenceOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

variable {O D : Type u} [Category.{0} O] [Category.{0} D]

namespace SectionFamily

variable {π : D ⥤ O} [π.IsFibered] {E E' : SSet.{u}} {p : E ⟶ nerve D} {p' : E' ⟶ nerve D}
  {f g : E ⟶ E'} (hf : f ≫ p' = p) (hg : g ≫ p' = p) (s : (nerve O) _⦋0⦌)

/-- **Naturally equivalent maps over the base** compose with sections to such maps. -/
theorem areNaturallyEquivalent_fibreMap_map (hp' : IsCoCartesianFibration p')
    (h : AreNaturallyEquivalentOver p' f g) :
    AreNaturallyEquivalent (fibreMap (map (t := nerveMap π) f hf) (map_proj f hf) s)
      (fibreMap (map g hg) (map_proj g hg) s) := by
  have := hp'.1
  have := quasicategory_of_innerFibration p'
  obtain ⟨H, h₀, h₁, hq, hk⟩ := h.exists_invertibleTransformation
  have hH : H ≫ p' = fst E _ ≫ p := by rw [hq, hf]
  let v : (fibre (proj (nerveMap π) p) s : SSet.{u}) ⊗ Δ[1] ⟶ fibre (proj (nerveMap π) p') s :=
    Subcomplex.lift ((fibre (proj (nerveMap π) p) s).ι ▷ Δ[1] ≫ mapHomotopy H hH)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, mapHomotopy_proj, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hv : v ≫ (fibre _ s).ι = (fibre _ s).ι ▷ Δ[1] ≫ mapHomotopy H hH := Subcomplex.lift_ι _ _
  refine ⟨v, ?_, ?_, fun V => isInvertibleEdge_of_fibreValue hp' _ fun a => ?_⟩
  · rw [← cancel_mono (fibre _ s).ι, Category.assoc, hv, ι₀_comp_assoc, ι₀_mapHomotopy hf hH h₀,
      Straightening.fibreMap_ι]
  · rw [← cancel_mono (fibre _ s).ι, Category.assoc, hv, ι₁_comp_assoc, ι₁_mapHomotopy hg hH h₁,
      Straightening.fibreMap_ι]
  · have hc := isCoCartesianEdge_of_isInvertibleEdge hp'.1 _
      ((isInvertibleEdge_iff_edge _).1 (hk ((fibreValue a).app _ V).1))
    refine CoreKan.isInvertibleEdge_of_invStruct (IsCoCartesianEdge.invStruct_fibre _
      ((congrArg (IsCoCartesianEdge p') ?_).mp hc)).some
    exact ((fibreEval_mapHomotopy ((SSet.const V).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
      ((SSet.const a).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) hv (SSet.yonedaEquiv (𝟙 Δ[1]))).trans
        (congrArg (fun z => H.app _ (z, _)) (NatTrans.naturality_apply
          (fibreValue a ≫ (fibre p _).ι) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op V))).symm

/-- **Equivalences over the base** compose with sections to equivalences. -/
theorem isEquivalence_fibreMap_map (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') (h : IsEquivalenceOver p p' f) :
    IsEquivalence (fibreMap (map (t := nerveMap π) f h.1) (map_proj f h.1) s) := by
  obtain ⟨hf, g, hg, h₁, h₂⟩ := h
  have := innerFibration_proj (π := π) hp.1
  have := innerFibration_proj (π := π) hp'.1
  refine ⟨quasicategory_fibre _ s, quasicategory_fibre _ s,
    fibreMap (map (t := nerveMap π) g hg) (map_proj g hg) s, ?_, ?_⟩
  · have h := areNaturallyEquivalent_fibreMap_map (π := π) (Category.id_comp p)
      (show (f ≫ g) ≫ p = p by rw [Category.assoc, hg, hf]) s hp h₁
    convert h using 1
    · simp [← cancel_mono (fibre _ s).ι, map_id]
    · simp [← cancel_mono (fibre _ s).ι, map_comp hf hg]
  · have h := areNaturallyEquivalent_fibreMap_map (π := π)
      (show (g ≫ f) ≫ p' = p' by rw [Category.assoc, hf, hg]) (Category.id_comp p') s hp' h₂
    convert h using 1
    · simp [← cancel_mono (fibre _ s).ι, map_comp hg hf]
    · simp [← cancel_mono (fibre _ s).ι, map_id]

end SectionFamily

section Transport

variable {F G : D ⥤ O} {Y X Z : SSet.{u}} {q : Y ⟶ nerve O} {a : X ⟶ Y} {p : X ⟶ nerve D}
  {b : Z ⟶ Y} {r : Z ⟶ nerve D}

/-- Objects of a base change are equivalent to those with a transport of their values along an
identity. -/
theorem areNaturallyEquivalentOver_of_isTransportOf_id (hq : IsCoCartesianFibration q)
    (sq : IsPullback a p q (nerveMap F)) {α : F ⟶ F} (hα : α = 𝟙 F) {t : X ⟶ X} (ht : t ≫ p = p)
    (h : IsTransportOf q α p a (t ≫ a)) : AreNaturallyEquivalentOver p (𝟙 X) t := by
  subst hα
  refine IsTransportOf.equivalent_of_id (F := 𝟭 D) (t := p) (.of_isPullback sq hq)
    (.of_isPullback sq ?_ (Category.id_comp _) ht)
  rw [Category.id_comp]
  exact (congrArg (fun α => IsTransportOf q α p a (t ≫ a))
    (NatTrans.ext (funext fun x => F.map_id x))).mpr h

/-- **Transport along an isomorphism of functors** is an equivalence of the base changes. -/
theorem IsTransportOf.isEquivalenceOver (hq : IsCoCartesianFibration q) (i : F ≅ G)
    (sp : IsPullback a p q (nerveMap F)) (sr : IsPullback b r q (nerveMap G)) {t : X ⟶ Z}
    (ht : t ≫ r = p) (h : IsTransportOf q i.hom p a (t ≫ b)) : IsEquivalenceOver p r t := by
  obtain ⟨e, he⟩ := exists_isTransportOf hq i.inv b r sr.w
  obtain ⟨g, rfl, hg⟩ : ∃ g : Z ⟶ X, g ≫ a = e ∧ g ≫ p = r :=
    ⟨sp.lift e r he.comp_eq, sp.lift_fst _ _ _, sp.lift_snd _ _ _⟩
  have h₁ := he.comp_left t
  have h₂ := h.comp_left g
  rw [ht] at h₁
  rw [hg] at h₂
  have k₁ := areNaturallyEquivalentOver_of_isTransportOf_id hq sp i.hom_inv_id
    (show (t ≫ g) ≫ p = p by rw [Category.assoc, hg, ht])
    (by rw [Category.assoc]; exact h.comp hq.1 h₁)
  have k₂ := areNaturallyEquivalentOver_of_isTransportOf_id hq sr i.inv_hom_id
    (show (g ≫ t) ≫ r = r by rw [Category.assoc, ht, hg])
    (by rw [Category.assoc]; exact he.comp hq.1 h₂)
  exact ⟨ht, g, hg, k₁, CatTransfer.areNaturallyEquivalentOver_symm (.of_isPullback sr hq) k₂⟩

end Transport

end SatakeTheory
