import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionEquivalence

/-!
# Equivalent maps to a family of sections

Maps to the family of sections along a fibred category are naturally equivalent over the base if
their values are.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13.

## Main results

* `SatakeTheory.SectionFamily.areNaturallyEquivalentOver_map`: composition of sections with naturally
  equivalent maps.
* `SatakeTheory.SectionFamily.areNaturallyEquivalentOver_lift`: maps with naturally equivalent values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace SatakeTheory.SectionFamily

section Lift

variable {S T E E' K : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {σ : K ⟶ S}

/-- A map to a family of sections is composition of the universal one with its values. -/
theorem lift_eq_comp_map (g : (matchedPairs σ t : SSet.{u}) ⟶ E)
    (hg : g ≫ p = (matchedPairs σ t).ι ≫ snd _ _) :
    lift g hg = lift (𝟙 _) (Category.id_comp _) ≫ map g hg :=
  hom_ext rfl fun z y h₁ h₂ => (eval_lift g hg z y h₁ h₁.symm).trans
    ((eval_map_app g hg _ y h₂ h₁).trans
      (congrArg (g.app _) (eval_lift (𝟙 _) (Category.id_comp _) z y h₁ h₁.symm))).symm

end Lift

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} [π.IsFibered]
  {E E' K : SSet.{u}} {p : E ⟶ nerve D} {p' : E' ⟶ nerve D}

/-- **Naturally equivalent maps over the base** compose with sections to such maps over the base. -/
theorem areNaturallyEquivalentOver_map {f g : E ⟶ E'} (hf : f ≫ p' = p) (hg : g ≫ p' = p)
    (hp' : IsCoCartesianFibration p') (h : AreNaturallyEquivalentOver p' f g) :
    AreNaturallyEquivalentOver (proj (nerveMap π) p') (map f hf) (map g hg) := by
  have := hp'.1
  have := innerFibration_proj (π := π) hp'.1
  have := quasicategory_of_innerFibration p'
  obtain ⟨H, h₀, h₁, hq, hk⟩ := h.exists_invertibleTransformation
  have hH : H ≫ p' = fst E _ ≫ p := by rw [hq, hf]
  refine areNaturallyEquivalentOver_of_transformation (mapHomotopy H hH) (ι₀_mapHomotopy hf hH h₀)
    (ι₁_mapHomotopy hg hH h₁) (mapHomotopy_proj H hH) fun V => ?_
  let s := (proj (nerveMap π) p).app _ V
  let V' : (fibre (proj (nerveMap π) p) s : SSet.{u}) _⦋0⦌ :=
    ⟨V, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  let v : (fibre (proj (nerveMap π) p) s : SSet.{u}) ⊗ Δ[1] ⟶ fibre (proj (nerveMap π) p') s :=
    Subcomplex.lift ((fibre (proj (nerveMap π) p) s).ι ▷ Δ[1] ≫ mapHomotopy H hH)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, mapHomotopy_proj, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hv : v ≫ (fibre _ s).ι = (fibre _ s).ι ▷ Δ[1] ≫ mapHomotopy H hH := Subcomplex.lift_ι _ _
  have hi : IsInvertibleEdge (Edge.mk'
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const V') (𝟙 Δ[1]) ≫ v))) := by
    refine isInvertibleEdge_of_fibreValue hp' _ fun a => ?_
    have hc := isCoCartesianEdge_of_isInvertibleEdge hp'.1 _
      ((isInvertibleEdge_iff_edge _).1 (hk ((fibreValue a).app _ V').1))
    refine CoreKan.isInvertibleEdge_of_invStruct (IsCoCartesianEdge.invStruct_fibre _
      ((congrArg (IsCoCartesianEdge p') ?_).mp hc)).some
    exact ((fibreEval_mapHomotopy ((SSet.const V').app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
      ((SSet.const a).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) hv (SSet.yonedaEquiv (𝟙 Δ[1]))).trans
        (congrArg (fun z => H.app _ (z, _)) (NatTrans.naturality_apply
          (fibreValue a ≫ (fibre p _).ι) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op V'))).symm
  refine isInvertibleEdge_of_edge_eq ?_ (hi.map (fibre _ s).ι)
  change (fibre _ s).ι.app _ (SSet.yonedaEquiv
    (CartesianMonoidalCategory.lift (SSet.const V') _ ≫ v)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hv, lift_whiskerRight_assoc, const_comp]
  rfl

/-- **Maps to a family of sections with naturally equivalent values** are naturally equivalent. -/
theorem areNaturallyEquivalentOver_lift {σ : K ⟶ nerve O}
    {g g' : (matchedPairs σ (nerveMap π) : SSet.{u}) ⟶ E}
    (hg : g ≫ p = (matchedPairs σ (nerveMap π)).ι ≫ snd _ _)
    (hg' : g' ≫ p = (matchedPairs σ (nerveMap π)).ι ≫ snd _ _) (hp : IsCoCartesianFibration p)
    (h : AreNaturallyEquivalentOver p g g') :
    AreNaturallyEquivalentOver (proj (nerveMap π) p) (lift g hg) (lift g' hg') := by
  rw [lift_eq_comp_map g, lift_eq_comp_map g']
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (areNaturallyEquivalentOver_map hg hg' hp h)

end SatakeTheory.SectionFamily

end
