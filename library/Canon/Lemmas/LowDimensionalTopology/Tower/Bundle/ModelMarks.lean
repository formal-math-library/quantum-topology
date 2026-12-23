/-
Marked subcomplexes over a model.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelMap

/-!
# Marked subcomplexes go to subcomplexes

Mark labels, and let the marks over the product be a set of cells, at every level or at the ends.
If the weights on the set go to a subcomplex of the model then the marked points go to a subcomplex.

## Main results

* `LowDimensionalTopology.Tower.Bundle.BaseModel.exists_marked_faces`.
-/

open Set Function Manifold3
open NormalSurfaces.Haken (memberFace)

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {Φ : Type} {B : FlagSurface Φ} [Fintype B.CellPoint] [DecidableEq B.CellPoint]

namespace FlagSurface

/-- The points of the surface with all their cells in a set. -/
def markedPoints (C : Set B.CellPoint) : Set (B.CellPoint → ℝ) :=
  {y ∈ trianglesSpace (range B.flagCells) | ∀ p, y p ≠ 0 → p ∈ C}

end FlagSurface

/-- Three of the four cells of a staircase at most are at an end. -/
theorem card_stairCells_ends :
    ∀ b j, ((stairCells b j).filter fun p => p.2 ≠ none).card ≤ 3 := by
  decide

namespace BaseModel

variable {d : ℕ × List (List ℕ)} {L : ProductLabels B (d.1 + 1)} {s K : ℕ}
  {M : BaseModel L (L.IsSpecialCell d.2) s K}

/-- **Marked points go to a subcomplex.** -/
theorem exists_marked_faces (hL : L.IsSeparatedPart d.2) (hM : M.HasLoneVertices)
    {P : Fin (d.1 + 1) → Prop} {ends : Bool} {C : Set B.CellPoint}
    (hP : ∀ φ k l, P (L.lab φ k l) ↔ (ends = true → l ≠ none) ∧ B.cellPoint φ k ∈ C)
    (hC : ∃ G : Finset (Finset M.Vertex), M.map '' B.markedPoints C = trianglesSpace ↑G) :
    ∃ F : Finset (Finset (Fin (d.1 + 1) ⊕ M.Vertex × Level)),
      (∀ f ∈ F, (∃ t ∈ M.modelSimplices, f ⊆ t) ∧
        (ends = true → (∀ m ∈ d.2, {i : Fin (d.1 + 1) | (i : ℕ) ∈ m ∧ P i}.ncard ≤ 3) →
          f.card ≤ 3)) ∧
      M.modelMap '' {x ∈ tetrahedraSpace d | ∀ i, x i ≠ 0 → P i} = trianglesSpace ↑F := by
  classical
  obtain ⟨G, hG⟩ := hC
  let out : List ℕ → Finset (Fin (d.1 + 1) ⊕ M.Vertex × Level) := fun m =>
    ((memberFace d m).filter P).image Sum.inl
  let side : M.tri × Bool × Fin 3 → Finset M.Vertex → Finset _ := fun x f =>
    ((stairCells x.2.1 x.2.2).filter fun p =>
      M.corner x.1 p.1 ∈ f ∧ (ends = true → p.2 ≠ none)).image (M.triLabel x.1)
  refine ⟨(L.outsideMembers d.2).image out ∪ ((Finset.univ : Finset (M.tri × Bool × Fin 3)) ×ˢ
    G).image fun x => side x.1 x.2, fun f hf => ?_, subset_antisymm ?_ ?_⟩
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
    rcases hf with ⟨m, hm, rfl⟩ | ⟨⟨x, g⟩, -, rfl⟩
    · refine ⟨⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm),
        Finset.image_subset_image (Finset.filter_subset _ _)⟩, fun _ h => ?_⟩
      refine Finset.card_image_le.trans (Eq.trans_le ?_ (h m (List.mem_toFinset.1
        (Finset.mem_filter.1 hm).1)))
      rw [← ncard_coe_finset]
      congr 1
      ext i
      simp [mem_memberFace]
    · refine ⟨⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
        Finset.image_subset_image (Finset.filter_subset _ _)⟩, fun he _ => ?_⟩
      refine Finset.card_image_le.trans ((Finset.card_le_card
        (Finset.monotone_filter_right _ fun p _ hp => hp.2 he)).trans ?_)
      exact card_stairCells_ends x.2.1 x.2.2
  · rintro _ ⟨x, ⟨hx, hxP⟩, rfl⟩
    by_cases hI : L.IsInside x
    · obtain ⟨φ, μ, y, z, hy, hz, rfl, ha⟩ := isImage_modelMap (M := M) hL hx hI
      obtain ⟨hyf, hym⟩ := M.reg_subset φ μ.1 y hy
      have hlab : ∀ k l, stair (y ∘ B.cellPoint φ) z (k, l) ≠ 0 → P (L.lab φ k l) := fun k l h =>
        hxP _ (by
          rw [← show L.flagLabel φ (k, l) = L.lab φ k l from rfl, ProductLabels.flagPoint,
            stairPoint_apply (L.flagLabel_injective φ)]
          exact h)
      have hyC : y ∈ B.markedPoints C := ⟨mem_space_of_flag hyf, fun p hp => by
        obtain ⟨k, rfl⟩ := exists_of_ne_zero hyf hp
        obtain ⟨l, hl⟩ := exists_stair_ne_zero (Z := y ∘ B.cellPoint φ) hp z
        exact ((hP φ k l).1 (hlab k l hl)).2⟩
      obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 (hG.subset (mem_image_of_mem _ hyC))
      have hnone : ends = true → ∀ k, stair (M.map y ∘ M.corner μ)
          (sideSign (!M.side φ μ) z) (k, none) = 0 := fun he => by
        have hsum := sum_comp hym (M.corner_injective μ) (M.range_corner μ).ge
        have hsum' := sum_comp hyf (B.cellPoint_injective φ)
          (ProductLabels.flagCells_subset_range φ)
        rw [← abs_eq_sum_iff (Y := M.map y ∘ M.corner μ) (fun k => hym.1 _)
            (by rw [abs_sideSign, hsum]; exact hz),
          abs_sideSign, hsum, ← hsum',
          abs_eq_sum_iff (Y := y ∘ B.cellPoint φ) (fun k => hyf.1 _) (hsum'.symm ▸ hz)]
        exact fun k => by_contra fun h => ((hP φ k none).1 (hlab k none h)).1 he rfl
      obtain ⟨b, j, hbj⟩ := exists_stairCells (W := stair (M.map y ∘ M.corner μ)
        (sideSign (!M.side φ μ) z)) fun p q => isBelow_of_stair_ne_zero fun k => hym.1 _
      rw [ha]
      have hmem : ((μ, b, j), g) ∈ (Finset.univ : Finset (M.tri × Bool × Fin 3)) ×ˢ G :=
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_coe.1 hg⟩
      refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hmem))) ?_
      refine stairPoint_mem (fun k => hym.1 _)
        (sum_comp hym (M.corner_injective μ) (M.range_corner μ).ge) fun p hp => ?_
      refine Finset.mem_filter.2 ⟨hbj p hp, by_contra fun h => hp ?_, fun he h => hp ?_⟩
      · exact stair_eq_zero (hyg.2.2 _ h) p.2
      · rw [← Prod.mk.eta (p := p), h]
        exact hnone he p.1
    · obtain ⟨m, hm, hxm⟩ := ProductLabels.exists_outside hx hI
      rw [modelMap_of_not_inside hI]
      refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hm))) ((image_pushWeights Sum.inl_injective.injOn).subset
          (mem_image_of_mem _ ⟨hxm.1, hxm.2.1, fun i hi => by_contra fun h => hi ?_⟩))
      exact Finset.mem_filter.2 ⟨by_contra fun g => h (hxm.2.2 i g), hxP i h⟩
  · intro a ha
    obtain ⟨f, hf, haf⟩ := mem_iUnion₂.1 ha
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
    rcases hf with ⟨m, hm, rfl⟩ | ⟨⟨⟨μ, b, j⟩, g⟩, hg, rfl⟩
    · rw [← image_pushWeights Sum.inl_injective.injOn] at haf
      obtain ⟨x, hxm, rfl⟩ := haf
      have hmem : ∀ i, x i ≠ 0 → (i : ℕ) ∈ m ∧ P i := fun i hi => by
        simpa [mem_memberFace] using by_contra fun h => hi (hxm.2.2 i h)
      have hxs : x ∈ tetrahedraSpace d := mem_tetrahedraSpace_iff.2
        ⟨m, List.mem_toFinset.1 (Finset.mem_filter.1 hm).1, hxm.1, hxm.2.1, fun i hi =>
          by_contra fun h => hi (mem_memberFace.2 (hmem i h).1)⟩
      exact ⟨x, ⟨hxs, fun i hi => (hmem i hi).2⟩, modelMap_eq_push hL hxs fun i hi =>
        ProductLabels.isFixed_of_mem_outside hm (hmem i hi).1⟩
    obtain ⟨Y, z, hY, hsum, hz, rfl⟩ := exists_eq_stairPoint (M.triLabel_injective hL hM μ)
      (b := b) (j := j) ⟨haf.1, haf.2.1, fun i hi => haf.2.2 i fun h =>
        hi (Finset.image_subset_image (Finset.filter_subset _ _) h)⟩
    -- the cells with weight are marked
    have hcell : ∀ p, stair Y z p ≠ 0 → M.corner μ p.1 ∈ g ∧ (ends = true → p.2 ≠ none) := by
      intro p hp
      have := by_contra fun h => hp ((stairPoint_apply (M.triLabel_injective hL hM μ) Y p).symm
        |>.trans (haf.2.2 (M.triLabel μ p) h))
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 this
      exact M.triLabel_injective hL hM μ e ▸ (Finset.mem_filter.1 hq).2
    set u := pushWeights (M.corner μ) Y
    have huY : u ∘ M.corner μ = Y :=
      funext fun k => pushWeights_apply_of_injective (M.corner_injective μ) Y k
    have hu : u ∈ weightsOn μ.1 ∧ u ∈ weightsOn g := by
      have h := (image_pushWeights (M.corner_injective μ).injOn (s := Finset.univ)).subset
        (mem_image_of_mem _ ⟨hY, hsum, fun k hk => absurd (Finset.mem_univ k) hk⟩)
      refine ⟨⟨h.1, h.2.1, fun w hw => h.2.2 w fun e => hw ?_⟩, h.1, h.2.1, fun w hw => ?_⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 e
        exact (M.exists_corner μ k).choose_spec.1
      · by_contra hne
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (by_contra fun e => hne (h.2.2 w e))
        rw [← comp_apply (f := u), huY] at hne
        obtain ⟨l, hl⟩ := exists_stair_ne_zero hne z
        exact hw (hcell _ hl).1
    obtain ⟨y, hy, hyu⟩ := hG.superset (mem_biUnion (Finset.mem_product.1 hg).2 hu.2)
    obtain ⟨φ, hφ, hsrc⟩ := M.exists_isImage_source μ hu.1 hz
    rw [← hyu, M.invOn.1 hy.1] at hφ hsrc
    have hyf := (M.reg_subset φ μ.1 y hφ).1
    refine ⟨_, ⟨(ProductLabels.flagPoint_mem hL.toIsPartOf hyf _).1, fun i hi => ?_⟩,
      by rw [modelMap_eq hL hsrc, hyu, triPoint, huY]⟩
    obtain ⟨k, l, rfl, hk, hl⟩ := exists_of_stairPoint_ne_zero hi
    refine (hP φ k l).2 ⟨fun he hln => hl ?_, hy.2 _ hk⟩
    subst hln
    have hsum' := sum_comp hyf (B.cellPoint_injective φ) (ProductLabels.flagCells_subset_range φ)
    refine (abs_eq_sum_iff (Y := y ∘ B.cellPoint φ) (fun k => hyf.1 _)
      (by rw [abs_sideSign, hsum']; exact hz)).1 ?_ k
    rw [abs_sideSign, hsum', ← hsum, abs_eq_sum_iff hY (hsum.symm ▸ hz)]
    exact fun k => by_contra fun h => (hcell _ h).2 he rfl

end BaseModel

end LowDimensionalTopology.Tower.Bundle
