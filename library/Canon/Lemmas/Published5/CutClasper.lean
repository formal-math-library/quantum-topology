/-
Cutting an edge of a graph clasper without disk-leaves.
-/
import Canon.Lemmas.Clasper.DistinctPieces
import Canon.Lemmas.Published5.CutSurface

/-!
# The clasper after the cut

An edge of a graph clasper without disk-leaves, whose star charts do not turn the bands over, is
replaced by two edges with linked leaves at their new ends.

## Main results

* `Published5.exists_cutClasper`: the new clasper, in the coordinates of a window.
-/

open Set Filter Topology Clasper FurtherTheory.HomologyCylinders FurtherTheory.ClasperFusion
open scoped Manifold ContDiff

noncomputable section

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- The star charts of a graph clasper without disk-leaves. -/
theorem exists_isStarAtlas_of_isAtlas {nl nd nn ne : ℕ} [IsEmpty (Fin nd)] {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ (ends' : Fin nl ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (ξ : Fin nl ⊕ Fin nn → ℝ × ℂ → M),
      IsStarAtlas o ends' twist ξ ∧ (∀ l, leaf l = ξ (.inl l) '' stdAnnulus) ∧
      (∀ v, node v = ξ (.inr v) '' stdDisc) ∧
      ∀ x, edge (ends' x).1 = ξ (placeStar x) '' (slotRot (placeSlot x) '' stdBand) := by
  let ι : Fin nl ⊕ Fin nn × Fin 3 ≃ Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
    (Equiv.refl _).sumCongr (Equiv.emptySum _ _).symm
  let κ : Fin nl ⊕ Fin nn ≃ Fin nl ⊕ Fin nd ⊕ Fin nn :=
    (Equiv.refl _).sumCongr (Equiv.emptySum _ _).symm
  have hs : ∀ x, endConstituent (ι x) = κ (placeStar x) := by
    rintro (l | x) <;> rfl
  have hp : ∀ x, endSlot (ι x) = placeSlot x := by
    rintro (l | x) <;> rfl
  have hd : ∀ c, starDomain c = chartDomain (κ c) := by
    rintro (l | v) <;> rfl
  refine ⟨ι.trans ends, χ ∘ κ, ⟨fun c => hd c ▸ h.1 _, fun c q hq => h.2.1 _ q (hd c ▸ hq),
    fun c c' q q' hq hq' => ?_⟩, h.2.2.1, h.2.2.2.2.1, fun x => ?_⟩
  · refine (h.2.2.2.2.2.2.1 _ _ _ _ (hd c ▸ hq) (hd c' ▸ hq')).trans ?_
    rw [κ.injective.eq_iff]
    refine or_congr_right ?_
    constructor
    · rintro ⟨x, y, hxy, he, hx, hy, r, hr, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := ι.surjective x
      obtain ⟨y, rfl⟩ := ι.surjective y
      rw [hs, κ.injective.eq_iff] at hx hy
      exact ⟨x, y, fun e => hxy (congrArg _ e), he, hx, hy, r, hr, by rw [hp], by rw [hp]; rfl⟩
    · rintro ⟨x, y, hxy, he, rfl, rfl, r, hr, rfl, rfl⟩
      exact ⟨ι x, ι y, ι.injective.ne hxy, he, hs x, hs y, r, hr, by rw [hp], by rw [hp]; rfl⟩
  · show edge (ends (ι x)).1 = χ (κ _) '' _
    rw [h.2.2.2.2.2.1, hs, hp]

/-- The graph clasper with given star charts. -/
theorem exists_clasper_of_isStarAtlas {L N F : Type*} [Finite L] [Finite N] [Finite F]
    {ends : L ⊕ N × Fin 3 ≃ F × Bool} {twist : F → Bool} {χ : L ⊕ N → ℝ × ℂ → M}
    (h : IsStarAtlas o ends twist χ) : ∃ (G : GraphClasper o (∅ : Set M)) (eF : F ≃ Fin G.numEdges),
      G.numDiskLeaves = 0 ∧ range G.leaf = range (fun l => χ (.inl l) '' stdAnnulus) ∧
      range G.node = range (fun v => χ (.inr v) '' stdDisc) ∧
      ∀ x, G.edge (eF (ends x).1) = χ (placeStar x) '' (slotRot (placeSlot x) '' stdBand) := by
  let eL := Finite.equivFin L
  let eN := Finite.equivFin N
  let eF := Finite.equivFin F
  refine ⟨⟨_, _, _, _, _, _, _, _, ⟨_, _, _, h.isAtlas eL eN eF⟩⟩, eF, rfl,
    eL.symm.surjective.range_comp fun l => χ (.inl l) '' stdAnnulus,
    eN.symm.surjective.range_comp fun v => χ (.inr v) '' stdDisc, fun x => h.image_band_eq ?_⟩
  rw [Equiv.apply_symm_apply]
  exact eF.symm_apply_apply _

/-- **Cutting an edge.**  In the coordinates `κ b` of a window, seen from the two ends of the edge,
the new leaf `b` lies over an annulus about `-1` and its edge leads from it to the old place. -/
theorem exists_cutClasper [T2Space M] {G : GraphClasper o (∅ : Set M)} (hG : G.numDiskLeaves = 0)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o ∅ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ) (e : Fin G.numEdges) :
    ∃ (G' : GraphClasper o (∅ : Set M)) (f : Bool → Fin G'.numEdges) (κ : Bool → ℝ × ℂ → M),
      (∀ b, ∀ p : ℝ × ℂ, |p.1| < 1 → |p.2.re| < 9 → PosAt o (κ b) p) ∧
      (∀ b, InjOn (κ b) {p | |p.1| < 1 ∧ |p.2.re| < 9}) ∧
      (∀ p : ℝ × ℂ, |p.1| < 1 → |p.2.re| < 9 → κ true p = κ false (p.1, -p.2)) ∧
      (∀ p : ℝ × ℂ, |p.1| < 1 → |p.2.re| < 6 →
        (κ false p ∈ G.carrier ↔ p.1 = 0 ∧ |p.2.im| ≤ 21 / 10)) ∧
      G.edge e = κ false '' {p | p.1 = 0 ∧ |p.2.re| ≤ 6 ∧ |p.2.im| ≤ 21 / 10} ∧
      range G'.leaf = range G.leaf ∪ range (fun b => κ b '' {p | p.1 = p.2.im / 4 ∧
        ((0 : ℝ), -(p.2 + 1)) ∈ stdDisc ∧ 19 / 10 ≤ ‖p.2 + 1‖}) ∧
      G'.numDiskLeaves = 0 ∧ range G'.node = range G.node ∧
      range G'.edge \ range (G'.edge ∘ f) = range G.edge \ {G.edge e} ∧
      ∀ b, G'.edge (f b) = κ b '' {p | p.1 = Real.smoothTransition (p.2.re + 4) * (p.2.im / 4) ∧
        -6 ≤ p.2.re ∧ p.2.re ≤ -3 ∧ |p.2.im| ≤ 21 / 10} := by
  have : IsEmpty (Fin G.numDiskLeaves) := hG ▸ Fin.isEmpty
  obtain ⟨ends, χ, h, hleaf, hnode, hedge⟩ := exists_isStarAtlas_of_isAtlas h
  obtain ⟨Λ, hΛ, hΛA, hΛB⟩ := exists_isEndLeaf
  obtain ⟨ξ, hξ, hξψ⟩ := (isSurfaceAtlas_cutChart h hΛ e).exists_isStarAtlas
  obtain ⟨G', eF, hG', hleaf', hnode', hedge'⟩ := exists_clasper_of_isStarAtlas hξ
  have hsub := stdBand_subset_stdOverlap
  have hmem : ∀ p : ℝ × ℂ, |p.1| < 1 → |p.2.re| < 9 → boxWindow p ∈ stdOverlap := fun p =>
    boxWindow_mem_stdOverlap
  have hband : boxWindow '' {p | p.1 = 0 ∧ |p.2.re| ≤ 6 ∧ |p.2.im| ≤ 21 / 10} = stdBand := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (boxWindow_mem_stdBand_iff p).2 hp
    · intro hq
      obtain ⟨p, rfl⟩ := exists_boxWindow_eq (hq.2.2.2.trans (by norm_num))
      exact ⟨p, (boxWindow_mem_stdBand_iff p).1 hq, rfl⟩
  have hGe : ∀ f b, G.edge f = boxChart ends χ (f, b) '' stdBand := fun f b => by
    have h1 := hedge (ends.symm (f, b))
    rwa [Equiv.apply_symm_apply, ← image_comp] at h1
  have hGe' : ∀ z, G'.edge (eF z.1) = cutBand ends χ Λ e z '' stdBand := fun z => by
    have h1 := hedge' (cutPlace ends e z)
    rw [cutEnds_cutPlace, ← image_comp] at h1
    refine h1.trans (image_congr fun q hq => ?_)
    refine (hξψ _ (.inr (mem_iUnion₂.2 ⟨_, rfl, mem_image_of_mem _ hq⟩))).trans ?_
    exact cutChart_slotRot hΛ z (hsub hq) (hq.2.2.2.trans (by norm_num))
  have hpiece : ∀ (c : Fin G.numLeaves ⊕ Fin G.numNodes), ∀ p ∈ starPiece c,
      ξ (c.map .inl id) p = χ c p := fun c p hp => by
    have h1 : p ∈ closedStar (c.map Sum.inl id : (Fin G.numLeaves ⊕ Bool) ⊕ Fin G.numNodes) := by
      rcases c with l | v
      · exact .inl hp
      · exact .inl hp
    exact (hξψ _ h1).trans
      (cutChart_of_le c fun k => (re_slotRotInv_le_two hp k).trans (by norm_num))
  refine ⟨G', fun b => eF (.inr b), fun b => boxChart ends χ (e, b) ∘ boxWindow, fun b p h1 h2 =>
    (posAt_boxChart h _ (hmem p h1 h2)).comp (smoothPosAt_boxWindow p), fun b p hp q hq E => ?_,
    fun p h1 h2 => ?_, fun p h1 h2 => ?_, ?_, ?_, hG', ?_, ?_, fun b => ?_⟩
  · rcases eq_or_of_boxChart_eq_boxChart h (hmem p hp.1 hp.2) (hmem q hq.1 hq.2) E with
      ⟨-, h1⟩ | ⟨h1, -⟩
    · exact (injective_boxWindow h1).symm
    · simp at h1
  · refine (boxChart_stdFlip h e true (hmem p h1 h2)).symm.trans ?_
    rw [stdFlip_boxWindow]
    rfl
  · have hq := hmem p h1 (h2.trans (by norm_num))
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    have hdisj : ∀ c, ∀ r ∈ starPiece c, χ c r ≠ boxChart ends χ (e, false) (boxWindow p) :=
      fun c r hr E => by
        have hr' : r ∈ starDomain c := by
          rcases c with l | v
          · exact stdAnnulus_subset_leafDomain hr
          · exact stdDisc_subset_nodeDomain hr
        rcases eq_or_of_boxChart_eq h hq hr' E.symm with ⟨-, h5⟩ | ⟨-, h5⟩
        · have h6 := re_slotRotInv_le_two hr (placeSlot (ends.symm (e, false)))
          rw [h5, slotRotInv_slotRot, boxWindow_re] at h6
          linarith
        · have h6 := re_slotRotInv_le_two hr (placeSlot (ends.symm (e, true)))
          rw [h5] at h6
          simp only [Bool.not_false, slotRotInv_slotRot, stdFlip_re, boxWindow_re] at h6
          linarith
    constructor
    · rintro (((hp | hp) | hp) | hp)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hp
        rw [hleaf] at hl
        obtain ⟨r, hr, E⟩ := hl
        exact absurd E (hdisj (.inl l) r hr)
      · obtain ⟨d, -⟩ := mem_iUnion.1 hp
        exact isEmptyElim d
      · obtain ⟨v, hv⟩ := mem_iUnion.1 hp
        rw [hnode] at hv
        obtain ⟨r, hr, E⟩ := hv
        exact absurd E (hdisj (.inr v) r hr)
      · obtain ⟨f, hf⟩ := mem_iUnion.1 hp
        rw [hGe f false] at hf
        obtain ⟨r, hr, E⟩ := hf
        have h5 : boxWindow p ∈ stdBand := by
          rcases eq_or_of_boxChart_eq_boxChart h (hsub hr) hq E with ⟨-, h6⟩ | ⟨-, h6⟩
          · rwa [h6]
          · rw [h6]
            exact stdFlip_mem_stdBand false hr
        have h6 := (boxWindow_mem_stdBand_iff p).1 h5
        exact ⟨h6.1, h6.2.2⟩
    · rintro ⟨h5, h6⟩
      refine .inr (mem_iUnion.2 ⟨e, ?_⟩)
      rw [hGe e false]
      exact mem_image_of_mem _ ((boxWindow_mem_stdBand_iff p).2 ⟨h5, h2.le, h6⟩)
  · rw [hGe e false, ← hband, image_comp]
  · rw [hleaf', Sum.range_eq]
    refine congrArg₂ _ (congrArg range (funext fun l => ?_)) (congrArg range (funext fun b => ?_))
    · rw [hleaf]
      exact image_congr (hpiece (.inl l))
    · rw [image_comp, ← hΛA, ← image_comp]
      exact image_congr fun p hp => hξψ (.inl (.inr b)) (.inl hp)
  · rw [hnode']
    refine congrArg range (funext fun v => ?_)
    rw [hnode]
    exact image_congr (hpiece (.inr v))
  · have hold : ∀ f : {f // f ≠ e}, G'.edge (eF (.inl f)) = G.edge f := fun f =>
      (hGe' (.inl f, false)).trans (hGe f false).symm
    ext s
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      obtain ⟨f | b, rfl⟩ := eF.surjective i
      · rw [hold]
        exact ⟨mem_range_self _, fun hf => f.2 (G.edge_injective hf)⟩
      · exact absurd ⟨b, rfl⟩ hi
    · rintro ⟨⟨f, rfl⟩, hf⟩
      have hfe : f ≠ e := fun hfe => hf (congrArg G.edge hfe)
      rw [← hold ⟨f, hfe⟩]
      refine ⟨mem_range_self _, ?_⟩
      rintro ⟨b, hb⟩
      exact Sum.inr_ne_inl (eF.injective (G'.edge_injective hb))
  · rw [image_comp, ← hΛB, ← image_comp]
    exact hGe' (.inr b, true)

end Published5

end
