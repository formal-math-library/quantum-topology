import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabEndGraph
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFlip
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLevelMap
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCompanion

/-!
# The framed ends of a slab band as graphs over the level

Near a face the framed points of a slab band are those of smooth graphs over the level with smooth
fields, one at each end on the face.

## Main results

* `Canon.IsSlabBand.exists_fieldGraph_bottom`, `Canon.IsSlabBand.exists_fieldGraph_top`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- **The framed ends at the bottom.** Near the bottom the framed points of a slab band are those
of graphs with fields over the level, starting at the bottom ends. -/
theorem IsSlabBand.exists_fieldGraph_bottom (h : IsSlabBand e γ W) :
    ∃ η > (0 : ℝ), ∃ q V : Fin n → ℝ → E, (∀ j, ContDiff ℝ ∞ (q j)) ∧
      (∀ j, ContDiff ℝ ∞ (V j)) ∧ (∀ j z, q j z 2 = z) ∧
      (∀ j, q j 0 = γ (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ) ∧
        V j 0 = W (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ)) ∧
      slabFramedPoints γ W ∩ {x | x.1 2 ≤ η} =
        ⋃ j, (fun z => (q j z, V j z)) '' Icc 0 η := by
  obtain ⟨η₀, hη₀, q₀, -, -, -, hnear⟩ := h.exists_endGraph
  have hgr : ∀ j : Fin n, ∃ a₀ > (0 : ℝ), ∃ (q : ℝ → E) (H σ : ℝ → ℝ), ContDiff ℝ ∞ q ∧
      (∀ z, q z 2 = z) ∧ Continuous H ∧ StrictMono H ∧ H 0 = 0 ∧ ContDiff ℝ ∞ σ ∧
      (∀ z, H (σ z) = z) ∧ ∀ s ∈ Icc (0 : ℝ) a₀,
        H s = γ (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2 s) 2 ∧
          q (H s) = γ (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2 s) := fun j =>
    h.exists_levelInverse (j := j) (by simp)
  choose a₀ ha₀ q H σ hq hq2 _ hHm hH0 hσ hHσ hHq using hgr
  have hfield : ∀ j : Fin n, ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ EqOn g
      (fun s => W (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2 s)) (Icc 0 1) :=
    fun j => exists_contDiff_eqOn_Icc zero_lt_one ((h.smooth_field _).comp
      (contDiff_endTimeAt _).contDiffOn fun s hs => endTimeAt_mem_Icc hs)
  choose g hg hgW using hfield
  have hσ0 : ∀ j, σ j 0 = 0 := fun j => (hHm j).injective (by rw [hHσ, hH0])
  -- short windows
  obtain ⟨η, ⟨hη', hηH⟩, hη⟩ := ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ η₀ from
      nhdsWithin_le_nhds (eventually_le_nhds hη₀)).and
    (eventually_all.2 fun j => show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ H j (min (a₀ j) (1 / 4)) from
      nhdsWithin_le_nhds (eventually_le_nhds (hH0 j ▸ hHm j (lt_min (ha₀ j) (by norm_num)))))).and
    eventually_mem_nhdsWithin |>.exists
  have hwin : ∀ j, ∀ z ∈ Icc (0 : ℝ) η, σ j z ∈ Icc (0 : ℝ) (min (a₀ j) (1 / 4)) := fun j z hz =>
    ⟨(hHm j).le_iff_le.1 (by rw [hH0, hHσ]; exact hz.1),
      (hHm j).le_iff_le.1 (by rw [hHσ]; exact hz.2.trans (hηH j))⟩
  -- the point of the level `z` at the end `j`
  have hpt : ∀ j, ∀ z ∈ Icc (0 : ℝ) η,
      endTimeAt (e.symm (.inl j)).2 (σ j z) ∈ Icc (0 : ℝ) 1 ∧
        γ (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2 (σ j z)) = q j z ∧
          W (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2 (σ j z)) = g j (σ j z) :=
    fun j z hz => by
      obtain ⟨h1, h2⟩ := hwin j z hz
      have hs : σ j z ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith [min_le_right (a₀ j) (1 / 4)]⟩
      refine ⟨endTimeAt_mem_Icc hs, ?_, (hgW j hs).symm⟩
      have := (hHq j (σ j z) ⟨h1, h2.trans (min_le_left _ _)⟩).2
      rw [hHσ] at this
      exact this.symm
  refine ⟨η, hη, q, fun j z => g j (σ j z), hq, fun j => (hg j).comp (hσ j), hq2,
    fun j => ⟨?_, ?_⟩, ?_⟩
  · simpa [hσ0, endTimeAt] using ((hpt j 0 ⟨le_rfl, hη.le⟩).2.1).symm
  · simpa [hσ0, endTimeAt] using ((hpt j 0 ⟨le_rfl, hη.le⟩).2.2).symm
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_image, mem_slabFramedPoints]
  constructor
  · rintro ⟨⟨c, t, ht, rfl⟩, hz⟩
    obtain ⟨j, rfl, hb, -⟩ := hnear c t ht (hz.trans hη')
    set i := (e.symm (.inl j)).1
    set b := (e.symm (.inl j)).2
    have hz0 : 0 ≤ γ (.inl i) t 2 := (h.apply_two_mem_Icc _ ht).1
    obtain ⟨ht', h1, h2⟩ := hpt j _ ⟨hz0, hz⟩
    -- both times are at this end, so they are one
    obtain ⟨k, hk, hb', hq'⟩ := hnear (.inl i) _ ht'
      (by rw [h1, hq2]; exact hz.trans hη')
    obtain ⟨j', hj', hbj, hqj⟩ := hnear (.inl i) t ht (hz.trans hη')
    have hkj : k = j := by
      have hi : (e.symm (.inl k)).1 = i := (Sum.inl_injective hk).symm
      have hbk : (e.symm (.inl k)).2 = b := by
        by_contra hne
        have := slabEndParam_add_slabEndParam hne (endTimeAt b (σ j (γ (.inl i) t 2)))
        rw [slabEndParam_endTimeAt] at this
        linarith [(hwin j _ ⟨hz0, hz⟩).2, min_le_right (a₀ j) (1 / 4)]
      exact Sum.inl_injective (e.symm.injective (Prod.ext hi hbk))
    have hjj : j' = j := by
      have hi : (e.symm (.inl j')).1 = i := (Sum.inl_injective hj').symm
      have hbk : (e.symm (.inl j')).2 = b := by
        by_contra hne
        linarith [slabEndParam_add_slabEndParam hne t]
      exact Sum.inl_injective (e.symm.injective (Prod.ext hi hbk))
    have heq : γ (.inl i) (endTimeAt b (σ j (γ (.inl i) t 2))) = γ (.inl i) t := hq'.trans (by
      rw [hkj, h1, hq2]
      rw [hjj] at hqj
      exact hqj.symm)
    obtain ⟨-, htt | ⟨⟨i', hi'⟩, -⟩⟩ := h.eq_imp _ _ _ ht' _ ht heq
    swap
    · simp at hi'
    refine ⟨j, γ (.inl i) t 2, ⟨hz0, hz⟩, ?_⟩
    rw [← h1, ← h2, htt]
  · rintro ⟨j, z, hz, rfl⟩
    obtain ⟨ht', h1, h2⟩ := hpt j z hz
    exact ⟨⟨.inl (e.symm (.inl j)).1, _, ht', by rw [h1, h2]⟩,
      by simpa [hq2] using hz.2⟩

/-- **The framed ends at the top.** Near the top the framed points of a slab band are those of
graphs with fields over the level, ending at the top ends. -/
theorem IsSlabBand.exists_fieldGraph_top (h : IsSlabBand e γ W) :
    ∃ η > (0 : ℝ), ∃ q V : Fin m → ℝ → E, (∀ j, ContDiff ℝ ∞ (q j)) ∧
      (∀ j, ContDiff ℝ ∞ (V j)) ∧ (∀ j z, q j z 2 = z) ∧
      (∀ j, q j 1 = γ (.inl (e.symm (.inr j)).1) (((e.symm (.inr j)).2 : ℕ) : ℝ) ∧
        V j 1 = W (.inl (e.symm (.inr j)).1) (((e.symm (.inr j)).2 : ℕ) : ℝ)) ∧
      slabFramedPoints γ W ∩ {x | 1 - η ≤ x.1 2} =
        ⋃ j, (fun z => (q j z, V j z)) '' Icc (1 - η) 1 := by
  obtain ⟨η, hη, q, V, hq, hV, hq2, hend, hpts⟩ := h.flip.exists_fieldGraph_bottom
  refine ⟨η, hη, fun j z => slabFlip (q j (1 - z)), fun j z => slabFlipLinear (V j (1 - z)),
    fun j => contDiff_slabFlip.comp ((hq j).comp (contDiff_const.sub contDiff_id)),
    fun j => slabFlipLinear.contDiff.comp ((hV j).comp (contDiff_const.sub contDiff_id)),
    fun j z => by simp [hq2], fun j => ?_, ?_⟩
  · have hs : (e.trans (Equiv.sumComm _ _)).symm (.inl j) = e.symm (.inr j) := rfl
    obtain ⟨h1, h2⟩ := hend j
    simp only [sub_self]
    rw [h1, h2, hs]
    exact ⟨slabFlip_slabFlip _, slabFlipLinear_slabFlipLinear _⟩
  ext x
  have hinv : ∀ y : E × E, (fun x : E × E => (slabFlip x.1, slabFlipLinear x.2))
      ((fun x : E × E => (slabFlip x.1, slabFlipLinear x.2)) y) = y := fun y =>
    Prod.ext (slabFlip_slabFlip _) (slabFlipLinear_slabFlipLinear _)
  constructor
  · rintro ⟨hx, hz⟩
    have hx' : (slabFlip x.1, slabFlipLinear x.2) ∈
        slabFramedPoints (flipCurve γ) (flipField W) ∩ {x | x.1 2 ≤ η} := by
      refine ⟨slabFramedPoints_flip γ W ▸ mem_image_of_mem _ hx, ?_⟩
      simp only [mem_ofPred_eq, slabFlip_apply] at hz ⊢
      simp
      linarith
    rw [hpts] at hx'
    obtain ⟨_, ⟨j, rfl⟩, z, hz', he⟩ := hx'
    refine mem_iUnion.2 ⟨j, 1 - z, ⟨by linarith [hz'.2], by linarith [hz'.1]⟩, ?_⟩
    simp only [sub_sub_cancel]
    exact (congrArg (fun y : E × E => (slabFlip y.1, slabFlipLinear y.2)) he).trans (hinv x)
  · intro hx
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
    have hy : (q j (1 - z), V j (1 - z)) ∈
        slabFramedPoints (flipCurve γ) (flipField W) ∩ {x | x.1 2 ≤ η} :=
      hpts ▸ mem_iUnion.2 ⟨j, 1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, rfl⟩
    refine ⟨?_, by simp [hq2]; linarith [hz.1]⟩
    have := mem_image_of_mem (fun x : E × E => (slabFlip x.1, slabFlipLinear x.2)) hy.1
    rw [← slabFramedPoints_flip, flipCurve_flipCurve, flipField_flipField] at this
    exact this

end Canon

end
