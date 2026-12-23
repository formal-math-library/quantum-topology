/-
Vertical strands on top of a drawn web.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Charts
import Canon.Lemmas.Skein.Spider.Drawing.Columns

/-!
# Vertical strands on top of a drawn web

A drawn web with straight pieces of its strands on top is carried onto the web itself by a
homeomorphism of the plane that does not move the points above. Further below it moves the web as a
whole.

## Main results

* `Skein.WebDrawing.Numbers.exists_homeomorph_collar`: the homeomorphism.
-/

open Set Complex Filter Jordan

namespace Skein.WebDrawing

/-- A homeomorphism of the plane that shrinks the heights between `-9/2` and `0` to those between
`-1/2` and `0`. -/
theorem exists_shrink : ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧
    (∀ z, -9 / 2 ≤ z.im → z.im ≤ 0 → φ z = ⟨z.re, z.im / 9⟩) ∧
      ∀ z, z.im ≤ -9 / 2 → φ z = z + 4 * I := by
  let f (y : ℝ) : ℝ := max (min (y / 9) (y + 4)) y
  have hf : Continuous f := by fun_prop
  have hmono : StrictMono f := fun x y h => max_lt_max (min_lt_min (by linarith) (by linarith)) h
  have hsurj : Function.Surjective f :=
    hf.surjective (tendsto_atTop_mono (fun y => le_max_right _ _) tendsto_id)
      (tendsto_atBot_mono (fun y => max_le (min_le_right _ _) (by linarith))
        (tendsto_atBot_add_const_right _ 4 tendsto_id))
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_bijective (k := fun z => ⟨z.re, f z.im⟩)
    (equivRealProdCLM.symm.continuous.comp (continuous_re.prodMk (hf.comp continuous_im)))
    ⟨fun z w h => Complex.ext (congrArg re h :) (hmono.injective (congrArg im h :)),
      fun z => (hsurj z.im).imp' (Complex.mk z.re) fun y h => Complex.ext rfl h⟩
  refine ⟨φ, fun z hz => ?_, fun z hz hz' => ?_, fun z hz => ?_⟩ <;> rw [hφ]
  · exact Complex.ext rfl (max_eq_right ((min_le_left _ _).trans (by linarith)))
  · exact Complex.ext rfl ((max_eq_left (le_min (by linarith) (by linarith))).trans
      (min_eq_left (by linarith)))
  · refine Complex.ext (by simp) ?_
    simp only [f]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp

namespace Numbers

/-- The drawing lies in the lower half plane. -/
theorem im_nonpos_of_mem_drawing {W : Numbers} {z : ℂ} (hz : z ∈ W.drawing) : z.im ≤ 0 := by
  obtain ⟨j, hj, h⟩ := hz
  have h₀ : W.height (j + 1) ≤ W.height W.length := height_le_height.2 hj
  rw [height_length] at h₀
  have h₁ := W.height_succ j
  rcases h with rfl | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · simp only [point]
    linarith
  · linarith
  · linarith

/-- **Straight pieces of the strands on top of a drawing can be taken away.** -/
theorem exists_homeomorph_collar (W : Numbers) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → g z = z) ∧ (∀ z, z.im ≤ -9 / 2 → g z = z + 4 * I) ∧
      g '' ((fun z => z - 4 * I) '' W.drawing ∪ vertical 4 (W.width W.length)) = W.drawing := by
  -- the strands just below the top are made vertical
  obtain ⟨φ, hφ⟩ := exists_homeomorph_columns (h := 1 / 2) (K := W.width W.length)
    (w := W.strand W.length) (by norm_num) (fun _ => continuous_strand) fun k _ y hy =>
      strand_strictMono W.length (by linarith [hy.1]) (by linarith [hy.2]) k.lt_succ_self
  have h₀ (k : ℕ) : W.strand W.length k 0 = k := by
    simp [strand, strand_of_nonneg]
  have him (z : ℂ) : (φ z).im = z.im := by rw [hφ]
  have hφ₀ (z : ℂ) (hz : 0 ≤ z.im) : φ z = z := by
    rw [hφ]
    refine Complex.ext ?_ rfl
    simp [min_eq_left hz, h₀, stretch, sum_clamp]
    ring
  have hφ₁ (z : ℂ) (hz : -1 / 2 ≤ z.im) :
      φ z ∈ W.drawing ↔ z.im ≤ 0 ∧ ∃ i < W.width W.length, z.re = i := by
    have key (hz' : z.im ≤ 0) : φ z ∈ W.drawing ↔ ∃ i < W.width W.length, z.re = i := by
      have hm : StrictMono (stretch (W.width W.length) fun k => W.strand W.length k z.im) :=
        strictMono_stretch fun k _ =>
          strand_strictMono W.length (by linarith) (by linarith) k.lt_succ_self
      have hre : (φ z).re =
          stretch (W.width W.length) (fun k => W.strand W.length k z.im) z.re := by
        rw [hφ, min_eq_right hz', max_eq_right (by linarith)]
      constructor
      · intro h
        obtain ⟨i, hi, e⟩ := exists_strand h (L := W.length)
          (.inr (by rw [him, height_length]; linarith)) (by rw [him, height_length]; linarith)
        refine ⟨i, hi, hm.injective ?_⟩
        rw [← hre, e, him, height_length, sub_zero, stretch_natCast hi.le]
      · rintro ⟨i, hi, e⟩
        refine mem_drawing_of_strand le_rfl hi (.inr (by rw [him, height_length]; linarith))
          (by rw [him, height_length]; linarith) (by rw [him]; exact hz') ?_
        rw [hre, e, him, height_length, sub_zero, stretch_natCast hi.le]
    exact ⟨fun h => have h' := him z ▸ im_nonpos_of_mem_drawing h; ⟨h', (key h').1 h⟩,
      fun h => (key h.1).2 h.2⟩
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_shrink
  have key (u : ℂ) : φ (σ u) ∈ W.drawing ↔
      φ (u + 4 * I) ∈ W.drawing ∨ u ∈ vertical 4 (W.width W.length) := by
    have him : (u + 4 * I).im = u.im + 4 := by simp
    have hre : (u + 4 * I).re = u.re := by simp
    rcases le_total u.im (-9 / 2) with h | h
    · rw [h₃ u h]
      exact (or_iff_left fun h' => by linarith [h'.1.1]).symm
    have e : φ (σ u) ∈ W.drawing ↔ u.im ≤ 0 ∧ ∃ i < W.width W.length, u.re = i := by
      rcases le_total 0 u.im with h' | h'
      · rw [h₁ u h', hφ₁ u (by linarith)]
      · rw [h₂ u h h', hφ₁ _ (by simp only; linarith)]
        exact and_congr_left' (by simp only; constructor <;> intro <;> linarith)
    rw [e, hφ₁ _ (by rw [him]; linarith), him, hre, vertical, mem_ofPred_eq, ← or_and_right]
    refine and_congr_left' ⟨fun h' => ?_, ?_⟩
    · exact (le_total (u.im + 4) 0).imp_right fun h'' => ⟨by linarith, h'⟩
    · rintro (h' | h')
      · linarith
      · exact h'.2
  let g : ℂ ≃ₜ ℂ := (((Homeomorph.addRight (4 * I)).trans φ.symm).trans
    (Homeomorph.subRight (4 * I))).trans (σ.trans φ)
  have hg (z : ℂ) : g z = φ (σ (φ.symm (z + 4 * I) - 4 * I)) := rfl
  have hsymm (z : ℂ) (hz : 0 ≤ z.im) : φ.symm z = z := φ.symm_apply_eq.2 (hφ₀ z hz).symm
  have hsymm' (z : ℂ) : (φ.symm (z + 4 * I) - 4 * I).im = z.im := by
    have := him (φ.symm (z + 4 * I))
    rw [φ.apply_symm_apply] at this
    simp [← this]
  refine ⟨g, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [hg, hsymm _ (by simp; linarith), add_sub_cancel_right, h₁ z hz, hφ₀ z hz]
  · rw [hg, h₃ _ (by rwa [hsymm']), sub_add_cancel, φ.apply_symm_apply]
  · refine (congrArg (g '' ·) ?_).trans (image_preimage_eq W.drawing g.surjective)
    ext z
    rw [mem_preimage, hg, key, sub_add_cancel, φ.apply_symm_apply]
    refine or_congr ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨_, h, by simp⟩⟩ ?_
    by_cases h : -4 ≤ z.im
    · rw [hsymm _ (by simp; linarith), add_sub_cancel_right]
    · exact iff_of_false (fun h' => h h'.1.1) fun h' => h (hsymm' z ▸ h'.1.1)

end Numbers

end Skein.WebDrawing
