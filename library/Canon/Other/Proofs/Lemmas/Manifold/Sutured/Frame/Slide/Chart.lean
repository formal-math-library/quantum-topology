import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Shift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Strip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The translation in a slide chart

The translation of a slide chart carries the finger right of the sutures and each ray to a curve
that crosses each of them once.

## Main results

* `Canon.Sutured.Frame.IsSlideChart.exists_translation`
* `Canon.Sutured.Frame.IsSlideChart.mem_squares`
* `Canon.Sutured.Frame.IsSlideChart.exists_crossing`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsSlideBox

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {Λ : ℝ} {A : ℂ ≃L[ℝ] ℂ}
  {M Lv : Finset ℝ} {top r : ℝ} {C : Finset ℝ} {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsSlideBox φ i Λ A M Lv top r C g a L f)
include he

/-- A box is at least as wide as the finger. -/
theorem one_le : 1 ≤ Λ := by
  linarith [(he.profile_mem 0).1.1, (he.profile_mem 0).1.2]

/-- The height is not negative where the third coordinate is not. -/
theorem nonneg_iff {p : ℂ × ℝ} (hp : p ∈ slideBox Λ) : 0 ≤ P.height (f p) ↔ 0 ≤ p.2 := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, he.isLevelChart.pos_iff p (he.box_subset hp),
    he.isLevelChart.eq_zero_iff p (he.box_subset hp), @eq_comm _ (0 : ℝ)]

/-- A translation by a profile carries the core to the translated one. -/
theorem norm_shift_iff {T : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {L' : ℝ → ℝ}
    (hr : ∀ x, L' x ∈ Icc 0 (Λ - 1)) (hT2 : ∀ p, (T p).2 = p.2)
    (hform : ∀ p : ℂ × ℝ, 0 ≤ p.2 → -(Λ / 2) ≤ p.1.re →
      p.1.re + L' p.2 * smoothTransition (2 - p.1.im) ≤ Λ - 3 / 4 → -1 ≤ p.1.im →
      T p = (p.1 + ((L' p.2 * smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2))
    {p : ℂ × ℝ} (hp0 : 0 ≤ p.2) :
    (‖A (T.symm p).1‖ ≤ 1 ↔ ‖A (p.1 - L' p.2)‖ ≤ 1) ∧
      (‖A (T.symm p).1‖ = 1 ↔ ‖A (p.1 - L' p.2)‖ = 1) ∧
      (1 ≤ ‖A (T.symm p).1‖ ↔ 1 ≤ ‖A (p.1 - L' p.2)‖) := by
  set q := T.symm p
  have hTq : T q = p := T.apply_symm_apply p
  have hq2 : q.2 = p.2 := by rw [← hT2 q, hTq]
  have hsmall : ∀ z : ℂ, ‖A z‖ ≤ 1 → T (z, p.2) = (z + L' p.2, p.2) := fun z hz => by
    obtain ⟨h1, h2⟩ := he.core_small z hz
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    obtain ⟨h2, h2'⟩ := abs_lt.1 h2
    have ht : smoothTransition (2 - z.im) = 1 := smoothTransition.one_of_one_le (by linarith)
    rw [hform (z, p.2) hp0 (show -(Λ / 2) ≤ z.re by linarith [he.one_le])
      (by simp only [ht, mul_one]; linarith [(hr p.2).2]) h2.le, ht, mul_one]
  have h1 : ‖A q.1‖ ≤ 1 → q.1 = p.1 - L' p.2 := fun h => by
    have := hsmall q.1 h
    rw [← hq2, Prod.mk.eta, hTq] at this
    rw [this, hq2]
    simp
  have h2 : ‖A (p.1 - L' p.2)‖ ≤ 1 → q.1 = p.1 - L' p.2 := fun h => by
    have := hsmall _ h
    rw [sub_add_cancel, ← hTq] at this
    exact congrArg Prod.fst (T.injective this).symm |>.trans (by rw [hTq])
  refine ⟨⟨fun h => h1 h ▸ h, fun h => (h2 h).symm ▸ h⟩,
    ⟨fun h => h1 h.le ▸ h, fun h => (h2 h.le).symm ▸ h⟩,
    fun h => not_lt.1 fun h' => ?_, fun h => not_lt.1 fun h' => ?_⟩
  · rw [h2 h'.le] at h
    exact h'.not_ge h
  · rw [← h1 h'.le] at h
    exact h'.not_ge h

end Canon.Sutured.Frame.IsSlideBox

namespace Canon.Sutured.Frame.IsSlideChart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {Λ : ℝ} {A : ℂ ≃L[ℝ] ℂ}
  {M Lv : Finset ℝ} {top r : ℝ} {C : Finset ℝ} {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f)
include he

/-- The translated finger lies right of the end of the top arc. -/
theorem right_lt {y : ℝ} (hy : |y - L 0| ≤ 1 / 2) : r < y := by
  by_contra! hle
  linarith [he.antitone_top hle, (he.clear 0 ⟨le_rfl, zero_le_one⟩ y hy).2, he.top_edge.2.1]

/-- The translated core does not meet the sutures. -/
theorem one_lt_norm_of_mem {c : ℝ} (hc : c ∈ C) {z : ℂ} (hz : z.re = c) :
    1 < ‖A (z - L 0)‖ := by
  by_contra! h
  have h1 := (he.core_small _ h).1
  rw [Complex.sub_re, Complex.ofReal_re, hz] at h1
  linarith [he.right_lt (y := c) (by linarith), (he.sutures_between c hc).2]

/-- The translation of the chart, and how the moved core and discs read. -/
theorem exists_translation :
    ∃ (T : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (K : Set (ℂ × ℝ)), IsCompact K ∧
      K ⊆ {p | |p.1.re| < Λ ∧ |p.1.im| < 3 ∧ |p.2| < 1} ∧ (∀ p ∉ K, T p = p) ∧
      (∀ p, (T p).2 = p.2) ∧
      (∀ p : ℂ × ℝ, 2 ≤ |p.1.im| ∨ 3 / 4 ≤ p.2 → T p = p) ∧
      (∀ p : ℂ × ℝ, 0 ≤ p.2 → -(Λ / 2) ≤ p.1.re → p.1.re ≤ 1 / 4 → -1 ≤ p.1.im →
        T p = (p.1 + ((L p.2 * smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2)) ∧
      ∀ p ∈ slideBox Λ, 0 ≤ p.2 →
        (0 ≤ F.core i (f (T.symm p)) ↔ ‖A (p.1 - L p.2)‖ ≤ 1) ∧
        (F.core i (f (T.symm p)) = 0 ↔ ‖A (p.1 - L p.2)‖ = 1) ∧
        (∀ k ≠ i, F.core k (f (T.symm p)) < 0) ∧
        (f (T.symm p) ∈ discSet P F.core F.disc ↔ 1 ≤ ‖A (p.1 - L p.2)‖ ∧ 0 < p.1.im ∧
          ∃ m ∈ M, p.1.re = -m * p.1.im + L p.2 * smoothTransition (2 - p.1.im)) := by
  obtain ⟨T, K, hK, hKbox, hfix, hTim, htop, -, hform'⟩ := exists_slideShift he.contDiff_profile
    (fun x => (he.profile_mem x).1) fun x => (he.profile_mem x).2
  have hform : ∀ p : ℂ × ℝ, 0 ≤ p.2 → -(Λ / 2) ≤ p.1.re → p.1.re ≤ 1 / 4 → -1 ≤ p.1.im →
      T p = (p.1 + ((L p.2 * smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2) := fun p h0 h1 h2 h3 =>
    hform' p h0 h1 (by
      linarith [(he.profile_mem p.2).1.2, mul_le_of_le_one_right (he.profile_mem p.2).1.1
        (smoothTransition.le_one (2 - p.1.im))]) h3
  refine ⟨T, K, hK, hKbox, hfix, fun p => (hTim p).2, htop, hform, fun p hp hp0 => ?_⟩
  set q := T.symm p
  have hTq : T q = p := T.apply_symm_apply p
  have hqb : q ∈ slideBox Λ := by
    by_cases hqK : q ∈ K
    · exact ⟨(hKbox hqK).1.le, (hKbox hqK).2.1.le, (hKbox hqK).2.2.le⟩
    · rwa [← hfix q hqK, hTq]
  have hq2 : q.2 = p.2 := by rw [← (hTim q).2, hTq]
  have hqim : q.1.im = p.1.im := by rw [← (hTim q).1, hTq]
  have hq0 : 0 ≤ q.2 := hq2 ▸ hp0
  obtain ⟨hle, heq, hge⟩ := he.toIsSlideBox.norm_shift_iff (fun x => (he.profile_mem x).1)
    (fun p => (hTim p).2) hform' hp0
  -- a ray goes to the leaning curve
  have hray : ∀ m ∈ M, ∀ t : ℝ, 0 < t → T (((-m * t : ℝ) : ℂ) + (t : ℂ) * Complex.I, p.2) =
      (((-m * t + L p.2 * smoothTransition (2 - t) : ℝ) : ℂ) + (t : ℂ) * Complex.I, p.2) := by
    intro m hm t ht
    obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
    rcases le_or_gt 2 t with ht2 | ht2
    · rw [htop _ (.inl (by simpa [abs_of_pos ht] using ht2)),
        smoothTransition.zero_of_nonpos (by linarith : 2 - t ≤ 0)]
      simp
    · have hre : (((-m * t : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = -m * t := by simp
      rw [hform (((-m * t : ℝ) : ℂ) + (t : ℂ) * Complex.I, p.2) hp0
        (by rw [hre]; nlinarith) (by rw [hre]; nlinarith) (by simp; linarith)]
      refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp
  refine ⟨(he.core_iff _ hqb hq0).1.trans hle, (he.core_iff _ hqb hq0).2.trans heq,
    fun k hk => he.core_neg k hk _ hqb hq0, (he.disc_iff _ hqb hq0).trans ?_⟩
  rw [hge, hqim]
  refine and_congr_right fun _ => and_congr_right fun ht => ⟨?_, ?_⟩
  · rintro ⟨m, hm, hre⟩
    refine ⟨m, hm, ?_⟩
    have h := hray m hm p.1.im ht
    rw [show (((-m * p.1.im : ℝ) : ℂ) + (p.1.im : ℂ) * Complex.I, p.2) = q from
      Prod.ext (Complex.ext (by simp [hre]) (by simp [hqim])) hq2.symm, hTq] at h
    simpa using congrArg (fun w : ℂ × ℝ => w.1.re) h
  · rintro ⟨m, hm, hre⟩
    refine ⟨m, hm, ?_⟩
    have h := hray m hm p.1.im ht
    rw [show (((-m * p.1.im + L p.2 * smoothTransition (2 - p.1.im) : ℝ) : ℂ) +
        (p.1.im : ℂ) * Complex.I, p.2) = p from
      Prod.ext (Complex.ext (by simp [hre]) (by simp)) rfl] at h
    have h' := congrArg T.symm h
    rw [T.symm_apply_apply] at h'
    simp [q, ← h']

/-- The discs in the box belong to squares. -/
theorem mem_squares {q : ℂ × ℝ} (hqb : q ∈ slideBox Λ)
    (hqS : f q ∈ discSet P F.core F.disc) :
    connectedComponentIn (discSet P F.core F.disc) (f q) ∈ F.squares := by
  have hq0 := (he.nonneg_iff hqb).1 hqS.1.1
  obtain ⟨h1, h2, m, hm, hre⟩ := (he.disc_iff q hqb hq0).1 hqS
  obtain ⟨hm0, -⟩ := he.slopes m hm
  set z : ℂ := ⟨-m, 1⟩
  have hz : 0 < ‖A z‖ := inv_pos.1 (he.norm_ray_mem (m := m)).1
  have hqz : q.1 = q.1.im • z := Complex.ext (by simp [z, hre]; ring) (by simp [z])
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖A (s • z)‖ = s * ‖A z‖ := fun s hs => by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  set s₀ := ‖A z‖⁻¹
  have hs₀ : s₀ ≤ q.1.im := by
    rw [inv_le_iff_one_le_mul₀ hz, ← hnorm _ h2.le, ← hqz]
    exact h1
  have hs₀0 : 0 < s₀ := inv_pos.2 hz
  set T := (fun s : ℝ => (s • z, q.2)) '' Icc s₀ q.1.im
  have hT : ∀ p ∈ T, p ∈ slideBox Λ ∧ f p ∈ discSet P F.core F.disc := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := hs₀0.trans_le hs.1
    have hb : (s • z, q.2) ∈ slideBox Λ := by
      refine ⟨?_, ?_, hqb.2.2⟩
      · refine le_trans ?_ hqb.1
        rw [show (s • z).re = -(m * s) by simp [z]; ring, hre, abs_neg,
          show -m * q.1.im = -(m * q.1.im) by ring, abs_neg, abs_of_pos (mul_pos hm0 hs0),
          abs_of_pos (mul_pos hm0 h2)]
        exact mul_le_mul_of_nonneg_left hs.2 hm0.le
      · refine le_trans ?_ hqb.2.1
        rw [show (s • z).im = s by simp [z], abs_of_pos hs0, abs_of_pos h2]
        exact hs.2
    refine ⟨hb, (he.disc_iff _ hb hq0).2 ⟨?_, by simpa [z] using hs0, m, hm,
      by simp [z]; ring⟩⟩
    show 1 ≤ ‖A (s • z)‖
    rw [hnorm s hs0.le, ← inv_mul_cancel₀ hz.ne']
    exact mul_le_mul_of_nonneg_right hs.1 hz.le
  have hpre : IsPreconnected (f '' T) :=
    (isPreconnected_Icc.image _ (by fun_prop)).image _
      (f.continuousOn.mono fun p hp => he.box_subset (hT p hp).1)
  have hsub := hpre.subset_connectedComponentIn
    (mem_image_of_mem f ⟨q.1.im, right_mem_Icc.2 hs₀, Prod.ext hqz.symm rfl⟩)
    (image_subset_iff.2 fun p hp => (hT p hp).2)
  have hmem : (s₀ • z, q.2) ∈ T := ⟨s₀, left_mem_Icc.2 hs₀, rfl⟩
  refine ⟨mem_image_of_mem _ hqS, i, f (s₀ • z, q.2), hsub (mem_image_of_mem f hmem), ?_⟩
  refine (he.core_iff _ (hT _ hmem).1 hq0).2.2 ?_
  rw [hnorm _ hs₀0.le, inv_mul_cancel₀ hz.ne']

/-- The moved ray at slope `m` crosses each suture once. -/
theorem exists_crossing {c m : ℝ} (hc : c ∈ C) (hm : m ∈ M) :
    ∃ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I, (0 : ℝ)) ∈ slideBox Λ ∧ 0 < t ∧
      -m * t + L 0 * smoothTransition (2 - t) = c ∧
      ∀ s, -m * s + L 0 * smoothTransition (2 - s) = c → s = t := by
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  obtain ⟨hc1, hc2⟩ := he.sutures_between c hc
  obtain ⟨hs0, h2, h1⟩ := he.norm_ray_mem (m := m)
  set s₀ := ‖A ⟨-m, 1⟩‖⁻¹
  have hr := he.right_lt (y := L 0 - 1 / 2) (by norm_num)
  have hend : -m * 3 + L 0 * smoothTransition (2 - 3) ≤ c := by
    rw [smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) - 3 ≤ 0), mul_zero, add_zero]
    nlinarith
  have hstart : c ≤ -m * s₀ + L 0 * smoothTransition (2 - s₀) := by
    rw [smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 - s₀), mul_one]
    linarith
  obtain ⟨t, ⟨ht0, ht3⟩, ht⟩ := intermediate_value_Icc' (show s₀ ≤ 3 by linarith)
    (show ContinuousOn (fun s => -m * s + L 0 * smoothTransition (2 - s)) (Icc s₀ 3) from
      ((continuous_const.mul continuous_id).add (continuous_const.mul
        (smoothTransition.continuous.comp (continuous_const.sub continuous_id)))).continuousOn)
    ⟨hend, hstart⟩
  have hanti : StrictAnti fun t => -m * t + L 0 * smoothTransition (2 - t) := fun s t hst =>
    he.re_slidRay_lt hm (x := 0) hst
  refine ⟨t, ⟨?_, ?_, by simp⟩, hs0.trans_le ht0, ht,
    fun s hs => hanti.injective (hs.trans ht.symm)⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
    rw [abs_of_pos (by linarith)]
    linarith [(he.profile_mem 0).1.2]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    rw [abs_of_pos (hs0.trans_le ht0)]
    exact ht3

end Canon.Sutured.Frame.IsSlideChart

end
