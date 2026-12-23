/-
Holomorphic maps of the disk that wind once around its points.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Maps of the disk with boundary values on a diameter and on the circle

A map of the circle that sends the right half to the real line and the left half once around the
unit circle winds once around the points of the disk off the real line.  So a holomorphic map of the
disk with these boundary values is a bijection onto the disk without the boundary values.

## Main results

* `Published5.SlitDisk.hasWinding_sub`: the winding number.
* `Published5.SlitDisk.bijOn_of_hasWinding`: the bijection.
-/

open Complex Metric Set Filter HeegaardFloer.ModelDisk
open scoped Topology ComplexConjugate Real

namespace Published5

namespace SlitDisk

/-- A map that sends the right half of the circle to the real line and the left half once around the
unit circle, from `1` to `1`, winds once around the points of the disk off the real line. -/
theorem hasWinding_sub {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1)) {ν : ℂ} (hν : ‖ν‖ = 1)
    (hν' : 0 < ν.im) (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 →
      ‖f z‖ = 1 ∧ (0 ≤ z.im → f z ≠ -ν) ∧ (z.im ≤ 0 → f z ≠ ν))
    (h1 : f I = 1 ∧ f (-I) = 1) (h2 : f (-1) = ν ^ 2) {c : ℂ} (hc1 : ‖c‖ < 1) (hc2 : c.im ≠ 0) :
    HasWinding (fun z => f z - c) 1 := by
  have hargc : ContinuousOn arg slitPlane := fun z hz =>
    (continuousAt_arg hz).continuousWithinAt
  have hfc : Continuous fun t : ℝ => f (Complex.exp (t * I)) :=
    hc.comp_continuous (by fun_prop) fun t => by simp [norm_exp_ofReal_mul_I]
  have hνν : conj ν * ν = 1 := by rw [conj_mul', hν]; simp
  have hcν : ‖conj ν‖ = 1 := by rwa [norm_conj]
  have hre : ∀ t ∈ Icc (π / 2) (3 * π / 2), ‖Complex.exp (t * I)‖ = 1 ∧
      (Complex.exp (t * I)).re ≤ 0 := fun t ht => ⟨norm_exp_ofReal_mul_I t, by
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])⟩
  have hright : ∀ t ∈ Icc (-(π / 2)) (π / 2), f (Complex.exp (t * I)) - c ∈ slitPlane := by
    intro t ht
    rw [mem_slitPlane_iff]
    right
    rw [sub_im, hr _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht), zero_sub, neg_ne_zero]
    exact hc2
  have hup : ∀ t ∈ Icc (π / 2) π, conj ν * f (Complex.exp (t * I)) ∈ slitPlane := by
    intro t ht
    have h3 := hre t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    obtain ⟨h4, h5, -⟩ := hl _ h3.1 h3.2
    refine mem_slitPlane_of_norm_eq_one (by rw [norm_mul, hcν, one_mul, h4]) fun h => h5 ?_ ?_
    · rw [exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2
    · linear_combination ν * h - f (Complex.exp (t * I)) * hνν
  have hdown : ∀ t ∈ Icc π (3 * π / 2), -conj ν * f (Complex.exp (t * I)) ∈ slitPlane := by
    intro t ht
    have h3 := hre t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    obtain ⟨h4, -, h5⟩ := hl _ h3.1 h3.2
    refine mem_slitPlane_of_norm_eq_one (by rw [norm_mul, norm_neg, hcν, one_mul, h4]) fun h =>
      h5 ?_ ?_
    · rw [exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])
    · linear_combination -ν * h - f (Complex.exp (t * I)) * hνν
  have hside : ∀ t ∈ Icc (π / 2) (3 * π / 2), 1 - c / f (Complex.exp (t * I)) ∈ slitPlane :=
    fun t ht => by
      have h3 := hre t ht
      have h4 : ‖-(c / f (Complex.exp (t * I)))‖ < 1 := by
        rwa [norm_neg, norm_div, (hl _ h3.1 h3.2).1, div_one]
      simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one h4
  set F : ℝ → ℝ := fun t => if t ≤ π then arg (conj ν * f (Complex.exp (t * I)))
    else arg (-conj ν * f (Complex.exp (t * I))) + π with hF
  have hFπ : f (Complex.exp (π * I)) = ν ^ 2 := by rw [exp_pi_mul_I, h2]
  have hF1 : ∀ t ∈ Icc (π / 2) π, F t = arg (conj ν * f (Complex.exp (t * I))) := fun t ht =>
    if_pos ht.2
  have hF2 : ∀ t ∈ Icc π (3 * π / 2), F t = arg (-conj ν * f (Complex.exp (t * I))) + π := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · rw [hF1 _ ⟨by linarith [Real.pi_pos], le_rfl⟩, hFπ, neg_mul, sq, ← mul_assoc, hνν, one_mul,
        arg_neg_eq_arg_sub_pi_of_im_pos hν']
      ring
    · exact if_neg h.not_ge
  have hu : Icc (π / 2) (3 * π / 2) = Icc (π / 2) π ∪ Icc π (3 * π / 2) :=
    (Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
  have hFc : ContinuousOn F (Icc (π / 2) (3 * π / 2)) := by
    rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hargc.comp (continuous_const.mul hfc).continuousOn hup).congr hF1
    · exact ((hargc.comp (continuous_const.mul hfc).continuousOn hdown).add
        continuousOn_const).congr hF2
  have hFe : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      Complex.exp (F t * I) = conj ν * f (Complex.exp (t * I)) := by
    intro t ht
    have h3 := hre t ht
    have h4 : ‖conj ν * f (Complex.exp (t * I))‖ = 1 := by
      rw [norm_mul, hcν, one_mul, (hl _ h3.1 h3.2).1]
    rcases hu.subset ht with h | h
    · rw [hF1 t h, exp_arg_mul_I (slitPlane_ne_zero (hup t h)), h4, ofReal_one, div_one]
    · rw [hF2 t h, ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I,
        exp_arg_mul_I (slitPlane_ne_zero (hdown t h)), neg_mul, norm_neg, h4, ofReal_one, div_one]
      ring
  refine ⟨fun t => arg (f (Complex.exp (t * I)) - c),
    fun t => arg ν + F t + arg (1 - c / f (Complex.exp (t * I))), ?_, ?_, ?_, ?_, ?_⟩
  · exact hargc.comp (hfc.sub continuous_const).continuousOn hright
  · refine (continuousOn_const.add hFc).add (hargc.comp ?_ hside)
    refine continuousOn_const.sub (continuousOn_const.div hfc.continuousOn fun t ht => ?_)
    have h3 := hre t ht
    exact norm_ne_zero_iff.1 (by rw [(hl _ h3.1 h3.2).1]; exact one_ne_zero)
  · exact fun t ht => exp_arg_mul_I (slitPlane_ne_zero (hright t ht))
  · intro t ht
    have h3 := hre t ht
    have h4 := (hl _ h3.1 h3.2).1
    have h5 : f (Complex.exp (t * I)) ≠ 0 := norm_ne_zero_iff.1 (by rw [h4]; exact one_ne_zero)
    have hfac : f (Complex.exp (t * I)) - c =
        f (Complex.exp (t * I)) * (1 - c / f (Complex.exp (t * I))) := by
      field_simp
    beta_reduce
    rw [ofReal_add, ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add, hFe t ht,
      exp_arg_mul_I (norm_ne_zero_iff.1 (hν ▸ one_ne_zero)), hν,
      exp_arg_mul_I (slitPlane_ne_zero (hside t ht)), hfac, norm_mul, h4, one_mul, ofReal_one,
      div_one, ← mul_assoc, mul_comm ν, hνν, one_mul, mul_div_assoc]
  · have e1 : F (3 * π / 2) = F (π / 2) + 2 * π := by
      rw [hF1 _ ⟨le_rfl, by linarith [Real.pi_pos]⟩, hF2 _ ⟨by linarith [Real.pi_pos], le_rfl⟩,
        exp_pi_div_two_mul_I', exp_three_pi_div_two_mul_I, h1.1, h1.2, mul_one, mul_one,
        arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hν')]
      ring
    simp only [exp_pi_div_two_mul_I', HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I,
      exp_three_pi_div_two_mul_I, h1.1, h1.2, e1]
    push_cast
    ring

/-- A holomorphic function that winds once has one zero. -/
theorem existsUnique_zero {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 1)) (hw : HasWinding g 1) :
    ∃! z, z ∈ ball (0 : ℂ) 1 ∧ g z = 0 := by
  have hc := hg.continuousOn_ball
  obtain ⟨a, ha, h0⟩ : ∃ a ∈ closedBall (0 : ℂ) 1, g a = 0 := by
    by_contra! h
    exact one_ne_zero (hw.unique (hasWinding_zero_of_forall_ne_zero hc h))
  have ha1 : ‖a‖ < 1 := (mem_closedBall_zero_iff.1 ha).lt_of_ne fun h => hw.ne_zero h h0
  obtain ⟨h, hhc, hhd, hgh, hh⟩ := hw.exists_blaschke_mul hc hg.differentiableOn ha1 h0
  refine ⟨a, ⟨mem_ball_zero_iff.2 ha1, h0⟩, fun b ⟨hb, hb0⟩ => ?_⟩
  have hb' := ball_subset_closedBall hb
  have h1 := hh.forall_ne_zero_of_zero hhc hhd b hb'
  have h2 := (mul_eq_zero.1 ((hgh b hb').symm.trans hb0)).resolve_right h1
  exact sub_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right
    (one_sub_conj_mul_ne_zero ha1 (mem_closedBall_zero_iff.1 hb')))

/-- An open set of complex numbers that is not empty contains a number that is not real. -/
theorem exists_im_ne_zero {s : Set ℂ} (hs : IsOpen s) (h : s.Nonempty) : ∃ c ∈ s, c.im ≠ 0 := by
  by_contra! hc
  obtain ⟨w, hw⟩ := h
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, w + t * I ∈ s := by
    have : Tendsto (fun t : ℝ => w + t * I) (𝓝 0) (𝓝 w) := by
      have : Continuous fun t : ℝ => w + t * I := by fun_prop
      simpa using this.tendsto 0
    exact (this.eventually (hs.mem_nhds hw)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 := hc _ ht
  rw [add_im, hc _ hw, zero_add] at h2
  simp at h2
  exact (ht0 : 0 < t).ne' h2

/-- **The image.**  A holomorphic map of the disk that winds once around every point of the disk off
the real line, with boundary values on the closed disk, is a bijection from the open disk onto the
open disk without the boundary values. -/
theorem bijOn_of_hasWinding {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hw : ∀ c : ℂ, ‖c‖ < 1 → c.im ≠ 0 → HasWinding (fun z => f z - c) 1) :
    BijOn f (ball 0 1) (ball 0 1 \ f '' sphere 0 1) := by
  have hu : ∀ c ∈ ball (0 : ℂ) 1, c.im ≠ 0 → ∃! z, z ∈ ball (0 : ℂ) 1 ∧ f z = c := fun c hc hi => by
    simpa only [sub_eq_zero] using existsUnique_zero (hf.sub_const c)
      (hw c (mem_ball_zero_iff.1 hc) hi)
  have hI : ∀ t : ℝ, |t| < 1 → (t * I : ℂ) ∈ ball (0 : ℂ) 1 := fun t ht => by simpa using ht
  have hopen : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (f '' s) := by
    refine (hf.differentiableOn.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball _ _).isPreconnected |>.resolve_left ?_
    rintro ⟨w, h⟩
    obtain ⟨a, ⟨ha, ha'⟩, -⟩ := hu _ (hI (1 / 2) (by norm_num [abs_lt])) (by norm_num)
    obtain ⟨b, ⟨hb, hb'⟩, -⟩ := hu _ (hI (1 / 3) (by norm_num [abs_lt])) (by norm_num)
    have := congrArg Complex.im ((ha'.symm.trans (h a ha)).trans ((hb'.symm.trans (h b hb)).symm))
    norm_num at this
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz =>
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf
      (by rwa [frontier_ball _ one_ne_zero]) (by rwa [closure_ball _ one_ne_zero])
  have hmaps : MapsTo f (ball 0 1) (ball 0 1) := by
    have h1 : f '' ball 0 1 ⊆ interior (closedBall (0 : ℂ) 1) :=
      interior_maximal (image_subset_iff.2 fun z hz => mem_closedBall_zero_iff.2
        (hcl z (ball_subset_closedBall hz))) (hopen _ Subset.rfl isOpen_ball)
    rw [interior_closedBall _ one_ne_zero] at h1
    exact mapsTo_iff_image_subset.2 h1
  -- two disjoint open sets have disjoint images
  have hdis : ∀ s ⊆ ball (0 : ℂ) 1, ∀ t ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen t → Disjoint s t →
      Disjoint (f '' s) (f '' t) := by
    intro s hs' t ht' hs ht hst
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h
    obtain ⟨c, ⟨⟨a, ha, rfl⟩, b, hb, hab⟩, hc⟩ := exists_im_ne_zero
      ((hopen s hs' hs).inter (hopen t ht' ht)) (nonempty_iff_ne_empty.2 h)
    have := (hu _ (hmaps (hs' ha)) hc).unique ⟨hs' ha, rfl⟩ ⟨ht' hb, hab⟩
    exact Set.disjoint_left.1 hst ha (this ▸ hb)
  refine ⟨fun z hz => ⟨hmaps hz, ?_⟩, fun z hz w hw h => ?_, ?_⟩
  · rintro ⟨b, hb, hbz⟩
    have hz1 := mem_ball_zero_iff.1 hz
    set V := ball (0 : ℂ) ((1 + ‖z‖) / 2) with hV
    have hV1 : V ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hfV := hopen V hV1 isOpen_ball
    set W := ball (0 : ℂ) 1 ∩ f ⁻¹' (f '' V) ∩ (closedBall 0 ((1 + ‖z‖) / 2))ᶜ with hW
    have hWo : IsOpen W := (hf.differentiableOn.continuousOn.isOpen_inter_preimage isOpen_ball
      hfV).inter isClosed_closedBall.isOpen_compl
    obtain ⟨a, ha⟩ : W.Nonempty := by
      have h1 : ∀ᶠ w in 𝓝[ball 0 1] b, f w ∈ f '' V :=
        ((hf.continuousOn_ball b (sphere_subset_closedBall hb)).mono ball_subset_closedBall)
          (hfV.mem_nhds (hbz ▸ ⟨z, mem_ball_zero_iff.2 (by linarith), rfl⟩))
      have h2 : ∀ᶠ w in 𝓝[ball 0 1] b, w ∈ (closedBall (0 : ℂ) ((1 + ‖z‖) / 2))ᶜ :=
        mem_nhdsWithin_of_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds fun h => by
          linarith [mem_sphere_zero_iff_norm.1 hb, mem_closedBall_zero_iff.1 h])
      have : (𝓝[ball (0 : ℂ) 1] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_ball _ one_ne_zero]
        exact sphere_subset_closedBall hb)
      obtain ⟨w, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      exact ⟨w, ⟨h5, h3⟩, h4⟩
    exact Set.disjoint_left.1 (hdis V hV1 W (fun w hw => hw.1.1) isOpen_ball hWo
      (Set.disjoint_left.2 fun w h1 h2 => h2.2 (ball_subset_closedBall h1))) ha.1.2 ⟨a, ha, rfl⟩
  · by_contra hne
    obtain ⟨s, t, hs, ht, hzs, hwt, hst⟩ := t2_separation hne
    exact Set.disjoint_left.1 (hdis _ inter_subset_right _ inter_subset_right
      (hs.inter isOpen_ball) (ht.inter isOpen_ball) (hst.mono inter_subset_left inter_subset_left))
      ⟨z, ⟨hzs, hz⟩, rfl⟩ ⟨w, ⟨hwt, hw⟩, h.symm⟩
  · rintro c ⟨hc, hc'⟩
    have h1 : c ∈ f '' closedBall 0 1 := by
      by_contra h
      obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := exists_im_ne_zero ((((isCompact_closedBall (0 : ℂ)
        1).image_of_continuousOn hf.continuousOn_ball).isClosed.isOpen_compl).inter isOpen_ball)
        ⟨c, h, hc⟩
      obtain ⟨a, ⟨ha, haw⟩, -⟩ := hu w hw2 hw3
      exact hw1 ⟨a, ball_subset_closedBall ha, haw⟩
    obtain ⟨a, ha, rfl⟩ := h1
    exact ⟨a, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 ha).lt_of_ne fun h =>
      hc' ⟨a, mem_sphere_zero_iff_norm.2 h, rfl⟩), rfl⟩

end SlitDisk

end Published5
