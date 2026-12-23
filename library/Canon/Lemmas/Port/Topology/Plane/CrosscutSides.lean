import Canon.Lemmas.Port.Topology.Plane.Straightening

/-!
# The two sides of a crosscut

A crosscut of the closed disc that avoids the centre has a continuous function which is positive
on the side of the centre and negative on the far side, together with a retraction of the closed
far side onto the crosscut which is injective on the circle.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology ComplexConjugate

namespace Port

/-- A function `g` which is positive on the side of the centre of a crosscut, negative on the far
side, and a retraction `r` of the closed far side onto the crosscut. -/
structure IsSideData (e : ℝ → ℂ) (g : ℂ → ℝ) (r : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn g (closedBall 0 1)
  pos_zero : 0 < g 0
  eq_zero_iff : ∀ z, ‖z‖ < 1 → (g z = 0 ↔ z ∈ e '' Ioo 0 1)
  isPreconnected_neg : IsPreconnected {z | ‖z‖ < 1 ∧ g z < 0}
  isPreconnected_pos : IsPreconnected {z | ‖z‖ < 1 ∧ 0 < g z}
  mem_closure_neg : ∀ z, ‖z‖ ≤ 1 → g z ≤ 0 → z ∈ closure {z | ‖z‖ < 1 ∧ g z < 0}
  mem_closure_pos : ∀ z, ‖z‖ ≤ 1 → 0 ≤ g z → z ∈ closure {z | ‖z‖ < 1 ∧ 0 < g z}
  exists_short : ∃ c ∈ e '' Icc 0 1, ‖c‖ = 1 ∧
    ((∀ z, ‖z‖ = 1 → g z ≤ 0 → dist z c ≤ diam (e '' Icc 0 1)) ∨
      ∀ z, ‖z‖ = 1 → 0 ≤ g z → dist z c ≤ diam (e '' Icc 0 1))
  continuousOn_retraction : ContinuousOn r (closedBall 0 1 ∩ {z | g z ≤ 0})
  retraction_mem : ∀ z, ‖z‖ ≤ 1 → g z ≤ 0 → ‖r z‖ ≤ 1 ∧ g (r z) = 0
  retraction_eq : ∀ z, ‖z‖ ≤ 1 → g z = 0 → r z = z
  retraction_arc : ∀ z, ‖z‖ = 1 → g z < 0 → r z ∈ e '' Ioo 0 1
  injOn_retraction : InjOn r {z | ‖z‖ = 1 ∧ g z < 0}
  surjOn_retraction : SurjOn r {z | ‖z‖ = 1 ∧ g z < 0} (e '' Ioo 0 1)

/-- Of two points of the circle cutting off an arc that faces away from the centre, the first is
at least as near to each point of the arc as to the second. -/
lemma dist_le_of_sideLine_nonpos {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hz : ‖z‖ = 1)
    (h0 : 0 ≤ sideLine u v 0) (h : sideLine u v z ≤ 0) : dist z u ≤ dist v u := by
  set a := conj u * z with ha
  set b := conj u * v with hb
  have huu : conj u * u = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hu]
    simp
  have hna : normSq a = 1 := by simp [ha, normSq_eq_norm_sq, hu, hz]
  have hnb : normSq b = 1 := by simp [hb, normSq_eq_norm_sq, hu, hv]
  have key : ∀ w : ℂ, sideLine u v w = (conj (conj u * w - 1) * (b - 1)).im := fun w ↦ by
    have : conj (conj u * w - 1) * (b - 1) = conj (w - u) * (v - u) := by
      simp only [map_sub, map_mul, map_one, conj_conj, hb]
      linear_combination (conj w * v - 1) * huu
    rw [this, sideLine]
  rw [key] at h0 h
  simp only [← ha, mul_zero, map_sub, map_one, sub_re, sub_im, one_re, one_im,
    mul_im, conj_re, conj_im, zero_sub, sub_zero, neg_re, neg_im] at h0 h
  rw [normSq_apply] at hna hnb
  have hb1 : b.re < 1 := by
    refine lt_of_le_of_ne (by nlinarith) fun hb1 ↦ huv ?_
    have hbim : b.im = 0 := by nlinarith
    have hbe : b = 1 := Complex.ext (by simpa using hb1) (by simpa using hbim)
    rw [hb] at hbe
    linear_combination (-(u : ℂ)) * hbe + v * huu
  have hre : b.re ≤ a.re := by
    by_contra! hlt
    have hA : 0 ≤ (1 - a.re) * (-b.im) := mul_nonneg (by linarith) (by nlinarith)
    have hB : (1 - a.re) * (-b.im) ≤ -a.im * (1 - b.re) := by linarith
    have hsq := pow_le_pow_left₀ hA hB 2
    have hfac : (-a.im * (1 - b.re)) ^ 2 - ((1 - a.re) * (-b.im)) ^ 2
        = (1 - a.re) * (1 - b.re) * (2 * (a.re - b.re)) := by
      linear_combination (1 - b.re) ^ 2 * hna - (1 - a.re) ^ 2 * hnb
    have hpos : 0 < (1 - a.re) * (1 - b.re) := mul_pos (by linarith) (by linarith)
    nlinarith
  have e1 : ∀ w : ℂ, ‖w‖ = 1 → ‖w - u‖ ^ 2 = 2 - 2 * (conj u * w).re := fun w hw ↦ by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, hw, hu,
      mul_comm (conj u) w]
    ring
  rw [dist_eq_norm, dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e1 z hz, e1 v hv, ← ha, ← hb]
  linarith

/-- The central projection from `q` onto the line through `u` and `v`. -/
def projectLine (u v q z : ℂ) : ℂ :=
  q + ((sideLine u v q / (sideLine u v q - sideLine u v z) : ℝ) : ℂ) * (z - q)

/-- The line function is affine along a ray. -/
lemma sideLine_add_mul {u v q z : ℂ} (t : ℝ) :
    sideLine u v (q + (t : ℂ) * (z - q)) =
      sideLine u v q + t * (sideLine u v z - sideLine u v q) := by
  simp [sideLine, mul_im]
  ring

/-- The projection onto the line lands on it. -/
lemma sideLine_projectLine {u v q z : ℂ} (hq : 0 < sideLine u v q) (hz : sideLine u v z ≤ 0) :
    sideLine u v (projectLine u v q z) = 0 := by
  rw [projectLine, sideLine_add_mul]
  have : sideLine u v q - sideLine u v z ≠ 0 := by linarith
  field_simp
  ring

/-- A crosscut that avoids the centre has side data. -/
theorem IsCrosscut.exists_sideData {e : ℝ → ℂ} (he : IsCrosscut e) (h0 : (0 : ℂ) ∉ e '' Ioo 0 1) :
    ∃ g r, IsSideData e g r := by
  obtain ⟨G, hGc, hGi, hGim, hGf, hGe⟩ := he.exists_straighten
  have hG : IsDiscAut G := ⟨hGc, hGi, hGim, hGf⟩
  set H := invFunOn G (closedBall 0 1)
  have hH : IsDiscAut H := hG.symm
  have hseg : G '' openSegment ℝ (e 0) (e 1) = e '' Ioo 0 1 := by
    rw [openSegment_eq_image, image_image]
    exact image_congr fun t ht ↦ hGe t (Ioo_subset_Icc_self ht)
  have hH0 : sideLine (e 0) (e 1) (H 0) ≠ 0 := fun h ↦ h0 <| by
    rw [← hseg, ← hG.apply_symm (z := 0) (by simp)]
    exact mem_image_of_mem G ((mem_openSegment_iff_sideLine he.norm_zero he.norm_one he.ne).2
      ⟨hH.norm_lt_one (by simp), h⟩)
  obtain ⟨u, v, hu, hv, huv, hue, hve, hseg, hpos⟩ : ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧
      u ∈ e '' Icc 0 1 ∧ v ∈ e '' Icc 0 1 ∧ G '' openSegment ℝ u v = e '' Ioo 0 1 ∧
      0 < sideLine u v (H 0) := by
    have m0 : e 0 ∈ e '' Icc 0 1 := mem_image_of_mem e (by simp)
    have m1 : e 1 ∈ e '' Icc 0 1 := mem_image_of_mem e (by simp)
    rcases lt_or_gt_of_ne hH0 with h | h
    · exact ⟨e 1, e 0, he.norm_one, he.norm_zero, he.ne.symm, m1, m0,
        by rwa [openSegment_symm], by rw [sideLine_swap]; linarith⟩
    · exact ⟨e 0, e 1, he.norm_zero, he.norm_one, he.ne, m0, m1, hseg, h⟩
  clear hH0
  obtain ⟨q, hq1, hq⟩ := exists_sphere_sideLine_pos hu hv huv
  set g : ℂ → ℝ := fun z ↦ sideLine u v (H z)
  have hgsph : ∀ z, ‖z‖ = 1 → g z = sideLine u v z := fun z hz ↦ by
    simp [g, hH.apply_eq z hz]
  have hneg : {z | ‖z‖ < 1 ∧ g z < 0} = G '' interior (chordHalfDisc v u) := by
    rw [interior_chordHalfDisc huv.symm]
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨H z, ⟨mem_ball_zero_iff.2 (hH.norm_lt_one h1), ?_⟩, hG.apply_symm h1.le⟩
      rw [mem_ofPred_eq, sideLine_swap u v]
      linarith [show sideLine u v (H z) < 0 from h2]
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [mem_ball_zero_iff] at h1
      rw [mem_ofPred_eq, sideLine_swap u v] at h2
      refine ⟨hG.norm_lt_one h1, ?_⟩
      simp only [g, H, hG.symm_apply h1.le]
      linarith
  have hposset : {z | ‖z‖ < 1 ∧ 0 < g z} = G '' interior (chordHalfDisc u v) := by
    rw [interior_chordHalfDisc huv]
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨H z, ⟨mem_ball_zero_iff.2 (hH.norm_lt_one h1), h2⟩, hG.apply_symm h1.le⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [mem_ball_zero_iff] at h1
      refine ⟨hG.norm_lt_one h1, ?_⟩
      simp only [g, H, hG.symm_apply h1.le]
      exact h2
  have hclosure : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → u ≠ v → ∀ w ∈ chordHalfDisc u v,
      G w ∈ closure (G '' interior (chordHalfDisc u v)) := fun u v hu hv huv w hw ↦ by
    refine ContinuousWithinAt.mem_closure_image
      ((hGc w hw.1).mono (interior_subset.trans inter_subset_left)) ?_
    rw [(convex_chordHalfDisc u v).closure_interior_eq_closure_of_nonempty_interior
      (interior_chordHalfDisc huv ▸ nonempty_openHalfDisc hu hv huv)]
    exact subset_closure hw
  have hproj : ∀ z, ‖z‖ ≤ 1 → sideLine u v z ≤ 0 → ‖projectLine u v q z‖ ≤ 1 := fun z hz hs ↦ by
    set t := sideLine u v q / (sideLine u v q - sideLine u v z) with ht
    have hd : 0 < sideLine u v q - sideLine u v z := by linarith
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
    rw [← mem_closedBall_zero_iff]
    have := (convex_closedBall (0 : ℂ) 1) (mem_closedBall_zero_iff.2 hq1.le)
      (mem_closedBall_zero_iff.2 hz) (sub_nonneg.2 ht1) ht0 (by ring)
    convert this using 1
    simp [projectLine, ← ht, Complex.real_smul]
    ring
  refine ⟨g, fun z ↦ G (projectLine u v q (H z)), ?_⟩
  refine
  { continuousOn := (continuous_sideLine u v).comp_continuousOn hH.continuousOn
    pos_zero := hpos
    eq_zero_iff := fun z hz ↦ ?_
    isPreconnected_neg := hneg ▸ ((convex_chordHalfDisc v u).interior.isPreconnected.image _
      (hGc.mono (interior_subset.trans inter_subset_left)))
    isPreconnected_pos := hposset ▸ ((convex_chordHalfDisc u v).interior.isPreconnected.image _
      (hGc.mono (interior_subset.trans inter_subset_left)))
    mem_closure_neg := fun z hz hgz ↦ ?_
    mem_closure_pos := fun z hz hgz ↦ ?_
    exists_short := ?_
    continuousOn_retraction := ?_
    retraction_mem := fun z hz hgz ↦ ?_
    retraction_eq := fun z hz hgz ↦ ?_
    retraction_arc := fun z hz hgz ↦ ?_
    injOn_retraction := ?_
    surjOn_retraction := ?_ }
  · rw [← hseg]
    refine ⟨fun h ↦ ⟨H z, (mem_openSegment_iff_sideLine hu hv huv).2
      ⟨hH.norm_lt_one hz, h⟩, hG.apply_symm hz.le⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_openSegment_iff_sideLine hu hv huv).1 hw
    simpa [g, H, hG.symm_apply h1.le] using h2
  · rw [hneg, ← hG.apply_symm hz]
    refine hclosure v u hv hu huv.symm _ ⟨hH.mapsTo (mem_closedBall_zero_iff.2 hz), ?_⟩
    rw [mem_ofPred_eq, sideLine_swap u v]
    linarith [show sideLine u v (H z) ≤ 0 from hgz]
  · rw [hposset, ← hG.apply_symm hz]
    exact hclosure u v hu hv huv _ ⟨hH.mapsTo (mem_closedBall_zero_iff.2 hz), hgz⟩
  · have hcomp : IsCompact (e '' Icc 0 1) := isCompact_Icc.image_of_continuousOn he.continuousOn
    have hd : dist v u ≤ diam (e '' Icc 0 1) := dist_le_diam_of_mem hcomp.isBounded hve hue
    rcases le_total 0 (sideLine u v 0) with h | h
    · exact ⟨u, hue, hu, Or.inl fun z hz hgz ↦
        (dist_le_of_sideLine_nonpos hu hv huv hz h (hgsph z hz ▸ hgz)).trans hd⟩
    · refine ⟨v, hve, hv, Or.inr fun z hz hgz ↦ ?_⟩
      rw [dist_comm v u] at hd
      refine (dist_le_of_sideLine_nonpos hv hu huv.symm hz ?_ ?_).trans hd
      · rw [sideLine_swap u v]; linarith
      · rw [sideLine_swap u v, ← hgsph z hz]; linarith
  · have hP : ContinuousOn (projectLine u v q) {z | sideLine u v z ≤ 0} := ?_
    · exact hGc.comp (hP.comp (hH.continuousOn.mono inter_subset_left) fun z hz ↦ hz.2) fun z hz ↦
        mem_closedBall_zero_iff.2 (hproj _ (mem_closedBall_zero_iff.1 (hH.mapsTo hz.1)) hz.2)
    unfold projectLine
    refine continuousOn_const.add ((continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (by fun_prop) fun z hz ↦ ?_)).mul (by fun_prop))
    have : sideLine u v z ≤ 0 := hz
    linarith
  · have h1 := hproj _ (mem_closedBall_zero_iff.1 (hH.mapsTo (mem_closedBall_zero_iff.2 hz))) hgz
    refine ⟨mem_closedBall_zero_iff.1 (hG.mapsTo (mem_closedBall_zero_iff.2 h1)), ?_⟩
    simp only [g, H, hG.symm_apply h1]
    exact sideLine_projectLine hq hgz
  · have hz' : sideLine u v (H z) = 0 := hgz
    have : projectLine u v q (H z) = H z := by
      simp [projectLine, hz', div_self hq.ne']
    simp only [this]
    exact hG.apply_symm hz
  · have hz' : sideLine u v z < 0 := hgsph z hz ▸ hgz
    rw [← hseg]
    refine ⟨_, (mem_openSegment_iff_sideLine hu hv huv).2
      ⟨(hproj _ hz.le hz'.le).lt_of_ne fun h ↦ ?_, sideLine_projectLine hq hz'.le⟩,
      by rw [hH.apply_eq z hz]⟩
    set t := sideLine u v q / (sideLine u v q - sideLine u v z) with ht
    have hd : 0 < sideLine u v q - sideLine u v z := by linarith
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by rw [ht, div_lt_one hd]; linarith
    have hne : q ≠ z := fun h ↦ by subst h; linarith
    have := norm_combo_lt_one hq1 hz hne ⟨ht0, ht1⟩
    have heq : projectLine u v q z = (1 - t) • q + t • z := by
      rw [projectLine, ← ht]
      simp [Complex.real_smul]
      ring
    rw [heq] at h
    exact this.ne h
  · rintro z ⟨hz, hgz⟩ w ⟨hw, hgw⟩ h
    rw [hgsph z hz] at hgz
    rw [hgsph w hw] at hgw
    simp only [hH.apply_eq z hz, hH.apply_eq w hw] at h
    have h' := hGi (mem_closedBall_zero_iff.2 (hproj z hz.le hgz.le))
      (mem_closedBall_zero_iff.2 (hproj w hw.le hgw.le)) h
    set s := sideLine u v q / (sideLine u v q - sideLine u v z) with hs
    set t := sideLine u v q / (sideLine u v q - sideLine u v w) with ht
    have hs0 : 0 < s := div_pos hq (by linarith)
    have ht0 : 0 < t := div_pos hq (by linarith)
    simp only [projectLine, ← hs, ← ht, add_right_inj] at h'
    have hk : w - q = ((s / t : ℝ) : ℂ) * (z - q) := by
      rw [ofReal_div, div_mul_eq_mul_div, h',
        mul_div_cancel_left₀ _ (ofReal_ne_zero.2 ht0.ne')]
    have hzq : z - q ≠ 0 := sub_ne_zero.2 fun h ↦ by subst h; linarith
    have e1 : ∀ k : ℝ, ‖q + (k : ℂ) * (z - q)‖ ^ 2 = 1 - k * (1 - k) * ‖z - q‖ ^ 2 := fun k ↦ by
      rw [← norm_combo_sq hq1 hz k]
      congr 2
      simp [Complex.real_smul]
      ring
    have h2 := e1 (s / t)
    rw [← hk, add_sub_cancel, hw, one_pow] at h2
    have h3 : (s / t) * (1 - s / t) * ‖z - q‖ ^ 2 = 0 := by linarith
    have h4 : 1 - s / t = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · exact (mul_eq_zero.1 h5).resolve_left (div_pos hs0 ht0).ne'
      · exact absurd h5 (pow_ne_zero 2 (norm_ne_zero_iff.2 hzq))
    rw [sub_eq_zero] at h4
    rw [← h4, ofReal_one, one_mul, sub_left_inj] at hk
    exact hk.symm
  · rintro _ hy
    rw [← hseg] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    obtain ⟨hm1, hm0⟩ := (mem_openSegment_iff_sideLine hu hv huv).1 hm
    have hmq : m - q ≠ 0 := sub_ne_zero.2 fun h ↦ by subst h; linarith
    have hN : 0 < normSq (m - q) := normSq_pos.2 hmq
    set k : ℝ := -2 * (conj q * (m - q)).re / normSq (m - q) with hk
    have hqq : normSq q = 1 := by rw [normSq_eq_norm_sq, hq1, one_pow]
    have hmm : normSq m < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg m]
    rw [normSq_apply] at hqq hmm
    have hk1 : 1 < k := by
      rw [hk, lt_div_iff₀ hN, normSq_apply]
      simp only [sub_re, sub_im, mul_re, conj_re, conj_im]
      nlinarith
    set z := q + (k : ℂ) * (m - q) with hz
    have hz1 : ‖z‖ = 1 := by
      have e2 : normSq z = 1 + k * (2 * (conj q * (m - q)).re + k * normSq (m - q)) := by
        simp only [hz, normSq_apply, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re,
          ofReal_im, conj_re, conj_im]
        linear_combination hqq
      have e3 : 2 * (conj q * (m - q)).re + k * normSq (m - q) = 0 := by
        rw [hk]; field_simp; ring
      rw [e3, mul_zero, add_zero, normSq_eq_norm_sq] at e2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 e2
    have hside : sideLine u v z = sideLine u v q * (1 - k) := by
      rw [hz, sideLine_add_mul, hm0]; ring
    have hzneg : sideLine u v z < 0 := by rw [hside]; nlinarith
    refine ⟨z, ⟨hz1, hgsph z hz1 ▸ hzneg⟩, ?_⟩
    simp only [hH.apply_eq z hz1]
    congr 1
    have hk0 : k ≠ 0 := by linarith
    have hval : sideLine u v q / (sideLine u v q - sideLine u v z) = 1 / k := by
      rw [hside, show sideLine u v q - sideLine u v q * (1 - k) = sideLine u v q * k by ring,
        div_mul_eq_div_div, div_self hq.ne']
    rw [projectLine, hval, hz, add_sub_cancel_left, ← mul_assoc, ← ofReal_mul,
      one_div_mul_cancel hk0, ofReal_one, one_mul, add_sub_cancel]

end Port

end
