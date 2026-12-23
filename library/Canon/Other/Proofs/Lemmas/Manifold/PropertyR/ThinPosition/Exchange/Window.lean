import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Profile
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Splice

/-!
# Windows for the exchange

Around an arc of a vertical curve above a level, an arc of the level gives a window in which the
new height has one maximum, below the level; around one below, a minimum above it; around two
successive arcs on opposite sides, a monotone height. In each the new piece follows the arc of
the level and has non-zero velocity.

## Main definitions

* `Canon.ThinPosition.Splice.ofNeg`

## Main results

* `Canon.ThinPosition.exists_splice_peak`, `Canon.ThinPosition.exists_splice_valley`
* `Canon.ThinPosition.exists_splice_monotone`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

variable {c : ℝ → ℂ} {L : ℝ → ℝ} {y₀ δ : ℝ}

private lemma image_of_neg {f g : ℝ → ℝ} {s : Set ℝ} {u v : ℝ}
    (h : (fun t => -f t) '' s = uIcc (-u) (-v)) (hg : ∀ t, g t = f t) :
    g '' s = uIcc u v := by
  have hne : ∀ w, -w ∈ uIcc (-u) (-v) ↔ w ∈ uIcc u v := fun w => by
    simp only [mem_uIcc, neg_le_neg_iff]
    tauto
  ext w
  rw [← hne, ← h]
  simp only [mem_image, neg_inj, hg]

/-- A window for the height with the other sign is one for the height. -/
def Splice.ofNeg (W : Splice c (fun t => -L t) (-y₀) δ) : Splice c L y₀ δ where
  lo := W.lo
  hi := W.hi
  fst := W.fst
  snd := W.snd
  mlo := W.mlo
  mhi := W.mhi
  path := W.path
  profile := fun t => -W.profile t
  lo_lt_fst := W.lo_lt_fst
  fst_lt_snd := W.fst_lt_snd
  snd_lt_hi := W.snd_lt_hi
  lo_lt_mlo := W.lo_lt_mlo
  mlo_lt_mhi := W.mlo_lt_mhi
  mhi_lt_hi := W.mhi_lt_hi
  hi_lt := W.hi_lt
  abs_lo := by
    have h := W.abs_lo
    rwa [neg_sub_neg, abs_sub_comm] at h
  abs_hi := by
    have h := W.abs_hi
    rwa [neg_sub_neg, abs_sub_comm] at h
  image_left := image_of_neg W.image_left fun _ => rfl
  image_right := image_of_neg W.image_right fun _ => rfl
  const_left := W.const_left
  const_right := W.const_right
  contDiff_path := W.contDiff_path
  contDiff_profile := W.contDiff_profile.neg
  path_left := W.path_left
  path_right := W.path_right
  injOn_path := W.injOn_path
  profile_ends := by
    obtain ⟨e, he, h⟩ := W.profile_ends
    exact ⟨e, he, fun t ht => by simp [h t ht]⟩
  profile_left := image_of_neg (f := fun t => -W.profile t) (u := L W.lo) (v := -W.profile W.mlo)
    (by simpa using W.profile_left) fun _ => rfl
  profile_right := image_of_neg (f := fun t => -W.profile t) (u := L W.hi) (v := -W.profile W.mhi)
    (by simpa using W.profile_right) fun _ => rfl
  injOn_left := fun x hx y hy h => W.injOn_left hx hy (neg_inj.1 h)
  injOn_right := fun x hx y hy h => W.injOn_right hx hy (neg_inj.1 h)
  abs_profile := fun t ht => by
    rw [← abs_neg]
    simpa [neg_sub, sub_eq_neg_add, add_comm] using W.abs_profile t ht
  regular := fun t ht => by
    rcases W.regular t ht with h | h
    · exact Or.inl (by rw [deriv.fun_neg, neg_ne_zero]; exact h)
    · exact Or.inr h

/-- An injective smooth arc of the plane runs over an interval with flat ends, at non-zero speed
at some point inside. -/
lemma exists_arcPath {A : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) (hAU : Icc (-1) 1 ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hinj : InjOn A (Icc (-1) 1)) {m₀ m₁ : ℝ} (hm : m₀ < m₁) :
    ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ (∀ t ≤ m₀, z t = A (-1)) ∧ (∀ t, m₁ ≤ t → z t = A 1) ∧
      InjOn z (Icc m₀ m₁) ∧ z '' Icc m₀ m₁ = A '' Icc (-1) 1 ∧
      ∃ m ∈ Ioo m₀ m₁, deriv z m ≠ 0 := by
  set r : ℝ → ℝ := fun t => -1 + 2 * Real.smoothTransition ((t - m₀) / (m₁ - m₀))
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hrI : ∀ t, r t ∈ Icc (-1 : ℝ) 1 := fun t => by
    have h1 := Real.smoothTransition.nonneg ((t - m₀) / (m₁ - m₀))
    have h2 := Real.smoothTransition.le_one ((t - m₀) / (m₁ - m₀))
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hlo : ∀ t ≤ m₀, r t = -1 := fun t ht => by
    simp [r, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hm).le)]
  have hhi : ∀ t, m₁ ≤ t → r t = 1 := fun t ht => by
    simp only [r, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hm)).2 (by linarith : m₁ - m₀ ≤ t - m₀))]
    norm_num
  have hq : ∀ {t}, t ∈ Icc m₀ m₁ → (t - m₀) / (m₁ - m₀) ∈ Icc (0 : ℝ) 1 := fun {t} ht =>
    ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hm).le,
      (div_le_one (sub_pos.2 hm)).2 (by linarith [ht.2])⟩
  have hmono : StrictMonoOn r (Icc m₀ m₁) := fun x hx y hy hxy => by
    have := smoothTransition_strictMonoOn (hq hx) (hq hy)
      (div_lt_div_of_pos_right (sub_lt_sub_right hxy m₀) (sub_pos.2 hm))
    simp only [r]
    linarith
  have himg : r '' Icc m₀ m₁ = Icc (-1) 1 := by
    rw [hr.continuous.continuousOn.image_Icc_of_monotoneOn hm.le hmono.monotoneOn,
      hlo m₀ le_rfl, hhi m₁ le_rfl]
  have hzc : ContDiff ℝ ∞ fun t => A (r t) :=
    contDiff_iff_contDiffAt.2 fun t =>
      (hA.contDiffAt (hU.mem_nhds (hAU (hrI t)))).comp t hr.contDiffAt
  refine ⟨fun t => A (r t), hzc, fun t ht => by simp only [hlo t ht], fun t ht => by
    simp only [hhi t ht], fun x hx y hy h => hmono.injOn hx hy (hinj (hrI x) (hrI y) h), ?_, ?_⟩
  · rw [← himg, image_image]
  · by_contra! hd
    have hc := constant_of_has_deriv_right_zero (f := fun t => A (r t)) (a := m₀) (b := m₁)
      hzc.continuous.continuousOn fun x hx => by
        have h0 : deriv (fun t => A (r t)) x = 0 := by
          rcases hx.1.eq_or_lt with h | h
          · have hclosed : IsClosed {x | deriv (fun t => A (r t)) x = 0} :=
              isClosed_eq (contDiff_infty_iff_deriv.1 hzc).2.continuous continuous_const
            have := hclosed.closure_subset_iff.2 fun y hy => hd y hy
            exact this (by rw [closure_Ioo hm.ne]; exact ⟨h.le, hx.2.le⟩)
          · exact hd x ⟨h, hx.2⟩
        have := (hzc.differentiable (by simp) x).hasDerivAt
        rw [h0] at this
        exact this.hasDerivWithinAt
    have h := hc m₁ (right_mem_Icc.2 hm.le)
    simp only [hlo m₀ le_rfl, hhi m₁ le_rfl] at h
    have := hinj (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num)) h
    norm_num at this

/-- A derivative without zero on an interval keeps its sign. -/
lemma forall_deriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s : Set ℝ} (hs : IsPreconnected s)
    (hne : ∀ x ∈ s, deriv f x ≠ 0) {t : ℝ} (ht : t ∈ s) (hpos : 0 < deriv f t) :
    ∀ x ∈ s, 0 < deriv f x := by
  intro x hx
  by_contra! h
  obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hx ht
    (contDiff_infty_iff_deriv.1 hf).2.continuous.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
      ⟨h, hpos.le⟩)
  exact hne z hz hz0

section Strands

variable (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1) (hc : ContDiff ℝ ∞ c) (hδ : 0 < δ)
  (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0)

include hL hLp hc hδ hvert in
/-- Before a point where the curve crosses the level upwards it rises vertically through the lower
half of the slab. -/
lemma exists_below {a : ℝ} (ha : L a = y₀) (hd : 0 < deriv L a) :
    ∃ t₀ ∈ Ioo (a - 1) a, L t₀ = y₀ - δ ∧ (∀ x ∈ Icc t₀ a, 0 < deriv L x) ∧
      L '' Icc t₀ a = Icc (y₀ - δ) y₀ ∧ ∀ x ∈ Icc t₀ a, c x = c a := by
  have hI : uIcc (L a) (y₀ - δ) = Icc (y₀ - δ) y₀ := by
    rw [ha, uIcc_of_ge (by linarith)]
  have hband : ∀ x, L x ∈ Icc (y₀ - δ) y₀ → |L x - y₀| ≤ δ := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨u, hu, huv, -, hmem⟩ := exists_strand hL hLp (t := a) (v := y₀ - δ)
    fun x hx => (hvert x (hband x (hI ▸ hx))).1
  have hpos : ∀ x ∈ uIcc a u, 0 < deriv L x :=
    forall_deriv_pos hL (ordConnected_uIcc.isPreconnected) (fun x hx => (hmem x hx).2)
      left_mem_uIcc hd
  have hlt : u < a := by
    by_contra! h
    rw [uIcc_of_le h] at hpos
    have := (strictMonoOn_of_deriv_pos (convex_Icc a u) hL.continuous.continuousOn
      fun x hx => hpos x (interior_subset hx)).monotoneOn (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    linarith
  rw [uIcc_of_ge hlt.le] at hpos hmem
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc u a) hL.continuous.continuousOn
    fun x hx => hpos x (interior_subset hx)
  have himg : L '' Icc u a = Icc (y₀ - δ) y₀ := by
    rw [hL.continuous.continuousOn.image_Icc_of_monotoneOn hlt.le hmono.monotoneOn, huv, ha]
  refine ⟨u, ⟨by linarith [(abs_lt.1 hu).1], hlt⟩, huv, hpos, himg, fun x hx => ?_⟩
  have hc0 : ∀ y ∈ Icc u a, c y = c u := constant_of_has_deriv_right_zero
    hc.continuous.continuousOn fun y hy => by
      have := (hc.differentiable (by simp) y).hasDerivAt
      rw [(hvert y (hband y (himg ▸ mem_image_of_mem L (Ico_subset_Icc_self hy)))).2] at this
      exact this.hasDerivWithinAt
  rw [hc0 x hx, hc0 a (right_mem_Icc.2 hlt.le)]

include hL hLp hc hδ hvert in
/-- After a point where the curve crosses the level downwards it falls vertically through the
lower half of the slab. -/
lemma exists_below_after {b : ℝ} (hb : L b = y₀) (hd : deriv L b < 0) :
    ∃ t₁ ∈ Ioo b (b + 1), L t₁ = y₀ - δ ∧ (∀ x ∈ Icc b t₁, deriv L x < 0) ∧
      L '' Icc b t₁ = Icc (y₀ - δ) y₀ ∧ ∀ x ∈ Icc b t₁, c x = c b := by
  have hd' : ∀ x, deriv (fun x => L (-x)) x = -deriv L (-x) := fun x => deriv_comp_neg (f := L) x
  obtain ⟨u, hu, huv, hpos, himg, hcon⟩ := exists_below (c := fun x => c (-x))
    (L := fun x => L (-x)) (hL.comp contDiff_neg) (fun x => by
      show L (-(x + 1)) = L (-x)
      rw [← hLp (-(x + 1))]; ring_nf) (hc.comp contDiff_neg) hδ (fun t ht => by
      rw [hd', neg_ne_zero, deriv_comp_neg (f := c) t, neg_eq_zero]
      exact hvert (-t) ht) (a := -b) (by simpa using hb) (by rw [hd', neg_neg]; linarith)
  have hmem : ∀ x, x ∈ Icc b (-u) → -x ∈ Icc u (-b) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, huv, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · have := hpos _ (hmem x hx)
    rw [hd', neg_neg] at this
    linarith
  · rw [← himg, show (fun x => L (-x)) '' Icc u (-b) = L '' ((fun x => -x) '' Icc u (-b)) from
      (image_image L _ _).symm, image_neg_eq_neg, Set.neg_Icc, neg_neg]
  · have := hcon _ (hmem x hx)
    simpa using this

end Strands

/-- At the ends of an arc above the level the height crosses the level transversally. -/
lemma deriv_signs_of_arc (hLd : Differentiable ℝ L) {a b : ℝ} (hab : a < b) (ha : L a = y₀)
    (hb : L b = y₀) (hhigh : ∀ t ∈ Ioo a b, y₀ < L t) (hna : deriv L a ≠ 0)
    (hnb : deriv L b ≠ 0) : 0 < deriv L a ∧ deriv L b < 0 := by
  constructor
  · refine lt_of_le_of_ne (ge_of_tendsto ((hLd a).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono a fun x (hx : x ∈ Ioi a) => ne_of_gt hx)) ?_) hna.symm
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    rw [slope_def_field]
    exact div_nonneg (by linarith [hhigh x hx]) (by linarith [hx.1])
  · refine lt_of_le_of_ne (le_of_tendsto ((hLd b).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono b fun x (hx : x ∈ Iio b) => ne_of_lt hx)) ?_) hnb
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith [hhigh x hx]) (by linarith [hx.2])

variable {A : ℝ → ℂ} {U : Set ℝ} {a b : ℝ}

private lemma deriv_sub_one (hLp : Periodic L 1) (x : ℝ) : deriv L (x - 1) = deriv L x := by
  rw [← deriv_comp_sub_const]
  exact congrArg (deriv · x) (funext fun y => hLp.sub_eq y)

/-- Around an arc above the level: a window with one maximum, below the level. -/
theorem exists_splice_peak (hc : ContDiff ℝ ∞ c) (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1)
    (hδ : 0 < δ) (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0) (hab : a < b)
    (hb1 : b < a + 1) (ha : L a = y₀) (hb : L b = y₀) (hhigh : ∀ t ∈ Ioo a b, y₀ < L t)
    (hU : IsOpen U) (hAU : Icc (-1) 1 ⊆ U) (hA : ContDiffOn ℝ ∞ A U)
    (hinj : InjOn A (Icc (-1) 1)) (hA0 : A (-1) = c a) (hA1 : A 1 = c b) :
    ∃ W : Splice c L y₀ δ, W.fst = a ∧ W.snd = b ∧ W.mid = A '' Icc (-1) 1 ∧
      L W.lo = y₀ - δ ∧ L W.hi = y₀ - δ ∧ L '' Icc W.lo a = Icc (y₀ - δ) y₀ ∧
      L '' Icc b W.hi = Icc (y₀ - δ) y₀ ∧ (∀ t ∈ Icc W.lo W.hi, W.profile t < y₀) ∧
      ∃ m ∈ Ioo W.lo W.hi, deriv W.profile m = 0 ∧ deriv (deriv W.profile) m ≠ 0 ∧
        ∀ t ∈ Icc W.lo W.hi, t ≠ m → deriv W.profile t ≠ 0 := by
  have hnz : ∀ t, L t = y₀ → deriv L t ≠ 0 := fun t ht => (hvert t (by simp [ht, hδ.le])).1
  obtain ⟨hda, hdb⟩ := deriv_signs_of_arc (hL.differentiable (by simp)) hab ha hb hhigh
    (hnz a ha) (hnz b hb)
  obtain ⟨t₀, ht₀, hLt₀, hup, himg₀, hc₀⟩ := exists_below hL hLp hc hδ hvert ha hda
  obtain ⟨t₁, ht₁, hLt₁, hdown, himg₁, hc₁⟩ := exists_below_after hL hLp hc hδ hvert hb hdb
  have hlen : t₁ < t₀ + 1 := by
    by_contra! hle
    have h1 := hdown (max b (t₀ + 1)) ⟨le_max_left _ _, max_le ht₁.1.le hle⟩
    have h2 := hup (max b (t₀ + 1) - 1) ⟨by linarith [le_max_right b (t₀ + 1)],
      by linarith [max_le (show b ≤ a + 1 by linarith) (show t₀ + 1 ≤ a + 1 by linarith [ht₀.2])]⟩
    rw [deriv_sub_one hLp] at h2
    linarith
  obtain ⟨m₀, m₁, hm₀, hm₁, hprof⟩ :=
    exists_peak hL hδ ht₀.2 hab ht₁.1 hup hdown hLt₀ ha hb hLt₁
  obtain ⟨z, hz, hz0, hz1, hzinj, hzimg, m, hm, hzm⟩ :=
    exists_arcPath hU hAU hA hinj (show m₀ < m₁ by linarith [hm₀.2, hm₁.1])
  obtain ⟨s, hs, ⟨e, he, hse⟩, hsup, hsm, hsmm, hsdown, hrange⟩ := hprof m hm
  have hmI : t₀ < m ∧ m < t₁ := ⟨hm₀.1.trans hm.1, hm.2.trans hm₁.2⟩
  have hmonoL : StrictMonoOn s (Icc t₀ m) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hs.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact hsup x ⟨hx.1.le, hx.2⟩
  have hmonoR : StrictAntiOn s (Icc m t₁) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hs.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact hsdown x ⟨hx.1, hx.2.le⟩
  have hst₀ : s t₀ = L t₀ := hse t₀ (Or.inl (by linarith))
  have hst₁ : s t₁ = L t₁ := hse t₁ (Or.inr (by linarith))
  have hstrict : ∀ t ∈ Ioo t₀ t₁, y₀ - δ < s t := fun t ht => by
    rcases le_or_gt t m with h | h
    · linarith [hmonoL (left_mem_Icc.2 hmI.1.le) ⟨ht.1.le, h⟩ ht.1]
    · linarith [hmonoR ⟨h.le, ht.2.le⟩ (right_mem_Icc.2 hmI.2.le) ht.2]
  have hne : ∀ t ∈ Icc t₀ t₁, t ≠ m → deriv s t ≠ 0 := fun t ht htm => by
    rcases lt_or_gt_of_ne htm with h | h
    · exact (hsup t ⟨ht.1, h⟩).ne'
    · exact (hsdown t ⟨h, ht.2⟩).ne
  let W : Splice c L y₀ δ :=
    { lo := t₀, hi := t₁, fst := a, snd := b, mlo := m₀, mhi := m₁, path := z, profile := s
      lo_lt_fst := ht₀.2
      fst_lt_snd := hab
      snd_lt_hi := ht₁.1
      lo_lt_mlo := hm₀.1
      mlo_lt_mhi := hm.1.trans hm.2
      mhi_lt_hi := hm₁.2
      hi_lt := hlen
      abs_lo := by rw [hLt₀]; simp [hδ.le]
      abs_hi := by rw [hLt₁]; simp [hδ.le]
      image_left := by rw [himg₀, hLt₀, uIcc_of_le (by linarith)]
      image_right := by rw [himg₁, hLt₁, uIcc_of_le (by linarith)]
      const_left := hc₀
      const_right := hc₁
      contDiff_path := hz
      contDiff_profile := hs
      path_left := fun t ht => (hz0 t ht).trans hA0
      path_right := fun t ht => (hz1 t ht).trans hA1
      injOn_path := hzinj
      profile_ends := ⟨e, he, hse⟩
      profile_left := by
        have hsub : Icc t₀ m₀ ⊆ Icc t₀ m := Icc_subset_Icc le_rfl hm.1.le
        rw [hs.continuous.continuousOn.image_Icc_of_monotoneOn hm₀.1.le
          (hmonoL.monotoneOn.mono hsub), hst₀, uIcc_of_le (hst₀ ▸ hmonoL.monotoneOn
            (left_mem_Icc.2 hmI.1.le) (hsub (right_mem_Icc.2 hm₀.1.le)) hm₀.1.le)]
      profile_right := by
        have hsub : Icc m₁ t₁ ⊆ Icc m t₁ := Icc_subset_Icc hm.2.le le_rfl
        rw [hs.continuous.continuousOn.image_Icc_of_antitoneOn hm₁.2.le
          (hmonoR.antitoneOn.mono hsub), hst₁, uIcc_of_le (hst₁ ▸ hmonoR.antitoneOn
            (hsub (left_mem_Icc.2 hm₁.2.le)) (right_mem_Icc.2 hmI.2.le) hm₁.2.le)]
      injOn_left := hmonoL.injOn.mono (Icc_subset_Icc le_rfl hm.1.le)
      injOn_right := hmonoR.injOn.mono (Icc_subset_Icc hm.2.le le_rfl)
      abs_profile := fun t ht => abs_lt.2 ⟨by linarith [hstrict t ht],
        by linarith [(hrange t (Ioo_subset_Icc_self ht)).2]⟩
      regular := fun t ht => by
        by_cases htm : t = m
        · exact Or.inr (htm ▸ hzm)
        · exact Or.inl (hne t ht htm) }
  exact ⟨W, rfl, rfl, hzimg, hLt₀, hLt₁, himg₀, himg₁, fun t ht => (hrange t ht).2,
    m, hmI, hsm, hsmm.ne, hne⟩

/-- Around an arc below the level: a window with one minimum, above the level. -/
theorem exists_splice_valley (hc : ContDiff ℝ ∞ c) (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1)
    (hδ : 0 < δ) (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0) (hab : a < b)
    (hb1 : b < a + 1) (ha : L a = y₀) (hb : L b = y₀) (hlow : ∀ t ∈ Ioo a b, L t < y₀)
    (hU : IsOpen U) (hAU : Icc (-1) 1 ⊆ U) (hA : ContDiffOn ℝ ∞ A U)
    (hinj : InjOn A (Icc (-1) 1)) (hA0 : A (-1) = c a) (hA1 : A 1 = c b) :
    ∃ W : Splice c L y₀ δ, W.fst = a ∧ W.snd = b ∧ W.mid = A '' Icc (-1) 1 ∧
      L W.lo = y₀ + δ ∧ L W.hi = y₀ + δ ∧ L '' Icc W.lo a = Icc y₀ (y₀ + δ) ∧
      L '' Icc b W.hi = Icc y₀ (y₀ + δ) ∧ (∀ t ∈ Icc W.lo W.hi, y₀ < W.profile t) ∧
      ∃ m ∈ Ioo W.lo W.hi, deriv W.profile m = 0 ∧ deriv (deriv W.profile) m ≠ 0 ∧
        ∀ t ∈ Icc W.lo W.hi, t ≠ m → deriv W.profile t ≠ 0 := by
  obtain ⟨W, hfst, hsnd, hmid, hlo, hhi, hl, hr, hlt, m, hm, hm1, hm2, hm3⟩ :=
    exists_splice_peak (L := fun t => -L t) (y₀ := -y₀) hc hL.neg
      (fun t => by simp [hLp t]) hδ (fun t ht => by
        rw [deriv.fun_neg, neg_ne_zero]
        refine hvert t ?_
        rwa [neg_sub_neg, abs_sub_comm] at ht)
      hab hb1 (by simp [ha]) (by simp [hb]) (fun t ht => neg_lt_neg (hlow t ht))
      hU hAU hA hinj hA0 hA1
  have hneg : ∀ {s : Set ℝ}, (fun t => -L t) '' s = Icc (-y₀ - δ) (-y₀) →
      L '' s = Icc y₀ (y₀ + δ) := fun {s} h => by
    rw [show L '' s = (fun x => -x) '' ((fun t => -L t) '' s) by simp [image_image], h,
      image_neg_eq_neg, Set.neg_Icc, neg_neg, neg_sub, sub_neg_eq_add, add_comm]
  refine ⟨W.ofNeg, hfst, hsnd, hmid, ?_, ?_, hneg hl, hneg hr,
    fun t ht => by simpa [Splice.ofNeg] using neg_lt_neg (hlt t ht), m, hm, ?_, ?_, fun t ht htm =>
      ?_⟩
  · show L W.lo = _
    linarith
  · show L W.hi = _
    linarith
  · show deriv (fun t => -W.profile t) m = 0
    rw [deriv.fun_neg, hm1, neg_zero]
  · show deriv (deriv fun t => -W.profile t) m ≠ 0
    rw [show deriv (fun t => -W.profile t) = fun t => -deriv W.profile t from
      funext fun _ => deriv.fun_neg, deriv.fun_neg, neg_ne_zero]
    exact hm2
  · show deriv (fun t => -W.profile t) t ≠ 0
    rw [deriv.fun_neg, neg_ne_zero]
    exact hm3 t ht htm

/-- Around two arcs that follow each other on the two sides: a window with falling height. -/
theorem exists_splice_descent (hc : ContDiff ℝ ∞ c) (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1)
    (hδ : 0 < δ) (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0) (hab : a < b)
    (hb1 : b < a + 1) (ha : L a = y₀) (hb : L b = y₀) (hda : deriv L a < 0)
    (hdb : deriv L b < 0) (hU : IsOpen U) (hAU : Icc (-1) 1 ⊆ U) (hA : ContDiffOn ℝ ∞ A U)
    (hinj : InjOn A (Icc (-1) 1)) (hA0 : A (-1) = c a) (hA1 : A 1 = c b) :
    ∃ W : Splice c L y₀ δ, W.fst = a ∧ W.snd = b ∧ W.mid = A '' Icc (-1) 1 ∧
      ∀ t ∈ Icc W.lo W.hi, deriv W.profile t ≠ 0 := by
  obtain ⟨t₀, ht₀, hLt₀', hup', himg₀', hc₀⟩ := exists_below (L := fun t => -L t) (y₀ := -y₀)
    hL.neg (fun t => by simp [hLp t]) hc hδ (fun t ht => by
      rw [deriv.fun_neg, neg_ne_zero]
      refine hvert t ?_
      rwa [neg_sub_neg, abs_sub_comm] at ht)
    (a := a) (by simp [ha]) (by rw [deriv.fun_neg]; linarith)
  have hLt₀ : L t₀ = y₀ + δ := by linarith
  have hleft : ∀ x ∈ Icc t₀ a, deriv L x < 0 := fun x hx => by
    have := hup' x hx
    rw [deriv.fun_neg] at this
    linarith
  obtain ⟨t₁, ht₁, hLt₁, hdown, himg₁, hc₁⟩ := exists_below_after hL hLp hc hδ hvert hb hdb
  have hmonoL := strictAntiOn_of_deriv_neg (convex_Icc t₀ a) hL.continuous.continuousOn
    fun x hx => hleft x (interior_subset hx)
  have hmonoR := strictAntiOn_of_deriv_neg (convex_Icc b t₁) hL.continuous.continuousOn
    fun x hx => hdown x (interior_subset hx)
  have hlen : t₁ < t₀ + 1 := by
    by_contra! hle
    set x := max b (t₀ + 1)
    have hx : x ∈ Icc b t₁ := ⟨le_max_left _ _, max_le ht₁.1.le hle⟩
    have hx' : x - 1 ∈ Icc t₀ a := ⟨by linarith [le_max_right b (t₀ + 1)],
      by linarith [max_le (show b ≤ a + 1 by linarith) (show t₀ + 1 ≤ a + 1 by linarith [ht₀.2])]⟩
    have h1 := hmonoR.antitoneOn (left_mem_Icc.2 ht₁.1.le) hx hx.1
    have h2 := hmonoL.antitoneOn hx' (right_mem_Icc.2 ht₀.2.le) hx'.2
    rw [hLp.sub_eq] at h2
    have hxb : x = b := hmonoR.injOn hx (left_mem_Icc.2 ht₁.1.le) (by linarith)
    have hxa : x - 1 = a := hmonoL.injOn hx' (right_mem_Icc.2 ht₀.2.le) (by
      rw [hLp.sub_eq]; linarith)
    linarith
  obtain ⟨m₀, m₁, hm₀, hm₁, s, hs, ⟨e, he, hse⟩, hsd⟩ :=
    exists_descent hL hδ ht₀.2 hab ht₁.1 hleft hdown hLt₀ ha hb hLt₁
  obtain ⟨z, hz, hz0, hz1, hzinj, hzimg, -⟩ :=
    exists_arcPath hU hAU hA hinj (show m₀ < m₁ by linarith [hm₀.2, hm₁.1])
  have hlh : t₀ < t₁ := by linarith [ht₀.2, ht₁.1]
  have hmono : StrictAntiOn s (Icc t₀ t₁) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hs.continuous.continuousOn fun x hx => hsd x (interior_subset hx)
  have hst₀ : s t₀ = L t₀ := hse t₀ (Or.inl (by linarith))
  have hst₁ : s t₁ = L t₁ := hse t₁ (Or.inr (by linarith))
  let W : Splice c L y₀ δ :=
    { lo := t₀, hi := t₁, fst := a, snd := b, mlo := m₀, mhi := m₁, path := z, profile := s
      lo_lt_fst := ht₀.2
      fst_lt_snd := hab
      snd_lt_hi := ht₁.1
      lo_lt_mlo := hm₀.1
      mlo_lt_mhi := by linarith [hm₀.2, hm₁.1]
      mhi_lt_hi := hm₁.2
      hi_lt := hlen
      abs_lo := by rw [hLt₀]; simp [hδ.le]
      abs_hi := by rw [hLt₁]; simp [hδ.le]
      image_left := by
        rw [hL.continuous.continuousOn.image_Icc_of_antitoneOn ht₀.2.le hmonoL.antitoneOn, ha,
          hLt₀, uIcc_of_ge (by linarith)]
      image_right := by rw [himg₁, hLt₁, uIcc_of_le (by linarith)]
      const_left := hc₀
      const_right := hc₁
      contDiff_path := hz
      contDiff_profile := hs
      path_left := fun t ht => (hz0 t ht).trans hA0
      path_right := fun t ht => (hz1 t ht).trans hA1
      injOn_path := hzinj
      profile_ends := ⟨e, he, hse⟩
      profile_left := by
        have hsub : Icc t₀ m₀ ⊆ Icc t₀ t₁ :=
          Icc_subset_Icc le_rfl (by linarith [hm₀.2, ht₁.1])
        rw [hs.continuous.continuousOn.image_Icc_of_antitoneOn hm₀.1.le
          (hmono.antitoneOn.mono hsub), hst₀, uIcc_of_ge (hst₀ ▸ hmono.antitoneOn
            (left_mem_Icc.2 hlh.le) (hsub (right_mem_Icc.2 hm₀.1.le)) hm₀.1.le)]
      profile_right := by
        have hsub : Icc m₁ t₁ ⊆ Icc t₀ t₁ :=
          Icc_subset_Icc (by linarith [hm₁.1, ht₀.2]) le_rfl
        rw [hs.continuous.continuousOn.image_Icc_of_antitoneOn hm₁.2.le
          (hmono.antitoneOn.mono hsub), hst₁, uIcc_of_le (hst₁ ▸ hmono.antitoneOn
            (hsub (left_mem_Icc.2 hm₁.2.le)) (right_mem_Icc.2 hlh.le) hm₁.2.le)]
      injOn_left := hmono.injOn.mono (Icc_subset_Icc le_rfl (by linarith [hm₀.2, ht₁.1]))
      injOn_right := hmono.injOn.mono (Icc_subset_Icc (by linarith [hm₁.1, ht₀.2]) le_rfl)
      abs_profile := fun t ht => abs_lt.2
        ⟨by linarith [hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hlh.le) ht.2],
          by linarith [hmono (left_mem_Icc.2 hlh.le) (Ioo_subset_Icc_self ht) ht.1]⟩
      regular := fun t ht => Or.inl (hsd t ht).ne }
  exact ⟨W, rfl, rfl, hzimg, fun t ht => (hsd t ht).ne⟩

/-- Around two arcs that follow each other on the two sides: a window with monotone height. -/
theorem exists_splice_monotone (hc : ContDiff ℝ ∞ c) (hL : ContDiff ℝ ∞ L) (hLp : Periodic L 1)
    (hδ : 0 < δ) (hvert : ∀ t, |L t - y₀| ≤ δ → deriv L t ≠ 0 ∧ deriv c t = 0) (hab : a < b)
    (hb1 : b < a + 1) (ha : L a = y₀) (hb : L b = y₀) (hd : 0 < deriv L a * deriv L b)
    (hU : IsOpen U) (hAU : Icc (-1) 1 ⊆ U) (hA : ContDiffOn ℝ ∞ A U)
    (hinj : InjOn A (Icc (-1) 1)) (hA0 : A (-1) = c a) (hA1 : A 1 = c b) :
    ∃ W : Splice c L y₀ δ, W.fst = a ∧ W.snd = b ∧ W.mid = A '' Icc (-1) 1 ∧
      ∀ t ∈ Icc W.lo W.hi, deriv W.profile t ≠ 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hd with ⟨hda, hdb⟩ | ⟨hda, hdb⟩
  · obtain ⟨W, hfst, hsnd, hmid, hne⟩ := exists_splice_descent (L := fun t => -L t) (y₀ := -y₀)
      hc hL.neg (fun t => by simp [hLp t]) hδ (fun t ht => by
        rw [deriv.fun_neg, neg_ne_zero]
        refine hvert t ?_
        rwa [neg_sub_neg, abs_sub_comm] at ht)
      hab hb1 (by simp [ha]) (by simp [hb]) (by rw [deriv.fun_neg]; linarith)
      (by rw [deriv.fun_neg]; linarith) hU hAU hA hinj hA0 hA1
    refine ⟨W.ofNeg, hfst, hsnd, hmid, fun t ht => ?_⟩
    show deriv (fun t => -W.profile t) t ≠ 0
    rw [deriv.fun_neg, neg_ne_zero]
    exact hne t ht
  · exact exists_splice_descent hc hL hLp hδ hvert hab hb1 ha hb hda hdb hU hAU hA hinj hA0 hA1

end Canon.ThinPosition

end
