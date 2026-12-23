import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSum
import Canon.Lemmas.Links3.Manifold3.CrossingSheets
import Canon.Published3.Manifold3.DoubleCurveSum

/-!
# Double curve sums of sheets

Proofs on sutured hierarchies cut a piece along sheets, the fibres over one of maps to the circle.
Their sum `Canon.Sutured.Piece.crossSum` is cut out by the rises of the turns of the two maps in a
window.  For narrow windows it is the double curve sum of the first sheet and of the second one with
the opposite orientation.

## Main definitions

* `Published3.Links.CrossSum.sheetMap`: the inclusion of a sheet into the piece.

## Main results

* `Published3.Links.CrossSum.exists_bicollar`: sheets have bicollars.
* `Published3.Links.CrossSum.isDoubleCurveSum_crossSum`,
  `Published3.Links.CrossSum.exists_isDoubleCurveSum_crossSum`: the sum of two transverse sheets is
  their double curve sum.
-/

noncomputable section

open Set Filter Topology Metric
open Canon
open Canon.Sutured (Piece)
open Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace Published3.Links.CrossSum

section Profile

variable {w r : ℝ}

/-- The rise is odd about the middle of the window. -/
theorem riseWindow_neg (w t : ℝ) : riseWindow w (-t) = 1 - riseWindow w t := by
  have h : -t / (2 * w) + 1 / 2 = 1 - (t / (2 * w) + 1 / 2) := by ring
  have hp := Real.smoothTransition.pos_denom (t / (2 * w) + 1 / 2)
  rw [riseWindow, riseWindow, h, Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    eq_sub_iff_add_eq, add_comm (expNegInvGlue _) (expNegInvGlue _), ← add_div,
    add_comm (expNegInvGlue (1 - _)), div_self hp.ne']

/-- A coordinate on the interval `(-r, r)`: in the window it is twice the centred rise, and it grows
to infinity outside the window. -/
def spread (w r t : ℝ) : ℝ :=
  2 * riseWindow w t - 1 + max (t - w) 0 / (r - t) - max (-t - w) 0 / (r + t)

/-- The coordinate is odd. -/
theorem spread_neg (t : ℝ) : spread w r (-t) = -spread w r t := by
  rw [spread, spread, riseWindow_neg, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- The coordinate in the window. -/
theorem spread_of_abs_le {t : ℝ} (ht : |t| ≤ w) : spread w r t = 2 * riseWindow w t - 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [spread, max_eq_right (by linarith), max_eq_right (by linarith), zero_div, zero_div, add_zero,
    sub_zero]

/-- The coordinate above the window. -/
theorem spread_of_le (hw : 0 < w) {t : ℝ} (ht : w ≤ t) :
    spread w r t = 1 + (t - w) / (r - t) := by
  rw [spread, riseWindow_of_ge hw ht, max_eq_left (by linarith), max_eq_right (by linarith),
    zero_div, sub_zero]
  ring

/-- The points outside the window have coordinates outside `[-1, 1]`. -/
theorem one_lt_abs_spread (hw : 0 < w) {t : ℝ} (ht : w < |t|) (htr : |t| < r) :
    1 < |spread w r t| := by
  have h : ∀ s, w < s → s < r → 1 < spread w r s := fun s h1 h2 => by
    rw [spread_of_le hw h1.le, lt_add_iff_pos_right]
    exact div_pos (by linarith) (by linarith)
  rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ht htr
  · exact (h t ht htr).trans_le (le_abs_self _)
  · rw [← abs_neg, ← spread_neg]
    exact (h (-t) ht htr).trans_le (le_abs_self _)

/-- The rise is strictly monotone in the window. -/
theorem strictMonoOn_riseWindow (hw : 0 < w) : StrictMonoOn (riseWindow w) (Icc (-w) w) := by
  have h (t : ℝ) (ht : t ∈ Icc (-w) w) : t / (2 * w) + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    have h1 : -(1 / 2) ≤ t / (2 * w) := by rw [le_div_iff₀ (by positivity)]; linarith [ht.1]
    have h2 : t / (2 * w) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [ht.2]
    constructor <;> linarith
  intro s hs t ht hst
  refine smoothTransition_strictMonoOn (h s hs) (h t ht) ?_
  gcongr

/-- The coordinate is strictly monotone. -/
theorem strictMonoOn_spread (hw : 0 < w) (hwr : w < r) :
    StrictMonoOn (spread w r) (Ioo (-r) r) := by
  have h1 : StrictMonoOn (spread w r) (Icc (-w) w) := by
    intro s hs t ht hst
    rw [spread_of_abs_le (abs_le.2 hs), spread_of_abs_le (abs_le.2 ht)]
    linarith [strictMonoOn_riseWindow hw hs ht hst]
  have h2 : StrictMonoOn (spread w r) (Ico w r) := by
    intro s hs t ht hst
    rw [spread_of_le hw hs.1, spread_of_le hw ht.1, add_lt_add_iff_left,
      div_lt_div_iff₀ (by linarith [hs.2]) (by linarith [ht.2])]
    nlinarith
  have h3 : StrictMonoOn (spread w r) (Ioc (-r) (-w)) := by
    intro s hs t ht hst
    have h := h2 (a := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (b := -s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (neg_lt_neg hst)
    rw [spread_neg, spread_neg] at h
    linarith
  have h4 := (h3.union h1 (isGreatest_Ioc (by linarith)) (isLeast_Icc (by linarith))).union h2
    (c := w) ⟨Or.inr ⟨by linarith, le_rfl⟩, ?_⟩ (isLeast_Ico hwr)
  · rwa [Ioc_union_Icc_eq_Ioc (by linarith) (by linarith),
      Ioc_union_Ico_eq_Ioo (by linarith) (by linarith)] at h4
  · rintro t (ht | ht)
    · linarith [ht.2]
    · exact ht.2

/-- The middle of the window has the coordinate zero. -/
theorem spread_zero (hw : 0 < w) : spread w r 0 = 0 := by
  rw [spread_of_abs_le (by simpa using hw.le), riseWindow_zero]
  norm_num

/-- A point of the interval has the sign of its coordinate. -/
theorem sign_spread (hw : 0 < w) (hwr : w < r) {t : ℝ} (ht : |t| < r) :
    SignType.sign (spread w r t) = SignType.sign t := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (spread_zero (r := r) hw ▸
      strictMonoOn_spread hw hwr (abs_lt.1 ht) h0 h)]
  · rw [spread_zero hw]
  · rw [sign_pos h, sign_pos (spread_zero (r := r) hw ▸
      strictMonoOn_spread hw hwr h0 (abs_lt.1 ht) h)]

/-- The coordinate is continuous. -/
theorem continuousOn_spread (w r : ℝ) : ContinuousOn (spread w r) (Ioo (-r) r) := by
  have h1 : Continuous (riseWindow w) := contDiff_riseWindow.continuous
  have h2 : ContinuousOn (fun t : ℝ => max (t - w) 0 / (r - t)) (Ioo (-r) r) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by linarith [ht.2]
  have h3 : ContinuousOn (fun t : ℝ => max (-t - w) 0 / (r + t)) (Ioo (-r) r) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by linarith [ht.1]
  exact ((by fun_prop : Continuous fun t => 2 * riseWindow w t - 1).continuousOn.add h2).sub h3

/-- The coordinate takes all values. -/
theorem surjOn_spread (hw : 0 < w) (hwr : w < r) : SurjOn (spread w r) (Ioo (-r) r) univ := by
  intro y _
  set m := |y| with hm
  have hm0 : 0 ≤ m := abs_nonneg y
  set t := (w + m * r) / (1 + m) with ht
  have h1 : t - w = m * (r - w) / (1 + m) := by rw [ht]; field_simp; ring
  have h2 : r - t = (r - w) / (1 + m) := by rw [ht]; field_simp; ring
  have hp : 0 < r - t := by rw [h2]; exact div_pos (by linarith) (by linarith)
  have hwt : w ≤ t := by
    have : 0 ≤ t - w := by rw [h1]; exact div_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
    linarith
  have hv : spread w r t = 1 + m := by
    rw [spread_of_le hw hwt, h1, h2]
    have : r - w ≠ 0 := by linarith
    field_simp
  have hsub : Icc (-t) t ⊆ Ioo (-r) r := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc (by linarith : -t ≤ t)
    ((continuousOn_spread w r).mono hsub)
    (show y ∈ Icc (spread w r (-t)) (spread w r t) by
      rw [spread_neg, hv]
      constructor <;> linarith [neg_abs_le y, le_abs_self y])
  exact ⟨s, hsub hs, hsy⟩

/-- The interval `(-r, r)` with the coordinate `spread` is the line. -/
def spreadHomeomorph (hw : 0 < w) (hwr : w < r) : Ioo (-r) r ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun t : Ioo (-r) r => spread w r t)
    (fun s t hst => strictMonoOn_spread hw hwr s.2 t.2 hst) fun y =>
      let ⟨t, ht, hy⟩ := surjOn_spread hw hwr (mem_univ y)
      ⟨⟨t, ht⟩, hy⟩).toHomeomorph

/-- The ball of radius `r` in the plane is a square. -/
theorem mem_ball_iff {p : ℝ × ℝ} :
    p ∈ ball (0 : ℝ × ℝ) r ↔ p.1 ∈ Ioo (-r) r ∧ p.2 ∈ Ioo (-r) r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt,
    abs_lt]
  rfl

/-- The square of radius `r` with the spread coordinates, of which the second one is reversed, is
the plane. -/
def spreadSquare (hw : 0 < w) (hwr : w < r) : ball (0 : ℝ × ℝ) r ≃ₜ ℝ × ℝ where
  toFun p := (spreadHomeomorph hw hwr ⟨p.1.1, (mem_ball_iff.1 p.2).1⟩,
    -spreadHomeomorph hw hwr ⟨p.1.2, (mem_ball_iff.1 p.2).2⟩)
  invFun q := ⟨((spreadHomeomorph hw hwr).symm q.1, (spreadHomeomorph hw hwr).symm (-q.2)),
    mem_ball_iff.2 ⟨Subtype.prop _, Subtype.prop _⟩⟩
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates of a point of the square. -/
theorem spreadSquare_apply (hw : 0 < w) (hwr : w < r) (p : ball (0 : ℝ × ℝ) r) :
    spreadSquare hw hwr p = (spread w r p.1.1, -spread w r p.1.2) :=
  rfl

end Profile

section Tube

variable {X F G K : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace F]
  [TopologicalSpace G] [TopologicalSpace K] [CompactSpace K] {f : C(F, X)} {g : C(G, X)}
  {S : f.Bicollar} {T : g.Bicollar} {u v : X → ℝ} {w r : ℝ}

/-- The common points of the two surfaces are the first factor of a box about them. -/
def crossingHomeomorph (hr : 0 < r) (hf : ∀ x, x ∈ range f ↔ u x = 0)
    (hg : ∀ x, x ∈ range g ↔ v x = 0)
    (e : {x | |u x| < r ∧ |v x| < r} ≃ₜ K × ball (0 : ℝ × ℝ) r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = (u x, v x)) : (range f ∩ range g : Set X) ≃ₜ K where
  toFun p := (e ⟨p, by simpa [(hf _).1 p.2.1, (hg _).1 p.2.2] using hr⟩).1
  invFun k := ⟨e.symm (k, ⟨0, mem_ball_self hr⟩), by
    have h := he (e.symm (k, ⟨0, mem_ball_self hr⟩))
    rw [e.apply_symm_apply] at h
    exact ⟨(hf _).2 (congrArg Prod.fst h).symm, (hg _).2 (congrArg Prod.snd h).symm⟩⟩
  left_inv p := by
    have hp : p.1 ∈ {x | |u x| < r ∧ |v x| < r} := by
      simpa [(hf _).1 p.2.1, (hg _).1 p.2.2] using hr
    have h : e ⟨p, hp⟩ = ((e ⟨p, hp⟩).1, ⟨0, mem_ball_self hr⟩) :=
      Prod.ext rfl (Subtype.ext ((he _).trans (Prod.ext ((hf _).1 p.2.1) ((hg _).1 p.2.2))))
    refine Subtype.ext ?_
    show (e.symm ((e ⟨p, hp⟩).1, ⟨0, mem_ball_self hr⟩) : X) = p
    rw [← h, e.symm_apply_apply]
  right_inv k := by
    show (e (e.symm (k, ⟨0, mem_ball_self hr⟩))).1 = k
    rw [e.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Let two surfaces be the zero sets of `u` and `v`, and let the box in which both functions are
smaller than `r` be the product of a compact space and a square with the coordinates `u` and `v`.
Then the set where the rises of `u` and `v` in a window smaller than `r` differ by a half is the
double curve sum of the first surface and of the second one with the opposite orientation. -/
theorem isDoubleCurveSum_of_box (hw : 0 < w) (hwr : w < r) (hf : ∀ x, x ∈ range f ↔ u x = 0)
    (hg : ∀ x, x ∈ range g ↔ v x = 0) (hU : IsOpen {x | |u x| < r ∧ |v x| < r})
    (e : {x | |u x| < r ∧ |v x| < r} ≃ₜ K × ball (0 : ℝ × ℝ) r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = (u x, v x))
    (hS : ∀ y, ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (u (S.toFun (y, t))) = SignType.sign t)
    (hT : ∀ y, ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (v (T.toFun (y, t))) = -SignType.sign t) :
    IsDoubleCurveSum S T {x | |riseWindow w (u x) - riseWindow w (v x)| = 1 / 2} := by
  have hr : 0 < r := hw.trans hwr
  have hzero : ∀ {t : ℝ}, |t| < r → (spread w r t = 0 ↔ t = 0) := fun ht => by
    rw [← sign_eq_zero_iff, sign_spread hw hwr ht, sign_eq_zero_iff]
  set H := crossingHomeomorph hr hf hg e he
  set c : (range f ∩ range g : Set X) × ℝ × ℝ → X :=
    fun q => e.symm (H q.1, (spreadSquare hw hwr).symm q.2) with hc
  have hemb : IsOpenEmbedding c := hU.isOpenEmbedding_subtypeVal.comp
    ((H.prodCongr (spreadSquare hw hwr).symm).trans e.symm).isOpenEmbedding
  have hrange : ∀ x, |u x| < r ∧ |v x| < r → x ∈ range c := fun x hx => by
    obtain ⟨q, hq⟩ := ((H.prodCongr (spreadSquare hw hwr).symm).trans e.symm).surjective ⟨x, hx⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  have hbox : ∀ q, |u (c q)| < r ∧ |v (c q)| < r := fun q =>
    (e.symm (H q.1, (spreadSquare hw hwr).symm q.2)).2
  have hq : ∀ q, q.2 = (spread w r (u (c q)), -spread w r (v (c q))) := fun q => by
    have h := he (e.symm (H q.1, (spreadSquare hw hwr).symm q.2))
    rw [e.apply_symm_apply] at h
    have h2 := spreadSquare_apply hw hwr ((spreadSquare hw hwr).symm q.2)
    rwa [Homeomorph.apply_symm_apply, h] at h2
  have hq1 : ∀ q, q.2.1 = spread w r (u (c q)) := fun q => congrArg Prod.fst (hq q)
  have hq2 : ∀ q, q.2.2 = -spread w r (v (c q)) := fun q => congrArg Prod.snd (hq q)
  let C : DoubleCurveTube S T :=
    { toFun := c
      isOpenEmbedding := hemb
      zero := fun p => by
        have h : (spreadSquare hw hwr).symm (0, 0) = ⟨0, mem_ball_self hr⟩ := by
          rw [Homeomorph.symm_apply_eq, spreadSquare_apply]
          simp [spread_zero hw]
        show (e.symm (H p, (spreadSquare hw hwr).symm (0, 0)) : X) = p
        rw [h]
        exact congrArg Subtype.val (H.symm_apply_apply p)
      mem_left := fun p a b => by
        rw [hf, ← hzero (hbox _).1, ← hq1]
      mem_right := fun p a b => by
        rw [hg, ← hzero (hbox _).2, ← neg_eq_zero, ← hq2]
      sign_left := fun y hy => by
        have h : ∀ᶠ t in 𝓝 (0 : ℝ), S.toFun (y, t) ∈ range c := by
          refine (S.toFun.continuous.comp (Continuous.prodMk_right y)).continuousAt.eventually_mem
            (hemb.isOpen_range.mem_nhds ?_)
          rwa [Function.comp_apply, S.zero]
        filter_upwards [h, hS y] with t ⟨q, hqt⟩ ht
        exact ⟨q, hqt, by rw [hq1, sign_spread hw hwr (hbox _).1, hqt, ht]⟩
      sign_right := fun y hy => by
        have h : ∀ᶠ t in 𝓝 (0 : ℝ), T.toFun (y, t) ∈ range c := by
          refine (T.toFun.continuous.comp (Continuous.prodMk_right y)).continuousAt.eventually_mem
            (hemb.isOpen_range.mem_nhds ?_)
          rwa [Function.comp_apply, T.zero]
        filter_upwards [h, hT y] with t ⟨q, hqt⟩ ht
        exact ⟨q, hqt, by rw [hq2, Left.sign_neg, sign_spread hw hwr (hbox _).2, hqt, ht, neg_neg]⟩
      isClosed := by
        have := H.symm.compactSpace
        have hK : IsCompact {z : ℝ × ℝ | |z.1| + |z.2| ≤ 1} :=
          (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
            (isClosed_le (by fun_prop) continuous_const) fun z hz => by
              rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
                Real.norm_eq_abs]
              exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hz,
                (le_add_of_nonneg_left (abs_nonneg _)).trans hz⟩
        convert ((isCompact_univ.prod hK).image hemb.continuous).isClosed using 2
        ext q
        simp }
  refine ⟨C, ?_⟩
  ext x
  have hfg : x ∈ range f ∪ range g ↔ u x = 0 ∨ v x = 0 := or_congr (hf x) (hg x)
  rw [mem_union, Set.mem_sdiff, hfg]
  by_cases hx : |u x| ≤ w ∧ |v x| ≤ w
  · obtain ⟨q, rfl⟩ := hrange x ⟨hx.1.trans_lt hwr, hx.2.trans_lt hwr⟩
    have hmem : ∀ Q : Set _, c q ∈ C.toFun '' Q ↔ q ∈ Q := fun Q => hemb.injective.mem_set_image
    have ha := hq1 q
    have hb := hq2 q
    rw [hmem, hmem, ← hzero (hbox q).1, ← hzero (hbox q).2, ← neg_eq_zero (a := spread w r (v _)),
      ← ha, ← hb]
    rw [spread_of_abs_le hx.1] at ha
    rw [spread_of_abs_le hx.2] at hb
    have h1 := riseWindow_mem_Icc (w := w) (u (c q))
    have h2 := riseWindow_mem_Icc (w := w) (v (c q))
    refine Iff.trans ?_ (CrossingSheets.abs_add_eq_one_iff (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩))
    · rw [mem_ofPred_eq, ha, hb, eq_div_iff two_ne_zero, ← abs_two, ← abs_mul]
      ring_nf
    all_goals linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [mem_ofPred_eq, abs_riseWindow_sub_eq_half_iff hw hx]
    have hout : ∀ q, c q = x → 1 < |q.2.1| + |q.2.2| := by
      rintro q rfl
      rw [hq1, hq2, abs_neg]
      rw [not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · exact (one_lt_abs_spread hw h (hbox q).1).trans_le (le_add_of_nonneg_right (abs_nonneg _))
      · exact (one_lt_abs_spread hw h (hbox q).2).trans_le (le_add_of_nonneg_left (abs_nonneg _))
    refine ⟨fun h => Or.inl ⟨h, ?_⟩, ?_⟩
    · rintro ⟨q, hq, hqx⟩
      exact (hout q hqx).not_gt hq
    · rintro (h | ⟨q, hq, hqx⟩)
      · exact h.1
      · exact absurd hq.2 (hout q hqx).ne'

end Tube

/-- In the right half plane the argument has the sign of the imaginary part. -/
theorem sign_arg {z : ℂ} (hz : 0 < z.re) : SignType.sign z.arg = SignType.sign z.im := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [sign_neg h, sign_neg (Complex.arg_neg_iff.2 h)]
  · rw [h, Complex.arg_eq_zero_iff.2 ⟨hz.le, h⟩]
  · rw [sign_pos h, sign_pos ((Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun h0 =>
      h.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2)]

section Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ}

/-- The inclusion of a sheet into the piece. -/
def sheetMap (P : Piece N) (φ : N → ℂ) : C(P.sheet φ, P.side) :=
  ⟨inclusion fun _ hx => hx.1, continuous_inclusion _⟩

/-- A point of the piece lies on the sheet when the turn of its value is zero. -/
theorem mem_range_sheetMap (hφ : P.IsSheet φ) (x : P.side) :
    x ∈ range (sheetMap P φ) ↔ turn (φ x) = 0 := by
  have h : x ∈ range (sheetMap P φ) ↔ φ x = 1 :=
    ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2, fun h => ⟨⟨x, x.2, h⟩, rfl⟩⟩
  rw [h]
  exact ⟨fun h => by rw [h, turn, Complex.arg_one, zero_div],
    eq_one_of_turn_eq_zero (hφ.norm_eq_one x x.2)⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A sheet has a bicollar in the piece along which the argument of the map grows. -/
theorem exists_bicollar (hφ : P.IsSheet φ) : ∃ S : (sheetMap P φ).Bicollar,
    ∀ x t, SignType.sign (φ (S.toFun (x, t))).arg = SignType.sign t := by
  have hW : IsOpen {x | 0 < (φ x).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  obtain ⟨O, hO, hCO, hOW, r, hr, hbox⟩ := exists_productBox hW hφ.contMDiff_im.contMDiffOn
    P.isCompactSide.contMDiff.contMDiffOn hφ.sheet_eq hφ.isCompact_sheet
    (fun x hx => surjective_mfderiv_of_ne_zero (hφ.regular x hx.1 hx.2))
    fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hφ.transverse x h0 hx.2)
  obtain ⟨e, he, -, hfix⟩ := hbox r ⟨hr, le_rfl⟩
  let κ : ℝ ≃ₜ ball (0 : ℝ) r := (spreadHomeomorph (half_pos hr) (half_lt_self hr)).symm.trans
    (Homeomorph.setCongr (by rw [Real.ball_eq_Ioo, zero_sub, zero_add]))
  have hκ : ∀ t, SignType.sign (κ t : ℝ) = SignType.sign t := fun t => by
    have h := sign_spread (half_pos hr) (half_lt_self hr) (abs_lt.2
      ((spreadHomeomorph (half_pos hr) (half_lt_self hr)).symm t).2)
    exact h.symm.trans (congrArg SignType.sign
      ((spreadHomeomorph (half_pos hr) (half_lt_self hr)).apply_symm_apply t))
  have hU : IsOpen {x : P.side | (x : N) ∈ O ∧ (φ x).im ∈ ball (0 : ℝ) r} :=
    (hO.preimage continuous_subtype_val).inter
      (isOpen_ball.preimage (hφ.contMDiff_im.continuous.comp continuous_subtype_val))
  let e' : {x : P.side | (x : N) ∈ O ∧ (φ x).im ∈ ball (0 : ℝ) r} ≃ₜ
      {x | x ∈ O ∧ 0 ≤ P.height x ∧ (φ x).im ∈ ball (0 : ℝ) r} :=
    { toFun := fun x => ⟨x, x.2.1, x.1.2, x.2.2⟩
      invFun := fun y => ⟨⟨y, y.2.2.1⟩, y.2.1, y.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c : P.sheet φ × ℝ ≃ₜ {x : P.side | (x : N) ∈ O ∧ (φ x).im ∈ ball (0 : ℝ) r} :=
    ((Homeomorph.refl _).prodCongr κ).trans (e'.trans e).symm
  refine ⟨⟨⟨fun q => c q, by fun_prop⟩, hU.isOpenEmbedding_subtypeVal.comp c.isOpenEmbedding,
    fun x => ?_⟩, fun x t => ?_⟩
  · have h0 : κ 0 = ⟨0, mem_ball_self hr⟩ :=
      Subtype.ext (sign_eq_zero_iff.1 ((hκ 0).trans sign_zero))
    have hx : (x : N) ∈ {x | x ∈ O ∧ 0 ≤ P.height x ∧ (φ x).im ∈ ball (0 : ℝ) r} :=
      ⟨hCO x.2, x.2.1, by simp [x.2.2, hr]⟩
    have h1 : e ⟨x, hx⟩ = (x, κ 0) :=
      Prod.ext (Subtype.ext (hfix _ x.2)) (h0 ▸ Subtype.ext ((he _).trans (by simp [x.2.2])))
    refine Subtype.ext ?_
    show ((e.symm (x, κ 0) : _) : N) = x
    rw [← h1, e.symm_apply_apply]
  · have h := he (e.symm (x, κ t))
    rw [e.apply_symm_apply] at h
    have hre : 0 < (φ (e.symm (x, κ t))).re := hOW (e.symm (x, κ t)).2.1
    refine (sign_arg hre).trans ?_
    rw [← h, hκ]

/-- For narrow windows the sum of two transverse sheets is their double curve sum, whenever the
argument of the first map grows along the bicollar of the first sheet and that of the second map
falls along the bicollar of the second one. -/
theorem isDoubleCurveSum_crossSum (hp : P.IsTransversePair φ ψ) {S : (sheetMap P φ).Bicollar}
    {T : (sheetMap P ψ).Bicollar}
    (hS : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (φ (S.toFun (x, t))).arg = SignType.sign t)
    (hT : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (ψ (T.toFun (x, t))).arg = -SignType.sign t) :
    ∃ r > 0, ∀ w ∈ Ioo 0 r, IsDoubleCurveSum S T {x | (x : N) ∈ P.crossSum w φ ψ} := by
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  obtain ⟨-, e, he⟩ := hbox r ⟨hr, le_rfl⟩
  refine ⟨r, hr, fun w ⟨hw, hwr⟩ => ?_⟩
  obtain ⟨U₁, U₂, hU₁, -, hU⟩ := exists_isOpen_turns hp.isSheet_left hp.isSheet_right hw.le hwr
    (hr4.trans (by norm_num))
  have hsign : ∀ z : ℂ, SignType.sign (turn z) = SignType.sign z.arg := fun z => by
    rw [turn, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 Real.two_pi_pos), mul_one]
  have : CompactSpace ↥(P.sheet φ ∩ P.sheet ψ) := isCompact_iff_compactSpace.1 hp.isCompact_inter
  let e' : {x : P.side | |turn (φ x)| < r ∧ |turn (ψ x)| < r} ≃ₜ P.crossBox φ ψ r :=
    { toFun := fun x => ⟨x, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  convert isDoubleCurveSum_of_box (S := S) (T := T) (u := fun x : P.side => turn (φ x))
    (v := fun x : P.side => turn (ψ x)) hw hwr (mem_range_sheetMap hp.isSheet_left)
    (mem_range_sheetMap hp.isSheet_right) ?_ (e'.trans e) (fun x => (he _).1) ?_ ?_ using 1
  · ext x
    exact and_iff_right x.2
  · convert hU₁.preimage (continuous_subtype_val (p := fun x => x ∈ P.side)) using 1
    ext x
    exact (hU x x.2).1.symm
  · simpa only [hsign] using hS
  · simpa only [hsign] using hT

/-- **The sum of two transverse sheets is their double curve sum.**  The sheets have bicollars along
which the argument of the first map grows and that of the second one falls, and for these and for
narrow windows `crossSum` is the double curve sum. -/
theorem exists_isDoubleCurveSum_crossSum (hp : P.IsTransversePair φ ψ) :
    ∃ (S : (sheetMap P φ).Bicollar) (T : (sheetMap P ψ).Bicollar),
      (∀ x t, SignType.sign (φ (S.toFun (x, t))).arg = SignType.sign t) ∧
      (∀ x t, SignType.sign (ψ (T.toFun (x, t))).arg = -SignType.sign t) ∧
      ∃ r > 0, ∀ w ∈ Ioo 0 r, IsDoubleCurveSum S T {x | (x : N) ∈ P.crossSum w φ ψ} := by
  obtain ⟨S, hS⟩ := exists_bicollar hp.isSheet_left
  obtain ⟨T, hT⟩ := exists_bicollar hp.isSheet_right
  let T' : (sheetMap P ψ).Bicollar :=
    { toFun := T.toFun.comp ⟨fun q => (q.1, -q.2), by fun_prop⟩
      isOpenEmbedding := T.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
      zero := fun x => (congrArg (fun t => T.toFun (x, t)) neg_zero).trans (T.zero x) }
  have hT' : ∀ x t, SignType.sign (ψ (T'.toFun (x, t))).arg = -SignType.sign t := fun x t =>
    (hT x (-t)).trans (Left.sign_neg t)
  exact ⟨S, T', hS, hT', isDoubleCurveSum_crossSum hp (fun x => .of_forall (hS x))
    fun x => .of_forall (hT' x)⟩

end Piece

end Published3.Links.CrossSum
