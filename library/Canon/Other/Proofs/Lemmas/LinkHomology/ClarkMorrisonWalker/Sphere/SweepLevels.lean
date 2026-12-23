import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentShadow
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# The levels of a line swept over the rest of a link

With a far arc bent by an affine factor its top projects to a line `y = H (c - e x)`, which meets
the rest of the link where the coordinate `y / H + e x` is `c`. For almost every `e` this
coordinate has only non-degenerate critical points on the rest and none at a double point. Then it
has finitely many events, the critical and the double points, and near one level the rest is in
small windows about the events of the level or far from them in `x`.

## Main definitions

* `Link.FarArc.levelCoord`, `Link.FarArc.IsSweepSlope`, `Link.FarArc.IsLevelEvent`.

## Main results

* `Link.FarArc.exists_isSweepSlope`;
* `Link.FarArc.IsSweepSlope.finite_events`, `Link.FarArc.IsSweepSlope.abs_fst_lt`;
* `Link.FarArc.IsSweepSlope.eventually_exists_level_window`,
  `Link.FarArc.IsSweepSlope.eventually_eq_of_level`.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology

namespace Canon.Link.FarArc

variable {L : Link} (F : L.FarArc)

/-- The line `y = H (c - e x)` passes a point of the shadow where this coordinate is `c`. -/
def levelCoord (e : ℝ) (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  L.curve i t 1 / F.height + e * L.curve i t 0

/-- The lines of slope `e` touch the rest only simply and never at a double point. -/
structure IsSweepSlope (e : ℝ) : Prop where
  pos : 0 < e
  deriv_ne_zero_of_double : ∀ p q : Fin L.numComponents × ℝ, ¬F.OnArc p.1 p.2 →
    ¬F.OnArc q.1 q.2 → ¬SameParam p q → L.shadow p.1 p.2 = L.shadow q.1 q.2 →
      deriv (F.levelCoord e p.1) p.2 ≠ 0
  second_ne_zero : ∀ i t, ¬F.OnArc i t → deriv (F.levelCoord e i) t = 0 →
    deriv (deriv (F.levelCoord e i)) t ≠ 0

/-- The point `q` of the plane is a critical or double point of the rest at the level `c`. -/
def IsLevelEvent (e c : ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ i t, ¬F.OnArc i t ∧ L.shadow i t = q ∧ F.levelCoord e i t = c ∧
    (deriv (F.levelCoord e i) t = 0 ∨
      ∃ p : Fin L.numComponents × ℝ, ¬F.OnArc p.1 p.2 ∧ ¬SameParam (i, t) p ∧
        L.shadow p.1 p.2 = q)

theorem height_ne_zero : F.height ≠ 0 :=
  (F.radius_pos.trans F.radius_lt_height).ne'

theorem onArc_add_int (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    F.OnArc i (t + k) ↔ F.OnArc i t := by
  refine and_congr_right fun _ => ⟨fun ⟨m, hm⟩ => ⟨k + m, ?_⟩, fun ⟨m, hm⟩ => ⟨m - k, ?_⟩⟩
  · convert hm using 1
    push_cast
    ring
  · convert hm using 1
    push_cast
    ring

theorem isClosed_setOf_not_onArc (i : Fin L.numComponents) :
    IsClosed {t | ¬F.OnArc i t} :=
  isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun t ht => by
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at ht ⊢
    exact F.eventually_onArc ht)

variable {e c : ℝ}

theorem hasDerivAt_levelCoord (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (F.levelCoord e i)
      (deriv (fun u => L.curve i u 1) t / F.height + e * deriv (fun u => L.curve i u 0) t) t :=
  (((contDiff_euclidean.1 (L.smooth i) 1).differentiable (by simp) t).hasDerivAt.div_const _).add
    (((contDiff_euclidean.1 (L.smooth i) 0).differentiable (by simp) t).hasDerivAt.const_mul e)

theorem hasDerivAt_deriv_levelCoord (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (deriv (F.levelCoord e i))
      (deriv (deriv fun u => L.curve i u 1) t / F.height +
        e * deriv (deriv fun u => L.curve i u 0) t) t := by
  have h : ∀ j, HasDerivAt (deriv fun u => L.curve i u j)
      (deriv (deriv fun u => L.curve i u j) t) t := fun j =>
    ((contDiff_infty_iff_deriv.1 (contDiff_euclidean.1 (L.smooth i) j)).2.differentiable
      (by simp) t).hasDerivAt
  rw [funext fun u => (F.hasDerivAt_levelCoord (e := e) i u).deriv]
  exact ((h 1).div_const _).add ((h 0).const_mul e)

theorem continuous_levelCoord (i : Fin L.numComponents) : Continuous (F.levelCoord e i) :=
  continuous_iff_continuousAt.2 fun t => (F.hasDerivAt_levelCoord i t).continuousAt

theorem levelCoord_eq (i : Fin L.numComponents) (t : ℝ) :
    F.levelCoord e i t = (L.shadow i t).2 / F.height + e * (L.shadow i t).1 :=
  rfl

theorem levelCoord_add_int (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    F.levelCoord e i (t + k) = F.levelCoord e i t := by
  simp only [levelCoord, curve_add_int]

theorem deriv_levelCoord_add_int (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    deriv (F.levelCoord e i) (t + k) = deriv (F.levelCoord e i) t := by
  conv_rhs => rw [← funext fun u => F.levelCoord_add_int (e := e) i u k]
  exact (deriv_comp_add_const _ _ _).symm

/-- Points of the shadow over one place at one level are one point. -/
theorem shadow_eq_of_levelCoord_eq {i : Fin L.numComponents} {t : ℝ} {q : ℝ × ℝ}
    (h : F.levelCoord e i t = q.2 / F.height + e * q.1) (hx : L.curve i t 0 = q.1) :
    L.shadow i t = q := by
  have h' : L.curve i t 1 / F.height = q.2 / F.height := by simpa [levelCoord, hx] using h
  exact Prod.ext hx ((div_left_inj' F.height_ne_zero).1 h')

/-- Where the level is stationary the shadow is not vertical. -/
theorem deriv_apply_zero_ne_zero (hL : L.IsGeneric) {i : Fin L.numComponents} {t : ℝ}
    (h : deriv (F.levelCoord e i) t = 0) : deriv (fun u => L.curve i u 0) t ≠ 0 := fun h₀ => by
  rw [(F.hasDerivAt_levelCoord i t).deriv, h₀, mul_zero, add_zero] at h
  refine hL.immersed i t ?_
  unfold shadow
  rw [((((contDiff_euclidean.1 (L.smooth i) 0).differentiable (by simp) t).hasDerivAt).prodMk
    (((contDiff_euclidean.1 (L.smooth i) 1).differentiable (by simp) t).hasDerivAt)).deriv,
    h₀, (div_eq_zero_iff.1 h).resolve_right F.height_ne_zero]
  rfl

/-- Every interval of slopes of length one has one in general position: this is Sard's theorem
for the slope of the shadow. -/
theorem exists_isSweepSlope (hL : L.IsGeneric) {e₀ : ℝ} (h : 0 ≤ e₀) :
    ∃ e ∈ Ioo e₀ (e₀ + 1), F.IsSweepSlope e := by
  let φ : Fin L.numComponents → ℝ → ℝ := fun i t =>
    -(deriv (fun u => L.curve i u 1) t / F.height) / deriv (fun u => L.curve i u 0) t
  let S : Fin L.numComponents → Set ℝ := fun i =>
    {t | deriv (fun u => L.curve i u 0) t ≠ 0 ∧ HasDerivAt (φ i) 0 t}
  let D := {p : Fin L.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}
  have hB : volume ((fun p => φ p.1 p.2) '' D ∪ ⋃ i, φ i '' S i) = 0 := by
    refine measure_union_null ((hL.finite_doublePoints.image _).measure_zero _)
      (measure_iUnion_null fun i => ?_)
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun t ht => by simpa using ht.2.hasFDerivAt.hasFDerivWithinAt (s := S i))
      (fun t _ => by simp [ContinuousLinearMap.det])
  obtain ⟨e, he, hne⟩ : ∃ e ∈ Ioo e₀ (e₀ + 1),
      e ∉ (fun p => φ p.1 p.2) '' D ∪ ⋃ i, φ i '' S i := by
    by_contra! hall
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 (lt_add_one e₀))).ne'
      (measure_mono_null hall hB)
  simp only [mem_union, not_or, mem_iUnion, not_exists] at hne
  obtain ⟨heD, heS⟩ := hne
  have hφ : ∀ i t, deriv (F.levelCoord e i) t = 0 →
      deriv (fun u => L.curve i u 0) t ≠ 0 ∧ φ i t = e := fun i t ht => by
    have hx := F.deriv_apply_zero_ne_zero hL ht
    rw [(F.hasDerivAt_levelCoord i t).deriv] at ht
    exact ⟨hx, by simp only [φ]; rw [div_eq_iff hx]; linarith⟩
  refine ⟨e, he, h.trans_lt he.1, fun p q _ _ hne heq hd => ?_, fun i t _ ht ht₂ => ?_⟩
  · obtain ⟨i, t⟩ := p
    have hfr : t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t := by
      push_cast; rw [Int.fract]; ring
    refine heD ⟨(i, Int.fract t), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, ?_⟩
    · rw [← hfr, isDoublePoint_iff_of_eq_add_int]
      exact L.isDoublePoint_of_eq heq.symm fun hs => hne (SameParam.symm hs)
    · refine (hφ i _ ?_).2
      rw [← hfr, deriv_levelCoord_add_int]
      exact hd
  · obtain ⟨hx, hval⟩ := hφ i t ht
    rw [(F.hasDerivAt_deriv_levelCoord i t).deriv] at ht₂
    refine heS i ⟨t, ⟨hx, ?_⟩, hval⟩
    have hd : ∀ j, HasDerivAt (deriv fun u => L.curve i u j)
        (deriv (deriv fun u => L.curve i u j) t) t := fun j =>
      ((contDiff_infty_iff_deriv.1 (contDiff_euclidean.1 (L.smooth i) j)).2.differentiable
        (by simp) t).hasDerivAt
    refine (((hd 1).div_const F.height).neg.div (hd 0) hx).congr_deriv ?_
    rw [(F.hasDerivAt_levelCoord i t).deriv] at ht
    simp only [Pi.neg_apply]
    rw [show deriv (deriv fun u => L.curve i u 1) t / F.height =
        -(e * deriv (deriv fun u => L.curve i u 0) t) by linarith,
      show deriv (fun u => L.curve i u 1) t / F.height =
        -(e * deriv (fun u => L.curve i u 0) t) by linarith]
    ring

namespace IsSweepSlope

variable {F} (h : F.IsSweepSlope e)

include h

/-- The events of all levels are finitely many. -/
theorem finite_events (hL : L.IsGeneric) : {q | ∃ c, F.IsLevelEvent e c q}.Finite := by
  have hcrit : ∀ i, ((Icc (0 : ℝ) 1 ∩ {t | ¬F.OnArc i t}) ∩
      {t | deriv (F.levelCoord e i) t = 0}).Finite := by
    intro i
    refine (isCompact_Icc.inter_right (F.isClosed_setOf_not_onArc i)).induction_on
      (p := fun U : Set ℝ => (U ∩ {t | deriv (F.levelCoord e i) t = 0}).Finite) (by simp)
      (fun U V hUV hV => hV.subset (inter_subset_inter_left _ hUV))
      (fun U V hU hV => by rw [union_inter_distrib_right]; exact hU.union hV)
      fun t htK => ?_
    have hev : ∀ᶠ u in 𝓝[≠] t, deriv (F.levelCoord e i) u ≠ 0 := by
      by_cases ht : deriv (F.levelCoord e i) t = 0
      · exact (F.hasDerivAt_deriv_levelCoord i t).eventually_ne (by
          rw [← (F.hasDerivAt_deriv_levelCoord i t).deriv]
          exact h.second_ne_zero i t htK.2 ht)
      · exact ((F.hasDerivAt_deriv_levelCoord i t).continuousAt.eventually_ne ht).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨U, hU, hUt⟩ := (eventually_nhdsWithin_iff.1 hev).exists_mem
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, (finite_singleton t).subset fun u hu => ?_⟩
    by_contra hut
    exact hUt u hu.1 hut hu.2
  refine ((hL.finite_doublePoints.image fun p => L.shadow p.1 p.2).union
    (finite_iUnion fun i => (hcrit i).image (L.shadow i))).subset ?_
  rintro q ⟨c, i, t, ht, rfl, -, hd | ⟨p, -, hne, hp⟩⟩
  · refine .inr (mem_iUnion.2 ⟨i, t + ((-⌊t⌋ : ℤ) : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, L.shadow_add_int i t _⟩)
    · exact Ico_subset_Icc_self (by simp [← sub_eq_add_neg, Int.fract_lt_one])
    · exact fun harc => ht ((F.onArc_add_int i t _).1 harc)
    · exact (F.deriv_levelCoord_add_int i t _).trans hd
  · refine .inl ⟨(i, t + ((-⌊t⌋ : ℤ) : ℝ)), ⟨by simp [← sub_eq_add_neg, Int.fract_lt_one], ?_⟩,
      L.shadow_add_int i t _⟩
    rw [isDoublePoint_iff_of_eq_add_int]
    exact L.isDoublePoint_of_eq hp fun hs => hne (SameParam.symm hs)

omit h in
theorem _root_.Canon.Link.FarArc.IsLevelEvent.level_eq {q : ℝ × ℝ}
    (hq : F.IsLevelEvent e c q) : q.2 / F.height + e * q.1 = c := by
  obtain ⟨i, t, -, rfl, hc, -⟩ := hq
  exact hc

/-- The levels with events are finitely many. -/
theorem finite_eventLevels (hL : L.IsGeneric) : {c | ∃ q, F.IsLevelEvent e c q}.Finite :=
  ((h.finite_events hL).image fun q : ℝ × ℝ => q.2 / F.height + e * q.1).subset
    fun c ⟨q, hq⟩ => ⟨q, ⟨c, hq⟩, hq.level_eq⟩

/-- The events are over the interior of the ball: where the rest reaches the sphere on the axis,
it goes along it or is regular, and it has no double point there. -/
theorem abs_fst_lt (hL : L.IsGeneric) {q : ℝ × ℝ} (hq : F.IsLevelEvent e c q) :
    |q.1| < F.radius := by
  obtain ⟨i, t, ht, rfl, -, hq⟩ := hq
  refine (F.abs_apply_zero_le ht).lt_of_ne fun hR => ?_
  have hflat : ∀ {j : Fin L.numComponents} {s : ℝ}, ¬F.OnArc j s →
      |L.curve j s 0| = F.radius → L.curve j s 1 = 0 ∧ L.curve j s 2 = 0 := by
    intro j s hs hs₀
    have hn := F.norm_le_of_not_onArc hs
    have hsq : ‖L.curve j s‖ ^ 2 ≤ F.radius ^ 2 := by
      gcongr
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
    rw [← hs₀, sq_abs] at hsq
    constructor <;> nlinarith [sq_nonneg (L.curve j s 1), sq_nonneg (L.curve j s 2)]
  rcases hq with hd | ⟨⟨j, s⟩, hs, hne, hp⟩
  swap
  · change L.shadow j s = (L.curve i t 0, L.curve i t 1) at hp
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hp
    change L.curve j s 0 = L.curve i t 0 at e0
    change L.curve j s 1 = L.curve i t 1 at e1
    obtain ⟨hy, hz⟩ := hflat ht hR
    obtain ⟨hy', hz'⟩ := hflat hs (e0 ▸ hR)
    exact hne (L.eq_imp i j t s (by
      ext l; fin_cases l; exacts [e0.symm, e1.symm, hz.trans hz'.symm]))
  have hx := F.deriv_apply_zero_ne_zero hL hd
  rw [(F.hasDerivAt_levelCoord i t).deriv] at hd
  have hy : deriv (fun u => L.curve i u 1) t ≠ 0 := fun h₀ => by
    rw [h₀, zero_div, zero_add] at hd
    exact hx ((mul_eq_zero.1 hd).resolve_left h.pos.ne')
  -- near the parameter the arc would be on the axis, so all is rest and `x` is extreme
  have hrest : ∀ᶠ u in 𝓝[≠] t, ¬F.OnArc i u := by
    rcases F.eventually_ite_onArc (K := fun _ => True) (K' := fun x => x 1 = 0) (i := i) t
      (fun x h₁ _ _ => eq_true h₁) with hax | hax
    · filter_upwards [hax.filter_mono nhdsWithin_le_nhds,
        ((contDiff_euclidean.1 (L.smooth i) 1).differentiable (by simp) t).hasDerivAt.eventually_ne
          (c := (0 : ℝ)) hy] with u hu hu' harc
      rw [if_pos harc] at hu
      exact hu' (of_eq_true hu)
    · exact absurd hax.self_of_nhds ht
  have hloc : ∀ᶠ u in 𝓝 t, |L.curve i u 0| ≤ F.radius := by
    filter_upwards [eventually_nhdsWithin_iff.1 hrest] with u hu
    by_cases hut : u = t
    · exact hut ▸ hR.le
    · exact F.abs_apply_zero_le (hu hut)
  rcases (abs_eq F.radius_pos.le).1 hR with hs | hs
  · exact hx (IsLocalMax.deriv_eq_zero (hloc.mono fun u hu => by
      change L.curve i t 0 = F.radius at hs
      show L.curve i u 0 ≤ L.curve i t 0
      linarith [le_abs_self (L.curve i u 0)]))
  · exact hx (IsLocalMin.deriv_eq_zero (hloc.mono fun u hu => by
      change L.curve i t 0 = -F.radius at hs
      show L.curve i t 0 ≤ L.curve i u 0
      linarith [neg_abs_le (L.curve i u 0)]))

/-- The parameters of one level on the rest are finitely many in a period. -/
theorem finite_level (i : Fin L.numComponents) (c : ℝ) :
    ((Icc (0 : ℝ) 1 ∩ {t | ¬F.OnArc i t}) ∩ {t | F.levelCoord e i t = c}).Finite := by
  refine (isCompact_Icc.inter_right (F.isClosed_setOf_not_onArc i)).induction_on
    (p := fun U : Set ℝ => (U ∩ {t | F.levelCoord e i t = c}).Finite) (by simp)
    (fun U V hUV hV => hV.subset (inter_subset_inter_left _ hUV))
    (fun U V hU hV => by rw [union_inter_distrib_right]; exact hU.union hV) fun t htK => ?_
  have hev : ∀ᶠ u in 𝓝[≠] t, F.levelCoord e i u ≠ c := by
    by_cases htc : F.levelCoord e i t = c
    swap
    · exact ((F.continuous_levelCoord i).continuousAt.eventually_ne htc).filter_mono
        nhdsWithin_le_nhds
    by_cases hd : deriv (F.levelCoord e i) t = 0
    swap
    · exact (F.hasDerivAt_levelCoord i t).eventually_ne
        ((F.hasDerivAt_levelCoord i t).deriv ▸ hd)
    have hd' : ∀ᶠ u in 𝓝[≠] t, deriv (F.levelCoord e i) u ≠ 0 :=
      (F.hasDerivAt_deriv_levelCoord i t).eventually_ne (by
        rw [← (F.hasDerivAt_deriv_levelCoord i t).deriv]
        exact h.second_ne_zero i t htK.2 hd)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hd')
    refine eventually_nhdsWithin_iff.2
      (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun u hu hne huc => ?_⟩)
    rw [Real.dist_eq, abs_lt] at hu
    rcases (show u ≠ t from hne).lt_or_gt with hlt | hlt
    · obtain ⟨v, hv, hv'⟩ := exists_deriv_eq_zero hlt (F.continuous_levelCoord i).continuousOn
        (huc.trans htc.symm)
      exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]) hv.2.ne hv'
    · obtain ⟨v, hv, hv'⟩ := exists_deriv_eq_zero hlt (F.continuous_levelCoord i).continuousOn
        (htc.trans huc.symm)
      exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]) hv.1.ne' hv'
  obtain ⟨U, hU, hUt⟩ := (eventually_nhdsWithin_iff.1 hev).exists_mem
  refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, (finite_singleton t).subset fun u hu => ?_⟩
  by_contra hut
  exact hUt u hu.1 hut hu.2

/-- Near one level the rest is in windows about the events of the level or far from all of
them in `x`: the windows of every small radius are apart, over the ball, free of other events,
and for a narrow band no other level with an event is in it. -/
theorem eventually_exists_level_window (hL : L.IsGeneric) (c : ℝ) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ η > 0, η ≤ r ∧
      (∀ q q', F.IsLevelEvent e c q → F.IsLevelEvent e c q' → q ≠ q' →
        2 * K * r < |q.1 - q'.1|) ∧
      (∀ q, F.IsLevelEvent e c q → |q.1| + K * r < F.radius ∧
        ∀ c' q', F.IsLevelEvent e c' q' → q' ≠ q → K * r < dist q' q) ∧
      (∀ c' q, F.IsLevelEvent e c' q → c' ≠ c → η < |c' - c|) ∧
      ∀ i t, ¬F.OnArc i t → |F.levelCoord e i t - c| ≤ η →
        (∃ q, F.IsLevelEvent e c q ∧ dist (L.shadow i t) q < r) ∨
          ∀ q, F.IsLevelEvent e c q → K * r < |(L.shadow i t).1 - q.1| := by
  set Q := {q | ∃ c, F.IsLevelEvent e c q}
  set Qc := {q | F.IsLevelEvent e c q}
  have hQ : Q.Finite := h.finite_events hL
  have hQc : Qc.Finite := hQ.subset fun q hq => ⟨c, hq⟩
  set M : Fin L.numComponents → Set ℝ := fun i =>
    (Icc (0 : ℝ) 1 ∩ {t | ¬F.OnArc i t}) ∩ {t | F.levelCoord e i t = c}
  have hx : ∀ i, Continuous fun t => (L.shadow i t).1 := fun i =>
    (contDiff_euclidean.1 (L.smooth i) 0).continuous
  have hK0 : 0 < K := one_pos.trans_le hK
  have hsmall : ∀ {a : ℝ}, 0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ), K * r < a := fun {a} ha =>
    eventually_nhdsWithin_of_eventually_nhds <|
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero K)).eventually
        (eventually_lt_nhds ha)
  -- the radius
  have hrad : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ q ∈ Qc, ∀ q' ∈ Qc, q ≠ q' → 2 * K * r < |q.1 - q'.1|) ∧
      (∀ q ∈ Qc, |q.1| + K * r < F.radius) ∧
      (∀ q ∈ Qc, ∀ q' ∈ Q, q' ≠ q → K * r < dist q' q) ∧
      (∀ i, ∀ t ∈ M i, ∀ q ∈ Qc, L.shadow i t ≠ q → K * r < |(L.shadow i t).1 - q.1|) := by
    refine (hQc.eventually_all.2 fun q hq => hQc.eventually_all.2 fun q' hq' => ?_).and
      ((hQc.eventually_all.2 fun q hq => ?_).and
      ((hQc.eventually_all.2 fun q _ => hQ.eventually_all.2 fun q' _ => ?_).and
      (eventually_all.2 fun i => (h.finite_level i c).eventually_all.2 fun t ht =>
        hQc.eventually_all.2 fun q hq => ?_)))
    · by_cases hqq : q = q'
      · exact .of_forall fun _ hne => absurd hqq hne
      have hx' : q.1 ≠ q'.1 := fun hxx => hqq (Prod.ext hxx ((div_left_inj' F.height_ne_zero).1
        (by simpa [hxx] using hq.level_eq.trans hq'.level_eq.symm)))
      filter_upwards [hsmall (half_pos (abs_pos.2 (sub_ne_zero.2 hx')))] with r hr _
      linarith
    · filter_upwards [hsmall (sub_pos.2 (h.abs_fst_lt hL hq))] with r hr
      linarith
    · by_cases hqq : q' = q
      · exact .of_forall fun _ hne => absurd hqq hne
      filter_upwards [hsmall (dist_pos.2 hqq)] with r hr _ using hr
    · by_cases hqq : L.shadow i t = q
      · exact .of_forall fun _ hne => absurd hqq hne
      have hx' : L.curve i t 0 ≠ q.1 := fun hxx =>
        hqq (F.shadow_eq_of_levelCoord_eq (ht.2.trans hq.level_eq.symm) hxx)
      filter_upwards [hsmall (abs_pos.2 (sub_ne_zero.2 hx'))] with r hr _ using hr
  filter_upwards [hrad, self_mem_nhdsWithin] with r ⟨hsep, hin, hoth, hfar⟩ (hr0 : 0 < r)
  -- the band
  set U : Fin L.numComponents → Set ℝ := fun i =>
    (⋃ q ∈ Qc, {t | dist (L.shadow i t) q < r}) ∪
      ⋂ q ∈ Qc, {t | K * r < |(L.shadow i t).1 - q.1|}
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_biUnion fun q _ => isOpen_lt
      ((L.contDiff_shadow_infty i).continuous.dist continuous_const) continuous_const).union
    (hQc.isOpen_biInter fun q _ => isOpen_lt continuous_const ((hx i).sub continuous_const).abs)
  have hlevel : ∀ i, ∀ t ∈ (Icc (0 : ℝ) 1 ∩ {t | ¬F.OnArc i t}) \ U i,
      0 < |F.levelCoord e i t - c| := by
    rintro i t ⟨ht, htU⟩
    refine abs_pos.2 (sub_ne_zero.2 fun htc => htU ?_)
    by_cases hq : L.shadow i t ∈ Qc
    · exact .inl (mem_iUnion₂.2 ⟨_, hq, by simpa using hr0⟩)
    · exact .inr (mem_iInter₂.2 fun q hq' => hfar i t ⟨ht, htc⟩ q hq' fun he => hq (he ▸ hq'))
  obtain ⟨η, hη0, hηr, hηlev, hηU⟩ : ∃ η, 0 < η ∧ η < r ∧
      (∀ c' ∈ {c | ∃ q, F.IsLevelEvent e c q}, c' ≠ c → η < |c' - c|) ∧
      (∀ i, ∀ t ∈ (Icc (0 : ℝ) 1 ∩ {t | ¬F.OnArc i t}) \ U i,
        η < |F.levelCoord e i t - c|) := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr0)).and
      (((h.finite_eventLevels hL).eventually_all.2 fun c' _ => ?_).and
      (eventually_all.2 fun i => ?_))))
    · by_cases hcc : c' = c
      · exact .of_forall fun _ hne => absurd hcc hne
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds
        (abs_pos.2 (sub_ne_zero.2 hcc)))] with η hη _ using hη
    · obtain ⟨m, hm, hle⟩ := ((isCompact_Icc.inter_right (F.isClosed_setOf_not_onArc i)).diff
        (hU i)).exists_forall_le' (a := (0 : ℝ))
        ((F.continuous_levelCoord i).sub continuous_const).abs.continuousOn (hlevel i)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hm)]
        with η hη t ht using hη.trans_le (hle t ht)
  refine ⟨η, hη0, hηr.le, fun q q' hq hq' => hsep q hq q' hq',
    fun q hq => ⟨hin q hq, fun c' q' hq' => hoth q hq q' ⟨c', hq'⟩⟩,
    fun c' q hq => hηlev c' ⟨q, hq⟩, fun i t ht htη => ?_⟩
  set k : ℤ := -⌊t⌋ with hk
  have htU : t + (k : ℝ) ∈ U i := by
    by_contra hn
    have := hηU i _ ⟨⟨Ico_subset_Icc_self (by simp [hk, ← sub_eq_add_neg, Int.fract_lt_one]),
      fun harc => ht ((F.onArc_add_int i t k).1 harc)⟩, hn⟩
    rw [levelCoord_add_int] at this
    exact this.not_ge htη
  rcases htU with hw | hw
  · obtain ⟨q, hq, hlt⟩ := mem_iUnion₂.1 hw
    exact .inl ⟨q, hq, by simpa [shadow_add_int] using hlt⟩
  · exact .inr fun q hq => by simpa [shadow_add_int] using mem_iInter₂.1 hw q hq

/-- For small radii a point of the level in the window of an event is that event. -/
theorem eventually_eq_of_level (hL : L.IsGeneric) (c K : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q, F.IsLevelEvent e c q → ∀ i t, ¬F.OnArc i t →
      F.levelCoord e i t = c → |L.curve i t 0 - q.1| ≤ K * r → L.shadow i t = q := by
  have hQc : {q | F.IsLevelEvent e c q}.Finite :=
    (h.finite_events hL).subset fun q hq => ⟨c, hq⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ {q | F.IsLevelEvent e c q}, ∀ i,
      ∀ t ∈ (Icc (0 : ℝ) 1 ∩ {t | ¬F.OnArc i t}) ∩ {t | F.levelCoord e i t = c},
        |L.curve i t 0 - q.1| ≤ K * r → L.shadow i t = q := by
    refine hQc.eventually_all.2 fun q hq => eventually_all.2 fun i =>
      (h.finite_level i c).eventually_all.2 fun t ht => ?_
    by_cases hqt : L.shadow i t = q
    · exact .of_forall fun _ _ => hqt
    have hx : L.curve i t 0 ≠ q.1 := fun hxx =>
      hqt (F.shadow_eq_of_levelCoord_eq (ht.2.trans hq.level_eq.symm) hxx)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero K)).eventually
        (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hx))))] with r hr hle
    exact absurd hle (not_le.2 hr)
  filter_upwards [hev] with r hr q hq i t ht hlev hx
  rw [← L.shadow_add_int i t (-⌊t⌋)]
  refine hr q hq i _ ⟨⟨Ico_subset_Icc_self (by simp [← sub_eq_add_neg, Int.fract_lt_one]),
    fun harc => ht ((F.onArc_add_int i t _).1 harc)⟩, (F.levelCoord_add_int i t _).trans hlev⟩ ?_
  rwa [curve_add_int]

end IsSweepSlope

end Canon.Link.FarArc

end
