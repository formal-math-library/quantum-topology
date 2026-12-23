/-
The cuts on the marked pieces and the finitely many crossings up to linking.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Bands
import Canon.Lemmas.Surface.FlatCover.Entire

/-!
# Cuts

A horizontal ray from a marked point runs to its first marked point or into a special point.  A
point of a marked piece off the short set is a cut on one of its sides when no band starts there;
then the ray on that side ends at an endpoint or at a special point, and so there are at most as
many cuts as germs of horizontal prongs and directions at the endpoints.  Between two cuts a band
runs along the side, so all crossings fall into boundedly many linking classes.

* `StandardForms.CurveGraph.StartsAt`, `Starts`, `IsCut`.
* `StandardForms.CurveGraph.exists_first_event`, `exists_event_of_not_starts`,
  `ncard_cuts_le`, `exists_band_between`, `exists_crossing_reps`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {f f' : ℂ → X} {g v : ℝ → X} {a a' r : ℝ} {J J' : Set ℝ} {σ σ' : ℤˣ}

/-- A band whose side `0` runs along a vertical prong in the given sense from the parameter `r`. -/
def StartsAt (D : FlatCover G X) (v : ℝ → X) (σ : ℤˣ) (r : ℝ) (f : ℂ → X) (a : ℝ) (J : Set ℝ) :
    Prop :=
  IsBand D f a J ∧ (0 : ℝ) ∈ J ∧
    ∀ y ∈ J, 0 < r + ((σ : ℤ) : ℝ) * y ∧ f ⟨0, y⟩ = v (r + ((σ : ℤ) : ℝ) * y)

/-- A band starts at the parameter of the prong on the given side. -/
def Starts (D : FlatCover G X) (v : ℝ → X) (σ : ℤˣ) (r : ℝ) : Prop :=
  ∃ f a J, StartsAt D v σ r f a J

/-- A marked point off the short set without a band on the given side. -/
def IsCut (D : FlatCover G X) (v : ℝ → X) (σ : ℤˣ) (r : ℝ) : Prop :=
  0 < r ∧ v r ∈ marked D ∧ v r ∉ shortSet D ∧ ¬ Starts D v σ r

/-- A band starts at the nearby parameters. -/
theorem startsAt_shift (h : StartsAt D v σ r f a J) {b : ℝ} (hb : b ∈ J) :
    StartsAt D v σ (r + ((σ : ℤ) : ℝ) * b) (fun z => f (z + ⟨0, b⟩)) a ((· + b) ⁻¹' J) := by
  refine ⟨isBand_shift h.1 b, by simpa using hb, fun y hy => ?_⟩
  have e : (⟨0, y⟩ : ℂ) + ⟨0, b⟩ = ⟨0, y + b⟩ := Complex.ext (by simp) (by simp)
  obtain ⟨h1, h2⟩ := h.2.2 (y + b) hy
  simp only [e, h2]
  exact ⟨by linarith, congrArg v (by ring)⟩

variable [T2Space X]

/-- A marked point of a prong is at most at the endpoint. -/
theorem mem_marked_iff_le (hns : D.rotate.NoSaddle) (hv : IsVProng D v) {e t : ℝ} (he : 0 < e)
    (hes : v e ∈ shortSet D) (hfirst : ∀ s ∈ Ioo 0 e, v s ∉ shortSet D) (ht : 0 < t) :
    v t ∈ marked D ↔ t ≤ e := by
  rw [vprong_mem_marked hns hv ht]
  exact ⟨fun h => le_of_not_gt fun hlt => h e ⟨he, hlt⟩ hes,
    fun h s hs => hfirst s ⟨hs.1, hs.2.trans_le h⟩⟩

/-- A marked point off the short set is before the endpoint, and conversely. -/
theorem marked_notMem_short_iff (hns : D.rotate.NoSaddle) (hv : IsVProng D v) {e t : ℝ}
    (he : 0 < e) (hes : v e ∈ shortSet D) (hfirst : ∀ s ∈ Ioo 0 e, v s ∉ shortSet D) (ht : 0 < t) :
    (v t ∈ marked D ∧ v t ∉ shortSet D) ↔ t < e := by
  rw [mem_marked_iff_le hns hv he hes hfirst ht]
  exact ⟨fun h => h.1.lt_of_ne fun e' => h.2 (e' ▸ hes),
    fun h => ⟨h.le, hfirst t ⟨ht, h⟩⟩⟩

/-- A natural map around a point of a vertical prong with the prong as its imaginary axis. -/
theorem exists_side_map (hv : IsVProng D v) (hr : 0 < r) (σ : ℤˣ) :
    ∃ F : ℂ → X, ∃ ε > 0, IsNatural D.charts F (Metric.ball 0 ε) ∧
      ∀ y : ℝ, |y| < ε → 0 < r + ((σ : ℤ) : ℝ) * y ∧ F ⟨0, y⟩ = v (r + ((σ : ℤ) : ℝ) * y) := by
  obtain ⟨δ, hδ, F, hF, hFv⟩ := (hv.1.mono (s' := Icc (r / 2) (2 * r)) fun t ht =>
    (half_pos hr).trans_le ht.1).exists_strip (by linarith)
  refine ⟨fun z => F (((σ : ℤ) : ℂ) * z + (r : ℂ) * I), min δ (r / 2), lt_min hδ (half_pos hr),
    hF.comp_affine σ _ fun z hz => ?_, fun y hy => ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hz
    have h1 := (abs_re_le_norm z).trans_lt hz.1
    have h2 := abs_lt.1 ((abs_im_le_norm z).trans_lt hz.2)
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [le_abs_self z.re, neg_abs_le z.re]
  · rw [lt_min_iff] at hy
    have h2 := abs_lt.1 hy.2
    have e : ((σ : ℤ) : ℂ) * ⟨0, y⟩ + (r : ℂ) * I = ((r + ((σ : ℤ) : ℝ) * y : ℝ) : ℂ) * I :=
      Complex.ext (by simp) (by simp; ring)
    have hmem : r + ((σ : ℤ) : ℝ) * y ∈ Icc (r / 2) (2 * r) := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> constructor <;> push_cast <;> linarith
    simp only [e]
    exact ⟨(half_pos hr).trans_le hmem.1, hFv _ hmem⟩

/-- The side of a prong is determined by a horizontal line on it. -/
theorem side_unique (hns : D.rotate.NoSaddle) (hv : IsVProng D v) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε)
    (hf : IsNatural D.charts f (Metric.ball 0 ε ∩ {z | 0 ≤ z.re}))
    (hf' : IsNatural D.charts f' (Metric.ball 0 ε ∩ {z | 0 ≤ z.re}))
    (hfv : ∀ᶠ y : ℝ in 𝓝 0, f ⟨0, y⟩ = v (r + ((σ : ℤ) : ℝ) * y))
    (hfv' : ∀ᶠ y : ℝ in 𝓝 0, f' ⟨0, y⟩ = v (r + ((σ' : ℤ) : ℝ) * y))
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, f x = f' x) : σ = σ' := by
  have hEq : EqOn f f' (Metric.ball 0 ε ∩ {z | 0 ≤ z.re}) := by
    refine eqOn_of_line hf hf' ((convex_ball _ _).inter (convex_halfSpace_re_ge _)).isPreconnected
      ⟨Metric.mem_ball_self hε, le_rfl (a := (0 : ℝ))⟩ ?_
    filter_upwards [he, Ioo_mem_nhdsGT hε] with x hx hx'
    rw [zero_add]
    exact ⟨⟨by simpa [abs_of_pos hx'.1] using hx'.2,
      show (0 : ℝ) ≤ (x : ℂ).re by simpa using hx'.1.le⟩,
      hx⟩
  obtain ⟨y, ⟨⟨h1, h2⟩, hy⟩, hy0⟩ := (((hfv.and hfv').and
    (Ioo_mem_nhds (neg_lt_zero.2 (lt_min hε hr)) (lt_min hε hr))).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and eventually_mem_nhdsWithin |>.exists
  have habs := abs_lt.2 hy
  rw [lt_min_iff] at habs
  have hm : (⟨0, y⟩ : ℂ) ∈ Metric.ball 0 ε ∩ {z | 0 ≤ z.re} := by
    refine ⟨?_, le_rfl (a := (0 : ℝ))⟩
    rw [Metric.mem_ball, dist_zero_right,
      show (⟨0, y⟩ : ℂ) = (y : ℂ) * I from Complex.ext (by simp) (by simp)]
    simpa using habs.1
  have h := abs_lt.1 habs.2
  have hpar := (vprong_eqOn_of_meet hns hv hv
    (show 0 < r + ((σ : ℤ) : ℝ) * y by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> linarith)
    (show 0 < r + ((σ' : ℤ) : ℝ) * y by
      rcases Int.units_eq_one_or σ' with rfl | rfl <;> push_cast <;> linarith)
    (by rw [← h1, ← h2, hEq hm])).1
  have := mul_right_cancel₀ hy0 (add_left_cancel hpar)
  exact Units.ext (by exact_mod_cast this)

/-- **Bands starting at one point on one side have one line there.** -/
theorem startsAt_unique (h : StartsAt D v σ r f a J) (h' : StartsAt D v σ r f' a' J') :
    a = a' ∧ ∀ x ∈ Icc 0 a, f ⟨x, 0⟩ = f' ⟨x, 0⟩ := by
  suffices key : ∀ (f f' : ℂ → X) a a' J J', StartsAt D v σ r f a J →
      StartsAt D v σ r f' a' J' → a ≤ a' → a = a' ∧ ∀ x ∈ Icc 0 a, f ⟨x, 0⟩ = f' ⟨x, 0⟩ by
    rcases le_total a a' with hle | hle
    · exact key f f' a a' J J' h h' hle
    · obtain ⟨rfl, h2⟩ := key f' f a' a J' J h' h hle
      exact ⟨rfl, fun x hx => (h2 x hx).symm⟩
  intro f f' a a' J J' h h' hle
  obtain ⟨⟨ha, hJ, hJc, hf, hm⟩, h0, hv⟩ := h
  obtain ⟨⟨ha', hJ', hJc', hf', hm'⟩, h0', hv'⟩ := h'
  have hS : IsPreconnected (Icc 0 a ×ℂ (J ∩ J')) :=
    (((convex_Icc (0 : ℝ) a).linear_preimage reLm).inter
      ((hJc.ordConnected.inter hJc'.ordConnected).convex.linear_preimage imLm)).isPreconnected
  have hz : (⟨0, 0⟩ : ℂ) ∈ Icc 0 a ×ℂ (J ∩ J') := ⟨⟨le_rfl, ha.le⟩, h0, h0'⟩
  have n1 := hf.mono (V := Icc 0 a ×ℂ (J ∩ J')) fun u hu => ⟨hu.1, hu.2.1⟩
  have n2 := hf'.mono (V := Icc 0 a ×ℂ (J ∩ J')) fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hle⟩, hu.2.2⟩
  have hEq : EqOn f f' (Icc 0 a ×ℂ (J ∩ J')) := by
    refine D.eqOn_of_eventuallyEq n1 n2 hS hz (D.eventuallyEq_of_frequently n1 n2 hz ?_)
    have hev : ∀ᶠ y : ℝ in 𝓝[≠] 0, y ∈ J ∩ J' :=
      mem_nhdsWithin_of_mem_nhds ((hJ.inter hJ').mem_nhds ⟨h0, h0'⟩)
    have hlim : Tendsto (fun y : ℝ => (⟨0, y⟩ : ℂ)) (𝓝[≠] 0)
        (𝓝[(Icc 0 a ×ℂ (J ∩ J')) \ {⟨0, 0⟩}] ⟨0, 0⟩) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hev, self_mem_nhdsWithin] with y hy hy0
      exact ⟨⟨⟨le_rfl, ha.le⟩, hy⟩, fun e => hy0 (congrArg im e)⟩
    exact hlim.frequently (hev.mono fun y hy =>
      (hv y hy.1).2.trans (hv' y hy.2).2.symm).frequently
  have hline : ∀ x ∈ Icc 0 a, f ⟨x, 0⟩ = f' ⟨x, 0⟩ := fun x hx => hEq ⟨hx, h0, h0'⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨rfl, hline⟩
  · exact absurd (hline a (right_mem_Icc.2 ha.le) ▸ (hm 0 h0).2.1)
      ((hm' 0 h0').2.2 a ⟨ha, hlt⟩)

/-- A crossing starting on a prong starts a band on one of its sides. -/
theorem exists_startsAt_of_linked (h : Linked D g g a) (hv : IsVProng D v) (hr : 0 < r)
    (e : g 0 = v r) :
    ∃ σ f J, StartsAt D v σ r f a J ∧ ∀ x ∈ Icc 0 a, f ⟨x, 0⟩ = g x := by
  obtain ⟨f, J, hf, ⟨y, hy, hl⟩, -⟩ := h
  obtain ⟨F, K, hF, ⟨w, hw, hwe⟩, -⟩ := exists_band_align hf hy hl
  have hF' := isBand_shift hF w
  have ez : ∀ x : ℝ, (⟨x, 0⟩ : ℂ) + ⟨0, w⟩ = ⟨x, w⟩ := fun x => Complex.ext (by simp) (by simp)
  have h0 : (0 : ℝ) ∈ (· + w) ⁻¹' K := by simpa using hw
  obtain ⟨σ, hσ⟩ := vprong_reparam hv (band_vline hF'.2.2.2.1 (left_mem_Icc.2 hF.1.le))
    hF'.2.2.1 h0 hr (by simp only [ez]; rw [hwe 0 (left_mem_Icc.2 hF.1.le), e])
  refine ⟨σ, _, _, ⟨hF', h0, fun y hy => ?_⟩, fun x hx => by simp only [ez]; exact hwe x hx⟩
  obtain ⟨h1, h2⟩ := hσ y hy
  rw [show ((σ : ℤ) : ℝ) * (y - 0) + r = r + ((σ : ℤ) : ℝ) * y by ring] at h1 h2
  exact ⟨h1, h2⟩

/-- **A band runs along a side between two cuts.** -/
theorem exists_band_between {r' : ℝ} (hle : r ≤ r') (h : ∀ t ∈ Icc r r', Starts D v σ t) :
    ∃ f a J, StartsAt D v σ r f a J ∧ ((σ : ℤ) : ℝ) * (r' - r) ∈ J := by
  have hσ2 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine isPreconnected_Icc.induction₂
    (fun x y => ∃ f a J, StartsAt D v σ x f a J ∧ ((σ : ℤ) : ℝ) * (y - x) ∈ J) (fun x hx => ?_)
    ?_ ?_ (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
  · obtain ⟨f, a, J, hf⟩ := h x hx
    have hlim : Tendsto (fun y => ((σ : ℤ) : ℝ) * (y - x)) (𝓝[Icc r r'] x) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) x 0 (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (hf.1.2.1.mem_nhds hf.2.1)] with y hy
    exact ⟨f, a, J, hf, hy⟩
  · rintro x y z - - - ⟨f, a, J, hf, hy⟩ ⟨f', a', J', hf', hz⟩
    set b := ((σ : ℤ) : ℝ) * (y - x) with hbdef
    have hxb : x + ((σ : ℤ) : ℝ) * b = y := by
      rw [hbdef]; linear_combination (y - x) * hσ2
    obtain ⟨rfl, hline⟩ := startsAt_unique (hxb ▸ startsAt_shift hf hy) hf'
    have hf₁ := isBand_shift hf'.1 (-b)
    have hb' : b ∈ (· + -b) ⁻¹' J' := by simpa using hf'.2.1
    obtain ⟨F, hF, hFf, hFf'⟩ := exists_rect_glue hf.1.1 hf.1.2.1 hf₁.2.1 hf.1.2.2.1 hf₁.2.2.1
      hf.1.2.2.2.1 hf₁.2.2.2.1 hy hb' fun u hu => by
        rw [show (⟨u, b⟩ : ℂ) + ⟨0, -b⟩ = ⟨u, 0⟩ from Complex.ext (by simp) (by simp),
          ← hline u hu]
        congr 1
        exact Complex.ext (by simp) (by simp)
    have h0 := left_mem_Icc.2 hf.1.1.le
    have ha := right_mem_Icc.2 hf.1.1.le
    refine ⟨F, a, _, ⟨⟨hf.1.1, hf.1.2.1.union hf₁.2.1, hf.1.2.2.1.union b hy hb' hf₁.2.2.1, hF,
      ?_⟩, Or.inl hf.2.1, ?_⟩, Or.inr ?_⟩
    · rintro u (hu | hu)
      · rw [hFf ⟨h0, hu⟩, hFf ⟨ha, hu⟩]
        refine ⟨(hf.1.2.2.2.2 u hu).1, (hf.1.2.2.2.2 u hu).2.1, fun p hp => ?_⟩
        rw [hFf ⟨Ioo_subset_Icc_self hp, hu⟩]
        exact (hf.1.2.2.2.2 u hu).2.2 p hp
      · rw [hFf' ⟨h0, hu⟩, hFf' ⟨ha, hu⟩]
        refine ⟨(hf₁.2.2.2.2 u hu).1, (hf₁.2.2.2.2 u hu).2.1, fun p hp => ?_⟩
        rw [hFf' ⟨Ioo_subset_Icc_self hp, hu⟩]
        exact (hf₁.2.2.2.2 u hu).2.2 p hp
    · rintro u (hu | hu)
      · rw [hFf ⟨h0, hu⟩]
        exact hf.2.2 u hu
      · rw [hFf' ⟨h0, hu⟩]
        obtain ⟨p1, p2⟩ := hf'.2.2 (u + -b) hu
        have e : y + ((σ : ℤ) : ℝ) * (u + -b) = x + ((σ : ℤ) : ℝ) * u := by
          linear_combination -hxb
        rw [e] at p1 p2
        refine ⟨p1, ?_⟩
        show f' _ = _
        rw [show (⟨0, u⟩ : ℂ) + ⟨0, -b⟩ = ⟨0, u + -b⟩ from Complex.ext (by simp) (by simp)]
        exact p2
    · show ((σ : ℤ) : ℝ) * (z - x) + -b ∈ J'
      convert hz using 1
      rw [hbdef]; ring
  · rintro x y - - ⟨f, a, J, hf, hy⟩
    refine ⟨fun z => f (z + ⟨0, ((σ : ℤ) : ℝ) * (y - x)⟩), a,
      (· + ((σ : ℤ) : ℝ) * (y - x)) ⁻¹' J, ?_, ?_⟩
    · have := startsAt_shift hf hy
      rwa [show x + ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * (y - x)) = y by
        linear_combination (y - x) * hσ2] at this
    · show ((σ : ℤ) : ℝ) * (x - y) + ((σ : ℤ) : ℝ) * (y - x) ∈ J
      convert hf.2.1 using 1
      ring

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special]
  {κ κ' : Type*} [Finite κ] [Finite κ'] {rp : κ → ℝ → X} {w : κ' → ℝ → X}

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Every long horizontal segment meets the marked set off the short set.** -/
theorem exists_long_hit (P : D.IsIrreducible) (hr : IsProngBasis D rp) :
    ∃ H > 0, ∀ g, D.IsHSeg g (Icc 0 H) → ∃ s ∈ Icc 0 H, g s ∈ marked D ∧ g s ∉ shortSet D := by
  obtain ⟨q⟩ := ‹Nonempty D.Special›
  obtain ⟨p, hp, hpq⟩ := exists_prong (D := D.rotate) P.noSaddle_rotate q 0
  have hv : IsVProng D p := isVProng_iff_rotate.2 ⟨hp, q, 0, by
    filter_upwards [Ioo_mem_nhdsGT D.rotate.radius_pos] with t ht using hpq t ht⟩
  obtain ⟨η, hη, hstart⟩ := exists_short_disjoint_start P hr
  obtain ⟨H, hH, hmin⟩ := P.isMinimal (η / 2) (half_pos hη)
  refine ⟨H, hH, fun g hg => ?_⟩
  obtain ⟨γ, s, hs, t, ht, e⟩ := hmin g (fun t => p (t + η / 4)) hg
    (hv.1.comp_add_const _ fun t ht => show 0 < t + η / 4 by linarith [ht.1])
  have hpos : 0 < t + η / 4 := by linarith [ht.1]
  refine ⟨s, hs, ?_, ?_⟩ <;> rw [e]
  · exact smul_mem_marked.2 ⟨p, hv, _, hpos, rfl,
      fun u hu => hstart p hv u ⟨hu.1, by linarith [hu.2, ht.2]⟩⟩
  · exact fun h => hstart p hv _ ⟨hpos, by linarith [ht.2]⟩ (smul_mem_shortSet.1 h)

/-- **A ray runs to its first marked point or into a special point.** -/
theorem exists_first_event (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) {U : Set ℂ} (hU : IsOpen U) (hF : IsNatural D.charts f U)
    {c : ℂ} (hc : c ∈ U) :
    ∃ h L, 0 < L ∧ D.IsHSeg h (Ico 0 L) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => f (x + c)) ∧
      (∀ x ∈ Ioo 0 L, h x ∉ marked D) ∧
      ((D.IsHSeg h (Icc 0 L) ∧ h L ∈ marked D) ∨
        ∃ q j, ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u) := by
  have first : ∀ (h : ℝ → X) (T : ℝ), D.IsHSeg h (Icc 0 T) →
      (h =ᶠ[𝓝[≥] 0] fun x : ℝ => f (x + c)) → ∀ s ∈ Ioc 0 T, h s ∈ marked D →
      ∃ h L, 0 < L ∧ D.IsHSeg h (Ico 0 L) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => f (x + c)) ∧
      (∀ x ∈ Ioo 0 L, h x ∉ marked D) ∧
      ((D.IsHSeg h (Icc 0 L) ∧ h L ∈ marked D) ∨
        ∃ q j, ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u) :=
    fun h T hh hst s hs hm => by
    obtain ⟨L, ⟨⟨hL, hLm⟩, hL0⟩, hmin⟩ := exists_min_image
      ({u ∈ Icc 0 T | h u ∈ marked D} ∩ Ioi 0) id
      ((finite_marked_inter P hw hh).subset inter_subset_left) ⟨s, ⟨⟨hs.1.le, hs.2⟩, hm⟩, hs.1⟩
    refine ⟨h, L, hL0, hh.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hL.2)), hst,
      fun x hx hxm => ?_, Or.inl ⟨hh.mono (Icc_subset_Icc_right hL.2), hLm⟩⟩
    exact (hmin x ⟨⟨⟨hx.1.le, hx.2.le.trans hL.2⟩, hxm⟩, hx.1⟩).not_gt hx.2
  obtain ⟨H, hH, hlong⟩ := exists_long_hit P hr
  rcases exists_ray hU hF hc with ⟨h, hh, hst⟩ | ⟨L, hL, h, hh, hst, q, j, hgerm⟩
  · obtain ⟨s, hs, hm, -⟩ := hlong (fun x => h (x + 1))
      (hh.comp_add_const 1 fun x hx => show 0 ≤ x + 1 by linarith [hx.1])
    exact first h (H + 1) (hh.mono Icc_subset_Ici_self) hst (s + 1)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hm
  · by_cases hex : ∃ s ∈ Ioo 0 L, h s ∈ marked D
    · obtain ⟨s, hs, hm⟩ := hex
      exact first h s (hh.mono fun u hu => ⟨hu.1, hu.2.trans_lt hs.2⟩) hst s ⟨hs.1, le_rfl⟩ hm
    · push Not at hex
      exact ⟨h, L, hL, hh, hst, hex, Or.inr ⟨q, j, hgerm⟩⟩

/-- **The ray from a cut ends at an endpoint or at a special point.** -/
theorem exists_event_of_not_starts (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hv : IsVProng D v) (hcut : IsCut D v σ r) {ε : ℝ} (hε : 0 < ε)
    (hF : IsNatural D.charts f (Metric.ball 0 ε))
    (hFv : ∀ y : ℝ, |y| < ε → f ⟨0, y⟩ = v (r + ((σ : ℤ) : ℝ) * y)) :
    ∃ h L, 0 < L ∧ D.IsHSeg h (Ico 0 L) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => f x) ∧
      (∀ x ∈ Ioo 0 L, h x ∉ marked D) ∧
      ((D.IsHSeg h (Icc 0 L) ∧ h L ∈ marked D ∧ h L ∈ shortSet D) ∨
        ∃ q j, ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u) := by
  obtain ⟨hr0, hm0, hs0, hno⟩ := hcut
  obtain ⟨h, L, hL, hh, hst, hi, hev⟩ :=
    exists_first_event P hr hw Metric.isOpen_ball hF (Metric.mem_ball_self hε)
  simp only [add_zero] at hst
  refine ⟨h, L, hL, hh, hst, hi, hev.imp_left fun ⟨hI, hm⟩ => ⟨hI, hm, not_not.1 fun hs => hno ?_⟩⟩
  have h0 : h 0 = v r := by
    rw [hst.self_of_nhdsWithin self_mem_Ici]
    simpa [show (((0 : ℝ) : ℂ)) = ⟨0, 0⟩ from rfl] using hFv 0 (by simpa using hε)
  obtain ⟨σ', F', J, hF', hline⟩ := exists_startsAt_of_linked
    (linked_of_segment P hr hw hL hI (h0 ▸ hm0) hm (h0 ▸ hs0) hs hi) hv hr0 h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF'.1.2.1 0 hF'.2.1
  set ε' := min (min ε δ) L
  have hε' : 0 < ε' := lt_min (lt_min hε hδ) hL
  obtain rfl : σ = σ' := by
    refine side_unique P.noSaddle_rotate hv hr0 hε' (hF.mono fun z hz =>
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz.1)
      (hF'.1.2.2.2.1.mono fun z hz => ?_)
      (Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.2 hε) hε) fun y hy =>
        hFv y (abs_lt.2 hy))
      (Filter.mem_of_superset (hF'.1.2.1.mem_nhds hF'.2.1) fun y hy => (hF'.2.2 y hy).2) ?_
    · have hn := hz.1
      rw [Metric.mem_ball, dist_zero_right, lt_min_iff, lt_min_iff] at hn
      exact ⟨⟨hz.2, (re_le_norm z).trans hn.2.le⟩,
        hball (by simpa using (abs_im_le_norm z).trans_lt hn.1.2)⟩
    · filter_upwards [hst.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
        Ioo_mem_nhdsGT hL] with x hx hx'
      rw [← hx, ← hline x (Ioo_subset_Icc_self hx')]
      rfl
  exact ⟨F', L, J, hF'⟩

/-- **The cuts inject into the germs and the directions at endpoints.** -/
theorem exists_injective_key (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) :
    ∃ key : {p : κ' × ℤˣ × ℝ // IsCut D (w p.1) p.2.1 p.2.2} → κ ⊕ κ' × ℤˣ,
      Function.Injective key := by
  classical
  have hwv : ∀ k, IsVProng D (w k) := fun k => isVProng_iff_rotate.2 (hw.1 k)
  choose e he hes hem hfirst using fun k => exists_endpoint P hr (hwv k)
  choose E εE hεE hE hEv using fun k => exists_side_map (hwv k) (he k) 1
  let ρ : κ ⊕ κ' × ℤˣ → ℝ → X :=
    Sum.elim rp fun p u => E p.1 (((p.2 : ℤ) : ℂ) * u)
  have hev : ∀ p : {p : κ' × ℤˣ × ℝ // IsCut D (w p.1) p.2.1 p.2.2},
      ∃ (k : κ ⊕ κ' × ℤˣ) (F : ℂ → X) (ε : ℝ) (h : ℝ → X) (L : ℝ) (γ : G), 0 < ε ∧
        IsNatural D.charts F (Metric.ball 0 ε) ∧
        (∀ y : ℝ, |y| < ε → F ⟨0, y⟩ = w p.1.1 (p.1.2.2 + ((p.1.2.1 : ℤ) : ℝ) * y)) ∧
        0 < L ∧ D.IsHSeg h (Ico 0 L) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => F x) ∧
        (∀ x ∈ Ioo 0 L, h x ∉ marked D) ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = γ • ρ k u := by
    rintro ⟨⟨i, σ, t⟩, hcut⟩
    obtain ⟨F, ε, hε, hF, hFv⟩ := exists_side_map (hwv i) hcut.1 σ
    obtain ⟨h, L, hL, hh, hst, hi, hend⟩ :=
      exists_event_of_not_starts P hr hw (hwv i) hcut hε hF fun y hy => (hFv y hy).2
    rcases hend with ⟨hI, hm, hs⟩ | ⟨q, j, hgerm⟩
    · obtain ⟨v', hv', t', ht', e', hfirst'⟩ := hm
      obtain ⟨⟨k, γ⟩, hk⟩ := exists_rep hw (isVProng_iff_rotate.1 hv')
      have ht'e : t' = e k := by
        refine le_antisymm (le_of_not_gt fun hlt => hfirst' (e k) ⟨he k, hlt⟩ ?_)
          (le_of_not_gt fun hlt => ?_)
        · rw [hk (e k) (he k)]
          exact smul_mem_shortSet.2 (hes k)
        · refine hfirst k t' ⟨ht', hlt⟩ ((smul_mem_shortSet (γ := γ)).1 ?_)
          rw [← hk t' ht', e']
          exact hs
      obtain ⟨τ, hτ⟩ := hI.exists_line_eq (right_mem_Icc.2 hL.le) (D.natural_smul (hE k) γ)
        (Metric.mem_ball_self (hεE k))
        ((Continuous.tendsto' (by fun_prop) 0 0 (by simp) : Tendsto (fun r : ℝ => (0 : ℂ) + r)
          (𝓝 0) (𝓝 0)).eventually (Metric.ball_mem_nhds _ (hεE k)))
        (by rw [← e', hk t' ht', ht'e, show (0 : ℂ) = ⟨0, 0⟩ from rfl,
          (hEv k 0 (by simpa using hεE k)).2]; simp)
      refine ⟨Sum.inr (k, -τ), F, ε, h, L, γ, hε, hF, fun y hy => (hFv y hy).2, hL, hh, hst, hi,
        ?_⟩
      have hlim : Tendsto (fun u => L - u) (𝓝[>] 0) (𝓝[Icc 0 L] L) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Continuous.tendsto' (by fun_prop) 0 L (by simp)).mono_left nhdsWithin_le_nhds)
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hL) fun u hu =>
            ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      filter_upwards [hlim.eventually hτ] with u hu
      rw [hu]
      simp only [ρ, Sum.elim_inr]
      congr 2
      push_cast
      ring
    · obtain ⟨p, hp, hpq⟩ := exists_prong P.noSaddle q j
      obtain ⟨⟨k, γ⟩, hk⟩ := exists_rep hr (h := p) ⟨hp, q, j, by
        filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with u hu using hpq u hu⟩
      refine ⟨Sum.inl k, F, ε, h, L, γ, hε, hF, fun y hy => (hFv y hy).2, hL, hh, hst, hi, ?_⟩
      filter_upwards [hgerm, Ioo_mem_nhdsGT D.radius_pos] with u hu hu'
      rw [hu, ← hpq u hu']
      exact hk u hu'.1
  choose key F ε h L γ hε hF hFv hL hh hst hi hkey using hev
  have h0 : ∀ p, h p 0 = w p.1.1 p.1.2.2 := fun p => by
    rw [(hst p).self_of_nhdsWithin self_mem_Ici]
    simpa [show (((0 : ℝ) : ℂ)) = ⟨0, 0⟩ from rfl] using hFv p 0 (by simpa using hε p)
  refine ⟨key, fun p p' hpp => ?_⟩
  -- the reversed segments of two cuts with one key are translates
  have hrev : ∀ p (δ : G) m, 0 < m → m ≤ L p →
      D.IsHSeg (fun u => δ • h p (L p - u)) (Ioc 0 m) := fun p δ m _ hmL =>
    ((hh p).comp_const_sub (L p) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩).smul δ
  have hEq : ∀ m, 0 < m → m ≤ L p → m ≤ L p' →
      EqOn (fun u => (γ p)⁻¹ • h p (L p - u)) (fun u => (γ p')⁻¹ • h p' (L p' - u)) (Ioc 0 m) := by
    intro m hm hm₁ hm₂
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (((hkey p).and (hkey p')).and (Ioo_mem_nhdsGT hm))
    refine (hrev p _ m hm hm₁).eqOn (hrev p' _ m hm hm₂) isPreconnected_Ioc (t := u / 2) ?_ ?_
    · exact Ioo_subset_Ioc_self (hsub ⟨half_pos hu, half_lt_self hu⟩).2
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (half_pos hu) (half_lt_self hu))]
        with x hx
      obtain ⟨⟨h1, h2⟩, -⟩ := hsub hx
      simp only [h1, h2, hpp, inv_smul_smul]
  have hLeq : L p = L p' := by
    rcases lt_trichotomy (L p) (L p') with hlt | he' | hlt
    · have := hEq (L p) (hL p) le_rfl hlt.le ⟨hL p, le_rfl⟩
      simp only [sub_self, h0] at this
      refine absurd ?_ (hi p' (L p' - L p) ⟨by linarith, by linarith [hL p]⟩)
      rw [← smul_mem_marked (γ := (γ p')⁻¹), ← this, smul_mem_marked]
      exact p.2.2.1
    · exact he'
    · have := hEq (L p') (hL p') hlt.le le_rfl ⟨hL p', le_rfl⟩
      simp only [sub_self, h0] at this
      refine absurd ?_ (hi p (L p - L p') ⟨by linarith, by linarith [hL p']⟩)
      rw [← smul_mem_marked (γ := (γ p)⁻¹), this, smul_mem_marked]
      exact p'.2.2.1
  have hall := hEq (L p) (hL p) le_rfl hLeq.le
  obtain ⟨⟨i, σ, t⟩, hc⟩ := p
  obtain ⟨⟨i', σ', t'⟩, hc'⟩ := p'
  set P₁ : {p : κ' × ℤˣ × ℝ // IsCut D (w p.1) p.2.1 p.2.2} := ⟨(i, σ, t), hc⟩
  set P₂ : {p : κ' × ℤˣ × ℝ // IsCut D (w p.1) p.2.1 p.2.2} := ⟨(i', σ', t'), hc'⟩
  have h00 := hall (show L P₁ ∈ Ioc 0 (L P₁) from ⟨hL P₁, le_rfl⟩)
  simp only [sub_self, ← hLeq, h0] at h00
  have hmeet : ((γ P₂) * (γ P₁)⁻¹) • w i t = w i' t' := by
    rw [mul_smul, show (γ P₁)⁻¹ • w i t = (γ P₂)⁻¹ • w i' t' from h00, smul_inv_smul]
  obtain rfl : t = t' := (vprong_eqOn_of_meet P.noSaddle_rotate
    (isVProng_smul (hwv i) (γ P₂ * (γ P₁)⁻¹)) (hwv i') hc.1 hc'.1 hmeet).1
  obtain rfl : i = i' := hw.2.2 i i' _ t hc.1 hmeet
  have hγ : γ P₁ = γ P₂ := (mul_inv_eq_one.1 (D.eq_one_of_smul_eq hmeet)).symm
  obtain rfl : σ = σ' := by
    refine side_unique P.noSaddle_rotate (hwv i) hc.1 (lt_min (hε P₁) (hε P₂))
      ((hF P₁).mono fun z hz => Metric.ball_subset_ball (min_le_left _ _) hz.1)
      ((hF P₂).mono fun z hz => Metric.ball_subset_ball (min_le_right _ _) hz.1)
      (Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.2 (hε P₁)) (hε P₁)) fun y hy =>
        hFv P₁ y (abs_lt.2 hy))
      (Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.2 (hε P₂)) (hε P₂)) fun y hy =>
        hFv P₂ y (abs_lt.2 hy)) ?_
    filter_upwards [(hst P₁).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
      (hst P₂).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
      Ioo_mem_nhdsGT (hL P₁)] with x h1 h2 hx
    have := hall (show L P₁ - x ∈ Ioc 0 (L P₁) from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    simp only [← hLeq, sub_sub_cancel, hγ, smul_left_cancel_iff] at this
    rw [← h1, ← h2]
    exact this
  rfl

/-- **There are boundedly many cuts.** -/
theorem ncard_cuts_le (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) :
    {p : κ' × ℤˣ × ℝ | IsCut D (w p.1) p.2.1 p.2.2}.Finite ∧
      {p : κ' × ℤˣ × ℝ | IsCut D (w p.1) p.2.1 p.2.2}.ncard ≤
        Nat.card κ + 2 * Nat.card κ' := by
  obtain ⟨key, hkey⟩ := exists_injective_key P hr hw
  have : Finite {p : κ' × ℤˣ × ℝ // IsCut D (w p.1) p.2.1 p.2.2} :=
    Finite.of_injective key hkey
  have hfin : {p : κ' × ℤˣ × ℝ | IsCut D (w p.1) p.2.1 p.2.2}.Finite := Set.finite_coe_iff.1 this
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective key hkey).trans ?_
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int]
  omega

/-- **There are boundedly many crossings up to linking.** -/
theorem exists_crossing_reps (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) :
    ∃ S : Set ((ℝ → X) × ℝ), S.Finite ∧ S.ncard ≤ Nat.card κ + 4 * Nat.card κ' ∧
      (∀ p ∈ S, Linked D p.1 p.1 p.2) ∧
      ∀ g a, Linked D g g a → ∃ p ∈ S, p.2 = a ∧ Linked D g p.1 a := by
  classical
  have hwv : ∀ k, IsVProng D (w k) := fun k => isVProng_iff_rotate.2 (hw.1 k)
  choose e he hes hem hfirst using fun k => exists_endpoint P hr (hwv k)
  obtain ⟨hfin, hcard⟩ := ncard_cuts_le P hr hw
  set Cuts := {p : κ' × ℤˣ × ℝ | IsCut D (w p.1) p.2.1 p.2.2}
  set T := Cuts ∪ range (fun p : κ' × ℤˣ => (p.1, p.2, e p.1))
  have hTfin : T.Finite := hfin.union (finite_range _)
  have hTcard : T.ncard ≤ Nat.card κ + 4 * Nat.card κ' := by
    have h1 : (range fun p : κ' × ℤˣ => (p.1, p.2, e p.1)).ncard ≤ 2 * Nat.card κ' := by
      rw [← Nat.card_coe_set_eq]
      refine (Finite.card_range_le _).trans ?_
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, mul_comm]
    exact (Set.ncard_union_le _ _).trans (by omega)
  -- the band just below a cut or an endpoint
  let Pre : κ' × ℤˣ × ℝ → (ℝ → X) × ℝ → Prop := fun p q =>
    ∃ t f J, t < p.2.2 ∧ (∀ s, t ≤ s → s < p.2.2 → Starts D (w p.1) p.2.1 s) ∧
      StartsAt D (w p.1) p.2.1 t f q.2 J ∧ ∀ x ∈ Icc 0 q.2, f ⟨x, 0⟩ = q.1 x
  have : Nonempty ((ℝ → X) × ℝ) := by
    obtain ⟨q⟩ := ‹Nonempty D.Special›
    exact ⟨(fun t => D.quarter q 0 t, 0)⟩
  choose! rep hrep using fun p (hp : ∃ q, Pre p q) => hp
  refine ⟨rep '' {p ∈ T | ∃ q, Pre p q}, (hTfin.subset (sep_subset _ _)).image _, ?_, ?_, ?_⟩
  · exact (Set.ncard_image_le (hTfin.subset (sep_subset _ _))).trans
      ((Set.ncard_le_ncard (sep_subset _ _) hTfin).trans hTcard)
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    obtain ⟨t, f, J, -, -, hf, hl⟩ := hrep p hp
    exact ⟨f, J, hf.1, ⟨0, hf.2.1, 1, Or.inl fun x hx => by simp [hl x hx]⟩,
      0, hf.2.1, 1, Or.inl fun x hx => by simp [hl x hx]⟩
  intro g a hg
  obtain ⟨ha, hgs, hg0, -, hg0', -, -⟩ := linked_spec P.noSaddle_rotate hg
  obtain ⟨v, hv, t, ht, hvt, -⟩ := id hg0
  obtain ⟨⟨i, γ⟩, hi⟩ := exists_rep hw (isVProng_iff_rotate.1 hv)
  obtain ⟨σ, f, J, hf, hline⟩ := exists_startsAt_of_linked hg hv ht hvt.symm
  have hf' : StartsAt D (w i) σ t (fun z => γ⁻¹ • f z) a J := by
    refine ⟨isBand_smul hf.1 γ⁻¹, hf.2.1, fun y hy => ⟨(hf.2.2 y hy).1, ?_⟩⟩
    show γ⁻¹ • f _ = _
    rw [(hf.2.2 y hy).2, hi _ (hf.2.2 y hy).1, inv_smul_smul]
  have hte : t < e i := by
    refine (marked_notMem_short_iff P.noSaddle_rotate (hwv i) (he i) (hes i) (hfirst i) ht).1 ?_
    rw [← smul_mem_marked (γ := γ), ← smul_mem_shortSet (γ := γ), ← hi t ht, hvt]
    exact ⟨hg0, hg0'⟩
  obtain ⟨p, ⟨⟨hpT, hpi, hps⟩, hpt⟩, hmin⟩ := exists_min_image
    ({p ∈ T | p.1 = i ∧ p.2.1 = σ} ∩ {p | t < p.2.2}) (fun p => p.2.2)
    ((hTfin.subset (sep_subset _ _)).subset inter_subset_left)
    ⟨(i, σ, e i), ⟨Or.inr ⟨(i, σ), rfl⟩, rfl, rfl⟩, hte⟩
  obtain ⟨i', σ', s'⟩ := p
  obtain rfl : i' = i := hpi
  obtain rfl : σ' = σ := hps
  have hpe : s' ≤ e i' := hmin (i', σ', e i') ⟨⟨Or.inr ⟨(i', σ'), rfl⟩, rfl, rfl⟩, hte⟩
  have hstart : ∀ s, t ≤ s → s < s' → Starts D (w i') σ' s := fun s h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨_, _, _, hf'⟩
    by_contra hno
    have hs0 : 0 < s := ht.trans h1
    obtain ⟨hsm, hss⟩ := (marked_notMem_short_iff P.noSaddle_rotate (hwv i') (he i') (hes i')
      (hfirst i') hs0).2 (h2.trans_le hpe)
    exact (hmin (i', σ', s) ⟨⟨Or.inl ⟨hs0, hsm, hss, hno⟩, rfl, rfl⟩, h1⟩).not_gt h2
  have hPre : Pre (i', σ', s') (fun x => γ⁻¹ • g x, a) :=
    ⟨t, _, J, hpt, hstart, hf', fun x hx => congrArg (γ⁻¹ • ·) (hline x hx)⟩
  obtain ⟨t', f₁, J₁, ht's, hstart', hf₁, hl₁⟩ := hrep _ ⟨_, hPre⟩
  obtain ⟨F, b, K, hK, hKm⟩ : ∃ F b K, StartsAt D (w i') σ' (min t t') F b K ∧
      ((σ' : ℤ) : ℝ) * (max t t' - min t t') ∈ K := by
    refine exists_band_between (min_le_max) fun s hs => ?_
    rcases le_total t t' with h | h
    · rw [min_eq_left h, max_eq_right h] at hs
      exact hstart s hs.1 (hs.2.trans_lt ht's)
    · rw [min_eq_right h, max_eq_left h] at hs
      exact hstart' s hs.1 (hs.2.trans_lt hpt)
  have hat : ∀ u, u = min t t' ∨ u = max t t' →
      ∃ y ∈ K, StartsAt D (w i') σ' u (fun z => F (z + ⟨0, y⟩)) b ((· + y) ⁻¹' K) := by
    rintro u (rfl | rfl)
    · exact ⟨0, hK.2.1, by simpa using startsAt_shift hK hK.2.1⟩
    · refine ⟨_, hKm, ?_⟩
      have := startsAt_shift hK hKm
      rwa [show min t t' + ((σ' : ℤ) : ℝ) * (((σ' : ℤ) : ℝ) * (max t t' - min t t')) = max t t' by
        rcases Int.units_eq_one_or σ' with rfl | rfl <;> simp] at this
  obtain ⟨y, hy, hY⟩ := hat t (by rcases le_total t t' with h | h <;> simp [h])
  obtain ⟨y', hy', hY'⟩ := hat t' (by rcases le_total t t' with h | h <;> simp [h])
  obtain ⟨rfl, hla⟩ := startsAt_unique hY hf'
  obtain ⟨hb, hlb⟩ := startsAt_unique hY' hf₁
  refine ⟨_, ⟨(i', σ', s'), ⟨hpT, _, hPre⟩, rfl⟩, hb.symm, F, K, hK.1, ⟨y, hy, ?_⟩, y', hy', ?_⟩
  · refine ⟨γ⁻¹, Or.inl fun x hx => ?_⟩
    have := hla x hx
    simp only [show (⟨x, 0⟩ : ℂ) + ⟨0, y⟩ = ⟨x, y⟩ from Complex.ext (by simp) (by simp)] at this
    show F _ = _
    rw [this, hline x hx]
  · refine ⟨1, Or.inl fun x hx => ?_⟩
    have := hlb x hx
    simp only [show (⟨x, 0⟩ : ℂ) + ⟨0, y'⟩ = ⟨x, y'⟩ from Complex.ext (by simp) (by simp)] at this
    show F _ = _
    rw [one_smul, this]
    exact hl₁ x (hb ▸ hx)

end StandardForms.CurveGraph
