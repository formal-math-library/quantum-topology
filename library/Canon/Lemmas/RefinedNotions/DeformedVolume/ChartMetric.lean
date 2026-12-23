/-
The metric of a compact space with an atlas of locally isometric charts.
-/
import Canon.Lemmas.Geometry.Metric.GluedDistance
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# The metric of an atlas of local isometries

Let a compact connected space have charts to metric spaces between which the changes of charts are
local isometries.  If near points of the models are joined by segments, there is a metric on the
space for which the charts are local isometries: the distance glued from finitely many balls of the
charts.

## Main result

* `RefinedNotions.exists_metricSpace_of_charts`.
-/

open Set Metric Topology Filter

noncomputable section

namespace RefinedNotions

/-- Any two points at distance less than `r` from `c` are joined by a segment, a path on which the
distance is the difference of the parameters. -/
def HasSegments {C : Type*} [MetricSpace C] (c : C) (r : ℝ) : Prop :=
  ∀ a ∈ ball c r, ∀ b ∈ ball c r, ∃ γ : ℝ → C, γ 0 = a ∧ γ (dist a b) = b ∧
    ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|

namespace ChartMetric

variable {M : Type*} [TopologicalSpace M] {κ : Type*} {C : κ → Type} [∀ k, MetricSpace (C k)]
  {e : ∀ k, OpenPartialHomeomorph M (C k)} {c : ∀ k, C k} {r : κ → ℝ}

variable (e c r) in
/-- The closed balls about the points `c k` of the charts as pieces of the space. -/
def glue (k : κ) (p : closedBall (c k) (r k)) : M :=
  (e k).symm p

/-- The pieces are continuous. -/
theorem continuous_glue (h : ∀ k, closedBall (c k) (r k) ⊆ (e k).target) (k : κ) :
    Continuous (glue e c r k) :=
  (e k).continuousOn_symm.comp_continuous continuous_subtype_val fun p => h k p.2

/-- The chart of a point of a piece. -/
theorem apply_glue (h : ∀ k, closedBall (c k) (r k) ⊆ (e k).target) (k : κ)
    (p : closedBall (c k) (r k)) : e k (glue e c r k p) = p :=
  (e k).right_inv (h k p.2)

/-- The pieces are injective. -/
theorem injective_glue (h : ∀ k, closedBall (c k) (r k) ⊆ (e k).target) (k : κ) :
    Function.Injective (glue e c r k) := fun p q hpq =>
  Subtype.ext (by rw [← apply_glue h, hpq, apply_glue h])

/-- The points of a piece lie in the source of its chart. -/
theorem glue_mem (h : ∀ k, closedBall (c k) (r k) ⊆ (e k).target) (k : κ)
    (p : closedBall (c k) (r k)) : glue e c r k p ∈ (e k).source :=
  (e k).map_target (h k p.2)

/-- **Every point inside a piece has a chart.** -/
theorem exists_chart [T2Space M] [Finite κ] (h : ∀ k, closedBall (c k) (r k) ⊆ (e k).target)
    (hcpt : ∀ k, IsCompact (closedBall (c k) (r k)))
    (hcompat : ∀ i j, ∀ x ∈ (e i).source, x ∈ (e j).source → ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (e i y) (e i z) = dist (e j y) (e j z))
    {x : M} {k : κ} (hx : x ∈ (e k).source) (hk : e k x ∈ ball (c k) (r k)) {R : ℝ} (hR : 0 < R)
    (hseg : HasSegments (e k x) R) :
    ∃ a : Metric.Glued.Chart (glue e c r) x (C k), a.toFun = e k ∧
      Metric.Glued.near (glue e c r) x a.radius ∈ 𝓝 x ∧
      Metric.Glued.near (glue e c r) x a.radius ⊆ (e k).source := by
  classical
  -- the charts agree near `x`
  have h1 : ∀ i, x ∈ (e i).source → ∃ U ∈ 𝓝 x, U ⊆ (e i).source ∧ ∀ y ∈ U, ∀ z ∈ U,
      dist (e i y) (e i z) = dist (e k y) (e k z) := fun i hi => by
    obtain ⟨U, hU, h2⟩ := hcompat i k x hi hx
    exact ⟨U ∩ (e i).source, inter_mem hU ((e i).open_source.mem_nhds hi), inter_subset_right,
      fun y hy z hz => h2 y hy.1 z hz.1⟩
  -- the pieces that do not contain `x` are away from it
  have h2 : ∀ i, ∃ U ∈ 𝓝 x, x ∉ range (glue e c r i) → Disjoint U (range (glue e c r i)) :=
    fun i => by
      have : CompactSpace (closedBall (c i) (r i)) := isCompact_iff_compactSpace.1 (hcpt i)
      by_cases hi : x ∈ range (glue e c r i)
      · exact ⟨univ, univ_mem, fun h => absurd hi h⟩
      · exact ⟨_, (isCompact_range (continuous_glue h i)).isClosed.isOpen_compl.mem_nhds hi,
          fun _ => disjoint_compl_left⟩
  have h3 : ∃ U ∈ 𝓝 x, (∀ i, x ∈ (e i).source → U ⊆ (e i).source ∧ ∀ y ∈ U, ∀ z ∈ U,
      dist (e i y) (e i z) = dist (e k y) (e k z)) ∧
      ∀ i, x ∉ range (glue e c r i) → Disjoint U (range (glue e c r i)) := by
    choose U hU hU' using h2
    choose V hV hV' using h1
    refine ⟨(⋂ i, U i) ∩ ⋂ i, if hi : x ∈ (e i).source then V i hi else univ,
      inter_mem (iInter_mem.2 hU) (iInter_mem.2 fun i => ?_), fun i hi => ?_, fun i hi => ?_⟩
    · split_ifs with hi
      exacts [hV i hi, univ_mem]
    · have h4 : (⋂ i, U i) ∩ (⋂ i, if hi : x ∈ (e i).source then V i hi else univ) ⊆ V i hi :=
        fun y hy => by simpa [hi] using mem_iInter.1 hy.2 i
      exact ⟨h4.trans (hV' i hi).1, fun y hy z hz => (hV' i hi).2 y (h4 hy) z (h4 hz)⟩
    · exact (hU' i hi).mono_left (inter_subset_left.trans (iInter_subset _ i))
  obtain ⟨U, hU, hUe, hUd⟩ := h3
  -- a radius within which the pieces through `x` lie in `U`
  have h4 : ∀ i, ∃ ρ > 0, x ∈ (e i).source → ball (e i x) ρ ⊆ (e i).target ∩ (e i).symm ⁻¹' U :=
    fun i => by
      by_cases hi : x ∈ (e i).source
      · obtain ⟨ρ, hρ, h5⟩ := Metric.mem_nhds_iff.1 (inter_mem
          ((e i).open_target.mem_nhds ((e i).map_source hi))
          (((e i).continuousAt_symm ((e i).map_source hi)).preimage_mem_nhds
            (by rwa [(e i).left_inv hi])))
        exact ⟨ρ, hρ, fun _ => h5⟩
      · exact ⟨1, one_pos, fun h => absurd h hi⟩
  choose ρ hρ hρU using h4
  obtain ⟨ρ₀, hρ₀, hρ₀i⟩ : ∃ ρ₀ > 0, ∀ i, ρ₀ ≤ ρ i := by
    have := Fintype.ofFinite κ
    refine ⟨Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ ρ, ?_, fun i => Finset.inf'_le _
      (Finset.mem_univ i)⟩
    exact (Finset.lt_inf'_iff _).2 fun i _ => hρ i
  set ρ₁ := min (min ρ₀ R) (r k - dist (e k x) (c k)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min (lt_min hρ₀ hR) (sub_pos.2 hk)
  have hle : ∀ i, ρ₁ ≤ ρ i := fun i =>
    ((min_le_left _ _).trans (min_le_left _ _)).trans (hρ₀i i)
  -- the points near `x`
  have hsrc : ∀ i p, glue e c r i p = x → x ∈ (e i).source ∧ e i x = p := fun i p hp =>
    hp ▸ ⟨glue_mem h i p, apply_glue h i p⟩
  have hnear : ∀ i p₀ p, glue e c r i p₀ = x → dist p p₀ < ρ₁ → glue e c r i p ∈ U :=
    fun i p₀ p hp₀ hp => by
      obtain ⟨h5, h6⟩ := hsrc i p₀ hp₀
      refine (hρU i h5 (?_ : (p : C i) ∈ ball (e i x) (ρ i))).2
      rw [mem_ball, h6]
      exact hp.trans_le (hle i)
  have hdist : ∀ i p₀ p q, glue e c r i p₀ = x → glue e c r i p ∈ U → glue e c r i q ∈ U →
      dist (e k (glue e c r i p)) (e k (glue e c r i q)) = dist p q := fun i p₀ p q hp₀ hp hq => by
    rw [← (hUe i (hsrc i p₀ hp₀).1).2 _ hp _ hq, apply_glue h, apply_glue h]
    rfl
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hsub : Metric.Glued.near (glue e c r) x ρ₁ ⊆ U := by
    rintro _ ⟨i, p₀, p, hp₀, hp, rfl⟩
    exact hnear i p₀ p hp₀ hp
  have hball : ∀ a ∈ ball (e k x) ρ₁, ∃ y ∈ Metric.Glued.near (glue e c r) x ρ₁,
      e k y = a ∧ y = (e k).symm a := fun a ha => by
    have hmem : ∀ b ∈ ball (e k x) ρ₁, b ∈ closedBall (c k) (r k) := fun b hb => by
      rw [mem_closedBall]
      linarith [dist_triangle b (e k x) (c k),
        (mem_ball.1 hb).trans_le (min_le_right _ _)]
    refine ⟨glue e c r k ⟨a, hmem a ha⟩, ⟨k, ⟨e k x, hmem _ (mem_ball_self hρ₁0)⟩, _,
      (e k).left_inv hx, ha, rfl⟩, apply_glue h k _, rfl⟩
  have hnd : ∀ i p₀ p, glue e c r i p₀ = x → glue e c r i p ∈ U →
      dist (e k (glue e c r i p)) (e k x) = dist p p₀ := fun i p₀ p hp₀ hp => by
    rw [← hdist i p₀ p p₀ hp₀ hp (hp₀ ▸ hxU), hp₀]
  refine ⟨{
    radius := ρ₁
    radius_pos := hρ₁0
    toFun := e k
    dist_eq := fun i p₀ hp₀ p q hp hq =>
      hdist i p₀ p q hp₀ (hnear i p₀ p hp₀ hp) (hnear i p₀ q hp₀ hq)
    mem_near := fun i p hp => ?_
    injOn := (e k).injOn.mono (hsub.trans (hUe k hx).1)
    image_eq := ?_
    segment := fun a ha b hb => hseg a ?_ b ?_ }, rfl, ?_, hsub.trans (hUe k hx).1⟩
  · obtain ⟨p₀, hp₀⟩ : x ∈ range (glue e c r i) := by
      by_contra hi
      exact disjoint_left.1 (hUd i hi) (hsub hp) (mem_range_self p)
    refine ⟨p₀, hp₀, ?_⟩
    rw [← hnd i p₀ p hp₀ (hsub hp)]
    obtain ⟨j, q₀, q, hq₀, hq, hqp⟩ := hp
    rw [← hqp, hnd j q₀ q hq₀ (hnear j q₀ q hq₀ hq)]
    exact hq
  · refine Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨_, ⟨i, p₀, p, hp₀, hp, rfl⟩, rfl⟩
      rw [mem_ball, hnd i p₀ p hp₀ (hnear i p₀ p hp₀ hp)]
      exact hp
    · obtain ⟨y, hy, rfl, -⟩ := hball a ha
      exact mem_image_of_mem _ hy
  · exact ball_subset_ball (by
      linarith [(min_le_left _ _ : ρ₁ ≤ _).trans (min_le_right ρ₀ R)]) ha
  · exact ball_subset_ball (by
      linarith [(min_le_left _ _ : ρ₁ ≤ _).trans (min_le_right ρ₀ R)]) hb
  · refine mem_of_superset (((e k).continuousAt hx).preimage_mem_nhds
      (ball_mem_nhds (e k x) hρ₁0) |> fun h => inter_mem h ((e k).open_source.mem_nhds hx))
      fun y hy => ?_
    obtain ⟨z, hz, -, h5⟩ := hball _ hy.1
    rw [(e k).left_inv hy.2] at h5
    exact h5 ▸ hz

end ChartMetric

open ChartMetric Metric.Glued

/-- **The metric of an atlas of local isometries**, for which every chart is an isometry of a ball
about each of its points onto a ball. -/
theorem exists_metricSpace_of_charts {M : Type*} [t : TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] {ι : Type*} {C : ι → Type} [∀ i, MetricSpace (C i)]
    (e : ∀ i, OpenPartialHomeomorph M (C i)) (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hcompat : ∀ i j, ∀ x ∈ (e i).source, x ∈ (e j).source → ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (e i y) (e i z) = dist (e j y) (e j z))
    (hseg : ∀ i, ∀ c ∈ (e i).target, ∃ r > 0, IsCompact (closedBall c r) ∧ HasSegments c r) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ i, ∀ x ∈ (e i).source, ∃ r > 0,
        (∀ y ∈ @ball M m.toPseudoMetricSpace x r, ∀ z ∈ @ball M m.toPseudoMetricSpace x r,
          dist (e i y) (e i z) = m.dist y z) ∧
        e i '' @ball M m.toPseudoMetricSpace x r = ball (e i x) r := by
  classical
  -- finitely many balls of the charts cover the space
  choose i hi using hcover
  have h1 : ∀ x, ∃ r > 0, closedBall (e (i x) x) r ⊆ (e (i x)).target ∧
      IsCompact (closedBall (e (i x) x) r) := fun x => by
    have hx := (e (i x)).map_source (hi x)
    obtain ⟨r, hr, hc, -⟩ := hseg (i x) _ hx
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((e (i x)).open_target.mem_nhds hx)
    exact ⟨min r ρ, lt_min hr hρ, (closedBall_subset_closedBall (min_le_right _ _)).trans h,
      hc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (min_le_left _ _))⟩
  choose r hr htar hcpt using h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => (e (i x)).source ∩ e (i x) ⁻¹' ball (e (i x) x) (r x)) fun x _ =>
      inter_mem ((e (i x)).open_source.mem_nhds (hi x))
        (((e (i x)).continuousAt (hi x)).preimage_mem_nhds (ball_mem_nhds _ (hr x)))
  have hcov : ∀ x, ∃ k : s, x ∈ (e (i k)).source ∧ e (i k) x ∈ ball (e (i k) k) (r k) := fun x => by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hs.2 (mem_univ x))
    exact ⟨⟨y, hy⟩, h⟩
  -- the pieces
  let K : ∀ k : s, closedBall (e (i k) k) (r k) → M :=
    glue (fun k : s => e (i k)) (fun k => e (i k) k) fun k => r k
  have htar' : ∀ k : s, closedBall (e (i k) k) (r k) ⊆ (e (i k)).target := fun k => htar k
  have hcomplete : ∀ k : s, CompleteSpace (closedBall (e (i k) k) (r k)) := fun k =>
    (hcpt k).isComplete.completeSpace_coe
  have hchart : ∀ x, ∃ (k : s) (a : Chart K x (C (i k))), x ∈ (e (i k)).source ∧
      a.toFun = e (i k) ∧ near K x a.radius ∈ 𝓝 x ∧ near K x a.radius ⊆ (e (i k)).source :=
    fun x => by
      obtain ⟨k, hx, hk⟩ := hcov x
      obtain ⟨R, hR, -, h⟩ := hseg (i k) _ ((e (i k)).map_source hx)
      obtain ⟨a, ha⟩ := exists_chart (e := fun k : s => e (i k)) htar' (fun k => hcpt k)
        (fun j l => hcompat (i j) (i l)) hx hk hR h
      exact ⟨k, a, hx, ha⟩
  have hfin : ∀ x k, (K k ⁻¹' {x}).Finite := fun x k =>
    (subsingleton_singleton.preimage (injective_glue htar' k)).finite
  have hsurj : ∀ y, ∃ k p, K k p = y := fun y => by
    obtain ⟨k, hy, hk⟩ := hcov y
    exact ⟨k, ⟨_, ball_subset_closedBall hk⟩, (e (i k)).left_inv hy⟩
  have hstep : ∀ x ρ, ∀ y ∈ near K x ρ, ∃ L, Chain K x y L := by
    rintro x ρ _ ⟨k, p₀, p, rfl, -, rfl⟩
    exact ⟨_, .step (κ := K) k p₀ p .refl⟩
  have hconn : ∀ y z, ∃ L, Chain K y z L := fun y => by
    have hopen : ∀ z, ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∃ L, Chain K z w L := fun z => by
      obtain ⟨k, a, -, -, h, -⟩ := hchart z
      exact ⟨_, h, hstep z _⟩
    have hclopen : IsClopen {z | ∃ L, Chain K y z L} := by
      refine ⟨⟨isOpen_iff_mem_nhds.2 fun z hz => ?_⟩, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩ <;>
        obtain ⟨V, hV, h⟩ := hopen z
      · refine mem_of_superset hV fun w hw ⟨L, hL⟩ => hz ?_
        obtain ⟨L', hL'⟩ := h w hw
        exact ⟨_, hL.trans hL'.symm⟩
      · refine mem_of_superset hV fun w hw => ?_
        obtain ⟨L, hL⟩ := hz
        obtain ⟨L', hL'⟩ := h w hw
        exact ⟨_, hL.trans hL'⟩
    have := hclopen.eq_univ ⟨y, 0, .refl⟩
    exact fun z => this.ge (mem_univ z)
  obtain ⟨m, rfl, hd⟩ := Metric.Glued.exists_metricSpace hfin hsurj hconn
    (fun x => let ⟨k, a, _⟩ := hchart x; ⟨_, _, ⟨a⟩⟩) (continuous_glue htar') fun U hU => by
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨k, hxk, hk⟩ := hcov x
      let p₀ : closedBall (e (i k) k) (r k) := ⟨_, ball_subset_closedBall hk⟩
      have hp₀ : K k p₀ = x := (e (i k)).left_inv hxk
      obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (hU k) p₀ (by rwa [mem_preimage, hp₀])
      refine mem_of_superset (inter_mem ((e (i k)).open_source.mem_nhds hxk)
        (((e (i k)).continuousAt hxk).preimage_mem_nhds (inter_mem (isOpen_ball.mem_nhds hk)
          (ball_mem_nhds _ hρ)))) fun y hy => ?_
      have h2 : K k ⟨e (i k) y, ball_subset_closedBall hy.2.1⟩ ∈ U := h hy.2.2
      rwa [show K k ⟨e (i k) y, ball_subset_closedBall hy.2.1⟩ = y from
        (e (i k)).left_inv hy.1] at h2
  refine ⟨m, rfl, fun j x hx => ?_⟩
  obtain ⟨k, a, hxk, ha, -, -⟩ := hchart x
  -- near `x` the distance is that of the chart
  obtain ⟨U, hU, hUd⟩ := hcompat j (i k) x hx hxk
  have ha0 := a.radius_pos
  have hcentre : ∀ y ∈ ball x (a.radius / 4), y ∈ near K x a.radius ∧
      dist (a.toFun y) (a.toFun x) < a.radius / 4 := fun y hy =>
    mem_near_of_gluedDist_lt a hsurj (hconn x y) (by rw [← hd]; exact mem_ball'.1 hy)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hU
    ((e j).open_source.mem_nhds hx)) (ball_mem_nhds x (by positivity : 0 < a.radius / 4)))
  have hiso : ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, dist (e j y) (e j z) = dist y z :=
    fun y hy z hz => by
      obtain ⟨h1, h2⟩ := hcentre y (hρU hy).2
      obtain ⟨h3, h4⟩ := hcentre z (hρU hz).2
      rw [hUd y (hρU hy).1.1 z (hρU hz).1.1, ← ha, ← dist_chart_eq a (hfin x) h1 h2 h3 h4]
      exact (hd y z).symm
  obtain ⟨ρ', hρ', h⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((e j).open_target.mem_nhds ((e j).map_source hx))
    (((e j).continuousAt_symm ((e j).map_source hx)).preimage_mem_nhds
      (by rw [(e j).left_inv hx]; exact ball_mem_nhds x hρ)))
  refine ⟨min ρ ρ', lt_min hρ hρ', fun y hy z hz => hiso y (ball_subset_ball (min_le_left _ _) hy) z
    (ball_subset_ball (min_le_left _ _) hz), Subset.antisymm ?_ fun b hb => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball, hiso y (ball_subset_ball (min_le_left _ _) hy) x (mem_ball_self hρ)]
    exact hy
  · obtain ⟨h1, h2⟩ := h (ball_subset_ball (min_le_right _ _) hb)
    refine ⟨(e j).symm b, ?_, (e j).right_inv h1⟩
    rw [mem_ball, ← hiso _ h2 x (mem_ball_self hρ), (e j).right_inv h1]
    exact hb

end RefinedNotions
