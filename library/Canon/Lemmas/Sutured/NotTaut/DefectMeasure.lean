/-
The point measures of the piece domains of a finger system.
-/
import Canon.Lemmas.Sutured.NotTaut.Defect
import Canon.Lemmas.Sutured.NotTaut.QuarterEnds

/-!
# The point measures of the piece domains

At an old crossing the domain of a piece is the indicator of the piece, at a crossing of a finger
this plus the side of the new circle with coefficient one at the child and minus one at the piece
of the finger.  So twice its point measure there is the number of the ends of the piece at the
crossing plus this coefficient, and over the points of a generator, one on every circle, twice the
point measure is the number of the ends of the piece plus its defect.

## Main results

* `Sutured.FingerSystem.two_mul_pointMeasureAt_dom`: at one crossing.
* `Sutured.FingerSystem.two_mul_pointMeasure_dom`: at a generator.
-/

open Set Function Filter Topology Metric
open HeegaardFloer HeegaardFloer.CurveFamily
open Manifold3 (circleSet IsCrossingChart)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.FingerSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}
  (F : FingerSystem E Pl Pu)

/-- The old circles are a family of embedded closed curves. -/
theorem isCurveFamily_source : IsCurveFamily F.source :=
  FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding F.source_isSmoothEmbedding
    F.source_pairwise_disjoint

omit F in
/-- Near a point of a circle of a family only this circle is met. -/
theorem eventually_mem_biUnion_iff {a : Fin E.size → Circle → E.Surface} (ha : IsCurveFamily a)
    (P : Set (Fin E.size)) {k : Fin E.size} (hk : k ∈ P) {p : E.Surface} (hp : p ∈ range (a k)) :
    ∀ᶠ y in 𝓝 p, y ∈ ⋃ i ∈ P, range (a i) ↔ y ∈ range (a k) := by
  have hev : ∀ᶠ y in 𝓝 p, ∀ l, l ≠ k → y ∉ range (a l) := eventually_all.2 fun l => by
    rcases eq_or_ne l k with rfl | hl
    · exact Eventually.of_forall fun y h => absurd rfl h
    · exact ((ha.isClosed_range l).isOpen_compl.eventually_mem
        (disjoint_right.1 (ha.disjoint hl) hp)).mono fun y hy _ => hy
  filter_upwards [hev] with y hy
  refine ⟨fun h => ?_, fun h => mem_iUnion₂.2 ⟨k, hk, h⟩⟩
  obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h
  by_contra hne
  exact hy l (fun e => hne (e ▸ hl)) hl

/-- A piece is a component of the complement of the walls. -/
theorem piece_eq_component (D : Fin F.count) :
    F.piece D = connectedComponentIn F.wallsᶜ (F.sample D) :=
  F.piece_eq D

/-- Near a point of a circle of the first family the walls are this circle. -/
theorem eventually_mem_walls_lower {i : Fin E.size} (hi : i ∈ Pl) {p : E.Surface}
    (hp : p ∈ range (E.lower i)) : ∀ᶠ y in 𝓝 p, y ∈ F.walls ↔ y ∈ range (E.lower i) := by
  have hB : IsClosed (⋃ j ∈ Pu, range (F.source j)) :=
    isClosed_biUnion_finset fun j _ => F.isCurveFamily_source.isClosed_range j
  have hpB : p ∉ ⋃ j ∈ Pu, range (F.source j) := fun h => by
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (F.separated i hi j hj) hp hpj
  filter_upwards [eventually_mem_biUnion_iff E.isCurveFamily_lower Pl hi hp,
    hB.isOpen_compl.eventually_mem hpB] with y h1 h2
  exact ⟨fun h => h.elim h1.1 fun h' => absurd h' h2, fun h => Or.inl (h1.2 h)⟩

/-- Near a point of an old circle of the second family the walls are this circle. -/
theorem eventually_mem_walls_source {j : Fin E.size} (hj : j ∈ Pu) {p : E.Surface}
    (hp : p ∈ range (F.source j)) : ∀ᶠ y in 𝓝 p, y ∈ F.walls ↔ y ∈ range (F.source j) := by
  have hA : IsClosed (⋃ i ∈ Pl, range (E.lower i)) :=
    isClosed_biUnion_finset fun i _ => E.isCurveFamily_lower.isClosed_range i
  have hpA : p ∉ ⋃ i ∈ Pl, range (E.lower i) := fun h => by
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (F.separated i hi j hj) hpi hp
  filter_upwards [eventually_mem_biUnion_iff F.isCurveFamily_source Pu hj hp,
    hA.isOpen_compl.eventually_mem hpA] with y h1 h2
  exact ⟨fun h => h.elim (fun h' => absurd h' h2) h1.1, fun h => Or.inr (h1.2 h)⟩

/-- The ends of a piece at a circle of the first family are those at any of its points. -/
theorem circleEnds_lower (D : Fin F.count) {i : Fin E.size} (hi : i ∈ Pl) {p : E.Surface}
    (hp : p ∈ range (E.lower i)) :
    circleEnds (F.piece D) (range (E.lower i)) = circleEnds (F.piece D) {p} := by
  rw [F.piece_eq_component]
  exact circleEnds_range E.isCurveFamily_lower F.isClosed_walls i
    (fun q hq => F.eventually_mem_walls_lower hi hq) hp

/-- The ends of a piece at an old circle of the second family are those at any of its points. -/
theorem circleEnds_source (D : Fin F.count) {j : Fin E.size} (hj : j ∈ Pu) {p : E.Surface}
    (hp : p ∈ range (F.source j)) :
    circleEnds (F.piece D) (range (F.source j)) = circleEnds (F.piece D) {p} := by
  rw [F.piece_eq_component]
  exact circleEnds_range F.isCurveFamily_source F.isClosed_walls j
    (fun q hq => F.eventually_mem_walls_source hj hq) hp

open scoped Classical in
/-- **The ends at a pushed circle** are one at the piece of the finger and one at its parent. -/
theorem circleEnds_arc (C D : Fin F.count) :
    circleEnds (F.piece D) (range (F.source (F.arc C))) =
      (if D = C then 1 else 0) + if F.parent C = some D then 1 else 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  have h0 : (0 : ℂ) ∈ fingerBox :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨r, hr, hsub⟩ : ∃ r > 0, ball (0 : ℂ) r ⊆
      fingerBox ∩ {z | ∀ c ∈ F.levels C, z.re < c} := by
    refine Metric.mem_nhds_iff.1 (inter_mem (isOpen_fingerBox.mem_nhds h0) ?_)
    refine (Finset.eventually_all _).2 fun c hc => ?_
    exact (Complex.continuous_re.tendsto 0).eventually
      (eventually_lt_nhds (by simpa using (F.levels_subset C hc).1))
  have hcont : ContinuousOn (F.chart C) (ball 0 r) :=
    (F.isDisc C).contMDiffOn.continuousOn.mono (hsub.trans inter_subset_left)
  have hopen : ∀ V, IsOpen V → V ⊆ ball (0 : ℂ) r → IsOpen (F.chart C '' V) := fun V hV hVr =>
    (F.isDisc C).isOpen_image hV (hVr.trans (hsub.trans inter_subset_left))
  have hL : ∀ z ∈ ball (0 : ℂ) r, F.chart C z ∈ F.walls ↔ Complex.reCLM z = 0 := by
    intro z hz
    refine ⟨fun h => ?_, fun h => Or.inr (mem_iUnion₂.2
      ⟨F.arc C, F.arc_mem C, (F.mem_source C z (hsub hz).1 _).2 ⟨rfl, h⟩⟩)⟩
    rcases h with h | h <;> obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 h
    · have hlev := (F.mem_lower C z (hsub hz).1).1 (mem_iUnion.2 ⟨k, hk⟩)
      exact absurd ((hsub hz).2 _ hlev) (lt_irrefl _)
    · exact ((F.mem_source C z (hsub hz).1 k).1 hk).2
  have ha : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hb : ((-(r / 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]; linarith
  have hpa : F.chart C ((r / 2 : ℝ) : ℂ) ∈ F.piece C :=
    F.child_side C _ (hsub ha).1 (by simp [hr]) (hsub ha).2
  have hpb := F.parent_side C _ (hsub hb).1 (by simp [hr]) D
  rw [F.circleEnds_source D (F.arc_mem C) ((F.mem_source C 0 h0 _).2 ⟨rfl, rfl⟩),
    F.piece_eq_component D]
  rw [circleEnds_singleton_of_halves (s := F.sample D) F.isClosed_walls hcont hopen Complex.reCLM
    hL (mem_ball_self hr) (map_zero _) ha (by simp [hr]) hb (by simp [hr])]
  rw [← F.piece_eq_component D]
  congr 1
  · rw [indicator_apply]
    exact if_congr ⟨fun h => F.eq_of_mem_piece h hpa, fun h => h ▸ hpa⟩ rfl rfl
  · rw [indicator_apply]
    exact if_congr hpb rfl rfl

omit F in
/-- A common point of a lower and an upper circle is a crossing. -/
theorem isCrossing_of_mem {p : E.Surface} (hl : p ∈ circleSet E.lower)
    (hu : p ∈ circleSet E.upper) :
    FloerAnalysis.IsCrossing (range ∘ E.lower) (range ∘ E.upper) p := by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hl
  obtain ⟨j, v, hv⟩ := mem_iUnion.1 hu
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := FloerAnalysis.exists_straightening_crossing
    (n := 1) one_ne_zero E.isCurveFamily_lower E.isCurveFamily_upper E.transverse
    E.isCurveFamily_lower.contMDiff E.isCurveFamily_upper.contMDiff hv.symm (U := univ) univ_mem
  exact ⟨_, FloerAnalysis.CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source
    hΨ.map_self hax⟩

open scoped Classical in
/-- **The point measure at a crossing.** -/
theorem two_mul_pointMeasureAt_dom (D : Fin F.count) {p : E.Surface} (hl : p ∈ circleSet E.lower)
    (hu : p ∈ circleSet E.upper) :
    2 * FloerAnalysis.pointMeasureAt (range ∘ E.lower) (range ∘ E.upper) (F.dom D) p =
      ((circleEnds (F.piece D) {p} + ∑ C, if p ∈ F.edgeSet C then
        (if F.parent C = some D then 1 else 0) - (if D = C then 1 else 0) else 0 : ℤ) : ℚ) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  have hp := isCrossing_of_mem hl hu
  have hc : IsCrossingChart univ (circleSet E.lower) (circleSet E.upper) p
      (FloerAnalysis.crossingChart hp) := Classical.choose_spec hp
  have hf : ∀ x ∉ circleSet E.lower ∪ circleSet E.upper,
      ∀ y ∈ connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ x,
        F.dom D y = F.dom D x := fun x hx y hy =>
    (F.isPeriodicDomain_dom D).1 x ⟨trivial, hx⟩ y (by rwa [← compl_eq_univ_sdiff])
  suffices key : ∑ q, F.dom D (FloerAnalysis.quadrantPoint (FloerAnalysis.crossingChart hp) q) =
      2 * (circleEnds (F.piece D) {p} + ∑ C, if p ∈ F.edgeSet C then
        (if F.parent C = some D then 1 else 0) - (if D = C then 1 else 0) else 0) by
    rw [FloerAnalysis.pointMeasureAt, dif_pos hp, ← Int.cast_sum, key]
    push_cast
    ring
  obtain ⟨j, hj⟩ := mem_iUnion.1 hu
  have hfree : (∀ᶠ y in 𝓝 p, y ∈ F.walls ↔ y ∈ circleSet E.lower) ∨
      (∀ᶠ y in 𝓝 p, y ∈ F.walls ↔ y ∈ circleSet E.upper) ∨ p ∉ F.walls := by
    by_cases hw : p ∈ F.walls
    swap
    · exact Or.inr (Or.inr hw)
    rcases hw with h | h <;> obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 h
    · refine Or.inl ?_
      filter_upwards [F.eventually_mem_walls_lower hk hpk,
        eventually_mem_biUnion_iff E.isCurveFamily_lower univ (mem_univ k) hpk] with y h1 h2
      rw [h1, ← h2]
      simp [circleSet]
    · refine Or.inr (Or.inl ?_)
      rcases F.mem_crossing_cases hl hj with ⟨C, c, hc', b, -, rfl⟩ | ⟨hbox, hs, -⟩
      · obtain ⟨z, hz, hze⟩ : ∃ z ∈ fingerBox, F.chart C z = F.edge C c b ∧ z.re = c :=
          ⟨_, F.edgePoint_mem_fingerBox hc' b, rfl, rfl⟩
        exact absurd ((F.mem_source C z hz k).1 (hze.1.symm ▸ hpk)).2
          (hze.2 ▸ (F.levels_subset C hc').1.ne')
      · obtain rfl : k = j := by
          by_contra hne
          exact disjoint_left.1 (F.source_pairwise_disjoint hne) hpk hs
        have hK := F.isClosed_iUnion_closedStrip.isOpen_compl.eventually_mem (x := p) fun h => by
          obtain ⟨C, hC⟩ := mem_iUnion.1 h
          exact hbox C (image_mono closedStrip_subset_fingerBox hC)
        filter_upwards [F.eventually_mem_walls_source hk hpk,
          eventually_mem_biUnion_iff E.isCurveFamily_upper univ (mem_univ k) hj, hK] with y h1 h2 h3
        rw [h1, F.mem_source_iff_of_notMem (fun C h => h3 (mem_iUnion.2 ⟨C, h⟩)), ← h2]
        simp [circleSet]
  rcases F.mem_crossing_cases hl hj with ⟨C, c, hc', b, -, rfl⟩ | ⟨hbox, -, -⟩
  · have hz := F.edgePoint_mem_fingerBox hc' b
    set z₀ : ℂ := ⟨c, if b then -fingerHeight c else fingerHeight c⟩
    have hc0 := (F.levels_subset C hc').1
    set k : ℤ := (if F.parent C = some D then 1 else 0) - if D = C then 1 else 0
    set V : Set ℂ := fingerBox ∩ {z | 0 < z.re}
    have hV : IsOpen V := isOpen_fingerBox.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hV0 : z₀ ∈ V := ⟨hz, hc0⟩
    set g := invFunOn (F.chart C) fingerBox
    have hg : ∀ z ∈ fingerBox, g (F.chart C z) = z := fun z hz => F.leftInvOn_coordinate C hz
    have hU : F.chart C '' V ∈ 𝓝 (F.edge C c b) :=
      ((F.isDisc C).isOpen_image hV inter_subset_left).mem_nhds ⟨z₀, hV0, rfl⟩
    have hgc : ContinuousOn g (F.chart C '' V) :=
      (F.continuousOn_coordinate C).mono (image_mono inter_subset_left)
    set Φ : E.Surface → ℝ := fun y => fingerProfile (g y).im - (g y).re
    have hΦ0 : fingerProfile z₀.im = c :=
      (fingerProfile_eq_iff ⟨hc0, by linarith [(F.levels_subset C hc').2]⟩).2
        (by simp only [z₀]; cases b <;> simp)
    have hnear : ∀ σ : ℝ, σ ≠ 0 → ∀ W ∈ 𝓝 (F.edge C c b),
        ∃ y ∈ W, y ∈ F.chart C '' V ∧ 0 < σ * Φ y := by
      intro σ hσ W hW
      have hpre : V ∩ F.chart C ⁻¹' W ∈ 𝓝 z₀ := inter_mem (hV.mem_nhds hV0)
        (((F.isDisc C).contMDiffOn.continuousOn.continuousAt
          (isOpen_fingerBox.mem_nhds hz)).preimage_mem_nhds hW)
      obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 hpre
      obtain ⟨δ, hδ, hδρ⟩ : ∃ δ : ℝ, 0 < σ * δ ∧ |δ| < ρ := by
        rcases lt_or_gt_of_ne hσ with h | h
        · exact ⟨-(ρ / 2), by nlinarith, by rw [abs_neg, abs_of_pos (by linarith)]; linarith⟩
        · exact ⟨ρ / 2, by positivity, by rw [abs_of_pos (by linarith)]; linarith⟩
      have hm : z₀ - (δ : ℂ) ∈ ball z₀ ρ := by
        simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real] using hδρ
      refine ⟨_, (hρW hm).2, ⟨_, (hρW hm).1, rfl⟩, ?_⟩
      simp only [Φ, hg _ (hρW hm).1.1]
      have hre : (z₀ - (δ : ℂ)).re = c - δ := by simp [z₀]
      have him : (z₀ - (δ : ℂ)).im = z₀.im := by simp
      rw [hre, him, hΦ0]
      linarith [show σ * (c - (c - δ)) = σ * δ by ring]
    have hsum : (∑ C', if F.edge C c b ∈ F.edgeSet C' then
        (if F.parent C' = some D then 1 else 0) - (if D = C' then 1 else 0) else (0 : ℤ)) = k := by
      rw [Finset.sum_eq_single C (fun C' _ hne => if_neg ?_) (by simp),
        if_pos ⟨c, hc', b, rfl⟩]
      rintro ⟨c', hc'', b', he⟩
      exact disjoint_left.1 (F.chart_disjoint hne)
        ⟨_, F.edgePoint_mem_fingerBox hc'' b', he.symm⟩ ⟨z₀, hz, rfl⟩
    rw [hsum, mul_add, F.piece_eq_component D]
    refine sum_quarters_eq (F := Φ) hf hc F.isClosed_walls hfree (fun _ => ⟨_, hU, ?_, ?_, ?_, ?_⟩)
      ?_
    · exact (contDiff_fingerProfile.continuous.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn hgc)).sub
          (Complex.continuous_re.comp_continuousOn hgc)
    · rintro _ ⟨z, hz', rfl⟩
      simp only [Φ, hg z hz'.1, sub_eq_zero]
      refine ⟨fun h => mem_iUnion.2 ⟨F.arc C, (F.mem_upper C z hz'.1 _).2 ⟨rfl, h.symm⟩⟩,
        fun h => ?_⟩
      obtain ⟨l, hl'⟩ := mem_iUnion.1 h
      exact ((F.mem_upper C z hz'.1 l).1 hl').2.symm
    · refine mem_closure_iff_nhds.2 fun W hW => ?_
      obtain ⟨y, hy, hyV, hy0⟩ := hnear 1 one_ne_zero W hW
      exact ⟨y, hy, hyV, by simpa using hy0⟩
    · refine mem_closure_iff_nhds.2 fun W hW => ?_
      obtain ⟨y, hy, hyV, hy0⟩ := hnear (-1) (by norm_num) W hW
      exact ⟨y, hy, hyV, by simpa using hy0⟩
    · filter_upwards [hU]
      rintro _ ⟨z, ⟨hzb, hz0 : 0 < z.re⟩, rfl⟩ -
      have hnr : z ∉ fingerRoot := fun h => hz0.ne' h.1
      have hst : z ∈ fingerStrip ↔ z.re < fingerProfile z.im := ⟨fun h => h.2, fun h => ⟨hz0.le, h⟩⟩
      rw [← F.piece_eq_component D, F.dom_chart C D hzb]
      simp only [hnr, and_false, or_false, hst, Φ, hg z hzb, sub_pos, k, indicator_apply,
        Pi.one_apply]
      by_cases hlt : z.re < fingerProfile z.im <;> simp [hlt] <;> ring
  · have hsum : (∑ C', if p ∈ F.edgeSet C' then
        (if F.parent C' = some D then 1 else 0) - (if D = C' then 1 else 0) else (0 : ℤ)) = 0 :=
      Finset.sum_eq_zero fun C' _ => if_neg fun ⟨c', hc'', b', he⟩ => hbox C'
        ⟨_, F.edgePoint_mem_fingerBox hc'' b', he.symm⟩
    rw [hsum, add_zero, F.piece_eq_component D]
    have h := sum_quarters_eq (F := fun _ => (0 : ℝ)) (k := 0) (s := F.sample D) hf hc F.isClosed_walls
      hfree (fun h => absurd rfl h) ?_
    · simpa using h
    · filter_upwards [F.isClosed_iUnion_closedStrip.isOpen_compl.eventually_mem (x := p) fun h => by
        obtain ⟨C, hC⟩ := mem_iUnion.1 h
        exact hbox C (image_mono closedStrip_subset_fingerBox hC)] with y hy _
      rw [← F.piece_eq_component D, F.dom_eq_indicator D fun C' h =>
        hy (mem_iUnion.2 ⟨C', image_mono fingerStrip_subset h⟩)]
      simp

/-- **The point measure at a generator**: twice the point measure of the domain of a piece is the
number of the ends of the piece plus its defect. -/
theorem two_mul_pointMeasure_dom (D : Fin F.count) {x : E.SymProduct}
    (hx : x ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper)) :
    2 * FloerAnalysis.pointMeasure (range ∘ E.lower) (range ∘ E.upper) (F.dom D) x =
      ((pieceEnds E.lower F.source Pl Pu (F.piece D) + F.defect x D : ℤ) : ℚ) := by
  classical
  set m := SymmetricProductSpace.points x
  set P := F.piece D
  set ends : E.Surface → ℤ := fun p =>
    (∑ i ∈ Pl, (⋃ l ∈ ({i} : Finset (Fin E.size)), range (E.lower l)).indicator 1 p *
      circleEnds P (range (E.lower i))) +
    ∑ j ∈ Pu, (⋃ l ∈ ({j} : Finset (Fin E.size)), range (E.upper l)).indicator 1 p *
      circleEnds P (range (F.source j)) with hends
  have hmem : ∀ p ∈ m, p ∈ circleSet E.lower ∧ p ∈ circleSet E.upper := by
    intro p hp
    obtain ⟨⟨q, hq, hqx⟩, q', hq', hqx'⟩ := hx
    obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1
      (show p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk q) from hqx ▸ hp)
    obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1
      (show p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk q') from hqx' ▸ hp)
    exact ⟨mem_iUnion.2 ⟨k, hk ▸ hq k⟩, mem_iUnion.2 ⟨l, hl ▸ hq' l⟩⟩
  have hpoint : ∀ p ∈ m, 2 * FloerAnalysis.pointMeasureAt (range ∘ E.lower) (range ∘ E.upper)
      (F.dom D) p = ((ends p + F.defectAt D p : ℤ) : ℚ) := by
    intro p hp
    obtain ⟨hl, hu⟩ := hmem p hp
    rw [F.two_mul_pointMeasureAt_dom D hl hu]
    congr 1
    obtain ⟨i, hi⟩ := mem_iUnion.1 hl
    obtain ⟨j, hj⟩ := mem_iUnion.1 hu
    have hlow : (∑ l ∈ Pl, (⋃ k ∈ ({l} : Finset (Fin E.size)), range (E.lower k)).indicator 1 p *
        circleEnds P (range (E.lower l))) = if i ∈ Pl then circleEnds P {p} else 0 := by
      rw [← Finset.sum_ite_eq' Pl i fun _ => circleEnds P {p}]
      refine Finset.sum_congr rfl fun l hl' => ?_
      rcases eq_or_ne l i with rfl | hne
      · rw [if_pos rfl, indicator_of_mem (by simpa using hi), Pi.one_apply, one_mul,
          F.circleEnds_lower D hl' hi]
      · rw [if_neg hne, indicator_of_notMem, zero_mul]
        simpa using fun h => disjoint_left.1 (E.lower_pairwise_disjoint hne) h hi
    have hupp : (∑ l ∈ Pu, (⋃ k ∈ ({l} : Finset (Fin E.size)), range (E.upper k)).indicator 1 p *
        circleEnds P (range (F.source l))) =
          if j ∈ Pu then circleEnds P (range (F.source j)) else 0 := by
      rw [← Finset.sum_ite_eq' Pu j fun l => circleEnds P (range (F.source l))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases eq_or_ne l j with rfl | hne
      · rw [if_pos rfl, indicator_of_mem (by simpa using hj), Pi.one_apply, one_mul]
      · rw [if_neg hne, indicator_of_notMem, zero_mul]
        simpa using fun h => disjoint_left.1 (E.upper_pairwise_disjoint hne) h hj
    have hPl : i ∈ Pl ↔ p ∈ ⋃ l ∈ Pl, range (E.lower l) := by
      refine ⟨fun h => mem_iUnion₂.2 ⟨i, h, hi⟩, fun h => ?_⟩
      obtain ⟨l, hl', hpl⟩ := mem_iUnion₂.1 h
      by_contra hne
      exact disjoint_left.1 (E.lower_pairwise_disjoint fun e : l = i => hne (e ▸ hl')) hpl hi
    have hoff : p ∉ F.walls → circleEnds P {p} = 2 * P.indicator 1 p := fun h => by
      have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
      simp only [P, F.piece_eq_component D]
      exact circleEnds_singleton_of_notMem F.isClosed_walls h
    have hon : p ∈ F.walls → P.indicator (1 : E.Surface → ℤ) p = 0 := fun h =>
      indicator_of_notMem (fun hP => F.piece_subset D hP h) _
    simp only [hends, hlow, hupp, defectAt]
    rcases F.mem_crossing_cases hl hj with ⟨C, c, hc, b, rfl, rfl⟩ | ⟨hbox, hs, hsep⟩
    · have hedge : ∀ C', F.edge C c b ∈ F.edgeSet C' ↔ C' = C := fun C' =>
        ⟨fun ⟨c', hc', b', he⟩ => by
          by_contra hne
          exact disjoint_left.1 (F.chart_disjoint hne) ⟨_, F.edgePoint_mem_fingerBox hc' b', he.symm⟩
            ⟨_, F.edgePoint_mem_fingerBox hc b, rfl⟩, fun h => by subst h; exact ⟨c, hc, b, rfl⟩⟩
      simp only [hedge, Finset.sum_ite_eq', Finset.mem_univ, if_true, if_pos (F.arc_mem C),
        P, F.circleEnds_arc C D, indicator_apply (s := F.edgeSet D), Pi.one_apply]
      have hns : F.edge C c b ∈ F.walls ↔ i ∈ Pl := by
        refine ⟨fun h => h.elim hPl.2 fun h' => ?_, fun h => Or.inl (hPl.1 h)⟩
        obtain ⟨l, -, hl'⟩ := mem_iUnion₂.1 h'
        exact absurd ((F.mem_source C _ (F.edgePoint_mem_fingerBox hc b) l).1 hl').2
          (F.levels_subset C hc).1.ne'
      by_cases hw : i ∈ Pl
      · rw [if_pos hw, hon (hns.2 hw)]
        split_ifs <;> omega
      · rw [if_neg hw, hoff fun h => hw (hns.1 h)]
        simp only [P]
        split_ifs <;> omega
    · have hedge : ∀ C', p ∉ F.edgeSet C' := fun C' ⟨c', hc', b', he⟩ =>
        hbox C' ⟨_, F.edgePoint_mem_fingerBox hc' b', he.symm⟩
      simp only [hedge, if_false, Finset.sum_const_zero, indicator_of_notMem (hedge D)]
      by_cases hju : j ∈ Pu
      · have hw : i ∉ Pl := fun h => hsep hju (hPl.1 h)
        rw [if_neg hw, if_pos hju, F.circleEnds_source D hju hs,
          hon (Or.inr (mem_iUnion₂.2 ⟨j, hju, hs⟩))]
        ring
      · rw [if_neg hju]
        by_cases hw : i ∈ Pl
        · rw [if_pos hw, hon (Or.inl (hPl.1 hw))]
          ring
        · rw [if_neg hw, hoff]
          · ring
          rintro (h | h)
          · exact hw (hPl.2 h)
          · obtain ⟨l, hl', hpl⟩ := mem_iUnion₂.1 h
            exact hju ((show l = j by
              by_contra hne
              exact disjoint_left.1 (F.source_pairwise_disjoint hne) hpl hs) ▸ hl')
  have htot : (m.map ends).sum = pieceEnds E.lower F.source Pl Pu P := by
    simp only [hends, Multiset.sum_map_add, pieceEnds]
    rw [Multiset.sum_map_sum, Multiset.sum_map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
    · rw [Multiset.sum_map_mul_right, sum_indicator_points E.isCurveFamily_lower {l} hx.1]
      simp
    · rw [Multiset.sum_map_mul_right, sum_indicator_points E.isCurveFamily_upper {l} hx.2]
      simp
  rw [FloerAnalysis.pointMeasure, ← Multiset.sum_map_mul_left, Multiset.map_congr rfl hpoint,
    ← htot, defect, ← Multiset.sum_map_add, Int.cast_multiset_sum, Multiset.map_map]
  rfl

end Sutured.FingerSystem

end
