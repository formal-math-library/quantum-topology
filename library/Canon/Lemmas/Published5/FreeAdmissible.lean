/-
Two small crossing circles and a basepoint, added to an admissible diagram.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.QuarterMeans
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.Links5.AddPair
import Canon.Lemmas.Published5.TwoDiscs

/-!
# Free stabilisations of admissible diagrams

If a pointed Heegaard diagram is admissible, then it remains so when two small circles that cross in
two points are added, together with a basepoint inside both.  A periodic domain without negative
multiplicities vanishes inside both circles; outside of them it is a periodic domain of the old
diagram, so it vanishes there too, and then at a crossing the two lunes have the sum zero.

## Main results

* `Published5.FreeAdmissible.isAdmissible_addPair`.
-/

open Set Metric Topology FloerAnalysis FloerAnalysis.CornerChart Manifold3

open scoped Manifold ContDiff

noncomputable section

namespace Published5

section Disc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The point near `x` with the coordinate `w`, in the unit `ε`. -/
def discPoint (x : S) (ε : ℝ) (w : ℂ) : S := (chartAt ℂ x).symm (chartAt ℂ x x + ε * w)

namespace IsClearDisc

variable {x : S} {K : Set S} {ε : ℝ} (h : IsClearDisc x K ε)

include h

theorem coordinate_mem_iff {t r : ℝ} {w : ℂ} :
    chartAt ℂ x x + ε * w ∈ closedBall (chartAt ℂ x x + (t * ε : ℝ)) (r * ε) ↔
      w ∈ closedBall (t : ℂ) r := by
  rw [mem_closedBall, mem_closedBall, dist_add_left, dist_eq_norm, dist_eq_norm,
    show (ε * w - (t * ε : ℝ) : ℂ) = ε * (w - t) by push_cast; ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h.1.le, mul_comm, mul_le_mul_iff_left₀ h.1]

theorem coordinate_mem {w : ℂ} (hw : w ∈ closedBall ((0 : ℝ) : ℂ) 8) :
    chartAt ℂ x x + ε * w ∈ closedBall (chartAt ℂ x x) (8 * ε) := by
  have := (h.coordinate_mem_iff (t := 0) (r := 8)).2 hw
  simpa using this

theorem continuousOn_discPoint : ContinuousOn (discPoint x ε) (closedBall ((0 : ℝ) : ℂ) 8) :=
  (chartAt ℂ x).continuousOn_symm.comp (by fun_prop) fun _ hw => h.2.1 (h.coordinate_mem hw)

theorem discPoint_notMem {w : ℂ} (hw : w ∈ closedBall ((0 : ℝ) : ℂ) 8) : discPoint x ε w ∉ K :=
  disjoint_left.1 h.2.2 ⟨_, h.coordinate_mem hw, rfl⟩

theorem discPoint_mem_range_iff {t : ℝ} (ht : |t| ≤ 6) {w : ℂ}
    (hw : w ∈ closedBall ((0 : ℝ) : ℂ) 8) :
    discPoint x ε w ∈ range (nearCircle x ε t) ↔ w ∈ sphere (t : ℂ) 2 := by
  rw [h.range_nearCircle, discPoint, (chartAt ℂ x).symm.injOn.mem_image_iff
    (sphere_subset_closedBall.trans ((h.closedBall_subset (by linarith)).trans h.2.1))
    (h.2.1 (h.coordinate_mem hw)), mem_sphere, mem_sphere, dist_add_left, dist_eq_norm,
    dist_eq_norm, show (ε * w - (t * ε : ℝ) : ℂ) = ε * (w - t) by push_cast; ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg h.1.le, mul_comm, mul_left_inj' h.1.ne']

/-- Every point of the chart has a coordinate. -/
theorem exists_discPoint_eq (ξ : ℂ) :
    ∃ w : ℂ, discPoint x ε w = (chartAt ℂ x).symm ξ ∧ ‖ξ - chartAt ℂ x x‖ = ε * ‖w‖ := by
  have hε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.1.ne'
  have e : (ε : ℂ) * ((ξ - chartAt ℂ x x) / ε) = ξ - chartAt ℂ x x := by field_simp
  refine ⟨(ξ - chartAt ℂ x x) / ε, congrArg (chartAt ℂ x).symm (by rw [e]; ring), ?_⟩
  rw [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1.le, e]

/-- The coordinate of a point near `x`. -/
theorem coordinate_discPoint {w : ℂ} (hw : w ∈ closedBall ((0 : ℝ) : ℂ) 8) :
    (chartAt ℂ x (discPoint x ε w) - chartAt ℂ x x) / ε = w := by
  have hε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.1.ne'
  rw [discPoint, (chartAt ℂ x).right_inv (h.2.1 (h.coordinate_mem hw)), add_sub_cancel_left,
    mul_div_cancel_left₀ _ hε]

theorem isOpen_image_discPoint : IsOpen (discPoint x ε '' ball ((0 : ℝ) : ℂ) 8) := by
  have e : discPoint x ε '' ball ((0 : ℝ) : ℂ) 8 =
      (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (8 * ε) := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h.1.le, mul_comm, mul_lt_mul_iff_left₀ h.1]
      simpa using hw
    · rintro ⟨ξ, hξ, rfl⟩
      obtain ⟨w, hw, hn⟩ := h.exists_discPoint_eq ξ
      rw [mem_ball_iff_norm, hn, mul_comm, mul_lt_mul_iff_left₀ h.1] at hξ
      exact ⟨w, by simpa using hξ, hw⟩
  rw [e]
  exact (chartAt ℂ x).symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans h.2.1)

theorem isClosed_image_discPoint [T2Space S] :
    IsClosed (discPoint x ε '' closedBall ((0 : ℝ) : ℂ) 6) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_discPoint.mono
    (closedBall_subset_closedBall (by norm_num)))).isClosed

end IsClearDisc

end Disc

namespace FreeAdmissible

variable {D : PointedDiagram} {x : D.Surface} {ε : ℝ}

/-- The circles of a family with one more circle. -/
theorem circleSet_cons {M : Type*} {d : ℕ} (c : Circle → M) (γ : Fin d → Circle → M) :
    circleSet (Fin.cons c γ : Fin (d + 1) → Circle → M) = range c ∪ circleSet γ := by
  ext p
  simp [circleSet, Fin.exists_fin_succ]

variable (D x ε) in
/-- The lower circles together with the new one. -/
def lowerSet : Set D.Surface := range (nearCircle x ε (-3)) ∪ circleSet D.lower

variable (D x ε) in
/-- The upper circles together with the new one. -/
def upperSet : Set D.Surface := range (nearCircle x ε 0) ∪ circleSet D.upper

variable (h : IsClearDisc x (marking D) ε)

include h

/-- In the disc about `x` the new circles are the only ones. -/
theorem discPoint_mem_iff {w : ℂ} (hw : w ∈ closedBall ((0 : ℝ) : ℂ) 8) :
    (discPoint x ε w ∈ lowerSet D x ε ↔ w ∈ sphere ((-3 : ℝ) : ℂ) 2) ∧
      (discPoint x ε w ∈ upperSet D x ε ↔ w ∈ sphere ((0 : ℝ) : ℂ) 2) := by
  have h0 := h.discPoint_notMem hw
  rw [lowerSet, upperSet, mem_union, mem_union, h.discPoint_mem_range_iff (by norm_num [abs_le]) hw,
    h.discPoint_mem_range_iff (by norm_num [abs_le]) hw]
  exact ⟨or_iff_left fun h' => h0 (Or.inl (Or.inl h')), or_iff_left fun h' =>
    h0 (Or.inl (Or.inr h'))⟩

/-- Outside the disc about `x` the circles are the old ones. -/
theorem mem_iff_of_notMem {p : D.Surface} (hp : p ∉ discPoint x ε '' closedBall ((0 : ℝ) : ℂ) 6) :
    (p ∈ circleSet D.lower ↔ p ∈ lowerSet D x ε) ∧
      (p ∈ circleSet D.upper ↔ p ∈ upperSet D x ε) := by
  have key : ∀ t : ℝ, |t| ≤ 4 → p ∉ range (nearCircle x ε t) := fun t ht hp' => by
    rw [h.range_nearCircle] at hp'
    obtain ⟨ξ, hξ, rfl⟩ := hp'
    obtain ⟨w, hw, hn⟩ := h.exists_discPoint_eq ξ
    refine hp ⟨w, ?_, hw⟩
    have h1 : ‖ξ - chartAt ℂ x x‖ ≤ 2 * ε + |t| * ε := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub ξ (chartAt ℂ x x + (t * ε : ℝ)) (chartAt ℂ x x)
      rw [mem_sphere_iff_norm.1 hξ, add_sub_cancel_left, Complex.norm_real, norm_mul,
        Real.norm_of_nonneg h.1.le, Real.norm_eq_abs] at h2
      exact h2
    rw [hn] at h1
    have h3 : ‖w‖ ≤ 6 := by nlinarith [h.1, norm_nonneg w]
    simpa using h3
  exact ⟨(or_iff_right (key (-3) (by norm_num [abs_le]))).symm,
    (or_iff_right (key 0 (by norm_num))).symm⟩

variable {b : Set D.Surface} {φ : D.Surface → ℤ}
  (hφ : IsPeriodicDomain univ (lowerSet D x ε) (upperSet D x ε) b φ)

include hφ

/-- A domain is constant on the connected parts of the disc about `x` without the new circles. -/
theorem eq_of_isPreconnected {T : Set ℂ} (hT : IsPreconnected T)
    (h8 : T ⊆ closedBall ((0 : ℝ) : ℂ) 8) (h3 : Disjoint T (sphere ((-3 : ℝ) : ℂ) 2))
    (h0 : Disjoint T (sphere ((0 : ℝ) : ℂ) 2)) {u v : ℂ} (hu : u ∈ T) (hv : v ∈ T) :
    φ (discPoint x ε v) = φ (discPoint x ε u) := by
  have hsub : discPoint x ε '' T ⊆ univ \ (lowerSet D x ε ∪ upperSet D x ε) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨mem_univ _, fun h' => ?_⟩
    rw [mem_union, (discPoint_mem_iff h (h8 hw)).1, (discPoint_mem_iff h (h8 hw)).2] at h'
    exact h'.elim (disjoint_left.1 h3 hw) (disjoint_left.1 h0 hw)
  exact hφ.1 _ (hsub ⟨u, hu, rfl⟩) _ ((hT.image _ (h.continuousOn_discPoint.mono
    h8)).subset_connectedComponentIn ⟨u, hu, rfl⟩ hsub ⟨v, hv, rfl⟩)

omit h hφ in
/-- The sum over the quarters is the alternating sum of the values at their middles. -/
theorem sum_eq_alternatingSum {M : Type*} [TopologicalSpace M] (f : M → ℤ)
    (c : OpenPartialHomeomorph (univ : Set M) ℂ) :
    ∑ j : ZMod 4, (-1) ^ j.val * f (quadrantPoint c j) = alternatingSum f c := by
  have e : ∀ g : ZMod 4 → ℤ, ∑ j, g j = g 0 + g 1 + g 2 + g 3 := Fin.sum_univ_four
  rw [e, alternatingSum, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  ring

open Classical in
variable (x ε φ) in
omit h hφ in
/-- The domain `φ` outside the disc about `x`, continued into the disc by its value beside it. -/
def continued (p : D.Surface) : ℤ :=
  if p ∈ discPoint x ε '' closedBall ((0 : ℝ) : ℂ) 6 then φ (discPoint x ε 7) else φ p

/-- In the disc about `x` the continued domain has one value. -/
theorem continued_discPoint {w : ℂ} (hw : w ∈ ball ((0 : ℝ) : ℂ) 8) :
    continued x ε φ (discPoint x ε w) = φ (discPoint x ε 7) := by
  rw [continued]
  split_ifs with h6
  · rfl
  have h7 : (7 : ℂ) ∈ TwoDiscs.outer := by
    rw [TwoDiscs.mem_outer]
    norm_num
  have hwo : w ∈ TwoDiscs.outer := by
    have h6' : w ∉ closedBall ((0 : ℝ) : ℂ) 6 := fun h' => h6 ⟨w, h', rfl⟩
    rw [TwoDiscs.mem_closedBall_iff (by norm_num), not_le] at h6'
    rw [TwoDiscs.mem_ball_iff (by norm_num)] at hw
    rw [TwoDiscs.mem_outer]
    exact ⟨by linarith, by nlinarith [sq_nonneg (w.re + 6)], by linarith⟩
  refine eq_of_isPreconnected h hφ TwoDiscs.isPreconnected_outer
    (sdiff_subset.trans ball_subset_closedBall) ?_ ?_ h7 hwo
  · exact disjoint_left.2 fun v hv hv' => hv.2 (Or.inl (sphere_subset_closedBall hv'))
  · exact disjoint_left.2 fun v hv hv' => hv.2 (Or.inr (sphere_subset_closedBall hv'))

/-- The continued domain is constant on the old regions. -/
theorem continued_eq {p : D.Surface} (hp : p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper))
    {q : D.Surface}
    (hq : q ∈ connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) p) :
    continued x ε φ q = continued x ε φ p := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  refine isPreconnected_connectedComponentIn.constant (fun a ha => ?_) hq
    (mem_connectedComponentIn hp)
  refine ContinuousAt.continuousWithinAt ?_
  have hK := h.isClosed_image_discPoint
  by_cases ha8 : a ∈ discPoint x ε '' ball ((0 : ℝ) : ℂ) 8
  · refine (continuousAt_const (y := φ (discPoint x ε 7))).congr ?_
    filter_upwards [h.isOpen_image_discPoint.mem_nhds ha8]
    rintro _ ⟨w, hw, rfl⟩
    exact (continued_discPoint h hφ hw).symm
  · have ha6 : a ∉ discPoint x ε '' closedBall ((0 : ℝ) : ℂ) 6 := fun h' =>
      ha8 (image_mono (closedBall_subset_ball (by norm_num)) h')
    have ha0 := connectedComponentIn_subset _ _ ha
    set O := (univ \ (circleSet D.lower ∪ circleSet D.upper)) \
      discPoint x ε '' closedBall ((0 : ℝ) : ℂ) 6
    have hO : IsOpen O :=
      (isOpen_univ.sdiff ((isClosed_lower D).union (isClosed_upper D))).sdiff hK
    have hsub : O ⊆ univ \ (lowerSet D x ε ∪ upperSet D x ε) := fun y hy => ⟨mem_univ y, fun h' =>
      hy.1.2 (h'.imp (mem_iff_of_notMem h hy.2).1.2 (mem_iff_of_notMem h hy.2).2.2)⟩
    refine (continuousAt_const (y := φ a)).congr ?_
    filter_upwards [hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn ⟨ha0, ha6⟩)]
      with y hy
    rw [continued, if_neg (connectedComponentIn_subset _ _ hy).2]
    exact (hφ.1 a (hsub ⟨ha0, ha6⟩) y (connectedComponentIn_mono a hsub hy)).symm

/-- The continued domain is a periodic domain of the old diagram. -/
theorem isPeriodicDomain_continued (hb : range D.w ⊆ b) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w)
      (continued x ε φ) := by
  have hout : ∀ p ∈ marking D, p ∉ discPoint x ε '' closedBall ((0 : ℝ) : ℂ) 6 := by
    rintro _ hp ⟨w, hw, rfl⟩
    exact h.discPoint_notMem (closedBall_subset_closedBall (by norm_num) hw) hp
  refine ⟨fun p hp q hq => continued_eq h hφ hp hq, fun p hp => ?_, fun p hp c hc q hq => ?_⟩
  · rw [continued, if_neg (hout p (Or.inr hp))]
    exact hφ.2.1 p (hb hp)
  · have hp6 := hout p (Or.inl (Or.inl hp.1))
    obtain ⟨c', hc', hc'', hU⟩ := exists_isCrossingChart_of_germ hc
      (h.isClosed_image_discPoint.isOpen_compl.mem_nhds hp6)
      (fun y hy => (mem_iff_of_notMem h hy).1) (fun y hy => (mem_iff_of_notMem h hy).2)
    have hcont : ∀ y ∉ circleSet D.lower ∪ circleSet D.upper,
        ∀ z ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ y,
          continued x ε φ z = continued x ε φ y := fun y hy z hz =>
      continued_eq h hφ ⟨mem_univ y, hy⟩ (by rwa [← compl_eq_univ_sdiff])
    have h0 : alternatingSum (continued x ε φ) c' = 0 := by
      have e : ∀ j, continued x ε φ (quadrantPoint c' j) = φ (quadrantPoint c' j) := fun j =>
        if_neg (hU _ (sector_subset_ball j (middle_mem_sector j)))
      rw [alternatingSum, e, e, e, e]
      exact DomainBoundary.alternatingSum_eq_zero hφ
        ⟨(mem_iff_of_notMem h hp6).1.1 hp.1, (mem_iff_of_notMem h hp6).2.1 hp.2⟩ hc''
    have e : ∀ j, continued x ε φ (q j) = continued x ε φ (quadrantPoint c j) := fun j => by
      obtain ⟨z, hz, hzq⟩ := hq j
      exact hzq ▸ apply_eq_quadrantPoint hcont hc hz
    simp only [e, sum_eq_alternatingSum]
    rcases alternatingSum_eq_or_neg hcont hc hc' with h' | h' <;> simp [h', h0]

/-- The values of a domain in the four regions of the disc about `x`. -/
theorem apply_discPoint {w : ℂ} (hw : w ∈ ball ((0 : ℝ) : ℂ) 8) :
    (w ∉ closedBall ((-3 : ℝ) : ℂ) 2 → w ∉ closedBall ((0 : ℝ) : ℂ) 2 →
      φ (discPoint x ε w) = φ (discPoint x ε 7)) ∧
    (w ∉ closedBall ((-3 : ℝ) : ℂ) 2 → w ∈ ball ((0 : ℝ) : ℂ) 2 →
      φ (discPoint x ε w) = φ (discPoint x ε 1)) ∧
    (w ∈ ball ((-3 : ℝ) : ℂ) 2 → w ∉ closedBall ((0 : ℝ) : ℂ) 2 →
      φ (discPoint x ε w) = φ (discPoint x ε (-4))) ∧
    (w ∈ ball ((-3 : ℝ) : ℂ) 2 → w ∈ ball ((0 : ℝ) : ℂ) 2 →
      φ (discPoint x ε w) = φ (discPoint x ε (-3 / 2))) := by
  have key : ∀ {T : Set ℂ}, IsPreconnected T → T ⊆ closedBall ((0 : ℝ) : ℂ) 8 →
      (∀ w ∈ T, w ∉ sphere ((-3 : ℝ) : ℂ) 2 ∧ w ∉ sphere ((0 : ℝ) : ℂ) 2) → w ∈ T → ∀ w' ∈ T,
        φ (discPoint x ε w) = φ (discPoint x ε w') := fun hT h8 hs hw w' hw' =>
    eq_of_isPreconnected h hφ hT h8 (disjoint_left.2 fun v hv => (hs v hv).1)
      (disjoint_left.2 fun v hv => (hs v hv).2) hw' hw
  have hin : ∀ {t : ℝ} {v : ℂ}, v ∈ ball (t : ℂ) 2 → v ∉ sphere (t : ℂ) 2 := fun hv h' =>
    (mem_ball.1 hv).ne (mem_sphere.1 h')
  have hout : ∀ {t : ℝ} {v : ℂ}, v ∉ closedBall (t : ℂ) 2 → v ∉ sphere (t : ℂ) 2 := fun hv h' =>
    hv (sphere_subset_closedBall h')
  have h28 : ∀ {t : ℝ}, |t| ≤ 3 → ball (t : ℂ) 2 ⊆ closedBall ((0 : ℝ) : ℂ) 8 := fun ht =>
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, sub_zero, Real.norm_eq_abs]
      linarith))
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · refine key TwoDiscs.isPreconnected_outer (sdiff_subset.trans ball_subset_closedBall)
      (fun v hv => ⟨hout fun h' => hv.2 (Or.inl h'), hout fun h' => hv.2 (Or.inr h')⟩)
      ⟨hw, fun h' => h'.elim h1 h2⟩ 7 ?_
    rw [TwoDiscs.mem_outer]
    norm_num
  · refine key TwoDiscs.isPreconnected_lune' (sdiff_subset.trans (h28 (by norm_num)))
      (fun v hv => ⟨hout hv.2, hin hv.1⟩) ⟨h2, h1⟩ 1 ?_
    rw [mem_sdiff, TwoDiscs.mem_ball_iff two_pos, TwoDiscs.mem_closedBall_iff two_pos]
    norm_num
  · refine key TwoDiscs.isPreconnected_lune (sdiff_subset.trans (h28 (by norm_num)))
      (fun v hv => ⟨hin hv.1, hout hv.2⟩) ⟨h1, h2⟩ (-4) ?_
    rw [TwoDiscs.mem_lune]
    norm_num
  · refine key ((convex_ball ((-3 : ℝ) : ℂ) 2).inter (convex_ball ((0 : ℝ) : ℂ) 2)).isPreconnected
      (inter_subset_left.trans (h28 (by norm_num))) (fun v hv => ⟨hin hv.1, hin hv.2⟩)
      ⟨h1, h2⟩ (-3 / 2) ?_
    rw [mem_inter_iff, TwoDiscs.mem_ball_iff two_pos, TwoDiscs.mem_ball_iff two_pos]
    norm_num

omit h hφ in
theorem sign_mul {s e u v : ℝ} (h1 : 0 < s * u) (h2 : 0 < e * (u * v)) : 0 < e * s * v := by
  refine pos_of_mul_pos_left (b := u * u) ?_ (mul_self_nonneg u)
  convert mul_pos h1 h2 using 1
  ring

/-- At a crossing of the new circles the values in the two lunes have the same sum as those in the
lens and outside. -/
theorem lune_add_lune {w₀ : ℂ} (h3 : w₀ ∈ sphere ((-3 : ℝ) : ℂ) 2)
    (h0 : w₀ ∈ sphere ((0 : ℝ) : ℂ) 2)
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : IsCrossingChart univ (lowerSet D x ε) (upperSet D x ε) (discPoint x ε w₀) c)
    (hU : ∀ z ∈ ball (0 : ℂ) 1, (c.symm z : D.Surface) ∈ discPoint x ε '' ball ((0 : ℝ) : ℂ) 8) :
    φ (discPoint x ε (-4)) + φ (discPoint x ε 1) =
      φ (discPoint x ε (-3 / 2)) + φ (discPoint x ε 7) := by
  set W : ℂ → ℂ := fun z => (chartAt ℂ x (c.symm z) - chartAt ℂ x x) / ε
  have hball : ball ((0 : ℝ) : ℂ) 8 ⊆ closedBall ((0 : ℝ) : ℂ) 8 := ball_subset_closedBall
  have hw8 : w₀ ∈ ball ((0 : ℝ) : ℂ) 8 :=
    closedBall_subset_ball (by norm_num) (sphere_subset_closedBall h0)
  have hW : ∀ z ∈ ball (0 : ℂ) 1, W z ∈ ball ((0 : ℝ) : ℂ) 8 ∧ discPoint x ε (W z) = c.symm z :=
    fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hU z hz
      have e : W z = w := by
        simp only [W, ← hwz]
        exact h.coordinate_discPoint (hball hw)
      rw [e]
      exact ⟨hw, hwz⟩
  have hcont : ContinuousOn W (ball 0 1) := by
    refine ((ContinuousOn.comp (chartAt ℂ x).continuousOn
      (continuous_subtype_val.comp_continuousOn (hc.1 ▸ c.continuousOn_symm)) fun z hz => ?_).sub
        continuousOn_const).div_const _
    show (c.symm z : D.Surface) ∈ (chartAt ℂ x).source
    rw [← (hW z hz).2]
    exact (chartAt ℂ x).map_target (h.2.1 (h.coordinate_mem (hball (hW z hz).1)))
  have hnear : ∀ᶠ w in 𝓝 w₀, ∃ z ∈ ball (0 : ℂ) 1, W z = w := by
    have h8 : closedBall ((0 : ℝ) : ℂ) 8 ∈ 𝓝 w₀ :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hw8) hball
    have hcw : ContinuousAt
        (fun w => (⟨discPoint x ε w, mem_univ _⟩ : (univ : Set D.Surface))) w₀ :=
      IsInducing.subtypeVal.continuousAt_iff.2 (h.continuousOn_discPoint.continuousAt h8)
    have hs : c.source ∈ 𝓝 (⟨discPoint x ε w₀, mem_univ _⟩ : (univ : Set D.Surface)) := by
      rw [← show c.symm 0 = ⟨discPoint x ε w₀, mem_univ _⟩ from Subtype.ext hc.2.1]
      exact c.open_source.mem_nhds (c.map_target (hc.1 ▸ mem_ball_self one_pos))
    filter_upwards [hcw.preimage_mem_nhds hs, h8] with w hw hw8
    refine ⟨c ⟨discPoint x ε w, mem_univ _⟩, hc.1 ▸ c.map_source hw, ?_⟩
    simp only [W]
    rw [c.left_inv hw]
    exact h.coordinate_discPoint hw8
  have hside : ∀ t : ℝ, w₀ ∈ sphere (t : ℂ) 2 → (∃ z ∈ ball (0 : ℂ) 1, ‖W z - t‖ - 2 < 0) ∧
      ∃ z ∈ ball (0 : ℂ) 1, 0 < ‖W z - t‖ - 2 := fun t ht => by
    constructor
    · have h1 : w₀ ∈ closure (ball (t : ℂ) 2) := by
        rw [closure_ball _ two_ne_zero]
        exact sphere_subset_closedBall ht
      obtain ⟨w, hw, z, hz, rfl⟩ := ((mem_closure_iff_frequently.1 h1).and_eventually hnear).exists
      exact ⟨z, hz, by rwa [sub_neg, ← mem_ball_iff_norm]⟩
    · have h1 : w₀ ∈ closure (closedBall (t : ℂ) 2)ᶜ := by
        rw [closure_compl, interior_closedBall _ two_ne_zero]
        exact fun h' => (mem_ball.1 h').ne (mem_sphere.1 ht)
      obtain ⟨w, hw, z, hz, rfl⟩ := ((mem_closure_iff_frequently.1 h1).and_eventually hnear).exists
      exact ⟨z, hz, by rwa [mem_compl_iff, mem_closedBall_iff_norm, not_le, ← sub_pos] at hw⟩
  have hzero : ∀ z ∈ ball (0 : ℂ) 1, (‖W z - (-3 : ℝ)‖ - 2 = 0 ↔ Complex.imCLM z = 0) ∧
      (‖W z - (0 : ℝ)‖ - 2 = 0 ↔ Complex.reCLM z = 0) := fun z hz => by
    have h1 := discPoint_mem_iff h (hball (hW z hz).1)
    rw [(hW z hz).2, (hc.2.2 z hz).1, (hc.2.2 z hz).2] at h1
    rw [sub_eq_zero, ← mem_sphere_iff_norm, sub_eq_zero, ← mem_sphere_iff_norm]
    exact ⟨h1.1.symm, h1.2.symm⟩
  obtain ⟨a, ha⟩ := TwoDiscs.exists_side
    ((hcont.sub continuousOn_const).norm.sub continuousOn_const) Complex.imCLM
    (fun z hz => (hzero z hz).1) (hside _ h3).1 (hside _ h3).2
  obtain ⟨b', hb'⟩ := TwoDiscs.exists_side
    ((hcont.sub continuousOn_const).norm.sub continuousOn_const) Complex.reCLM
    (fun z hz => (hzero z hz).2) (hside _ h0).1 (hside _ h0).2
  set V : ℤˣ → ℤˣ → ℤ := fun u v => if u = 1 then (if v = 1 then φ (discPoint x ε 7) else
    φ (discPoint x ε 1)) else if v = 1 then φ (discPoint x ε (-4)) else φ (discPoint x ε (-3 / 2))
  have hV : ∀ z ∈ ball (0 : ℂ) 1, ∀ u v : ℤˣ, 0 < ((u : ℤ) : ℝ) * (‖W z - (-3 : ℝ)‖ - 2) →
      0 < ((v : ℤ) : ℝ) * (‖W z - (0 : ℝ)‖ - 2) → φ (c.symm z) = V u v := by
    intro z hz u v hu hv
    rw [← (hW z hz).2]
    obtain ⟨h1, h2, h3, h4⟩ := apply_discPoint h hφ (hW z hz).1
    have out : ∀ t : ℝ, 0 < (((1 : ℤˣ) : ℤ) : ℝ) * (‖W z - t‖ - 2) → W z ∉ closedBall (t : ℂ) 2 :=
      fun t h => by
        rw [mem_closedBall_iff_norm, not_le]
        simpa using h
    have inn : ∀ t : ℝ, 0 < (((-1 : ℤˣ) : ℤ) : ℝ) * (‖W z - t‖ - 2) → W z ∈ ball (t : ℂ) 2 :=
      fun t h => by
        rw [mem_ball_iff_norm]
        simpa using h
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · exact (h1 (out _ hu) (out _ hv)).trans (by simp [V])
    · exact (h2 (out _ hu) (inn _ hv)).trans (by simp [V])
    · exact (h3 (inn _ hu) (out _ hv)).trans (by simp [V])
    · exact (h4 (inn _ hu) (inn _ hv)).trans (by simp [V])
  have hj : ∀ j : ZMod 4, φ (quadrantPoint c j) =
      V (a * (-1) ^ (j.val / 2)) (b' * (-1) ^ ((j.val + 1) / 2)) := fun j => by
    have hz := middle_mem_sector j
    obtain ⟨-, hre, him⟩ := (mem_sector_iff j _).1 hz
    have hz1 := sector_subset_ball j hz
    refine hV _ hz1 _ _ ?_ ?_
    · have := ha _ hz1 (im_ne_zero_of_mem_sector hz)
      simpa using sign_mul him this
    · have := hb' _ hz1 (re_ne_zero_of_mem_sector hz)
      simpa using sign_mul hre this
  have h' := DomainBoundary.alternatingSum_eq_zero hφ
    ⟨(discPoint_mem_iff h (hball hw8)).1.2 h3, (discPoint_mem_iff h (hball hw8)).2.2 h0⟩ hc
  rw [alternatingSum, hj, hj, hj, hj, show (0 : ZMod 4).val = 0 from rfl,
    show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl] at h'
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b' with rfl | rfl <;>
    simp [V] at h' <;> linarith

omit hφ in
/-- **Free stabilisations keep admissibility.**  An admissible diagram stays admissible when two
small crossing circles and a basepoint inside both are added. -/
theorem isAdmissible_addPair (hD : D.IsAdmissible) : (addPair h).IsAdmissible := by
  have key : ∀ φ : D.Surface → ℤ, IsPeriodicDomain univ (lowerSet D x ε) (upperSet D x ε)
      (range (Fin.cons (nearPoint x ε (-3 / 2)) D.w : Fin (D.k + 1) → D.Surface)) φ →
      (∀ y ∈ univ \ (lowerSet D x ε ∪ upperSet D x ε), 0 ≤ φ y) →
        ∀ y ∈ univ \ (lowerSet D x ε ∪ upperSet D x ε), φ y = 0 := by
    intro φ hφ hpos
    have hpos' : ∀ {w : ℂ}, w ∈ closedBall ((0 : ℝ) : ℂ) 8 → w ∉ sphere ((-3 : ℝ) : ℂ) 2 →
        w ∉ sphere ((0 : ℝ) : ℂ) 2 → 0 ≤ φ (discPoint x ε w) := fun hw h3 h0 =>
      hpos _ ⟨mem_univ _, fun h' => h'.elim (fun h' => h3 ((discPoint_mem_iff h hw).1.1 h'))
        fun h' => h0 ((discPoint_mem_iff h hw).2.1 h')⟩
    have h7 : 0 ≤ φ (discPoint x ε 7) := hpos' (by simp; norm_num) (by norm_num [dist_eq_norm])
      (by norm_num [dist_eq_norm])
    have h4 : 0 ≤ φ (discPoint x ε (-4)) := hpos' (by simp; norm_num) (by norm_num [dist_eq_norm])
      (by norm_num [dist_eq_norm])
    have h1 : 0 ≤ φ (discPoint x ε 1) := hpos' (by simp) (by norm_num [dist_eq_norm])
      (by norm_num [dist_eq_norm])
    have hold := hD _ (isPeriodicDomain_continued h hφ (by
      rintro _ ⟨m, rfl⟩
      exact ⟨m.succ, rfl⟩)) fun y hy => by
        rw [continued]
        split_ifs with h6
        · exact h7
        · exact hpos y ⟨mem_univ y, fun h' => hy.2 (h'.imp (mem_iff_of_notMem h h6).1.2
            (mem_iff_of_notMem h h6).2.2)⟩
    have hmark : ∀ {w : ℂ}, w ∈ closedBall ((0 : ℝ) : ℂ) 8 →
        discPoint x ε w ∈ univ \ (circleSet D.lower ∪ circleSet D.upper) := fun hw =>
      ⟨mem_univ _, fun h' => h.discPoint_notMem hw (Or.inl h')⟩
    have e7 : φ (discPoint x ε 7) = 0 := by
      rw [← continued_discPoint h hφ (w := 0) (by simp)]
      exact hold _ (hmark (by simp))
    have e3 : φ (discPoint x ε (-3 / 2)) = 0 := by
      refine hφ.2.1 _ ⟨0, ?_⟩
      show nearPoint x ε (-3 / 2) = _
      rw [nearPoint, discPoint]
      congr 2
      push_cast
      ring
    have hsum : φ (discPoint x ε (-4)) + φ (discPoint x ε 1) = 0 := by
      have h7' : √(7 : ℝ) * √7 = 7 := Real.mul_self_sqrt (by norm_num)
      set w₀ : ℂ := ⟨-3 / 2, √7 / 2⟩
      have hw : ∀ t : ℝ, (-3 / 2 - t) ^ 2 = 9 / 4 → w₀ ∈ sphere (t : ℂ) 2 := fun t ht => by
        rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) two_pos.le, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [w₀, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
        linear_combination ht + h7' / 4
      have hw3 := hw (-3) (by norm_num)
      have hw0 := hw 0 (by norm_num)
      have hw8 : w₀ ∈ ball ((0 : ℝ) : ℂ) 8 :=
        closedBall_subset_ball (by norm_num) (sphere_subset_closedBall hw0)
      have hmem := discPoint_mem_iff h (ball_subset_closedBall hw8)
      obtain ⟨c, hc⟩ : ∃ c, IsCrossingChart univ (lowerSet D x ε) (upperSet D x ε)
          (discPoint x ε w₀) c := by
        have e1 := Set.ext_iff.1 (circleSet_cons (nearCircle x ε (-3)) D.lower)
        have e2 := Set.ext_iff.1 (circleSet_cons (nearCircle x ε 0) D.upper)
        obtain ⟨c, hc⟩ := (addPair h).exists_isCrossingChart (p := discPoint x ε w₀)
          ⟨(e1 _).2 (hmem.1.2 hw3), (e2 _).2 (hmem.2.2 hw0)⟩
        exact ⟨c, hc.1, hc.2.1, fun z hz => ⟨(e1 _).symm.trans (hc.2.2 z hz).1,
          (e2 _).symm.trans (hc.2.2 z hz).2⟩⟩
      obtain ⟨c', hc', -, hU⟩ := exists_isCrossingChart_of_germ hc
        (h.isOpen_image_discPoint.mem_nhds ⟨w₀, hw8, rfl⟩) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
      rw [lune_add_lune h hφ hw3 hw0 hc' hU, e3, e7, add_zero]
    intro y hy
    by_cases h6 : y ∈ discPoint x ε '' closedBall ((0 : ℝ) : ℂ) 6
    · obtain ⟨w, hw, rfl⟩ := h6
      have hw8 := closedBall_subset_ball (show (6 : ℝ) < 8 by norm_num) hw
      have hmem := discPoint_mem_iff h (ball_subset_closedBall hw8)
      obtain ⟨v1, v2, v3, v4⟩ := apply_discPoint h hφ hw8
      have side : ∀ {t : ℝ}, w ∉ sphere (t : ℂ) 2 → w ∉ closedBall (t : ℂ) 2 ∨ w ∈ ball (t : ℂ) 2 :=
        fun hs => or_iff_not_imp_left.2 fun h' => by
          rw [← closedBall_sdiff_sphere]
          exact ⟨not_not.1 h', hs⟩
      rcases side fun h' => hy.2 (Or.inl (hmem.1.2 h')) with s3 | s3 <;>
        rcases side fun h' => hy.2 (Or.inr (hmem.2.2 h')) with s0 | s0
      · rw [v1 s3 s0, e7]
      · rw [v2 s3 s0]
        linarith
      · rw [v3 s3 s0]
        linarith
      · rw [v4 s3 s0, e3]
    · have := hold y ⟨mem_univ y, fun h' => hy.2 (h'.imp (mem_iff_of_notMem h h6).1.1
        (mem_iff_of_notMem h h6).2.1)⟩
      rwa [continued, if_neg h6] at this
  show Manifold3.IsAdmissibleDiagram (univ : Set D.Surface)
    (Fin.cons (nearCircle x ε (-3)) D.lower : Fin (D.d + 1) → Circle → D.Surface)
    (Fin.cons (nearCircle x ε 0) D.upper : Fin (D.d + 1) → Circle → D.Surface)
    (range (Fin.cons (nearPoint x ε (-3 / 2)) D.w : Fin (D.k + 1) → D.Surface))
  rw [Manifold3.IsAdmissibleDiagram, circleSet_cons, circleSet_cons]
  exact key

end FreeAdmissible

end Published5
