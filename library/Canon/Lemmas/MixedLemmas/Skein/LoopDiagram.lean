/-
Links of the half-plane with one marked point whose diagrams are arcs of parabola.
-/
import Canon.Lemmas.MixedLemmas.Skein.ArcDiagram
import Canon.Lemmas.MixedLemmas.Skein.EndFlow
import Canon.Lemmas.MixedLemmas.Skein.TwoLoops

/-!
# Loops at a marked point and their diagrams

On the half-plane with the marked point `(0, 5)` a loop leaves the vertical line over the marked
point and comes back to it at a greater height.  Its diagram is an arc of parabola below the marked
point.  The diagram of two such loops, whose ends lie in turn above each other, is two crossing
arcs.

## Main results

* `MixedLemmas.Skein.Loop.isDrawnBy_oneArc`: the diagram of one loop.
* `MixedLemmas.Skein.Loop.isDrawnBy_twoArcs`: the diagram of two loops.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram _root_.Skein.SurfaceDiagram.Parabolas
  _root_.Skein.HalfPlaneBoundary

noncomputable section

namespace MixedLemmas.Skein

namespace Loop

open CrossedArcs

/-! ### The heights of the ends -/

/-- A smooth function of one variable which near each of the numbers `-1`, `0`, `1`, `2` is constant
with this value. -/
def staircase (y : ℝ) : ℝ :=
  -1 + Real.smoothTransition (2 * (y + 1) - 1 / 2) + Real.smoothTransition (2 * y - 1 / 2) +
    Real.smoothTransition (2 * (y - 1) - 1 / 2)

/-- The staircase is smooth. -/
theorem contDiff_staircase : ContDiff ℝ ∞ staircase := by
  unfold staircase
  fun_prop

/-- The staircase has no value above `2`. -/
theorem staircase_le (y : ℝ) : staircase y ≤ 2 := by
  have h := Real.smoothTransition.le_one
  unfold staircase
  linarith [h (2 * (y + 1) - 1 / 2), h (2 * y - 1 / 2), h (2 * (y - 1) - 1 / 2)]

/-- The steps of the staircase. -/
theorem staircase_eq {y : ℝ} :
    (y ∈ Icc (-9 / 8 : ℝ) (-7 / 8) → staircase y = -1) ∧
    (y ∈ Icc (-1 / 8 : ℝ) (1 / 8) → staircase y = 0) ∧
    (y ∈ Icc (7 / 8 : ℝ) (9 / 8) → staircase y = 1) ∧
    (y ∈ Icc (15 / 8 : ℝ) (17 / 8) → staircase y = 2) := by
  have h0 := fun {x : ℝ} => Real.smoothTransition.zero_of_nonpos (x := x)
  have h1 := fun {x : ℝ} => Real.smoothTransition.one_of_one_le (x := x)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [staircase, h0 (by linarith [h.2]), h0 (by linarith [h.2]), h0 (by linarith [h.2])]
    norm_num
  · rw [staircase, h1 (by linarith [h.1]), h0 (by linarith [h.2]), h0 (by linarith [h.2])]
    norm_num
  · rw [staircase, h1 (by linarith [h.1]), h1 (by linarith [h.1]), h0 (by linarith [h.2])]
    norm_num
  · rw [staircase, h1 (by linarith [h.1]), h1 (by linarith [h.1]), h1 (by linarith [h.1])]
    norm_num

/-- The heights of the ends of the loops, as a function on the half-plane. -/
def endHeight (x : EuclideanHalfSpace 2) : ℝ :=
  Real.log (5 - staircase (x.1 1))

/-- This function is smooth. -/
theorem contMDiff_endHeight : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ endHeight := by
  intro x
  have h : ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 2) => Real.log (5 - staircase (y 1))) x.1 :=
    (contDiffAt_const.sub (contDiff_staircase.contDiffAt.comp x.1 (by fun_prop))).log
      (sub_pos.2 ((staircase_le _).trans_lt (by norm_num))).ne'
  exact h.contMDiffAt.comp x (ModelWithCorners.contMDiff (I := 𝓡∂ 2) x)

/-- The ends of the loops have these heights. -/
theorem endHeight_arcPoint {p : ℝ × ℝ} (hp : p ∈ bandRect) (he : p.1 = 0 ∨ p.1 = 1) :
    endHeight (arcPoint 0 p) = (loop 5 p).2 ∧ endHeight (arcPoint 1 p) = (loop 4 p).2 := by
  have hs0 := hp.2.1
  have hs1 := hp.2.2
  have h : ∀ c, endHeight (arcPoint c p) =
      Real.log (5 - staircase (c + (1 - 2 * p.1) * (1 + p.2 / 8))) := fun c => by
    rw [endHeight, arcPoint, HalfPlaneBand.pt_val_one]
  rw [h, h]
  show _ = Real.log _ ∧ _ = Real.log _
  rcases he with he | he <;> rw [he]
  · rw [staircase_eq.2.2.1 ⟨by linarith, by linarith⟩, staircase_eq.2.2.2
      ⟨by linarith, by linarith⟩]
    constructor <;> congr 1 <;> norm_num
  · rw [staircase_eq.1 ⟨by linarith, by linarith⟩, staircase_eq.2.1 ⟨by linarith, by linarith⟩]
    constructor <;> congr 1 <;> norm_num

/-! ### The push of the loops -/

/-- A loop slides down to the flat band about the first arc. -/
theorem slideFlow_loop_eq {k : ℝ} (hk : 1 < k) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    slideFlow (-1) (Real.exp (loop k p).2) (loop k p).1 = arcPoint 0 p := by
  obtain ⟨h0, h1⟩ := slideFlow_loop hk hp
  refine halfPlane_ext ?_ ?_
  · rw [h0, arcPoint, HalfPlaneBand.pt_val_zero, max_eq_left (loopX_nonneg hp)]
    rfl
  · rw [h1, arcPoint, HalfPlaneBand.pt_val_one, zero_add]

/-- The height of a point of a loop, as a function of the point to which it slides down. -/
theorem heights_arcPoint {k : ℝ} (hk : 1 < k) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    heights k (arcPoint 0 p) = (loop k p).2 := by
  rw [← slideFlow_loop_eq hk hp, heights_slideFlow_loop hk hp]

/-- The band about the second arc is the one about the first arc, moved up by one. -/
theorem slideFlow_arcPoint (p : ℝ × ℝ) :
    slideFlow 1 1 (arcPoint 0 p) = arcPoint 1 p ∧
      slideFlow (-1) 1 (arcPoint 1 p) = arcPoint 0 p := by
  constructor <;> refine halfPlane_ext (slideFlow_val_zero _ _ _) ?_ <;>
    rw [slideFlow_val_one, arcPoint, arcPoint, HalfPlaneBand.pt_val_one,
      HalfPlaneBand.pt_val_one] <;> ring

/-- The two loops stay near the marked point. -/
theorem loop_bounds {k : ℝ} (hk : k = 4 ∨ k = 5) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Real.exp (loop k p).2 ∈ Icc (0 : ℝ) 7 ∧ (loop k p).1.1 0 ≤ 2 ∧ |k - (loop k p).1.1 1| ≤ 2 := by
  have hk1 : 1 < k := by rcases hk with rfl | rfl <;> norm_num
  have hu := sq_le_one hp
  have h1 : (loop k p).1.1 0 = loopX p := by
    show (HalfPlaneBand.pt (loopX p) (loopY k p)).1 0 = _
    rw [HalfPlaneBand.pt_val_zero, max_eq_left (loopX_nonneg hp)]
  have h2 : (loop k p).1.1 1 = loopY k p := HalfPlaneBand.pt_val_one _ _
  have h3 : Real.exp (loop k p).2 = k - ((1 - 2 * p.1) + (1 - 2 * p.1) ^ 3) / 2 :=
    Real.exp_log (exp_loopZ_pos hk1 hu)
  have hs0 := hp.2.1
  have hs1 := hp.2.2
  have hu' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hu)
  refine ⟨⟨(Real.exp_pos _).le, ?_⟩, ?_, ?_⟩
  · rw [h3]
    have : -1 ≤ (1 - 2 * p.1) ^ 3 := by nlinarith
    rcases hk with rfl | rfl <;> linarith [hu'.1]
  · rw [h1, loopX]
    nlinarith [sq_nonneg (1 - 2 * p.1)]
  · rw [h2, loopY, abs_le]
    constructor <;> nlinarith

variable {φ : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2}

/-- The first loop is pushed to a band about the first arc. -/
theorem fibrePush_loop (hφ : ∀ t ∈ Icc (0 : ℝ) 7, ∀ x : EuclideanHalfSpace 2, x.1 0 ≤ 2 →
    |5 - x.1 1| ≤ 2 → φ t x = slideFlow (-1) t x) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    fibrePush φ endHeight (loop 5 p) = arcBand 0 (fun x => heights 5 x - endHeight x) p := by
  obtain ⟨h1, h2, h3⟩ := loop_bounds (Or.inr rfl) hp
  have h : push φ (loop 5 p) = arcPoint 0 p := by
    rw [push, hφ _ h1 _ h2 h3, slideFlow_loop_eq (by norm_num) hp]
  rw [fibrePush, h, ← heights_arcPoint (by norm_num) hp]
  rfl

/-- The second loop is pushed to a band about the second arc. -/
theorem fibrePush_upLoop (hφ : ∀ t ∈ Icc (0 : ℝ) 7, ∀ x : EuclideanHalfSpace 2, x.1 0 ≤ 2 →
    |5 - x.1 1| ≤ 2 → φ t x = slideFlow (-1) t x) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    fibrePush φ endHeight (upLoop p) =
      arcBand 1 (fun x => heights 4 (slideFlow (-1) 1 x) - endHeight x) p := by
  obtain ⟨h1, h2, h3⟩ := loop_bounds (Or.inl rfl) hp
  have h : push φ (upLoop p) = arcPoint 1 p := by
    show φ (Real.exp (loop 4 p).2) (slideFlow 1 1 (loop 4 p).1) = _
    rw [hφ _ h1 _ (by rwa [slideFlow_val_zero]) (by
      rw [slideFlow_val_one]
      convert h3 using 2
      ring), ← (slideFlow_arcPoint p).1, ← slideFlow_loop_eq (k := 4) (by norm_num) hp]
    exact halfPlane_ext (by simp only [slideFlow_val_zero]) (by simp only [slideFlow_val_one]; ring)
  rw [fibrePush, h]
  refine Prod.ext rfl ?_
  show (loop 4 p).2 - _ = _ - _
  rw [(slideFlow_arcPoint p).2, heights_arcPoint (by norm_num) hp]

/-- At the crossing the first loop is the higher one. -/
theorem heights_lt : heights 4 (slideFlow (-1) 1 c₀) < heights 5 c₀ := by
  have h1 : level c₀.1 = 1 / 2 := by
    show 1 / 2 * Real.smoothTransition (4 * (3 / 4 + (1 / 2) ^ 2) - 1) /
      √(3 / 4 + (1 / 2) ^ 2) = 1 / 2
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      show (3 / 4 + (1 / 2) ^ 2 : ℝ) = 1 by norm_num, Real.sqrt_one]
    norm_num
  have h2 : level (slideFlow (-1) 1 c₀).1 = -(1 / 2) := by
    rw [level, slideFlow_val_zero, slideFlow_val_one]
    show (1 / 2 + 1 * -1) * Real.smoothTransition (4 * (3 / 4 + (1 / 2 + 1 * -1) ^ 2) - 1) /
      √(3 / 4 + (1 / 2 + 1 * -1) ^ 2) = -(1 / 2)
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      show (3 / 4 + (1 / 2 + 1 * -1) ^ 2 : ℝ) = 1 by norm_num, Real.sqrt_one]
    norm_num
  rw [heights, heights, h1, h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- On the half-plane with the marked point `(0, 5)` there is a forward flow that slides the loops
down. -/
theorem exists_isForwardFlow_slide : ∃ φ, IsForwardFlow _root_.Skein.halfPlaneOrientation B₀ φ ∧
    ∀ t ∈ Icc (0 : ℝ) 7, ∀ x : EuclideanHalfSpace 2, x.1 0 ≤ 2 → |5 - x.1 1| ≤ 2 →
      φ t x = slideFlow (-1) t x := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨φ, hφ, h⟩ := (isEndCharts_edgeChart 5).exists_isForwardFlow (R := 7) (by norm_num)
  exact ⟨φ, hφ, fun t ht x h0 h1 => eq_slideFlow h ht h0 h1⟩

/-- The centre lines of the two loops end over the marked point. -/
theorem loops_fst_zero {t : ℝ} (ht : t = 0 ∨ t = 1) (j : Fin 2) :
    ((![loop 5, upLoop] : Fin 2 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) j (t, 0)).1 ∈ B₀ := by
  fin_cases j
  exacts [loop_fst_zero ht, slideFlow_eq_b₀_iff.2 (loop_fst_zero ht)]

/-- **The two crossing arcs represent the two loops.** -/
theorem isDrawnBy_twoArcs : IsDrawnBy _root_.Skein.halfPlaneOrientation twoLoops twoArcs := by
  obtain ⟨φ, hφ, hs⟩ := exists_isForwardFlow_slide
  have hcont : Continuous endHeight := contMDiff_endHeight.continuous
  refine ⟨φ, endHeight, 0, 2, _, _, hφ, contMDiff_endHeight, isMarkedLinkParam_loops, rfl,
    fun j => ⟨loops_fst_zero (Or.inl rfl) j, loops_fst_zero (Or.inr rfl) j⟩, ?_⟩
  have h := ((isDiagramOf_iff (ζ := fun x => heights 5 x - endHeight x)
    (ξ := fun x => heights 4 (slideFlow (-1) 1 x) - endHeight x)
    ((contMDiff_heights (by norm_num)).continuous.sub hcont)
    (((contMDiff_heights (by norm_num)).continuous.comp
      (contMDiff_slideFlow_apply (-1) 1).continuous).sub hcont) (fun p hp he => ?_)
    fun h => heights_lt.ne' (sub_left_inj.1 h)).2 (sub_lt_sub_right heights_lt _)).congr
    (a' := fun j p => fibrePush φ endHeight (![loop 5, upLoop] j p)) (fun j p hp => ?_)
  · convert h using 1
  · obtain ⟨h0, h1⟩ := endHeight_arcPoint hp he
    rw [h0, h1, (slideFlow_arcPoint p).2, heights_arcPoint (by norm_num) hp,
      heights_arcPoint (by norm_num) hp, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  · fin_cases j
    exacts [fibrePush_loop hs hp, fibrePush_upLoop hs hp]

/-- The first of the two loops, as a link of the half-plane with the marked point `(0, 5)`. -/
def oneLoop : MarkedLink (𝓡∂ 2) B₀ :=
  ⟨_, 0, 1, Fin.elim0, fun _ => loop 5, isMarkedLinkParam_loop (by norm_num) (by norm_num), rfl⟩

/-- The first loop passes over the marked point at two heights. -/
theorem mem_oneLoop_iff {h : ℝ} : (b₀, h) ∈ oneLoop.1 ↔ h = Real.log 4 ∨ h = Real.log 6 := by
  have h1 := bpt_mem_loop_iff (k := 5) (h := h)
  rw [show (5 : ℝ) - 1 = 4 by norm_num, show (5 : ℝ) + 1 = 6 by norm_num] at h1
  rw [← h1]
  exact Set.ext_iff.1 (HalfPlaneBand.bandSystemSet_single (loop 5)) _

/-- **The first arc represents the first loop.** -/
theorem isDrawnBy_oneArc : IsDrawnBy _root_.Skein.halfPlaneOrientation oneLoop oneArc := by
  obtain ⟨φ, hφ, hs⟩ := exists_isForwardFlow_slide
  refine ⟨φ, endHeight, 0, 1, Fin.elim0, fun _ => loop 5, hφ, contMDiff_endHeight,
    isMarkedLinkParam_loop (by norm_num) (by norm_num), rfl,
    fun _ => ⟨loop_fst_zero (Or.inl rfl), loop_fst_zero (Or.inr rfl)⟩, ?_⟩
  set ζ := fun x => heights 5 x - endHeight x
  have hcore : ∀ {x}, x ∈ relCoreSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => arcBand 0 ζ) ↔ x.1 ∈ arc 0 ∧ x.2 = ζ x.1 := fun {x} =>
    Iff.trans ⟨fun h => h.elim (fun ⟨i, _⟩ => i.elim0) fun ⟨_, h⟩ => h, fun h => Or.inr ⟨0, h⟩⟩
      exists_arcBand_eq_iff
  have h : IsDiagramOf _root_.Skein.halfPlaneOrientation oneArc Fin.elim0
      (fun _ : Fin 1 => arcBand 0 ζ) := by
    refine ⟨fun i => i.elim0, fun _ => isFlatBand_arcBand _ _, fun _ p hp he => ?_, ?_,
      fun x hx y hy hxy hlt => ?_⟩
    · show heights 5 (arcPoint 0 p) - endHeight (arcPoint 0 p) = 0
      rw [(endHeight_arcPoint hp he).1, heights_arcPoint (by norm_num) hp, sub_self]
    · ext q
      exact ⟨fun hq => ⟨(q, ζ q), hcore.2 ⟨hq, rfl⟩, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ (hcore.1 hx).1⟩
    · rw [(hcore.1 hx).2, (hcore.1 hy).2, hxy] at hlt
      exact absurd hlt (lt_irrefl _)
  convert h.congr (a' := fun _ p => fibrePush φ endHeight (loop 5 p)) (fun _ p hp =>
    fibrePush_loop hs hp) using 1

end Loop

end MixedLemmas.Skein
