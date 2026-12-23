/-
The continuation of an edge beyond the wall.
-/
import Canon.Lemmas.RibbonGraph.Tail.Step
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Collars

A straight edge that reaches the level `1/2` transversally is continued to the top of the cube.
Shortly after the level `1/2` it stands over its end point; between the levels `6/10` and `7/10`
its second coordinate moves to its slot, and between `8/10` and `9/10` its first coordinate moves
to `1/2`.  So ends with different first coordinates and different slots never collide.

## Main definitions

* `Skein.SLnCounit.collarPoint`: the continuation.
* `Skein.SLnCounit.collarFraming`: its framing.

## Main results

* `Skein.SLnCounit.collarPoint_ne`: two continuations are disjoint.
* `Skein.SLnCounit.collarPoint_eventually`: near the top a continuation is vertical.
-/

open Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-- The drift beside the end point, in units of the size: the identity before `0`, zero from `1`
on. -/
def collarDrift (τ : ℝ) : ℝ :=
  τ * (1 - smoothTransition τ)

/-- The drift is the identity before `0`. -/
theorem collarDrift_of_nonpos {τ : ℝ} (h : τ ≤ 0) : collarDrift τ = τ := by
  simp [collarDrift, smoothTransition.zero_of_nonpos h]

/-- The drift is bounded on the positive half-line. -/
theorem abs_collarDrift_le {τ : ℝ} (h : 0 ≤ τ) : |collarDrift τ| ≤ 1 := by
  rcases le_or_gt 1 τ with h1 | h1
  · simp [collarDrift, smoothTransition.one_of_one_le h1]
  · rw [collarDrift, abs_mul, abs_of_nonneg h,
      abs_of_nonneg (sub_nonneg.2 (smoothTransition.le_one τ))]
    exact mul_le_one₀ h1.le (sub_nonneg.2 (smoothTransition.le_one τ))
      (by linarith [smoothTransition.nonneg τ])

/-- The continuation at the time `u ≤ 0` of the edge that has the end point `p` and leaves it
with the velocity `w` for positive times, to the slot `q`. -/
def collarPoint (η : ℝ) (p w : ℝ × ℝ × ℝ) (q u : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - smoothStep (8 / 10) (9 / 10) (1 / 2 + u * w.2.2)) *
      (p.1 - η * collarDrift (-u / η) * w.1) +
    smoothStep (8 / 10) (9 / 10) (1 / 2 + u * w.2.2) * (1 / 2),
   (1 - smoothStep (6 / 10) (7 / 10) (1 / 2 + u * w.2.2)) *
      (p.2.1 - η * collarDrift (-u / η) * w.2.1) +
    smoothStep (6 / 10) (7 / 10) (1 / 2 + u * w.2.2) * q,
   1 / 2 + u * w.2.2)

/-- The framing of the continuation, `r` at the end point and `1` at the top. -/
def collarFraming (r : ℝ) (w : ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - smoothStep (6 / 10) (7 / 10) (1 / 2 + u * w.2.2)) * r +
    smoothStep (6 / 10) (7 / 10) (1 / 2 + u * w.2.2), 0, 0)

variable {η : ℝ} {p w : ℝ × ℝ × ℝ} {q r : ℝ}

/-- Inside the edge the continuation is the edge. -/
theorem collarPoint_of_nonneg (hη : 0 < η) (hp : p.2.2 = 1 / 2) (hw : w.2.2 < 0) {u : ℝ}
    (hu : 0 ≤ u) : collarPoint η p w q u = p + u • w := by
  have h1 : 1 / 2 + u * w.2.2 ≤ 1 / 2 := by nlinarith
  have h2 : -u / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  have h3 : η * collarDrift (-u / η) = -u := by
    rw [collarDrift_of_nonpos h2]
    field_simp [hη.ne']
  simp only [collarPoint, h3, smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num)
    (by linarith : 1 / 2 + u * w.2.2 ≤ 8 / 10),
    smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num)
      (by linarith : 1 / 2 + u * w.2.2 ≤ 6 / 10)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hp]

/-- Inside the edge the framing is that of the end. -/
theorem collarFraming_of_nonneg (hw : w.2.2 < 0) {u : ℝ} (hu : 0 ≤ u) :
    collarFraming r w u = (r, 0, 0) := by
  have h1 : 1 / 2 + u * w.2.2 ≤ 6 / 10 := by nlinarith
  simp only [collarFraming, smoothStep_of_le (show (6 / 10 : ℝ) < 7 / 10 by norm_num) h1]
  simp

/-- The framing stays a positive multiple of the first direction. -/
theorem collarFraming_pos (hr : 0 < r) (u : ℝ) : 0 < (collarFraming r w u).1 := by
  show 0 < (1 - smoothStep (6 / 10) (7 / 10) (1 / 2 + u * w.2.2)) * r +
    smoothStep (6 / 10) (7 / 10) (1 / 2 + u * w.2.2)
  rcases eq_or_lt_of_le (smoothStep_le_one (6 / 10) (7 / 10) (1 / 2 + u * w.2.2)) with h | h
  · rw [h]
    simp
  · nlinarith [mul_pos (sub_pos.2 h) hr, smoothStep_nonneg (6 / 10) (7 / 10) (1 / 2 + u * w.2.2)]

/-- The time at which the continuation reaches the top. -/
def collarTime (w : ℝ × ℝ × ℝ) : ℝ :=
  1 / (2 * w.2.2)

/-- The top is reached at a negative time. -/
theorem collarTime_neg (hw : w.2.2 < 0) : collarTime w < 0 :=
  div_neg_of_pos_of_neg one_pos (by linarith)

/-- At that time the level is `1`. -/
theorem collarPoint_level_time (hw : w.2.2 < 0) : 1 / 2 + collarTime w * w.2.2 = 1 := by
  rw [collarTime]
  field_simp [hw.ne]
  ring

/-- **Near the top a continuation is vertical** over the slot, framed by the first direction. -/
theorem collarPoint_eventually (hw : w.2.2 < 0) :
    (∀ᶠ u in 𝓝 (collarTime w), collarPoint η p w q u = (1 / 2, q, 1 / 2 + u * w.2.2) ∧
      collarFraming r w u = (1, 0, 0)) := by
  have hc : Continuous fun u : ℝ => 1 / 2 + u * w.2.2 := by fun_prop
  have h9 : (9 / 10 : ℝ) < 1 / 2 + collarTime w * w.2.2 := by
    rw [collarPoint_level_time hw]
    norm_num
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h9)] with u hu
  simp only [collarPoint, collarFraming,
    smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num) hu.le,
    smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num)
      (by linarith : 7 / 10 ≤ 1 / 2 + u * w.2.2)]
  simp

/-- The drift is small. -/
theorem abs_drift_le (hη : 0 < η) {u : ℝ} (hu : u ≤ 0) (a : ℝ) :
    |η * collarDrift (-u / η) * a| ≤ η * |a| := by
  rw [abs_mul, abs_mul, abs_of_pos hη]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg a)
  exact mul_le_of_le_one_right hη.le
    (abs_collarDrift_le (div_nonneg (by linarith) hη.le))

/-- **Continuations of different ends are disjoint.** -/
theorem collarPoint_ne {p' w' : ℝ × ℝ × ℝ} {q' u u' : ℝ} (hη : 0 < η) (hu : u ≤ 0) (hu' : u' ≤ 0)
    (hq : q ≠ q') (hgap : η * (|w.1| + |w'.1|) < |p.1 - p'.1|) :
    collarPoint η p w q u ≠ collarPoint η p' w' q' u' := by
  intro he
  have h1 : _ = _ := congrArg Prod.fst he
  have h2 : _ = _ := congrArg (fun z => z.2.1) he
  have h3 : _ = _ := congrArg (fun z => z.2.2) he
  simp only [collarPoint] at h1 h2 h3
  rw [← h3] at h1 h2
  set T := 1 / 2 + u * w.2.2
  rcases le_or_gt T (8 / 10) with hT | hT
  · rw [smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num) hT] at h1
    have e : p.1 - p'.1 = η * collarDrift (-u / η) * w.1 - η * collarDrift (-u' / η) * w'.1 := by
      linarith
    have b := abs_sub (η * collarDrift (-u / η) * w.1) (η * collarDrift (-u' / η) * w'.1)
    rw [← e] at b
    linarith [abs_drift_le hη hu w.1, abs_drift_le hη hu' w'.1]
  · rw [smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (by linarith : 7 / 10 ≤ T)] at h2
    exact hq (by linarith)

/-- A mean of two numbers of `(0, 1)` lies in `(0, 1)`. -/
theorem mean_mem_Ioo {s a b : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : (1 - s) * a + s * b ∈ Ioo (0 : ℝ) 1 :=
  by simpa [smul_eq_mul] using
    (convex_Ioo (0 : ℝ) 1) ha hb (sub_nonneg.2 h1) h0 (sub_add_cancel 1 s)

/-- The continuation stays in the cube below the top. -/
theorem collarPoint_mem_openCube (hη : 0 < η) (hw : w.2.2 < 0) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hx : η * |w.1| < min p.1 (1 - p.1)) (hy : η * |w.2.1| < min p.2.1 (1 - p.2.1)) {u : ℝ}
    (hu : u ≤ 0) (hu' : collarTime w < u) : collarPoint η p w q u ∈ openCube := by
  have hT : 1 / 2 + u * w.2.2 < 1 := by
    have := collarPoint_level_time hw
    linarith [mul_lt_mul_of_neg_right hu' hw]
  have hT' : 0 < 1 / 2 + u * w.2.2 := by nlinarith
  have hb : ∀ a b : ℝ, η * |b| < min a (1 - a) →
      a - η * collarDrift (-u / η) * b ∈ Ioo (0 : ℝ) 1 := fun a b hab => by
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hab
    have h := abs_le.1 (abs_drift_le hη hu b)
    constructor <;> linarith [h.1, h.2]
  exact ⟨⟨mean_mem_Ioo (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _) (hb _ _ hx)
      ⟨by norm_num, by norm_num⟩,
    mean_mem_Ioo (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _) (hb _ _ hy) hq⟩, hT', hT⟩

/-- The level along a continuation has the constant derivative of the edge. -/
theorem collarPoint_deriv_level {d : ℝ × ℝ × ℝ} {u : ℝ}
    (hd : HasDerivAt (collarPoint η p w q) d u) : d.2.2 = w.2.2 := by
  have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u hd
  have h' : HasDerivAt (fun u : ℝ => 1 / 2 + u * w.2.2) w.2.2 u := by
    simpa using ((hasDerivAt_id u).mul_const w.2.2).const_add (1 / 2)
  exact h.unique h'

/-- Continuations depend smoothly on all data, the size not vanishing. -/
theorem contDiffAt_collarPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {hη hu : E → ℝ} {hp hw : E → ℝ × ℝ × ℝ} {hq : E → ℝ} {a : E} (eη : ContDiffAt ℝ ∞ hη a)
    (ep : ContDiffAt ℝ ∞ hp a) (ew : ContDiffAt ℝ ∞ hw a) (eq : ContDiffAt ℝ ∞ hq a)
    (eu : ContDiffAt ℝ ∞ hu a) (h0 : hη a ≠ 0) :
    ContDiffAt ℝ ∞ (fun e => collarPoint (hη e) (hp e) (hw e) (hq e) (hu e)) a := by
  have hT : ContDiffAt ℝ ∞ (fun e => 1 / 2 + hu e * (hw e).2.2) a :=
    contDiffAt_const.add (eu.mul ew.snd.snd)
  have hs : ∀ b c : ℝ, ContDiffAt ℝ ∞ (fun e => smoothStep b c (1 / 2 + hu e * (hw e).2.2)) a :=
    fun b c => (contDiff_smoothStep b c).contDiffAt.comp a hT
  have hd : ContDiffAt ℝ ∞ (fun e => hη e * collarDrift (-hu e / hη e)) a :=
    eη.mul (((eu.neg.div eη h0)).mul
      (contDiffAt_const.sub (smoothTransition.contDiffAt.comp a (eu.neg.div eη h0))))
  exact (((contDiffAt_const.sub (hs _ _)).mul (ep.fst.sub (hd.mul ew.fst))).add
      ((hs _ _).mul contDiffAt_const)).prodMk
    ((((contDiffAt_const.sub (hs _ _)).mul (ep.snd.fst.sub (hd.mul ew.snd.fst))).add
      ((hs _ _).mul eq)).prodMk hT)

/-- The framings depend smoothly on all data. -/
theorem contDiffAt_collarFraming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {hr hu : E → ℝ} {hw : E → ℝ × ℝ × ℝ} {a : E} (er : ContDiffAt ℝ ∞ hr a)
    (ew : ContDiffAt ℝ ∞ hw a) (eu : ContDiffAt ℝ ∞ hu a) :
    ContDiffAt ℝ ∞ (fun e => collarFraming (hr e) (hw e) (hu e)) a := by
  have hs : ContDiffAt ℝ ∞
      (fun e => smoothStep (6 / 10) (7 / 10) (1 / 2 + hu e * (hw e).2.2)) a :=
    (contDiff_smoothStep _ _).contDiffAt.comp a (contDiffAt_const.add (eu.mul ew.snd.snd))
  exact (((contDiffAt_const.sub hs).mul er).add hs).prodMk contDiffAt_const

end Skein.SLnCounit

end
