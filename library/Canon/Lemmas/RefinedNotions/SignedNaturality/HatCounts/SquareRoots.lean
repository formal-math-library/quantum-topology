/-
Square roots of maps to the circle, and arcs of the unit circle.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Square roots of maps to the circle

A continuous map from the line to the circle has two continuous square roots.  Whether the values of
one of them at two points lie in one half plane is a sign, which is kept in families with fixed
values at the two points.  The unit circle is read by arcs on which the height is a coordinate.

## Main definitions

* `RefinedNotions.SignedNaturality.EdgeSigns.halfSign`: the half plane in which a complex number lies.
* `RefinedNotions.SignedNaturality.EdgeSigns.rootSign`: the sign of a map between two points.
* `RefinedNotions.SignedNaturality.EdgeSigns.arc`: arcs of the circle.

## Main results

* `RefinedNotions.SignedNaturality.EdgeSigns.rootSign_eq_of_family`: the sign in families.
* `RefinedNotions.SignedNaturality.EdgeSigns.exists_root_on`: square roots with a prescribed value.
-/

open Set Metric

noncomputable section

namespace RefinedNotions.SignedNaturality.EdgeSigns

/-! ### Square roots of maps to the circle -/

/-- The sign of a complex number: whether it lies in the right half plane, with the upper half of
the axis. -/
def halfSign (w : ℂ) : ℤˣ :=
  if 0 < w.re ∨ w.re = 0 ∧ 0 < w.im then 1 else -1

theorem halfSign_neg {w : ℂ} (hw : w ≠ 0) : halfSign (-w) = -halfSign w := by
  have h : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra! h
    exact hw (Complex.ext h.1 h.2)
  unfold halfSign
  rw [Complex.neg_re, Complex.neg_im]
  rcases lt_trichotomy w.re 0 with h1 | h1 | h1
  · rw [if_pos (.inl (neg_pos.2 h1)), if_neg (by simp [h1.not_gt, h1.ne]), neg_neg]
  · rcases (h.resolve_left (absurd h1)).lt_or_gt with h2 | h2
    · rw [if_pos (.inr ⟨by simp [h1], neg_pos.2 h2⟩), if_neg (by simp [h1, h2.le]), neg_neg]
    · rw [if_neg (by simp [h1, h2.le]), if_pos (.inr ⟨h1, h2⟩)]
  · rw [if_neg (by simp [h1.le, h1.ne']), if_pos (.inl h1)]

/-- A map from a vector space to the circle has a square root. -/
theorem exists_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(E, Circle)) :
    ∃ R : C(E, ℂ), ∀ y, R y ^ 2 = f y := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.arg (f 0)) (Circle.exp_arg _)
  refine ⟨⟨fun y => Circle.exp (L y / 2), by fun_prop⟩, fun y => ?_⟩
  have h : Circle.exp (L y) = f y := congrFun hL y
  rw [← h]
  simp only [ContinuousMap.coe_mk, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Two square roots of a map from a connected space to the circle agree up to a sign. -/
theorem eq_or_eq_neg_of_root {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {f : E → Circle} {V W : E → ℂ} (hV : Continuous V) (hW : Continuous W)
    (h : ∀ y, V y ^ 2 = f y) (h' : ∀ y, W y ^ 2 = f y) : (∀ y, V y = W y) ∨ ∀ y, V y = -W y := by
  have h0 : ∀ y, W y ≠ 0 := fun y e => (f y).coe_ne_zero (by rw [← h', e, zero_pow two_ne_zero])
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hV.continuousOn hW.continuousOn
    (fun y _ => (h y).trans (h' y).symm) fun {y} _ => h0 y with h | h
  exacts [.inl fun y => h (mem_univ y), .inr fun y => h (mem_univ y)]

/-- The sign of a map from the line to the circle between `s` and `t`: whether the values there of a
square root have one sign. -/
def rootSign (f : C(ℝ, Circle)) (s t : ℝ) : ℤˣ :=
  halfSign ((exists_root f).choose s) * halfSign ((exists_root f).choose t)

theorem rootSign_eq {f : C(ℝ, Circle)} {V : ℝ → ℂ} (hV : Continuous V) (h : ∀ y, V y ^ 2 = f y)
    (s t : ℝ) : rootSign f s t = halfSign (V s) * halfSign (V t) := by
  have h0 : ∀ y, V y ≠ 0 := fun y e => (f y).coe_ne_zero (by rw [← h, e, zero_pow two_ne_zero])
  unfold rootSign
  rcases eq_or_eq_neg_of_root (exists_root f).choose.continuous hV (exists_root f).choose_spec h
    with e | e
  · rw [e, e]
  · rw [e, e, halfSign_neg (h0 _), halfSign_neg (h0 _), neg_mul_neg]

/-- The sign is kept in families with fixed values at the two ends. -/
theorem rootSign_eq_of_family (F : C(ℝ × ℝ, Circle)) {s t : ℝ} (hs : ∀ a, F (a, s) = F (0, s))
    (ht : ∀ a, F (a, t) = F (0, t)) (a : ℝ) :
    rootSign ⟨fun y => F (a, y), by fun_prop⟩ s t =
      rootSign ⟨fun y => F (0, y), by fun_prop⟩ s t := by
  obtain ⟨R, hR⟩ := exists_root F
  have key : ∀ {r}, (∀ a, F (a, r) = F (0, r)) → R (a, r) = R (0, r) := fun {r} hr => by
    rcases eq_or_eq_neg_of_root (f := fun a => F (a, r)) (V := fun a => R (a, r))
      (W := fun _ => R (0, r)) (by fun_prop) continuous_const (fun a => hR _)
      (fun a => (hR _).trans (congrArg _ (hr a).symm)) with h | h
    · exact h a
    · have h1 := hR (0, r)
      rw [self_eq_neg.1 (h 0), zero_pow two_ne_zero] at h1
      exact absurd h1.symm (Circle.coe_ne_zero _)
  rw [rootSign_eq (V := fun y => R (a, y)) (by fun_prop) fun y => hR _,
    rootSign_eq (V := fun y => R (0, y)) (by fun_prop) fun y => hR _, key hs, key ht]

/-- A square root of a map from the line to the circle on a closed set, with a prescribed value. -/
theorem exists_root_on (f : C(ℝ, Circle)) {A : Set ℝ} (hA : IsClosed A) {r : ℝ} {w : ℂ}
    (h : r ∈ A → w ^ 2 = f r) : ∃ R : C(ℝ, ℂ), R r = w ∧ ∀ y ∈ A, R y ^ 2 = f y := by
  obtain ⟨R, hR⟩ := exists_root f
  by_cases hr : r ∈ A
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((h hr).trans (hR r).symm) with e | e
    · exact ⟨R, e.symm, fun y _ => hR y⟩
    · exact ⟨-R, by simp [e], fun y _ => by simpa using hR y⟩
  · obtain ⟨F, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hA isClosed_singleton
      (disjoint_singleton_right.2 hr)
    refine ⟨⟨fun y => R y + F y * (w - R r), by fun_prop⟩, ?_, fun y hy => ?_⟩
    · simp [h1 rfl]
    · simp [h0 hy, hR]

/-! ### Arcs of the circle -/

/-- The point of the circle on the right, or on the left, at the height `y` clamped to `[s, t]`. -/
def arc (b : Bool) (s t : ℝ) : C(ℝ, closedBall (0 : ℂ) 1) where
  toFun y := ⟨⟨(bif b then 1 else -1) * √(1 - (max (-1) (min 1 (max s (min t y)))) ^ 2),
    max (-1) (min 1 (max s (min t y)))⟩, by
      set c := max (-1) (min 1 (max s (min t y)))
      have h1 : -1 ≤ c := le_max_left _ _
      have h2 : c ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_mk]
      have h3 := Real.mul_self_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
      cases b <;> simp <;> nlinarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_) <;> fun_prop

variable {b : Bool} {s t : ℝ}

theorem arc_im (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (y : ℝ) :
    (arc b s t y : ℂ).im = max s (min t y) := by
  have h1 : s ≤ max s (min t y) := le_max_left _ _
  have h2 : max s (min t y) ≤ t := max_le hst (min_le_left _ _)
  show max (-1) (min 1 (max s (min t y))) = _
  rw [min_eq_right (h2.trans ht), max_eq_right (hs.trans h1)]

theorem norm_arc (y : ℝ) : ‖(arc b s t y : ℂ)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm]
  show Complex.normSq ⟨(bif b then 1 else -1) * √(1 - (max (-1) (min 1 (max s (min t y)))) ^ 2),
    max (-1) (min 1 (max s (min t y)))⟩ = 1
  set c := max (-1) (min 1 (max s (min t y)))
  have h1 : -1 ≤ c := le_max_left _ _
  have h2 : c ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have h3 := Real.mul_self_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
  rw [Complex.normSq_mk]
  cases b <;> simp <;> nlinarith

theorem re_arc (y : ℝ) : bif b then 0 ≤ (arc b s t y : ℂ).re else (arc b s t y : ℂ).re ≤ 0 := by
  cases b
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · exact mul_nonneg zero_le_one (Real.sqrt_nonneg _)

theorem eq_of_im_eq {z w : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (hw : ‖(w : ℂ)‖ = 1)
    (hb : bif b then 0 ≤ (z : ℂ).re else (z : ℂ).re ≤ 0)
    (hb' : bif b then 0 ≤ (w : ℂ).re else (w : ℂ).re ≤ 0) (h : (z : ℂ).im = (w : ℂ).im) :
    z = w := by
  have h1 := Complex.sq_norm (z : ℂ)
  have h2 := Complex.sq_norm (w : ℂ)
  rw [hz, Complex.normSq_apply] at h1
  rw [hw, Complex.normSq_apply, ← h] at h2
  have h3 : (z : ℂ).re ^ 2 = (w : ℂ).re ^ 2 := by nlinarith
  refine Subtype.ext (Complex.ext ?_ h)
  cases b
  · exact neg_injective ((sq_eq_sq₀ (neg_nonneg.2 hb) (neg_nonneg.2 hb')).1 (by simpa using h3))
  · exact (sq_eq_sq₀ hb hb').1 h3

/-- A point of an arc with prescribed height. -/
theorem coe_arc_eq (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) {r : ℝ} (hr : r ∈ Icc s t) {w : ℂ}
    (hw : ‖w‖ = 1) (hb : bif b then 0 ≤ w.re else w.re ≤ 0) (hi : w.im = r) :
    (arc b s t r : ℂ) = w :=
  congrArg Subtype.val (eq_of_im_eq (w := ⟨w, mem_closedBall_zero_iff.2 hw.le⟩) (norm_arc r) hw
    (re_arc r) hb (by rw [arc_im hs hst ht, min_eq_right hr.2, max_eq_right hr.1, hi]))

theorem coe_arc_bottom (ht : -1 ≤ t) (ht' : t ≤ 1) : (arc b (-1) t (-1) : ℂ) = -Complex.I :=
  coe_arc_eq le_rfl ht ht' ⟨le_rfl, ht⟩ (by simp) (by cases b <;> simp) (by simp)

theorem coe_arc_top (hs : -1 ≤ s) (hs' : s ≤ 1) : (arc b s 1 1 : ℂ) = Complex.I :=
  coe_arc_eq hs hs' le_rfl ⟨hs', le_rfl⟩ (by simp) (by cases b <;> simp) (by simp)

theorem arc_im_mem (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (y : ℝ) :
    (arc b s t y : ℂ).im ∈ Icc s t := by
  rw [arc_im hs hst ht]
  exact ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩

theorem arc_im_eq (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) {y : ℝ} (hy : y ∈ Icc s t) :
    (arc b s t y : ℂ).im = y := by
  rw [arc_im hs hst ht, min_eq_right hy.2, max_eq_right hy.1]

end RefinedNotions.SignedNaturality.EdgeSigns
