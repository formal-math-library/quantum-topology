/-
Plane drawings upside down.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Pieces

/-!
# Plane drawings upside down

The reflection in the line of height `1 / 2` turns minima into maxima.  A drawing without vertices
becomes a drawing of the slices in the opposite order.

## Main results

* `PlaneTangle.isDrawing_upsideDown`: a drawing upside down.
-/

open Set Filter Topology ShadedPlanar FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace PlaneTangle

variable {S : Set ℂ} {z : ℂ}

/-- The reflection in the line of height `1 / 2`. -/
def upsideDown (z : ℂ) : ℂ :=
  ⟨z.re, 1 - z.im⟩

@[simp]
theorem upsideDown_re (z : ℂ) : (upsideDown z).re = z.re := rfl

@[simp]
theorem upsideDown_im (z : ℂ) : (upsideDown z).im = 1 - z.im := rfl

@[simp]
theorem upsideDown_upsideDown (z : ℂ) : upsideDown (upsideDown z) = z :=
  Complex.ext rfl (sub_sub_cancel 1 z.im)

theorem continuous_upsideDown : Continuous upsideDown :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (continuous_const.sub Complex.continuous_im))

theorem isRegularAt_upsideDown (h : IsRegularAt S (upsideDown z)) :
    IsRegularAt (upsideDown ⁻¹' S) z := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨fun y => g (1 - y), hg.comp (contDiff_const.sub contDiff_id),
    (continuous_upsideDown.tendsto z).eventually h⟩

theorem deriv_one_sub (g : ℝ → ℝ) : deriv (fun x => 1 - g x) = fun x => -deriv g x := by
  funext x
  rw [deriv_const_sub]

theorem isMaxAt_upsideDown (h : IsMinAt S (upsideDown z)) : IsMaxAt (upsideDown ⁻¹' S) z := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  refine ⟨fun x => 1 - g x, contDiff_const.sub hg, ?_, ?_, ?_⟩
  · rw [deriv_one_sub]
    exact neg_eq_zero.2 h1
  · rw [deriv_one_sub, deriv.fun_neg]
    exact neg_lt_zero.2 h2
  · filter_upwards [(continuous_upsideDown.tendsto z).eventually h] with q hq
    refine hq.trans ?_
    simp only [upsideDown_im, upsideDown_re]
    constructor <;> intro h <;> linarith

theorem isMinAt_upsideDown (h : IsMaxAt S (upsideDown z)) : IsMinAt (upsideDown ⁻¹' S) z := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  refine ⟨fun x => 1 - g x, contDiff_const.sub hg, ?_, ?_, ?_⟩
  · rw [deriv_one_sub]
    exact neg_eq_zero.2 h1
  · rw [deriv_one_sub, deriv.fun_neg]
    exact neg_pos.2 h2
  · filter_upwards [(continuous_upsideDown.tendsto z).eventually h] with q hq
    refine hq.trans ?_
    simp only [upsideDown_im, upsideDown_re]
    constructor <;> intro h <;> linarith

theorem leftCount_upsideDown (S : Set ℂ) (z : ℂ) :
    leftCount (upsideDown ⁻¹' S) z = leftCount S (upsideDown z) := by
  have h1 := leftCount_mk (upsideDown ⁻¹' S) z.re z.im
  have h2 := leftCount_mk S z.re (1 - z.im)
  exact h1.trans h2.symm

/-- A slice upside down. -/
def turnSlice : Slice Empty → Slice Empty
  | .min p => .max p
  | .max p => .min p
  | .disc p i => .disc p i

variable {X : Empty → Colour} {v : Empty → ℂ}

theorem isEvent_upsideDown {g : Slice Empty} (h : IsEvent X v S g (upsideDown z)) :
    IsEvent X v (upsideDown ⁻¹' S) (turnSlice g) z := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [← leftCount_upsideDown] at h2
  cases g with
  | min p => exact ⟨h1, h2, isMaxAt_upsideDown h3⟩
  | max p => exact ⟨h1, h2, isMinAt_upsideDown h3⟩
  | disc p i => exact i.elim

/-- **A drawing upside down.** -/
theorem isDrawing_upsideDown {s t r : ℝ} {A B : Set ℝ} {w : List (Slice Empty)}
    (h : IsDrawing X v s t r A w B S) :
    IsDrawing X v (1 - t) (1 - s) r B (w.map turnSlice).reverse A (upsideDown ⁻¹' S) := by
  obtain ⟨e, h1, h2, h3⟩ := h.events
  refine ⟨h.isClosed.preimage continuous_upsideDown, fun z hz => h.abs_re_lt (upsideDown z) hz,
    fun z hz => h.above (upsideDown z) ?_, fun z hz => h.below (upsideDown z) ?_,
    (e.map upsideDown).reverse, ?_, ?_, fun z hz => ?_⟩
  · simpa using by linarith
  · simpa using by linarith
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact h1.imp fun h => by simpa using h
  · rw [List.forall₂_reverse_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h2.imp fun g z hg => isEvent_upsideDown (by rwa [upsideDown_upsideDown])
  · refine (h3 _ hz).imp (fun h4 => ?_) isRegularAt_upsideDown
    rw [List.mem_reverse]
    exact List.mem_map.2 ⟨_, h4, upsideDown_upsideDown z⟩

end PlaneTangle
