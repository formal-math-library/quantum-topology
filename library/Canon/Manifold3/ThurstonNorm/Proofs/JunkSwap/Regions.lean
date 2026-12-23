/-
Functions put together on the regions of a double sum by the labels of a part of it.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Labels

/-!
# The regions of the swap

Near the crossing a function is chosen by the labels of the two arcs over the nearest crossing
point, along each sheet by the label of the side, and elsewhere it is constant.  If the choices
agree where they overlap, the function is near every point one of them.

## Main definitions

* `Manifold3.JunkSwap.IsPart`, `Manifold3.JunkSwap.pick`, `Manifold3.JunkSwap.IsGlued`

## Main results

* `Manifold3.JunkSwap.IsGlued.eventually_pick_box`, `Manifold3.JunkSwap.IsGlued.eventually_pick_fst`
* `Manifold3.JunkSwap.IsGlued.eventually_pick_snd`, `Manifold3.JunkSwap.IsGlued.eventually_pick_off`
-/

noncomputable section

open Set Filter Topology Real Metric
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

variable {N : Type} [TopologicalSpace N] {f g : C(N, Circle)} {r w δ : ℝ}

/-- The square of phases of radius `r / 2` about the first phase `δ`. -/
def shiftBox (f g : C(N, Circle)) (r δ : ℝ) : Set N :=
  {x | |phase f x - δ| < r / 2 ∧ |phase g x| < r / 2}

variable [ChartedSpace (EuclideanHalfSpace 3) N]

/-- For a shift of at most `r / 2` the shifted box lies in the crossing box. -/
theorem mem_crossingBox_of_shiftBox (D : CrossingFlows f g r) (hδ : |δ| ≤ r / 2) {x : N}
    (hx : x ∈ shiftBox f g r δ) : x ∈ crossingBox f g r := by
  refine ⟨?_, by linarith [hx.2, D.pos]⟩
  have := abs_add_le (phase f x - δ) δ
  rw [sub_add_cancel] at this
  linarith [hx.1]

/-- For a shift of at most `r / 2` the shifted box is open. -/
theorem isOpen_shiftBox (D : CrossingFlows f g r) (hδ : |δ| ≤ r / 2) :
    IsOpen (shiftBox f g r δ) := by
  have hc : ContinuousOn (fun x => (phase f x, phase g x)) (crossingBox f g r) := fun x hx =>
    ((Circle.continuousAt_phase f.continuous (D.abs_lt_half hx.1)).prodMk
      (Circle.continuousAt_phase g.continuous (D.abs_lt_half hx.2))).continuousWithinAt
  have hopen := hc.isOpen_inter_preimage (Circle.isOpen_crossingBox f g r)
    (((isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (continuous_snd.abs) continuous_const)) :
      IsOpen {q : ℝ × ℝ | |q.1 - δ| < r / 2 ∧ |q.2| < r / 2})
  have e : shiftBox f g r δ = crossingBox f g r ∩ (fun x => (phase f x, phase g x)) ⁻¹'
      {q : ℝ × ℝ | |q.1 - δ| < r / 2 ∧ |q.2| < r / 2} :=
    ext fun x => ⟨fun hx => ⟨mem_crossingBox_of_shiftBox D hδ hx, hx⟩, fun hx => hx.2⟩
  rwa [e]

/-- An open and closed part of the double sum of small width, and a shift smaller than it. -/
structure IsPart (D : CrossingFlows f g r) (T : Set N) (w δ : ℝ) : Prop where
  pos : 0 < w
  lt : w < r / 8
  abs_shift : |δ| = w / 2
  subset : T ⊆ doubleSum w f g
  isClopen : IsClopen (Subtype.val ⁻¹' T : Set (doubleSum w f g))

variable {D : CrossingFlows f g r} {T : Set N}

namespace IsPart

variable (h : IsPart D T w δ)

include h

/-- The width of a part is less than `r / 4`. -/
theorem lt_quarter : w < r / 4 := by linarith [h.lt, D.pos]

/-- The width of a part is less than `1 / 2`. -/
theorem lt_half : w < 1 / 2 := by linarith [h.lt, D.le, D.pos]

/-- Twice the width of a part is less than `r / 4`. -/
theorem two_mul_lt : 2 * w < r / 4 := by linarith [h.lt]

/-- The shift of a part is non-zero. -/
theorem shift_ne : δ ≠ 0 := fun h0 => by
  have := h.abs_shift
  rw [h0, abs_zero] at this
  linarith [h.pos]

/-- A part is open and closed also in the double sum in the other order. -/
theorem isClopen_symm : IsClopen (Subtype.val ⁻¹' T : Set (doubleSum w g f)) := by
  rw [show doubleSum w g f = doubleSum w f g by simp only [doubleSum, sumMap_comm]]
  exact h.isClopen

/-- The shifted box of a part lies in the crossing box. -/
theorem shiftBox_subset {x : N} (hx : x ∈ shiftBox f g r δ) : x ∈ crossingBox f g r :=
  mem_crossingBox_of_shiftBox D (by linarith [h.abs_shift, h.lt, D.pos]) hx

/-- Off the doubled window the shift does not change the side. -/
theorem shift_side {u : ℝ} (hu : 2 * w < |u|) : w ≤ |u - δ| ∧ (u - δ < 0 ↔ u < 0) := by
  have h1 := h.abs_shift
  obtain ⟨h2, h3⟩ := abs_le.1 h1.le
  have hw := h.pos
  rcases lt_abs.1 hu with h4 | h4
  · exact ⟨le_abs.2 (Or.inl (by linarith)),
      iff_of_false (by linarith) (by linarith)⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), iff_of_true (by linarith) (by linarith)⟩

end IsPart

/-- The choice by the labels. -/
def pick {α : Type*} (D : CrossingFlows f g r) (T : Set N) (w δ : ℝ)
    (A : Bool → Bool → N → α) (B B' : Bool → N → α) (o : α) (x : N) : α :=
  open scoped Classical in
  if x ∈ shiftBox f g r δ then
    A (arcLabel D T false (D.foot x)) (arcLabel D T true (D.foot x)) x
  else if |phase g x| ≤ 2 * w then B (sideLabel D T x) x
  else if |phase f x| ≤ 2 * w then B' (sideLabel D.symm T x) x
  else o

/-- The choices agree where they overlap. -/
structure IsGlued {α : Type*} (f g : C(N, Circle)) (r w δ : ℝ) (A : Bool → Bool → N → α)
    (B B' : Bool → N → α) (o : α) : Prop where
  box_fst : ∀ i j x, x ∈ shiftBox f g r δ → 2 * w < |phase f x| →
    A i j x = B (if phase f x < 0 then i else j) x
  box_snd : ∀ i j x, x ∈ shiftBox f g r δ → 2 * w < |phase g x| →
    A i j x = B' (if phase g x < 0 then i else j) x
  off_fst : ∀ l x, 2 * w < |phase f x| → 2 * w < |phase g x| → B l x = o
  off_snd : ∀ l x, 2 * w < |phase f x| → 2 * w < |phase g x| → B' l x = o

namespace IsGlued

variable {α : Type*} {A : Bool → Bool → N → α} {B B' : Bool → N → α} {o : α}

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- Every point is near the crossing, along one of the sheets or off both. -/
theorem cases (hw : 0 < w) (hwr : w < r / 8) (hδ : |δ| = w / 2) (x : N) :
    x ∈ shiftBox f g r δ ∨ (2 * w < |phase f x| ∧ |phase g x| ≤ 2 * w) ∨
      (|phase f x| ≤ 2 * w ∧ 2 * w < |phase g x|) ∨
      (2 * w < |phase f x| ∧ 2 * w < |phase g x|) := by
  rcases le_or_gt |phase f x| (2 * w) with h1 | h1 <;>
    rcases le_or_gt |phase g x| (2 * w) with h2 | h2
  · refine Or.inl ⟨?_, by linarith⟩
    have := abs_sub (phase f x) δ
    linarith
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

variable (hG : IsGlued f g r w δ A B B' o) (h : IsPart D T w δ)

include hG h

/-- Along the second sheet the choice is by the side. -/
theorem pick_fst {x : N} (hu : 2 * w < |phase f x|) :
    pick D T w δ A B B' o x = B (sideLabel D T x) x := by
  have hne : phase f x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hu; linarith [h.pos]
  unfold pick
  split_ifs with hb h2 h3
  · rw [hG.box_fst _ _ x hb hu,
      sideLabel_eq_arcLabel h.isClopen h.pos h.lt_quarter (h.shiftBox_subset hb) hne]
    congr 1
    rcases lt_or_gt_of_ne hne with hs | hs
    · rw [if_pos hs, decide_eq_false (by linarith)]
    · rw [if_neg hs.le.not_gt, decide_eq_true hs]
  · rfl
  · linarith
  · exact (hG.off_fst _ x hu (not_le.1 h2)).symm

/-- Along the first sheet the choice is by the side. -/
theorem pick_snd {x : N} (hv : 2 * w < |phase g x|) :
    pick D T w δ A B B' o x = B' (sideLabel D.symm T x) x := by
  have hne : phase g x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hv; linarith [h.pos]
  unfold pick
  split_ifs with hb h2 h3
  · rw [hG.box_snd _ _ x hb hv,
      sideLabel_symm_eq_arcLabel h.isClopen h.pos h.lt_quarter (h.shiftBox_subset hb) hne]
    congr 1
    rcases lt_or_gt_of_ne hne with hs | hs
    · rw [if_pos hs, decide_eq_false (by linarith)]
    · rw [if_neg hs.le.not_gt, decide_eq_true hs]
  · linarith
  · rfl
  · exact (hG.off_snd _ x (not_le.1 h3) hv).symm

/-- Off both sheets the choice is constant. -/
theorem pick_off {x : N} (hu : 2 * w < |phase f x|) (hv : 2 * w < |phase g x|) :
    pick D T w δ A B B' o x = o := by
  rw [hG.pick_fst h hu, hG.off_fst _ x hu hv]

omit hG in
/-- Near a point of the box the labels are constant and the choice is the function of the two
labels. -/
theorem eventually_pick_box {x : N} (hx : x ∈ shiftBox f g r δ) :
    ∀ᶠ y in 𝓝 x, y ∈ shiftBox f g r δ ∧ arcLabel D T false (D.foot y) =
        arcLabel D T false (D.foot x) ∧
      arcLabel D T true (D.foot y) = arcLabel D T true (D.foot x) ∧
      pick D T w δ A B B' o y =
        A (arcLabel D T false (D.foot x)) (arcLabel D T true (D.foot x)) y := by
  have hb := h.shiftBox_subset hx
  have hfoot : Tendsto D.foot (𝓝 x) (𝓝[crossingSet f g] D.foot x) :=
    tendsto_nhdsWithin_iff.2 ⟨((D.continuousOn_foot x hb).continuousAt
      ((Circle.isOpen_crossingBox f g r).mem_nhds hb)),
      (eventually_of_mem ((Circle.isOpen_crossingBox f g r).mem_nhds hb) fun y hy =>
        D.foot_mem hy)⟩
  filter_upwards [(isOpen_shiftBox D (by linarith [h.abs_shift, h.lt, D.pos])).mem_nhds hx,
    hfoot.eventually (eventually_arcLabel h.isClopen h.pos h.lt_quarter false (D.foot_mem hb)),
    hfoot.eventually (eventually_arcLabel h.isClopen h.pos h.lt_quarter true (D.foot_mem hb))]
    with y hy h1 h2
  exact ⟨hy, h1, h2, by rw [pick, if_pos hy, h1, h2]⟩

/-- Along the second sheet away from the first the choice is near a point the function of the
label of the side. -/
theorem eventually_pick_fst {x : N} (hu : 2 * w < |phase f x|) (hv : |phase g x| < r) :
    ∀ᶠ y in 𝓝 x, (2 * w < |phase f y| ∧ |phase g y| < r) ∧
      pick D T w δ A B B' o y = B (sideLabel D T x) y := by
  have hne : phase f x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hu; linarith [h.pos]
  filter_upwards [(Circle.continuous_abs_phase f.continuous).continuousAt.eventually
      (eventually_gt_nhds hu),
    (Circle.continuous_abs_phase g.continuous).continuousAt.eventually (eventually_lt_nhds hv),
    eventually_sideLabel h.isClopen h.pos h.lt_quarter hv hne] with y h1 h2 h3
  exact ⟨⟨h1, h2⟩, by rw [hG.pick_fst h h1, h3]⟩

/-- Along the first sheet away from the second the choice is near a point the function of the
label of the side. -/
theorem eventually_pick_snd {x : N} (hu : |phase f x| < r) (hv : 2 * w < |phase g x|) :
    ∀ᶠ y in 𝓝 x, (|phase f y| < r ∧ 2 * w < |phase g y|) ∧
      pick D T w δ A B B' o y = B' (sideLabel D.symm T x) y := by
  have hne : phase g x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hv; linarith [h.pos]
  filter_upwards [(Circle.continuous_abs_phase f.continuous).continuousAt.eventually
      (eventually_lt_nhds hu),
    (Circle.continuous_abs_phase g.continuous).continuousAt.eventually (eventually_gt_nhds hv),
    eventually_sideLabel (D := D.symm) h.isClopen_symm h.pos h.lt_quarter hu hne] with y h1 h2 h3
  exact ⟨⟨h1, h2⟩, by rw [hG.pick_snd h h2, h3]⟩

/-- Off both sheets the choice is near every point the constant. -/
theorem eventually_pick_off {x : N} (hu : 2 * w < |phase f x|) (hv : 2 * w < |phase g x|) :
    ∀ᶠ y in 𝓝 x, (2 * w < |phase f y| ∧ 2 * w < |phase g y|) ∧
      pick D T w δ A B B' o y = o := by
  filter_upwards [(Circle.continuous_abs_phase f.continuous).continuousAt.eventually
      (eventually_gt_nhds hu),
    (Circle.continuous_abs_phase g.continuous).continuousAt.eventually (eventually_gt_nhds hv)]
    with y h1 h2
  exact ⟨⟨h1, h2⟩, hG.pick_off h h1 h2⟩

end IsGlued

end Manifold3.JunkSwap

end
