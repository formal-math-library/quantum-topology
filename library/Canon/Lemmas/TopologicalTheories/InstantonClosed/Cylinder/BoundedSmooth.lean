/-
Paths with bounded derivatives.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Paths with bounded derivatives

A path is bounded smooth to the order `j` when it is continuous and bounded with `j` derivatives
that are continuous and bounded.  Such paths are closed under sums, bounded linear maps and
bounded bilinear products.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsBddSmooth j u`: the property.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsBddSmooth.bilinear`: products.
* `FarTopology.InstantonClosed.Cylinder.contDiff_of_forall_isBddSmooth`: smoothness.
-/

open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The path has `j` derivatives, it and they continuous and bounded. -/
def IsBddSmooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] : ℕ → (ℝ → X) → Prop
  | 0, u => Continuous u ∧ ∃ C, ∀ t, ‖u t‖ ≤ C
  | j + 1, u => (∃ C, ∀ t, ‖u t‖ ≤ C) ∧ ∃ u', (∀ t, HasDerivAt u (u' t) t) ∧ IsBddSmooth j u'

namespace IsBddSmooth

variable {j : ℕ} {u v : ℝ → X}

/-- The bound. -/
theorem exists_bound (h : IsBddSmooth j u) : ∃ C, ∀ t, ‖u t‖ ≤ C := by
  cases j with
  | zero => exact h.2
  | succ j => exact h.1

/-- The continuity. -/
theorem continuous (h : IsBddSmooth j u) : Continuous u := by
  cases j with
  | zero => exact h.1
  | succ j =>
    obtain ⟨-, u', hu, -⟩ := h
    exact continuous_iff_continuousAt.2 fun t => (hu t).continuousAt

/-- A lower order. -/
theorem of_succ (h : IsBddSmooth (j + 1) u) : IsBddSmooth j u := by
  induction j generalizing u with
  | zero => exact ⟨h.continuous, h.1⟩
  | succ j ih =>
    obtain ⟨hb, u', hu, hu'⟩ := h
    exact ⟨hb, u', hu, ih hu'⟩

/-- Sums. -/
theorem add (hu : IsBddSmooth j u) (hv : IsBddSmooth j v) :
    IsBddSmooth j fun t => u t + v t := by
  induction j generalizing u v with
  | zero =>
    obtain ⟨C, hC⟩ := hu.2
    obtain ⟨D, hD⟩ := hv.2
    exact ⟨hu.1.add hv.1, C + D, fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hD t))⟩
  | succ j ih =>
    obtain ⟨⟨C, hC⟩, u', hu1, hu'⟩ := hu
    obtain ⟨⟨D, hD⟩, v', hv1, hv'⟩ := hv
    exact ⟨⟨C + D, fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hD t))⟩, _,
      fun t => ((hu1 t).add (hv1 t) : HasDerivAt (fun s => u s + v s) _ t), ih hu' hv'⟩

/-- Images under bounded linear maps. -/
theorem map (hu : IsBddSmooth j u) (L : X →L[ℝ] Y) : IsBddSmooth j fun t => L (u t) := by
  induction j generalizing u with
  | zero =>
    obtain ⟨C, hC⟩ := hu.2
    exact ⟨L.continuous.comp hu.1, ‖L‖ * C, fun t =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg L))⟩
  | succ j ih =>
    obtain ⟨⟨C, hC⟩, u', hu1, hu'⟩ := hu
    exact ⟨⟨‖L‖ * C, fun t =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg L))⟩, _,
      fun t => L.hasFDerivAt.comp_hasDerivAt t (hu1 t), ih hu'⟩

/-- Differences. -/
theorem sub (hu : IsBddSmooth j u) (hv : IsBddSmooth j v) :
    IsBddSmooth j fun t => u t - v t := by
  simpa [sub_eq_add_neg] using hu.add (hv.map (-ContinuousLinearMap.id ℝ X))

/-- Products by bounded bilinear maps. -/
theorem bilinear {w : ℝ → Y} (hu : IsBddSmooth j u) (hw : IsBddSmooth j w)
    (L : X →L[ℝ] Y →L[ℝ] Z) : IsBddSmooth j fun t => L (u t) (w t) := by
  induction j generalizing u w with
  | zero =>
    obtain ⟨C, hC⟩ := hu.2
    obtain ⟨D, hD⟩ := hw.2
    exact ⟨(L.continuous.comp hu.1).clm_apply hw.1, ‖L‖ * C * D, fun t =>
      (L.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg L))
        (hD t) (norm_nonneg _) (mul_nonneg (norm_nonneg L) ((norm_nonneg _).trans (hC t))))⟩
  | succ j ih =>
    obtain ⟨⟨C, hC⟩, u', hu1, hu'⟩ := id hu
    obtain ⟨⟨D, hD⟩, w', hw1, hw'⟩ := id hw
    exact ⟨⟨‖L‖ * C * D, fun t =>
      (L.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg L))
        (hD t) (norm_nonneg _) (mul_nonneg (norm_nonneg L) ((norm_nonneg _).trans (hC t))))⟩, _,
      fun t => L.hasDerivAt_of_bilinear (fun _ => hu1 t) (fun _ => hw1 t),
      (ih hu.of_succ hw').add (ih hu' hw.of_succ)⟩

/-- Application of a path of operators. -/
theorem clmApply {B : ℝ → X →L[ℝ] Y} (hB : IsBddSmooth j B) (hu : IsBddSmooth j u) :
    IsBddSmooth j fun t => B t (u t) :=
  hB.bilinear hu (ContinuousLinearMap.id ℝ _)

/-- Translates in time. -/
theorem comp_sub_const (hu : IsBddSmooth j u) (c : ℝ) : IsBddSmooth j fun t => u (t - c) := by
  induction j generalizing u with
  | zero =>
    exact ⟨hu.1.comp (continuous_sub_right c), hu.2.choose, fun t => hu.2.choose_spec (t - c)⟩
  | succ j ih =>
    obtain ⟨⟨C, hC⟩, u', hu1, hu'⟩ := hu
    exact ⟨⟨C, fun t => hC (t - c)⟩, _, fun t => (hu1 (t - c)).comp_sub_const t c, ih hu'⟩

/-- Once bounded smooth paths are Lipschitz. -/
theorem exists_norm_sub_le (hu : IsBddSmooth 1 u) :
    ∃ C, 0 ≤ C ∧ ∀ s t, ‖u t - u s‖ ≤ C * |t - s| := by
  obtain ⟨-, u', hd, hu'⟩ := hu
  obtain ⟨C, hC⟩ := hu'.exists_bound
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun s t => ?_⟩
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => hC r) (Set.mem_univ s) (Set.mem_univ t)

end IsBddSmooth

/-- The derivative of a path that is bounded smooth to every order is one too. -/
theorem forall_isBddSmooth_deriv {u : ℝ → X} (h : ∀ j, IsBddSmooth j u) :
    ∀ j, IsBddSmooth j (deriv u) := fun j => by
  obtain ⟨-, u', hu, hu'⟩ := h (j + 1)
  rwa [show deriv u = u' from funext fun t => (hu t).deriv]

/-- Every derivative of such a path is bounded. -/
theorem forall_isBddSmooth_iteratedDeriv {u : ℝ → X} (h : ∀ j, IsBddSmooth j u) (n : ℕ) :
    ∀ j, IsBddSmooth j (iteratedDeriv n u) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact forall_isBddSmooth_deriv ih

/-- A path that is bounded smooth to every order is smooth. -/
theorem contDiff_of_forall_isBddSmooth {u : ℝ → X} (h : ∀ j, IsBddSmooth j u) :
    ContDiff ℝ ∞ u := by
  refine contDiff_of_differentiable_iteratedDeriv fun n _ t => ?_
  obtain ⟨-, u', hu, -⟩ := forall_isBddSmooth_iteratedDeriv h n 1
  exact (hu t).differentiableAt

end FarTopology.InstantonClosed.Cylinder
