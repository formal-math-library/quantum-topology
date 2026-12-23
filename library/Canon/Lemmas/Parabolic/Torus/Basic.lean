/-
Periodic functions of several variables and their Sobolev sums, for parabolic equations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Periodic functions and Sobolev sums

The setting of the existence theory of parabolic systems on the torus: real functions on
`Fin d → ℝ` with period one in every variable, their partial derivatives, and the sums of squares
of partial derivatives integrated over the unit cube.
-/

open scoped ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Parabolic

variable {d : ℕ}

/-- The partial derivative in the `i`-th variable. -/
def pd (i : Fin d) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => fderiv ℝ f x (Pi.single i 1)

/-- Iterated partial derivatives, the first entry of the list acting last. -/
def pdl (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  l.foldr pd f

/-- Period one in every variable. -/
def IsPeriodic (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x i, f (x + Pi.single i 1) = f x

/-- The unit cube, a fundamental domain of the periods. -/
def cube (d : ℕ) : Set (Fin d → ℝ) :=
  Icc 0 1

/-- The squared Sobolev norm of order `k` over the unit cube, by recursion on `k`. -/
def sob : ℕ → ((Fin d → ℝ) → ℝ) → ℝ
  | 0, f => ∫ x in cube d, f x ^ 2
  | k + 1, f => (∫ x in cube d, f x ^ 2) + ∑ i, sob k (pd i f)

/-! ### Partial derivatives -/

/-- Differentiating zero times. -/
@[simp] theorem pdl_nil (f : (Fin d → ℝ) → ℝ) : pdl [] f = f := rfl

/-- Differentiating once more. -/
@[simp] theorem pdl_cons (i : Fin d) (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    pdl (i :: l) f = pd i (pdl l f) := rfl

/-- Iterated derivatives compose by concatenation. -/
theorem pdl_append (l l' : List (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    pdl (l ++ l') f = pdl l (pdl l' f) := by
  simp [pdl, List.foldr_append]

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_pd {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- An iterated partial derivative of a smooth function is smooth. -/
theorem contDiff_pdl {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin d)) :
    ContDiff ℝ ∞ (pdl l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact contDiff_pd ih i

/-- Partial derivatives of a smooth function commute. -/
theorem pd_comm {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin d) :
    pd i (pd j f) = pd j (pd i f) := by
  funext x
  have h2 : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact
      (WithTop.coe_le_coe.2 le_top))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have key : ∀ v w : Fin d → ℝ,
      fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1)
  rw [key, key]
  exact h2 _ _

/-- Partial derivatives are additive. -/
theorem pd_add {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    pd i (f + g) = pd i f + pd i g := by
  funext x
  simp [pd, fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]

/-- Partial derivatives commute with scalars. -/
theorem pd_smul {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin d) :
    pd i (c • f) = c • pd i f := by
  funext x
  simp [pd, fderiv_const_smul ((hf.differentiable (by simp)) x) c]

/-- The Leibniz rule for a partial derivative. -/
theorem pd_mul {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    pd i (f * g) = f * pd i g + pd i f * g := by
  funext x
  simp [pd, fderiv_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  ring

/-- A partial derivative of the zero function. -/
@[simp] theorem pd_zero (i : Fin d) : pd i (0 : (Fin d → ℝ) → ℝ) = 0 := by
  funext x
  simp [pd]

/-- A partial derivative of a finite sum. -/
theorem pd_sum {κ : Type*} (S : Finset κ) {f : κ → (Fin d → ℝ) → ℝ}
    (hf : ∀ a ∈ S, ContDiff ℝ ∞ (f a)) (i : Fin d) :
    pd i (∑ a ∈ S, f a) = ∑ a ∈ S, pd i (f a) := by
  classical
  funext x
  simp [pd, fderiv_sum (fun a ha => (hf a ha).differentiable (by simp) x)]

/-! ### Periodicity -/

/-- A partial derivative of a periodic function is periodic. -/
theorem IsPeriodic.pd {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (i : Fin d) :
    IsPeriodic (Parabolic.pd i f) := by
  intro x j
  have h : (fun y => f (y + Pi.single j 1)) = f := funext fun y => hf y j
  change fderiv ℝ f (x + Pi.single j 1) _ = _
  rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := f) (Pi.single j (1 : ℝ)), h]
  rfl

/-- An iterated partial derivative of a periodic function is periodic. -/
theorem IsPeriodic.pdl {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (l : List (Fin d)) :
    IsPeriodic (Parabolic.pdl l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd i

/-- A sum of periodic functions is periodic. -/
theorem IsPeriodic.add {f g : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (f + g) := fun x i => by simp [hf x i, hg x i]

/-- A product of periodic functions is periodic. -/
theorem IsPeriodic.mul {f g : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (f * g) := fun x i => by simp [hf x i, hg x i]

/-- A multiple of a periodic function is periodic. -/
theorem IsPeriodic.smul {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (c : ℝ) :
    IsPeriodic (c • f) := fun x i => by simp [hf x i]

/-- The zero function is periodic. -/
theorem IsPeriodic.zero : IsPeriodic (0 : (Fin d → ℝ) → ℝ) := fun _ _ => rfl

/-- A periodic function has every integer vector as a period. -/
theorem IsPeriodic.add_int {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (x : Fin d → ℝ)
    (m : Fin d → ℤ) : f (x + fun i => (m i : ℝ)) = f x := by
  classical
  have h1 : ∀ (i : Fin d) (n : ℤ) (y : Fin d → ℝ), f (y + Pi.single i (n : ℝ)) = f y := by
    intro i n
    induction n using Int.induction_on with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      push_cast
      rw [Pi.single_add, ← add_assoc, hf]
      simpa using ih y
    | pred k ih =>
      intro y
      have e := hf (y + Pi.single i ((-(k : ℝ)) - 1)) i
      rw [add_assoc, ← Pi.single_add, sub_add_cancel] at e
      push_cast
      rw [← e]
      simpa using ih y
  have h2 : ∀ (S : Finset (Fin d)) (y : Fin d → ℝ),
      f (y + ∑ i ∈ S, Pi.single i (m i : ℝ)) = f y := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert a S ha ih =>
      intro y
      rw [Finset.sum_insert ha, ← add_assoc, ih, h1]
  conv_lhs => rw [← Finset.univ_sum_single (fun i => (m i : ℝ))]
  exact h2 _ x

/-- Every value of a periodic function is taken in the unit cube. -/
theorem IsPeriodic.exists_mem_cube {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (x : Fin d → ℝ) :
    ∃ y ∈ cube d, f x = f y := by
  refine ⟨fun i => Int.fract (x i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
    ?_⟩
  conv_lhs => rw [show x = (fun i => Int.fract (x i)) + fun i => (⌊x i⌋ : ℝ) from
    funext fun i => (Int.fract_add_floor (x i)).symm]
  exact hf.add_int _ _

/-- The unit cube is compact. -/
theorem isCompact_cube : IsCompact (cube d) := isCompact_Icc

/-- A continuous periodic function is bounded. -/
theorem IsPeriodic.exists_abs_le {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hc : Continuous f) :
    ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_cube.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨y, hy, e⟩ := hf.exists_mem_cube x
  rw [e]
  exact hM y hy

/-! ### Sobolev sums -/

/-- Sobolev sums are non-negative. -/
theorem sob_nonneg (k : ℕ) (f : (Fin d → ℝ) → ℝ) : 0 ≤ sob k f := by
  induction k generalizing f with
  | zero => exact integral_nonneg fun x => sq_nonneg _
  | succ k ih =>
    exact add_nonneg (integral_nonneg fun x => sq_nonneg _) (Finset.sum_nonneg fun i _ => ih _)

/-- Sobolev sums increase with the order. -/
theorem sob_le_succ (k : ℕ) (f : (Fin d → ℝ) → ℝ) : sob k f ≤ sob (k + 1) f := by
  induction k generalizing f with
  | zero => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sob_nonneg _ _)
  | succ k ih => exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih _)

/-- The Sobolev sum of a derivative is bounded by that of one order more. -/
theorem sob_pd_le (k : ℕ) (f : (Fin d → ℝ) → ℝ) (i : Fin d) :
    sob k (pd i f) ≤ sob (k + 1) f :=
  (Finset.single_le_sum (f := fun j => sob k (pd j f)) (fun _ _ => sob_nonneg _ _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))

/-- The Sobolev sum of a sum of two smooth functions. -/
theorem sob_add_le (k : ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sob k (f + g) ≤ 2 * sob k f + 2 * sob k g := by
  have h0 : ∀ {f g : (Fin d → ℝ) → ℝ}, Continuous f → Continuous g →
      ∫ x in cube d, (f + g) x ^ 2 ≤
        2 * (∫ x in cube d, f x ^ 2) + 2 * ∫ x in cube d, g x ^ 2 := by
    intro f g hf hg
    have i1 : IntegrableOn (fun x => f x ^ 2) (cube d) :=
      ((hf.pow 2).continuousOn).integrableOn_compact isCompact_cube
    have i2 : IntegrableOn (fun x => g x ^ 2) (cube d) :=
      ((hg.pow 2).continuousOn).integrableOn_compact isCompact_cube
    have i3 : IntegrableOn (fun x => (f + g) x ^ 2) (cube d) :=
      (((hf.add hg).pow 2).continuousOn).integrableOn_compact isCompact_cube
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - g x)]
  induction k generalizing f g with
  | zero => exact h0 hf.continuous hg.continuous
  | succ k ih =>
    have hs : ∑ i, sob k (pd i (f + g)) ≤
        2 * ∑ i, sob k (pd i f) + 2 * ∑ i, sob k (pd i g) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pd_add hf hg]
      exact ih (contDiff_pd hf i) (contDiff_pd hg i)
    have := h0 hf.continuous hg.continuous
    simp only [sob] at *
    linarith

/-- The Sobolev sum of the zero function. -/
@[simp] theorem sob_zero (k : ℕ) : sob k (0 : (Fin d → ℝ) → ℝ) = 0 := by
  induction k with
  | zero => simp [sob]
  | succ k ih => simp [sob, ih]

end Parabolic
