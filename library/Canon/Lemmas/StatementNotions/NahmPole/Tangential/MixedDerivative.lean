/-
The value of a function as an integral of its mixed derivative.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A bound by the mixed derivative

A function on a half space that vanishes where some coordinate is large is bounded by the integral
over the half space of the norm of its derivative once along each coordinate, by the fundamental
theorem of calculus along rays.

## Main results

* `NahmPole.enorm_le_lmarginal_mixed`: the bound over some of the coordinates.
* `NahmPole.enorm_le_lintegral_mixed`: the bound.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

noncomputable section

namespace NahmPole

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- One step: a function on the half space that vanishes where the coordinate `j` exceeds `M` is
bounded by the integral over that coordinate of the norm of its derivative there. -/
theorem enorm_le_lintegral_update {k : κ} {g : (κ → ℝ) → F}
    (hg : ∀ x, 0 < x k → ContDiffAt ℝ ∞ g x) {M : ℝ}
    (h0 : ∀ x, 0 < x k → (∃ j, M < x j) → g x = 0) {x : κ → ℝ} (hx : 0 < x k) (j : κ) :
    ‖g x‖ₑ ≤ ∫⁻ s, {y : κ → ℝ | 0 < y k}.indicator
      (fun y => ‖fderiv ℝ g y (Pi.single j 1)‖ₑ) (Function.update x j s) := by
  set M' := max (M + 1) (x j)
  have hmem : ∀ s, x j ≤ s → 0 < Function.update x j s k := fun s hs => by
    rcases eq_or_ne k j with rfl | hkj
    · simpa using hx.trans_le hs
    · rwa [Function.update_of_ne hkj]
  have hd : ∀ s ∈ uIcc (x j) M', HasDerivAt (fun r => g (Function.update x j r))
      (fderiv ℝ g (Function.update x j s) (Pi.single j 1)) s := fun s hs => by
    rw [uIcc_of_le (le_max_right _ _)] at hs
    exact ((hg _ (hmem s hs.1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_update x j s)
  have hc : ContinuousOn (fun s => fderiv ℝ g (Function.update x j s) (Pi.single j 1))
      (uIcc (x j) M') := continuousOn_of_forall_continuousAt fun s hs => by
    rw [uIcc_of_le (le_max_right _ _)] at hs
    exact (((hg _ (hmem s hs.1)).fderiv_right (m := ∞) le_rfl).continuousAt.comp
      (hasDerivAt_update x j s).continuousAt).clm_apply continuousAt_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [h0 _ (hmem M' (le_max_right _ _)) ⟨j, by simp [M']⟩, Function.update_eq_self, zero_sub,
    intervalIntegral.integral_of_le (le_max_right _ _)] at hftc
  calc ‖g x‖ₑ = ‖∫ s in Ioc (x j) M', fderiv ℝ g (Function.update x j s) (Pi.single j 1)‖ₑ := by
        rw [hftc, enorm_neg]
    _ ≤ ∫⁻ s in Ioc (x j) M', ‖fderiv ℝ g (Function.update x j s) (Pi.single j 1)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ s in Ioc (x j) M', {y : κ → ℝ | 0 < y k}.indicator
          (fun y => ‖fderiv ℝ g y (Pi.single j 1)‖ₑ) (Function.update x j s) :=
        setLIntegral_congr_fun measurableSet_Ioc fun s hs => by
          rw [indicator_of_mem (show Function.update x j s ∈ {y : κ → ℝ | 0 < y k} from
            hmem s hs.1.le)]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **The bound by the mixed derivative over some coordinates.**  A function on the half space
that vanishes where some coordinate exceeds `M` is bounded by the integral over the coordinates of
a list, each once, of its derivative along the list. -/
theorem enorm_le_lmarginal_mixed {k : κ} {g : (κ → ℝ) → F}
    (hg : ∀ x, 0 < x k → ContDiffAt ℝ ∞ g x) {M : ℝ}
    (h0 : ∀ x, 0 < x k → (∃ j, M < x j) → g x = 0) {l : List κ} (hl : l.Nodup)
    {x : κ → ℝ} (hx : 0 < x k) :
    ‖g x‖ₑ ≤ lmarginal (fun _ => volume) l.toFinset ({y : κ → ℝ | 0 < y k}.indicator
      fun y => ‖tangentialDeriv (fun j => Pi.single j (1 : ℝ)) l g y‖ₑ) x := by
  set O := {y : κ → ℝ | 0 < y k}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_apply k)
  set D : List κ → (κ → ℝ) → ℝ≥0∞ := fun l =>
    O.indicator fun y => ‖tangentialDeriv (fun j => Pi.single j (1 : ℝ)) l g y‖ₑ
  have hDm : ∀ l, Measurable (D l) := fun l => by
    classical
    simp only [D, ← piecewise_eq_indicator]
    exact (ContinuousOn.enorm (continuousOn_of_forall_continuousAt fun y hy =>
      (contDiffAt_tangentialDeriv (hg y hy) l).continuousAt)).measurable_piecewise
        (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const hO.measurableSet
  have hM : IsOpen {y : κ → ℝ | ∃ j, M < y j} := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun j => isOpen_lt continuous_const (continuous_apply j)
  have h0l : ∀ (l : List κ) (y : κ → ℝ), 0 < y k → (∃ j, M < y j) →
      tangentialDeriv (fun j => Pi.single j (1 : ℝ)) l g y = 0 := fun l y hy hyM => by
    rw [tangentialDeriv_congr (hO.inter hM) (g := fun _ => 0) (fun z hz => h0 z hz.1 hz.2) l
      ⟨hy, hyM⟩, tangentialDeriv_zero]
  suffices key : ∀ l : List κ, l.Nodup → D [] ≤ lmarginal (fun _ => volume) l.toFinset (D l) by
    simpa only [D, indicator_of_mem (show x ∈ O from hx), tangentialDeriv] using key l hl x
  intro l hl
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    refine (ih hl).trans ?_
    rw [List.toFinset_cons, lmarginal_insert' _ (hDm _) (by simpa using hj)]
    refine lmarginal_mono fun y => ?_
    by_cases hy : y ∈ O
    · simp only [D, indicator_of_mem hy]
      exact enorm_le_lintegral_update
        (fun z hz => contDiffAt_tangentialDeriv (hg z hz) l) (h0l l) hy j
    · simp [D, indicator_of_notMem hy]

/-- **The bound by the mixed derivative.**  A function on the half space that vanishes where some
coordinate exceeds `M` is bounded by the integral of its derivative along a list of all the
coordinates, each once. -/
theorem enorm_le_lintegral_mixed {k : κ} {g : (κ → ℝ) → F}
    (hg : ∀ x, 0 < x k → ContDiffAt ℝ ∞ g x) {M : ℝ}
    (h0 : ∀ x, 0 < x k → (∃ j, M < x j) → g x = 0) {l : List κ} (hl : l.Nodup)
    (hall : l.toFinset = Finset.univ) {x : κ → ℝ} (hx : 0 < x k) :
    ‖g x‖ₑ ≤ ∫⁻ y in {y : κ → ℝ | 0 < y k},
      ‖tangentialDeriv (fun j => Pi.single j (1 : ℝ)) l g y‖ₑ := by
  have h := enorm_le_lmarginal_mixed hg h0 hl hx
  rwa [hall, lmarginal_univ, ← volume_pi,
    lintegral_indicator (isOpen_lt continuous_const (continuous_apply k)).measurableSet] at h

end NahmPole
