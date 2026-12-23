/-
Finite linear combinations of smooth periodic functions: the states of a Galerkin scheme.
-/
import Canon.Lemmas.Parabolic.Torus.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Combinations of a finite family

For a finite family `e` of functions on `Fin d → ℝ`, `Parabolic.synth e c` is the combination with
coefficients `c` and `Parabolic.coef e h` lists the integrals `∫ h e_k` over the cube. When `e` is
orthonormal, `synth e (coef e h)` is the orthogonal projection of `h` on the span.

* linearity of the derivatives and of the inner products `ip` in the coefficients;
* `Parabolic.hasDerivWithinAt_sobTuple_synth`: the time derivative of an energy of a curve of
  combinations;
* `Parabolic.QuasilinearSystem.contDiff_rhs`, `Parabolic.QuasilinearSystem.isPeriodic_rhs`: the right hand side of an
  admissible system on smooth periodic data is smooth and periodic.
-/

open scoped ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Parabolic

variable {d m L : ℕ} {ι : Type*} [Fintype ι]

/-- The combination of the family `e` with the coefficients `c`. -/
def synth (e : ι → (Fin d → ℝ) → ℝ) (c : ι → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => ∑ k, c k * e k x

/-- The integrals of `h` against the members of the family `e` over the cube. -/
def coef (e : ι → (Fin d → ℝ) → ℝ) (h : (Fin d → ℝ) → ℝ) : ι → ℝ :=
  fun k => ∫ x in cube d, h x * e k x

variable {e : ι → (Fin d → ℝ) → ℝ}

/-- A combination of smooth functions is smooth. -/
theorem contDiff_synth (he : ∀ k, ContDiff ℝ ∞ (e k)) (c : ι → ℝ) :
    ContDiff ℝ ∞ (synth e c) :=
  ContDiff.sum fun k _ => contDiff_const.mul (he k)

/-- A combination of periodic functions is periodic. -/
theorem isPeriodic_synth (he : ∀ k, IsPeriodic (e k)) (c : ι → ℝ) : IsPeriodic (synth e c) :=
  fun x p => Finset.sum_congr rfl fun k _ => by rw [he k x p]

/-- A combination as a sum of multiples of functions. -/
theorem synth_eq_sum (c : ι → ℝ) : synth e c = ∑ k, c k • e k := by
  funext x
  simp [synth]

/-- A partial derivative of a combination is the combination of the derivatives. -/
theorem pd_synth (he : ∀ k, ContDiff ℝ ∞ (e k)) (c : ι → ℝ) (i : Fin d) :
    pd i (synth e c) = synth (fun k => pd i (e k)) c := by
  rw [synth_eq_sum, synth_eq_sum,
    pd_sum Finset.univ (f := fun k => c k • e k) (fun k _ => (he k).const_smul (c k)) i]
  exact Finset.sum_congr rfl fun k _ => pd_smul (he k) (c k) i

/-- An iterated derivative of a combination is the combination of the derivatives. -/
theorem pdl_synth (he : ∀ k, ContDiff ℝ ∞ (e k)) (c : ι → ℝ) (l : List (Fin d)) :
    pdl l (synth e c) = synth (fun k => pdl l (e k)) c := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pdl_cons, ih, pd_synth fun k => contDiff_pdl (he k) l]; rfl

/-- The derivative along a field of a combination. -/
theorem alongField_synth (X : (Fin d → ℝ) → Fin d → ℝ) (he : ∀ k, ContDiff ℝ ∞ (e k))
    (c : ι → ℝ) : alongField X (synth e c) = synth (fun k => alongField X (e k)) c := by
  funext x
  simp only [alongField_eq_sum, Finset.sum_apply, Pi.mul_apply, pd_synth he, synth, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

/-- The second derivative along fields of a combination. -/
theorem alongFields_synth {X Y : (Fin d → ℝ) → Fin d → ℝ} (hY : ContDiff ℝ ∞ Y)
    (he : ∀ k, ContDiff ℝ ∞ (e k)) (c : ι → ℝ) :
    alongFields X Y (synth e c) = synth (fun k => alongFields X Y (e k)) c := by
  rw [alongFields, alongField_synth Y he,
    alongField_synth X fun k => contDiff_alongField hY (he k)]
  rfl

/-- The integral over the cube of a combination times a continuous function. -/
theorem integral_synth_mul (he : ∀ k, Continuous (e k)) (c : ι → ℝ) {h : (Fin d → ℝ) → ℝ}
    (hh : Continuous h) :
    ∫ x in cube d, synth e c x * h x = ∑ k, c k * ∫ x in cube d, e k x * h x := by
  simp only [synth, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  · exact fun k _ => ((continuous_const.mul (he k)).mul hh).continuousOn.integrableOn_compact
      isCompact_cube

/-- The inner products are linear in a combination on the left. -/
theorem ip_synth_left (he : ∀ k, ContDiff ℝ ∞ (e k)) (c : ι → ℝ) (n : ℕ) :
    ∀ {h : (Fin d → ℝ) → ℝ}, ContDiff ℝ ∞ h →
      ip n (synth e c) h = ∑ k, c k * ip n (e k) h := by
  induction n generalizing e with
  | zero => intro h hh; exact integral_synth_mul (fun k => (he k).continuous) c hh.continuous
  | succ n ih =>
    intro h hh
    simp only [ip, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [integral_synth_mul (fun k => (he k).continuous) c hh.continuous, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_synth he, ih (fun k => contDiff_pd (he k) i) (contDiff_pd hh i)]

/-- The inner products are linear in a combination on the right. -/
theorem ip_synth_right (he : ∀ k, ContDiff ℝ ∞ (e k)) (c : ι → ℝ) (n : ℕ) :
    ∀ {h : (Fin d → ℝ) → ℝ}, ContDiff ℝ ∞ h →
      ip n h (synth e c) = ∑ k, c k * ip n h (e k) := by
  induction n generalizing e with
  | zero =>
    intro h hh
    simp only [ip, mul_comm (h _)]
    exact integral_synth_mul (fun k => (he k).continuous) c hh.continuous
  | succ n ih =>
    intro h hh
    simp only [ip, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm (h _)]
    rw [integral_synth_mul (fun k => (he k).continuous) c hh.continuous, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_synth he, ih (fun k => contDiff_pd (he k) i) (contDiff_pd hh i)]

/-- An energy of a combination as a quadratic form in the coefficients. -/
theorem sob_synth (he : ∀ k, ContDiff ℝ ∞ (e k)) (c : ι → ℝ) (n : ℕ) :
    sob n (synth e c) = ∑ k, ∑ l, c k * c l * ip n (e k) (e l) := by
  rw [← ip_self, ip_synth_left he c n (contDiff_synth he c)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ip_synth_right he c n (he k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- An energy of a combination is a smooth function of the coefficients. -/
theorem contDiff_sobTuple_synth (he : ∀ k, ContDiff ℝ ∞ (e k)) (n : ℕ) :
    ContDiff ℝ ∞ (fun c : Fin m → ι → ℝ => sobTuple n fun j => synth e (c j)) := by
  simp only [sobTuple, sob_synth he]
  fun_prop

/-- The time derivative of an energy along a curve of combinations is twice the inner product
with the combination of the derivatives. -/
theorem hasDerivWithinAt_sobTuple_synth (he : ∀ k, ContDiff ℝ ∞ (e k)) (n : ℕ)
    {c : ℝ → Fin m → ι → ℝ} {c' : Fin m → ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt c c' s t) :
    HasDerivWithinAt (fun r => sobTuple n fun j => synth e (c r j))
      (2 * ∑ i, ip n (synth e (c t i)) (synth e (c' i))) s t := by
  have hk : ∀ i k, HasDerivWithinAt (fun r => c r i k) (c' i k) s t := fun i k =>
    hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 hc i) k
  simp only [sobTuple, sob_synth he]
  rw [Finset.mul_sum]
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have h : HasDerivWithinAt (fun r => ∑ k, ∑ l, c r i k * c r i l * ip n (e k) (e l))
      (∑ k, ∑ l, (c' i k * c t i l + c t i k * c' i l) * ip n (e k) (e l)) s t :=
    HasDerivWithinAt.fun_sum fun k _ => HasDerivWithinAt.fun_sum fun l _ =>
      ((hk i k).mul (hk i l)).mul_const _
  refine h.congr_deriv ?_
  rw [ip_synth_left he _ n (contDiff_synth he _)]
  have e1 : ∑ k, ∑ l, c' i k * c t i l * ip n (e k) (e l) =
      ∑ k, ∑ l, c t i k * c' i l * ip n (e k) (e l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [ip_symm n (e l) (e k)]; ring
  simp only [add_mul, Finset.sum_add_distrib, e1]
  rw [← two_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [ip_synth_right he _ n (he k), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### The right hand side of a system -/

namespace QuasilinearSystem

variable {S : QuasilinearSystem d m L}

/-- The right hand side of an admissible system on smooth data is smooth. -/
theorem contDiff_rhs (hS : S.IsAdmissible) (t : ℝ) {U : Fin m → (Fin d → ℝ) → ℝ}
    (hU : ∀ j, ContDiff ℝ ∞ (U j)) (i : Fin m) : ContDiff ℝ ∞ (S.rhs t U i) := by
  have hu : ContDiff ℝ ∞ fun x => fun j => U j x := contDiff_pi.2 hU
  have hq : ContDiff ℝ ∞ fun x => fun a j => alongField (S.X a) (U j) x :=
    contDiff_pi.2 fun a => contDiff_pi.2 fun j => contDiff_alongField (hS.contDiff_X a) (hU j)
  refine ContDiff.add (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_)
    ((hS.contDiff_f i).comp (contDiff_const.prodMk (contDiff_id.prodMk (hu.prodMk hq))))
  exact ((hS.contDiff_A a b).comp (contDiff_const.prodMk (contDiff_id.prodMk hu))).mul
    (contDiff_alongField (hS.contDiff_X a) (contDiff_alongField (hS.contDiff_X b) (hU i)))

/-- The right hand side of an admissible system on periodic data is periodic. -/
theorem isPeriodic_rhs (hS : S.IsAdmissible) (t : ℝ) {U : Fin m → (Fin d → ℝ) → ℝ}
    (hU : ∀ j, IsPeriodic (U j)) (i : Fin m) : IsPeriodic (S.rhs t U i) := by
  intro x p
  have hu : (fun j => U j (x + Pi.single p 1)) = fun j => U j x := funext fun j => hU j x p
  have hq : (fun a j => alongField (S.X a) (U j) (x + Pi.single p 1)) =
      fun a j => alongField (S.X a) (U j) x :=
    funext fun a => funext fun j => (hU j).alongField (hS.periodic_X a) x p
  simp only [rhs, hu, hq, hS.periodic_A, hS.periodic_f]
  refine congrArg (· + _) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  rw [alongFields, ((hU i).alongField (hS.periodic_X b)).alongField (hS.periodic_X a) x p]

end QuasilinearSystem

end Parabolic
