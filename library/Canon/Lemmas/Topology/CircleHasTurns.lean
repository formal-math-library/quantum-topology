/-
The number of turns of a curve in the circle of period one.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Turns of periodic curves in the circle

A curve `f : ℝ → S¹` of period `1` lifts through `Circle.exp` to a function that grows by `2π q`
over one period, for one integer `q`, its number of turns.  It does not change in a periodic
family, and it is the image in `ℤ` of the class of the loop `f` restricted to `[0, 1]`.

## Main results

* `Circle.HasTurns.unique`, `Circle.exists_hasTurns_family`, `Circle.hasTurns_congr_family`.
* `Circle.HasTurns.fundamentalGroupEquiv_eq`.
-/

open Set unitInterval

noncomputable section

namespace Circle

/-- The curve `f` has period one and turns `q` times around the circle over a period. -/
def HasTurns (f : ℝ → Circle) (q : ℤ) : Prop :=
  ∃ D : C(ℝ, ℝ), (∀ τ, Circle.exp (D τ) = f τ) ∧ ∀ τ, D (τ + 1) = D τ + q * (2 * Real.pi)

/-- A continuous real function on a preconnected space that the exponential sends to `1` is a
constant multiple of `2π`. -/
theorem exists_const_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {g : X → ℝ} (hg : Continuous g) (h : ∀ x, Circle.exp (g x) = 1) :
    ∃ m : ℤ, ∀ x, g x = m * (2 * Real.pi) := by
  choose m hm using fun x => Circle.exp_eq_one.1 (h x)
  have hmc : Continuous m := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have h1 : ((↑) : ℤ → ℝ) ∘ m = fun x => g x / (2 * Real.pi) := by
      funext x
      simp only [Function.comp_apply]
      rw [hm x, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    rw [h1]
    exact hg.div_const _
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  · exact ⟨m x₀, fun x => by rw [hm x, PreconnectedSpace.constant ‹_› hmc]⟩

/-- Two lifts of one map from a preconnected space differ by a constant multiple of `2π`. -/
theorem exists_lift_sub_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {D D' : X → ℝ}
    (hD : Continuous D) (hD' : Continuous D') (h : ∀ x, Circle.exp (D x) = Circle.exp (D' x)) :
    ∃ m : ℤ, ∀ x, D x = D' x + m * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := exists_const_of_exp_eq_one (hD.sub hD') fun x => by
    rw [Pi.sub_apply, Circle.exp_sub, h x, div_self']
  exact ⟨m, fun x => by rw [← hm x, Pi.sub_apply]; ring⟩

/-- The number of turns is unique. -/
theorem HasTurns.unique {f : ℝ → Circle} {q q' : ℤ} (h : HasTurns f q) (h' : HasTurns f q') :
    q = q' := by
  obtain ⟨D, hD, hDq⟩ := h
  obtain ⟨D', hD', hDq'⟩ := h'
  obtain ⟨m, hm⟩ := exists_lift_sub_const D.continuous D'.continuous
    fun τ => (hD τ).trans (hD' τ).symm
  have h1 := hDq 0
  rw [hm (0 + 1), hDq' 0, hm 0] at h1
  have : (q' : ℝ) * (2 * Real.pi) = q * (2 * Real.pi) := by linarith
  exact_mod_cast (mul_right_cancel₀ Real.two_pi_pos.ne' this).symm

/-- A periodic family of curves has one number of turns. -/
theorem exists_hasTurns_family {H : ℝ → ℝ → Circle}
    (hH : Continuous fun p : ℝ × ℝ => H p.1 p.2) (hper : ∀ r τ, H r (τ + 1) = H r τ) :
    ∃ q : ℤ, ∀ r, HasTurns (H r) q := by
  obtain ⟨D, hD⟩ := Circle.exists_lift_of_forall_map_eq_one (⟨_, hH⟩ : C(ℝ × ℝ, Circle)) (0, 0)
    fun α => by rw [Subsingleton.elim α 1, map_one]
  obtain ⟨q, hq⟩ := exists_lift_sub_const (D := fun p : ℝ × ℝ => D (p.1, p.2 + 1)) (D' := D)
    (by fun_prop) D.continuous fun p => by
      rw [hD, hD]; exact hper p.1 p.2
  exact ⟨q, fun r => ⟨⟨fun τ => D (r, τ), by fun_prop⟩, fun τ => hD (r, τ), fun τ => hq (r, τ)⟩⟩

/-- Every continuous curve of period one has a number of turns. -/
theorem exists_hasTurns {f : ℝ → Circle} (hf : Continuous f) (hper : ∀ τ, f (τ + 1) = f τ) :
    ∃ q : ℤ, HasTurns f q :=
  let ⟨q, hq⟩ := exists_hasTurns_family (H := fun _ => f) (hf.comp continuous_snd) fun _ => hper
  ⟨q, hq 0⟩

/-- The curves of a periodic family turn equally often. -/
theorem hasTurns_congr_family {H : ℝ → ℝ → Circle}
    (hH : Continuous fun p : ℝ × ℝ => H p.1 p.2) (hper : ∀ r τ, H r (τ + 1) = H r τ) {r : ℝ}
    {q : ℤ} (hq : HasTurns (H r) q) (r' : ℝ) : HasTurns (H r') q := by
  obtain ⟨q', hq'⟩ := exists_hasTurns_family hH hper
  exact hq.unique (hq' r) ▸ hq' r'

/-- A curve run `m` times as fast turns `m` times as often. -/
theorem HasTurns.comp_int_mul {f : ℝ → Circle} {q : ℤ} (h : HasTurns f q) (m : ℤ) :
    HasTurns (fun τ => f (m * τ)) (m * q) := by
  obtain ⟨D, hD, hDq⟩ := h
  have hk : ∀ (k : ℤ) τ, D (τ + k) = D τ + k * (q * (2 * Real.pi)) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro τ
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hDq, ih]
      ring
    | pred k ih =>
      intro τ
      have := hDq (τ + ((-k - 1 : ℤ) : ℝ))
      rw [show τ + ((-k - 1 : ℤ) : ℝ) + 1 = τ + ((-k : ℤ) : ℝ) by push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  refine ⟨⟨fun τ => D (m * τ), by fun_prop⟩, fun τ => hD _, fun τ => ?_⟩
  show D (m * (τ + 1)) = D (m * τ) + _
  rw [mul_add, mul_one, hk, Int.cast_mul]
  ring

/-- The number of turns is the image in `ℤ` of the class of the loop over one period. -/
theorem HasTurns.fundamentalGroupEquiv_eq {f : ℝ → Circle} {q : ℤ} (h : HasTurns f q) {z : Circle}
    (γ : Path z z) (hγ : ∀ t : I, γ t = f t) :
    Circle.fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd q := by
  obtain ⟨D, hD, hDq⟩ := h
  refine (fundamentalGroupEquiv_apply_eq_iff γ ⟨fun t : I => D t, by fun_prop⟩
    (fun t => (hD _).trans (hγ t).symm) q).2 ?_
  simpa using hDq 0

end Circle
