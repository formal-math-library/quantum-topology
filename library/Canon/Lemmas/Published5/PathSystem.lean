import Canon.Lemmas.Published5.PointedGraph
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Sequences of matrices between longer and longer paths
-/

open Filter
open scoped Matrix ComplexOrder

noncomputable section

namespace Published5

open PointedGraph

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem exists_conjTranspose_mul_add_eq {W : Type*} [Fintype W] {P Q : W → Type*}
    [∀ w, Fintype (P w)] [∀ w, Fintype (Q w)] [∀ w, DecidableEq (P w)]
    (T : ∀ w, Matrix (Q w) (P w) ℂ) :
    ∃ (C : ℝ) (B : ∀ w, Matrix (P w) (P w) ℂ),
      ∀ w, (T w)ᴴ * T w + (B w)ᴴ * B w = (C : ℂ) • 1 := by
  have h : ∀ w, ∃ B : Matrix (P w) (P w) ℂ,
      (T w)ᴴ * T w + Bᴴ * B = ((∑ v, ‖(T v)ᴴ * T v‖ : ℝ) : ℂ) • 1 := fun w => by
    have h1 : (T w)ᴴ * T w ≤ algebraMap ℝ _ ‖(T w)ᴴ * T w‖ :=
      IsSelfAdjoint.le_algebraMap_norm_self
        (Matrix.isHermitian_conjTranspose_mul_self (T w)).isSelfAdjoint
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 <| sub_nonneg.2 <| h1.trans <|
      algebraMap_mono _ <| Finset.single_le_sum (f := fun v => ‖(T v)ᴴ * T v‖)
        (fun v _ => norm_nonneg _) (Finset.mem_univ w)
    refine ⟨B, ?_⟩
    rw [← Matrix.star_eq_conjTranspose B, ← hB, add_sub_cancel, Algebra.algebraMap_eq_smul_one]
    rfl
  choose B hB using h
  exact ⟨_, B, hB⟩

theorem conjTranspose_step_mul_step {L : PointedGraph} {P Q : L.Vertex → Type} [∀ w, Fintype (Q w)]
    [∀ w, DecidableEq (Q w)] {I : Type} [Fintype I] {w : L.Vertex}
    {V : Matrix I (Prolong Q L.Edge w) ℂ}
    (hV : Vᴴ * V = 1) (x y : ∀ w, Matrix (Q w) (P w) ℂ) :
    (V * amplify L.Edge x w)ᴴ * (V * amplify L.Edge y w) = amplify L.Edge
    (fun w => (x w)ᴴ * y w) w := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul,
    amplify_conjTranspose, amplify_mul]

/-- The trace of a product with a matrix unit is an entry. -/
theorem stringTrace_single_mul {L : PointedGraph} {P Q : L.Vertex → Type} [∀ w, Fintype (P w)]
    [∀ w, Fintype (Q w)] [∀ w, DecidableEq (P w)] [∀ w, DecidableEq (Q w)] (n : ℕ)
    {w : L.Vertex} (i : Q w)
    (p : P w) (y : ∀ v, Matrix (Q v) (P v) ℂ) :
    stringTrace n
    (fun v => (Pi.single (M := fun v => Matrix (Q v) (P v) ℂ) w (Matrix.single i p 1) v)ᴴ * y v) =
      L.weight w / L.norm ^ n * y w i p := by
  rw [stringTrace_apply, Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun v _ hv => by
    rw [Pi.single_eq_of_ne hv, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
      mul_zero],
    Pi.single_eq_same, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul, one_smul]
  ring

/-- An entry of a prolonged matrix unit. -/
theorem mul_amplify_single_apply {L : PointedGraph} {P Q : L.Vertex → Type} [∀ w, Fintype (Q w)]
    [∀ w, DecidableEq (P w)] [∀ w, DecidableEq (Q w)] {I : Type} {w : L.Vertex}
    (V : Matrix I (Prolong Q L.Edge w) ℂ) (i : I) {z : L.Vertex} (q : Q z) (p : P z)
    (l : L.Edge z w) :
    (V * amplify L.Edge (Pi.single (M := fun v => Matrix (Q v) (P v) ℂ) z (Matrix.single q p 1)) w)
    i ⟨z, p, l⟩ =
      V i ⟨z, q, l⟩ := by
  rw [mul_amplify_apply, Pi.single_eq_same, Finset.sum_eq_single_of_mem q (Finset.mem_univ q)
    fun r _ hr => by
    rw [Matrix.single_apply_of_row_ne hr.symm, mul_zero], Matrix.single_apply_same, mul_one]

section Steps

variable {L : PointedGraph} {P Q : ℕ → L.Vertex → Type} [∀ n w, Fintype (P n w)]
  [∀ n w, Fintype (Q n w)]
  [∀ n w, DecidableEq (P n w)] [∀ n w, DecidableEq (Q n w)]
  {U : ∀ n w, Matrix (P (n + 1) w) (Prolong (P n) L.Edge w) ℂ}
  {V : ∀ n w, Matrix (Q (n + 1) w) (Prolong (Q n) L.Edge w) ℂ}

/-- Matrices that are prolonged by unitary steps are bounded. -/
theorem exists_bound_of_steps (hU : ∀ n w, (U n w)ᴴ * U n w = 1) (hU' : ∀ n w, U n w * (U n w)ᴴ = 1)
    (hV : ∀ n w, (V n w)ᴴ * V n w = 1) {T : ∀ n w, Matrix (Q n w) (P n w) ℂ}
    (hT : ∀ᶠ n in atTop, ∀ w, T (n + 1) w = V n w * amplify L.Edge (T n) w * (U n w)ᴴ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ B : ∀ w, Matrix (P n w) (P n w) ℂ,
      ∀ w, (T n w)ᴴ * T n w + (B w)ᴴ * B w = (C : ℂ) • 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hT
  obtain ⟨C, B, hB⟩ := exists_conjTranspose_mul_add_eq (T N)
  refine ⟨C, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => exact ⟨B, hB⟩
  | succ n hn ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨fun w => U n w * amplify L.Edge D w * (U n w)ᴴ, fun w => ?_⟩
    have h : (amplify L.Edge (T n) w)ᴴ * amplify L.Edge (T n) w +
        (amplify L.Edge D w)ᴴ * amplify L.Edge D w = (C : ℂ) • 1 := by
      rw [amplify_conjTranspose, amplify_conjTranspose, ← amplify_mul, ← amplify_mul,
        ← amplify_add, ← amplify_one, ← amplify_smul]
      exact congrArg (amplify L.Edge · w) (funext hD)
    have h2 : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {S : Matrix I J ℂ}
      (_ : Sᴴ * S = 1)
        (A : Matrix J (Prolong (P n) L.Edge w) ℂ), (S * A * (U n w)ᴴ)ᴴ * (S * A * (U n w)ᴴ) =
          U n w * (Aᴴ * A) * (U n w)ᴴ := fun {_ _} _ _ _ {S} hS A => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc _ = U n w * (Aᴴ * (Sᴴ * S) * A) * (U n w)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hS, Matrix.mul_one]
    rw [hN n hn, h2 (hV n w), h2 (hU n w), ← Matrix.add_mul, ← Matrix.mul_add, h, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hU']

/-- The trace of the products of open strings does not depend on their length. -/
theorem stringTrace_eq_of_steps (hV : ∀ n w, (V n w)ᴴ * V n w = 1) {N : ℕ}
    {x y : ∀ n w, Matrix (Q n w) (L.Path n w) ℂ}
    (hx : ∀ n, N ≤ n → ∀ w, x (n + 1) w = V n w * amplify L.Edge (x n) w)
    (hy : ∀ n, N ≤ n → ∀ w, y (n + 1) w = V n w * amplify L.Edge (y n) w) {n : ℕ} (hn : N ≤ n) :
    stringTrace n (fun w => (x n w)ᴴ * y n w) = stringTrace N fun w => (x N w)ᴴ * y N w := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    refine Eq.trans (congrArg (stringTrace (n + 1)) (funext fun w => ?_))
      ((stringTrace_amplify n _).trans ih)
    rw [hx n hn, hy n hn]
    exact conjTranspose_step_mul_step (hV n w) (x n) (y n)

end Steps

theorem re_stringTrace_mul_le {L : PointedGraph} {P Q S : L.Vertex → Type} [∀ w, Fintype (P w)]
    [∀ w, Fintype (Q w)]
    [∀ w, Fintype (S w)] [∀ w, DecidableEq (Q w)] (n : ℕ) {T : ∀ w, Matrix (P w) (Q w) ℂ}
    {B : ∀ w, Matrix (Q w) (Q w) ℂ} {C : ℝ} (h : ∀ w, (T w)ᴴ * T w + (B w)ᴴ * B w = (C : ℂ) • 1)
    (x : ∀ w, Matrix (Q w) (S w) ℂ) : (stringTrace n fun w => (T w * x w)ᴴ * (T w * x w)).re ≤
      C * (stringTrace n fun w => (x w)ᴴ * x w).re := by
  have h1 : (stringTrace n fun w => (T w * x w)ᴴ * (T w * x w)) +
      (stringTrace n fun w => (B w * x w)ᴴ * (B w * x w)) =
        C * stringTrace n fun w => (x w)ᴴ * x w := by
    refine (map_add _ _ _).symm.trans <| Eq.trans (congrArg (stringTrace n) (funext fun w => ?_))
      (map_smul (stringTrace n) (C : ℂ) _)
    have h2 := congrArg (fun A => (x w)ᴴ * A * x w) (h w)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one] at h2
    refine Eq.trans ?_ h2
    show (T w * x w)ᴴ * (T w * x w) + (B w * x w)ᴴ * (B w * x w) = _
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h2 := (Complex.nonneg_iff.1 (stringTrace_nonneg n fun w =>
    Matrix.posSemidef_conjTranspose_mul_self (B w * x w))).1
  have h3 := congrArg Complex.re h1
  rw [Complex.add_re, Complex.re_ofReal_mul] at h3
  exact (le_add_of_nonneg_right h2).trans h3.le

theorem exists_forall_succ_eq {X : ℕ → Type} [∀ n, Zero (X n)] (step : ∀ n, X n → X (n + 1)) (N : ℕ)
    (x : X N) : ∃ f : ∀ n, X n, f N = x ∧ ∀ n, N ≤ n → f (n + 1) = step n (f n) := by
  refine ⟨fun n => if h : N ≤ n then Nat.leRecOn h (fun {k} => step k) x else 0,
    (dif_pos le_rfl).trans (Nat.leRecOn_self x), fun n h => ?_⟩
  exact (dif_pos (h.trans n.le_succ)).trans
    ((Nat.leRecOn_succ (C := X) h x).trans (congrArg (step n) (dif_pos h).symm))

end Published5
