import Canon.Published5.OpenStrings
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operators on the Hilbert space of open strings
-/

open Filter Topology UniformSpace
open scoped InnerProductSpace Matrix

noncomputable section

namespace Published5.PathSystem

open PointedGraph

variable {L : PointedGraph} {R R' R'' : PathSystem L}

theorem conjTranspose_succ_mul_succ {n : ℕ} {w : L.Vertex} {x y : L.paths.intertwiners R}
    (hx : x.1 (n + 1) w * L.paths.rewrite n w = R.rewrite n w * amplify L.Edge (x.1 n) w)
    (hy : y.1 (n + 1) w * L.paths.rewrite n w = R.rewrite n w * amplify L.Edge (y.1 n) w) :
    (x.1 (n + 1) w)ᴴ * y.1 (n + 1) w = amplify L.Edge (fun w => (x.1 n w)ᴴ * y.1 n w) w :=
  (congrArg₂ (fun A B : Matrix (R.path (n + 1) w) (L.Path (n + 1) w) ℂ => Aᴴ * B)
    ((Matrix.mul_one _).symm.trans hx) ((Matrix.mul_one _).symm.trans hy)).trans
      (conjTranspose_step_mul_step (R.conjTranspose_mul_rewrite n w) (x.1 n) (y.1 n))

/-- Every combination of open strings of one length occurs. -/
theorem exists_intertwiner (N : ℕ) (x : ∀ w, Matrix (R.path N w) (L.paths.path N w) ℂ) :
    ∃ T : L.paths.intertwiners R, T.1 N = x ∧ ∀ n, N ≤ n → ∀ w,
      T.1 (n + 1) w * L.paths.rewrite n w = R.rewrite n w * amplify L.Edge (T.1 n) w := by
  obtain ⟨f, h1, h2⟩ := exists_forall_succ_eq
    (X := fun n => ∀ w, Matrix (R.path n w) (L.paths.path n w) ℂ)
    (fun n y w => R.rewrite n w * amplify L.Edge y w) N x
  have h3 : ∀ n, N ≤ n → ∀ w, f (n + 1) w * L.paths.rewrite n w =
      R.rewrite n w * amplify L.Edge (f n) w := fun n h w =>
    (Matrix.mul_one _).trans (congrFun (h2 n h) w)
  exact ⟨⟨f, eventually_atTop.2 ⟨N, h3⟩⟩, h1, h3⟩

theorem dense_range_vector (R : PathSystem L) : Dense (Set.range (vector (R := R))) :=
  Completion.denseRange_coe (α := R.OpenStrings)

theorem vector_eq_vector {x y : L.paths.intertwiners R} (h : ∀ᶠ n in atTop, x.1 n = y.1 n) :
    vector x = vector y := by
  have h1 : vector x - vector y = vector (x - y) :=
    (Completion.coe_sub (α := R.OpenStrings) x y).symm
  rw [← sub_eq_zero, h1, ← norm_eq_zero, ← sq_eq_zero_iff]
  obtain ⟨n, h2, h3⟩ := ((norm_vector_sq (x - y)).and h).exists
  have h4 : (fun w => ((x - y).1 n w)ᴴ * (x - y).1 n w) = 0 := funext fun w => by
    show (x.1 n w - y.1 n w)ᴴ * (x.1 n w - y.1 n w) = 0
    rw [h3, sub_self, Matrix.mul_zero]
  rw [h2, h4, map_zero, Complex.zero_re]

/-- Open strings that are prolonged from the length `N` on have the inner product of that length. -/
theorem inner_vector_of_le {N : ℕ} {x y : L.paths.intertwiners R} (hx : ∀ n, N ≤ n → ∀ w,
      x.1 (n + 1) w * L.paths.rewrite n w = R.rewrite n w * amplify L.Edge (x.1 n) w)
    (hy : ∀ n, N ≤ n → ∀ w,
      y.1 (n + 1) w * L.paths.rewrite n w = R.rewrite n w * amplify L.Edge (y.1 n) w) :
    ⟪vector x, vector y⟫_ℂ = stringTrace N fun w => (x.1 N w)ᴴ * y.1 N w :=
  have ⟨_, h, hn⟩ := ((inner_vector x y).and (eventually_ge_atTop N)).exists
  h.trans (stringTrace_eq_of_steps R.conjTranspose_mul_rewrite
    (fun n hn w => (Matrix.mul_one _).symm.trans (hx n hn w))
    (fun n hn w => (Matrix.mul_one _).symm.trans (hy n hn w)) hn)

theorem toCLM_comp (S : R'.intertwiners R'') (T : R.intertwiners R') :
    toCLM (comp S T) = toCLM S ∘L toCLM T :=
  ext_vector fun x => by
    rw [ContinuousLinearMap.comp_apply, toCLM_vector, toCLM_vector, toCLM_vector]
    exact congrArg vector (Subtype.ext (funext fun n => funext fun w =>
      Matrix.mul_assoc (S.1 n w) (T.1 n w) (x.1 n w)))

/-- The operator depends on the matrices for large lengths only. -/
theorem toCLM_eq_toCLM {S T : R.intertwiners R'} (h : ∀ᶠ n in atTop, S.1 n = T.1 n) :
    toCLM S = toCLM T :=
  ext_vector fun x => by
    rw [toCLM_vector, toCLM_vector]
    exact vector_eq_vector (h.mono fun n hn => congrArg (fun A w => A w * x.1 n w) hn)

theorem toCLM_id (R : PathSystem L) : toCLM (PathSystem.id R) = 1 :=
  ext_vector fun x => (toCLM_vector _ x).trans <| congrArg vector <| Subtype.ext <| funext fun n =>
    funext fun w => Matrix.one_mul (x.1 n w)

theorem toCLM_eq_one {T : R.intertwiners R} (h : ∀ᶠ n in atTop, T.1 n = 1) : toCLM T = 1 :=
  (toCLM_eq_toCLM (T := PathSystem.id R) h).trans (toCLM_id R)

theorem inner_toCLM_dagger_vector (T : R.intertwiners R') (x : L.paths.intertwiners R')
    (y : L.paths.intertwiners R) :
    ⟪toCLM (dagger T) (vector x), vector y⟫_ℂ = ⟪vector x, toCLM T (vector y)⟫_ℂ := by
  rw [toCLM_vector, toCLM_vector]
  obtain ⟨n, h1, h2⟩ := ((inner_vector (comp (dagger T) x) y).and
    (inner_vector x (comp T y))).exists
  rw [h1, h2]
  refine congrArg _ (funext fun w => ?_)
  show ((T.1 n w)ᴴ * x.1 n w)ᴴ * y.1 n w = (x.1 n w)ᴴ * (T.1 n w * y.1 n w)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem adjoint_toCLM (T : R.intertwiners R') :
    ContinuousLinearMap.adjoint (toCLM T) = toCLM (dagger T) :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => Completion.induction_on₂ u v
    (isClosed_eq (by fun_prop) (by fun_prop)) (inner_toCLM_dagger_vector T)).symm

theorem adjoint_toCLM_comp_toCLM (S : R'.intertwiners R'') (T : R.intertwiners R'') :
    ContinuousLinearMap.adjoint (toCLM S) ∘L toCLM T = toCLM (comp (dagger S) T) := by
  rw [adjoint_toCLM, toCLM_comp]

end Published5.PathSystem
