import Canon.Lemmas.Published5.RightAction

/-!
# Open strings of one length

The combinations of open strings of length `n` are matrices. They are mapped into the Hilbert space
of all open strings. These maps keep the inner products, are compatible with each other, and their
images fill a dense subspace, so an operator is determined by its matrix entries between open
strings of large lengths.

## Main definitions

* `Links5.StartsAt`: matrices that are compatible from the length `n` on.
* `Links5.ofLevel`: the vector of a combination of open strings of length `n`.

## Main results

* `Links5.inner_ofLevel`, `Links5.ofLevel_succ`
* `Links5.ofLevel_eq_vector`: the vector of the open strings that start at the length `n`.
* `Links5.toCLM_ofLevel`: the operators of matrices between the paths.
* `Links5.ext_inner_ofLevel`: an operator is determined by its matrix entries.
-/

open Filter UniformSpace
open scoped InnerProductSpace Matrix

noncomputable section

namespace Links5

open Published5 PointedGraph PathSystem

variable {L : PointedGraph} {R R' : PathSystem L}

/-- The matrices between the paths of two systems are compatible from the length `n` on. -/
def StartsAt (n : ℕ) (T : R.intertwiners R') : Prop :=
  ∀ m, n ≤ m → ∀ w, T.1 (m + 1) w * R.rewrite m w = R'.rewrite m w * amplify L.Edge (T.1 m) w

theorem eventually_startsAt (T : R.intertwiners R') : ∀ᶠ n in atTop, StartsAt n T :=
  let ⟨N, hN⟩ := eventually_atTop.1 T.2
  eventually_atTop.2 ⟨N, fun _ hn m hm => hN m (hn.trans hm)⟩

theorem StartsAt.succ {n : ℕ} {T : R.intertwiners R'} (h : StartsAt n T) : StartsAt (n + 1) T :=
  fun m hm => h m (n.le_succ.trans hm)

theorem StartsAt.comp {R'' : PathSystem L} {n : ℕ} {S : R'.intertwiners R''}
    {T : R.intertwiners R'} (hS : StartsAt n S) (hT : StartsAt n T) :
    StartsAt n (PathSystem.comp S T) := fun m hm w => by
  show S.1 (m + 1) w * T.1 (m + 1) w * R.rewrite m w =
    R''.rewrite m w * amplify L.Edge (fun w => S.1 m w * T.1 m w) w
  rw [Matrix.mul_assoc, hT m hm, ← Matrix.mul_assoc, hS m hm, Matrix.mul_assoc, amplify_mul]

/-- Open strings that start at the same length and agree there have the same vector. -/
theorem StartsAt.vector_eq {n : ℕ} {x y : L.paths.intertwiners R} (hx : StartsAt n x)
    (hy : StartsAt n y) (h : x.1 n = y.1 n) : vector x = vector y :=
  vector_eq_vector <| eventually_atTop.2 ⟨n, fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m hm ih =>
      exact funext fun w => (Matrix.mul_one _).symm.trans ((hx m hm w).trans
        ((congrArg (fun z => R.rewrite m w * amplify L.Edge z w) ih).trans
          ((hy m hm w).symm.trans (Matrix.mul_one _))))⟩

variable (R) in
/-- The vector of a combination of open strings of length `n`. -/
def ofLevel (n : ℕ) : (∀ w, Matrix (R.path n w) (L.paths.path n w) ℂ) →ₗ[ℂ] R.Space where
  toFun x := vector (Classical.choose (exists_intertwiner n x))
  map_add' x y := by
    have h := fun z => Classical.choose_spec (exists_intertwiner (R := R) n z)
    rw [← vector_add]
    refine (show StartsAt n _ from (h (x + y)).2).vector_eq (fun m hm w => ?_) ?_
    · refine (Matrix.add_mul _ _ _).trans ((congrArg₂ (· + ·) ((h x).2 m hm w)
        ((h y).2 m hm w)).trans ((Matrix.mul_add _ _ _).symm.trans ?_))
      exact congrArg _ (amplify_add _ _ w).symm
    · exact (h (x + y)).1.trans (congrArg₂ (· + ·) (h x).1 (h y).1).symm
  map_smul' c x := by
    have h := fun z => Classical.choose_spec (exists_intertwiner (R := R) n z)
    rw [RingHom.id_apply, ← vector_smul]
    refine (show StartsAt n _ from (h (c • x)).2).vector_eq (fun m hm w => ?_) ?_
    · refine (Matrix.smul_mul _ _ _).trans ((congrArg (c • ·) ((h x).2 m hm w)).trans
        ((Matrix.mul_smul _ _ _).symm.trans ?_))
      exact congrArg _ (amplify_smul c _ w).symm
    · exact (h (c • x)).1.trans (congrArg (c • ·) (h x).1).symm

/-- The vector of open strings that start at the length `n`. -/
theorem ofLevel_eq_vector {n : ℕ} {x : L.paths.intertwiners R} (h : StartsAt n x) :
    ofLevel R n (x.1 n) = vector x :=
  have h1 := Classical.choose_spec (exists_intertwiner n (x.1 n))
  StartsAt.vector_eq h1.2 h h1.1

/-- Combinations of open strings of length `n` are also combinations of length `n + 1`. -/
theorem ofLevel_succ {n : ℕ} (x : ∀ w, Matrix (R.path n w) (L.paths.path n w) ℂ) :
    ofLevel R (n + 1) (fun w => R.rewrite n w * amplify L.Edge x w) = ofLevel R n x := by
  obtain ⟨X, rfl, h⟩ := exists_intertwiner n x
  rw [ofLevel_eq_vector h, ← ofLevel_eq_vector (StartsAt.succ h)]
  exact congrArg _ (funext fun w => (h n le_rfl w).symm.trans (Matrix.mul_one _))

/-- The operators of matrices between the paths. -/
theorem toCLM_ofLevel {n : ℕ} {T : R.intertwiners R'} (h : StartsAt n T)
    (x : ∀ w, Matrix (R.path n w) (L.paths.path n w) ℂ) :
    toCLM T (ofLevel R n x) = ofLevel R' n fun w => T.1 n w * x w := by
  obtain ⟨X, rfl, hX⟩ := exists_intertwiner n x
  rw [ofLevel_eq_vector hX, toCLM_vector]
  exact (ofLevel_eq_vector (h.comp hX)).symm

theorem inner_ofLevel {n : ℕ} (x y : ∀ w, Matrix (R.path n w) (L.paths.path n w) ℂ) :
    ⟪ofLevel R n x, ofLevel R n y⟫_ℂ = stringTrace n fun w => (x w)ᴴ * y w := by
  obtain ⟨X, rfl, hX⟩ := exists_intertwiner n x
  obtain ⟨Y, rfl, hY⟩ := exists_intertwiner n y
  rw [ofLevel_eq_vector hX, ofLevel_eq_vector hY]
  obtain ⟨m, h, hm⟩ := ((inner_vector X Y).and (eventually_ge_atTop n)).exists
  rw [h]
  clear h
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    refine Eq.trans (congrArg (stringTrace (m + 1)) (funext fun w => ?_))
      ((stringTrace_amplify m _).trans ih)
    exact conjTranspose_succ_mul_succ (hX m hm w) (hY m hm w)

/-- An operator is determined by its matrix entries between open strings of large lengths. -/
theorem ext_inner_ofLevel {A B : R.Space →L[ℂ] R'.Space} (h : ∀ᶠ n in atTop, ∀ x y,
    ⟪ofLevel R' n y, A (ofLevel R n x)⟫_ℂ = ⟪ofLevel R' n y, B (ofLevel R n x)⟫_ℂ) : A = B := by
  refine ext_vector fun x => ext_inner_left ℂ fun v => ?_
  refine Completion.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  obtain ⟨n, h1, h2, h3⟩ := (h.and ((eventually_startsAt x).and
    (eventually_startsAt (R' := R') y))).exists
  have h4 := h1 (x.1 n) (Subtype.val (p := (· ∈ L.paths.intertwiners R')) y n)
  rwa [ofLevel_eq_vector h2, ofLevel_eq_vector h3] at h4

end Links5
