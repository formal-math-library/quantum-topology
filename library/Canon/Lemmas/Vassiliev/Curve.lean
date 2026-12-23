/-
Closed curves with transversal double points in Euclidean 3-space and their positive unfoldings,
in terms of plain functions of a real variable.
-/
import Canon.Knot.TripleProduct
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Singular closed curves and positive unfoldings, in coordinates

This file restates the notions around singular knots in `ℝ³` for plain functions `ℝ → ℝ³`, where
the calculus is done: closed curves are `2π`-periodic functions, a singular curve has its `k` double
points at prescribed pairs of parameters `a j`, `b j`, and an unfolding is a family of curves
depending on `u ∈ ℝ ^ k` that is only required to behave well for `u` in a small cube around the
origin.  The alternating sum of a function of curves over the corners of such a cube is
`Vassiliev.cornerSum`.

## Main definitions

* `Vassiliev.SamePt`: two parameters give the same point of the circle.
* `Vassiliev.IsChordParams`: the `2k` parameters `a j`, `b j` are distinct points of the circle.
* `Vassiliev.IsEmbCurve`, `Vassiliev.IsSingCurve`: embedded and singular closed curves.
* `Vassiliev.IsPosUnfOn`: positive unfoldings on a cube.
* `Vassiliev.cornerSum`: the alternating sum over the corners of a cube.
* `Vassiliev.IsIsotopyInvariant`, `Vassiliev.HasOrderLE`: the two properties of a function of
  curves that come from a Vassiliev invariant.
* `Vassiliev.IsIsolatedChord`: a chord with no other chord crossing it.
-/

open scoped ContDiff

namespace Vassiliev

variable {k : ℕ} {A : Type*}

/-- Two real parameters are the same point of the circle `ℝ / 2πℤ`. -/
def SamePt (s t : ℝ) : Prop :=
  ∃ m : ℤ, s - t = m * (2 * Real.pi)

/-- The parameters `a j`, `b j` are `2k` pairwise distinct points of the circle. -/
def IsChordParams (a b : Fin k → ℝ) : Prop :=
  (∀ j j', SamePt (a j) (a j') → j = j') ∧ (∀ j j', SamePt (b j) (b j') → j = j') ∧
    ∀ j j', ¬ SamePt (a j) (b j')

/-- The parameters `s`, `t` are the two ends of the `j`-th chord, in one of the two orders. -/
def IsChordPair (a b : Fin k → ℝ) (j : Fin k) (s t : ℝ) : Prop :=
  (SamePt s (a j) ∧ SamePt t (b j)) ∨ (SamePt s (b j) ∧ SamePt t (a j))

/-- A smooth embedded closed curve in `ℝ³`, as a periodic function: a smooth immersion of the
line that identifies exactly the parameters that differ by a multiple of `2π`. -/
def IsEmbCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ ∀ s t, γ s = γ t ↔ SamePt s t

/-- A smooth closed curve in `ℝ³` whose only self-intersections are `k` transversal double points,
the `j`-th one being the common image of the parameters `a j` and `b j`. -/
def IsSingCurve (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ) : Prop :=
  ContDiff ℝ ∞ κ ∧ (∀ t, deriv κ t ≠ 0) ∧
    (∀ s t, κ s = κ t ↔ SamePt s t ∨ ∃ j, IsChordPair a b j s t) ∧
    ∀ j, LinearIndependent ℝ ![deriv κ (a j), deriv κ (b j)]

/-- The velocity at which the point of parameter `a j` of the curve `X u` moves away from the
point of parameter `b j` as the `j`-th coordinate of `u` increases. -/
noncomputable def sepVel (X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ)
    (u : Fin k → ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) :=
  deriv (fun s => X (Function.update u j s) (a j)) 0 -
    deriv (fun s => X (Function.update u j s) (b j)) 0

/-- The family of closed curves `X u`, jointly smooth in `u ∈ ℝ ^ k` and the parameter, is a
positive unfolding on the open cube `|u j| < δ`: there every `X u` is an immersion, two parameters
have the same image under `X u` exactly when they are the same point of the circle or the two ends
of a chord `j` with `u j = 0`, and on the wall `u j = 0` the velocities of the two branches and
the velocity at which the first branch leaves the second form a positively oriented basis. -/
def IsPosUnfOn (δ : ℝ) (X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ) :
    Prop :=
  ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × ℝ => X p.1 p.2) ∧
    (∀ u t, X u (t + 2 * Real.pi) = X u t) ∧
    ∀ u : Fin k → ℝ, (∀ j, |u j| < δ) →
      (∀ t, deriv (X u) t ≠ 0) ∧
      (∀ s t, X u s = X u t ↔ SamePt s t ∨ ∃ j, u j = 0 ∧ IsChordPair a b j s t) ∧
      ∀ j, u j = 0 →
        0 < Knot.tripleProduct (deriv (X u) (a j)) (deriv (X u) (b j)) (sepVel X a b u j)

/-- The corner of the cube of half-side `η` in `ℝ ^ k` with the sign `+` at the coordinates where
`ε` is true. -/
def cubeCorner (η : ℝ) (ε : Fin k → Bool) : Fin k → ℝ :=
  fun j => if ε j then η else -η

/-- The alternating sum of the function `w` of curves over the corners of the cube of half-side
`η` in the family `X`; a corner with `m` coordinates `-η` has the sign `(-1) ^ m`. -/
def cornerSum [AddCommGroup A] (w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A)
    (X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ) : A :=
  ∑ ε : Fin k → Bool,
    (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • w (X (cubeCorner η ε))

/-- The function `w` of curves takes the same value at the two ends of every smooth family of
embedded closed curves parametrized by the unit interval. -/
def IsIsotopyInvariant (w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A) : Prop :=
  ∀ Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ p.1 p.2) →
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, IsEmbCurve (Γ τ)) → w (Γ 0) = w (Γ 1)

/-- The alternating sums of the function `w` of curves over the corners of every positive
unfolding with more than `d` double points vanish. -/
def HasOrderLE [AddCommGroup A] (d : ℕ) (w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A) : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℝ) (X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (δ η : ℝ),
    d < k → IsChordParams a b → IsPosUnfOn δ X a b → 0 < η → η < δ → cornerSum w X η = 0

/-- The chord `j₀` is isolated: every other chord has both of its ends on the same side of it,
that is, in the same one of the two arcs into which the ends of the chord `j₀` cut the circle. -/
def IsIsolatedChord (a b : Fin k → ℝ) (j₀ : Fin k) : Prop :=
  ∀ j, j ≠ j₀ →
    (toIcoMod Real.two_pi_pos (a j₀) (a j) < toIcoMod Real.two_pi_pos (a j₀) (b j₀) ↔
      toIcoMod Real.two_pi_pos (a j₀) (b j) < toIcoMod Real.two_pi_pos (a j₀) (b j₀))

/-- Every parameter is the same point of the circle as itself. -/
theorem SamePt.refl (s : ℝ) : SamePt s s :=
  ⟨0, by simp⟩

/-- Being the same point of the circle is symmetric. -/
theorem SamePt.symm {s t : ℝ} (h : SamePt s t) : SamePt t s := by
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, ?_⟩
  push_cast
  linarith

/-- Being the same point of the circle is transitive. -/
theorem SamePt.trans {s t u : ℝ} (h : SamePt s t) (h' : SamePt t u) : SamePt s u := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  refine ⟨m + m', ?_⟩
  push_cast
  linarith

/-- A parameter and its translate by the period are the same point of the circle. -/
theorem samePt_add_two_pi (s : ℝ) : SamePt (s + 2 * Real.pi) s :=
  ⟨1, by simp⟩

/-- A periodic function takes the same value at parameters that are the same point of the
circle. -/
theorem SamePt.apply_eq {α : Type*} {f : ℝ → α} (hf : ∀ t, f (t + 2 * Real.pi) = f t) {s t : ℝ}
    (h : SamePt s t) : f s = f t := by
  obtain ⟨m, hm⟩ := h
  have hp : Function.Periodic f (2 * Real.pi) := hf
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs]
  exact_mod_cast hp.int_mul m t

/-- Parameters that are the same point of the circle and less than a period apart are equal. -/
theorem SamePt.eq_of_abs_sub_lt {s t : ℝ} (h : SamePt s t) (hst : |s - t| < 2 * Real.pi) :
    s = t := by
  obtain ⟨m, hm⟩ := h
  have hpi := Real.pi_pos
  rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hst
  have h1 : |(m : ℝ)| < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h2 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  subst h2
  simp at hm
  linarith

/-- Every parameter is the same point of the circle as its representative in a half-open interval
of the length of a period. -/
theorem samePt_toIcoMod (c s : ℝ) : SamePt (toIcoMod Real.two_pi_pos c s) s := by
  refine ⟨-toIcoDiv Real.two_pi_pos c s, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos c s
  rw [zsmul_eq_mul] at h
  push_cast
  linarith

/-- Two parameters are the same point of the circle exactly when they have the same
representative in a half-open interval of the length of a period. -/
theorem samePt_iff_toIcoMod_eq (c s t : ℝ) :
    SamePt s t ↔ toIcoMod Real.two_pi_pos c s = toIcoMod Real.two_pi_pos c t := by
  constructor
  · rintro ⟨m, hm⟩
    have hs : s = t + m • (2 * Real.pi) := by
      rw [zsmul_eq_mul]
      linarith
    rw [hs, toIcoMod_add_zsmul]
  · intro h
    exact ((samePt_toIcoMod c s).symm.trans (h ▸ SamePt.refl _)).trans (samePt_toIcoMod c t)

/-- The two ends of a chord may be exchanged. -/
theorem IsChordPair.symm {a b : Fin k → ℝ} {j : Fin k} {s t : ℝ} (h : IsChordPair a b j s t) :
    IsChordPair a b j t s :=
  h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

/-- The ends of a chord are a chord pair. -/
theorem isChordPair_self (a b : Fin k → ℝ) (j : Fin k) : IsChordPair a b j (a j) (b j) :=
  Or.inl ⟨SamePt.refl _, SamePt.refl _⟩

/-- A singular curve is periodic. -/
theorem IsSingCurve.periodic {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (h : IsSingCurve κ a b) (t : ℝ) : κ (t + 2 * Real.pi) = κ t :=
  (h.2.2.1 _ _).2 (Or.inl (samePt_add_two_pi t))

/-- An embedded curve is periodic. -/
theorem IsEmbCurve.periodic {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbCurve γ) (t : ℝ) :
    γ (t + 2 * Real.pi) = γ t :=
  (h.2.2 _ _).2 (samePt_add_two_pi t)

/-- The two ends of a chord of a singular curve have the same image. -/
theorem IsSingCurve.apply_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (h : IsSingCurve κ a b) (j : Fin k) : κ (a j) = κ (b j) :=
  (h.2.2.1 _ _).2 (Or.inr ⟨j, isChordPair_self a b j⟩)

/-- A singular curve without double points is an embedded curve. -/
theorem IsSingCurve.isEmbCurve {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin 0 → ℝ}
    (h : IsSingCurve κ a b) : IsEmbCurve κ := by
  refine ⟨h.1, h.2.1, fun s t => ?_⟩
  rw [h.2.2.1]
  constructor
  · rintro (h | ⟨j, _⟩)
    · exact h
    · exact j.elim0
  · exact Or.inl

/-- The absolute value of every coordinate of a corner of the cube of half-side `η`. -/
theorem abs_cubeCorner (η : ℝ) (ε : Fin k → Bool) (j : Fin k) : |cubeCorner η ε j| = |η| := by
  unfold cubeCorner
  split_ifs <;> simp

/-- A positive unfolding on a cube is one on every smaller cube. -/
theorem IsPosUnfOn.mono {δ δ' : ℝ} {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} (h : IsPosUnfOn δ X a b) (hδ : δ' ≤ δ) : IsPosUnfOn δ' X a b :=
  ⟨h.1, h.2.1, fun u hu => h.2.2 u fun j => (hu j).trans_le hδ⟩

/-- Each member of a positive unfolding is a smooth curve. -/
theorem IsPosUnfOn.contDiff {δ : ℝ} {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} (h : IsPosUnfOn δ X a b) (u : Fin k → ℝ) : ContDiff ℝ ∞ (X u) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  exact h.1.comp h1

/-- The members of a positive unfolding at the points of the cube with no vanishing coordinate
are embedded curves. -/
theorem IsPosUnfOn.isEmbCurve {δ : ℝ} {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} (h : IsPosUnfOn δ X a b) {u : Fin k → ℝ} (hu : ∀ j, |u j| < δ)
    (hu0 : ∀ j, u j ≠ 0) : IsEmbCurve (X u) := by
  obtain ⟨h1, h2, -⟩ := h.2.2 u hu
  refine ⟨h.contDiff u, h1, fun s t => ?_⟩
  rw [h2]
  constructor
  · rintro (h | ⟨j, hj, -⟩)
    · exact h
    · exact absurd hj (hu0 j)
  · exact Or.inl

/-- The corners of a cube of positive half-side inside the cube of a positive unfolding are
embedded curves. -/
theorem IsPosUnfOn.isEmbCurve_cubeCorner {δ η : ℝ}
    {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} (h : IsPosUnfOn δ X a b)
    (hη : 0 < η) (hηδ : η < δ) (ε : Fin k → Bool) : IsEmbCurve (X (cubeCorner η ε)) := by
  refine h.isEmbCurve (fun j => ?_) fun j => ?_
  · rw [abs_cubeCorner, abs_of_pos hη]
    exact hηδ
  · intro h0
    have := abs_cubeCorner η ε j
    rw [h0, abs_zero, abs_of_pos hη] at this
    linarith

/-- The triple product in coordinates. -/
theorem tripleProduct_eq (x y z : EuclideanSpace ℝ (Fin 3)) :
    Knot.tripleProduct x y z =
      x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 + x 2 * y 0 * z 1 -
        x 2 * y 1 * z 0 := by
  unfold Knot.tripleProduct
  rw [Matrix.det_fin_three]
  simp

/-- The triple product is additive in its third argument. -/
theorem tripleProduct_add_right (x y z z' : EuclideanSpace ℝ (Fin 3)) :
    Knot.tripleProduct x y (z + z') = Knot.tripleProduct x y z + Knot.tripleProduct x y z' := by
  simp only [tripleProduct_eq, PiLp.add_apply]
  ring

/-- The triple product is homogeneous in its third argument. -/
theorem tripleProduct_smul_right (x y z : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    Knot.tripleProduct x y (c • z) = c * Knot.tripleProduct x y z := by
  simp only [tripleProduct_eq, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The triple product is unchanged when multiples of the third vector are added to the first
two. -/
theorem tripleProduct_add_smul_add_smul (x y z : EuclideanSpace ℝ (Fin 3)) (c d : ℝ) :
    Knot.tripleProduct (x + c • z) (y + d • z) z = Knot.tripleProduct x y z := by
  simp only [tripleProduct_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The triple product is a continuous function of its three arguments. -/
theorem continuous_tripleProduct {α : Type*} [TopologicalSpace α]
    {f g h : α → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun p => Knot.tripleProduct (f p) (g p) (h p) := by
  simp only [tripleProduct_eq]
  fun_prop

/-- Three vectors of `ℝ³` with nonzero triple product are linearly independent. -/
theorem linearIndependent_of_tripleProduct_ne_zero {x y z : EuclideanSpace ℝ (Fin 3)}
    (h : Knot.tripleProduct x y z ≠ 0) : LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hg
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at h0 h1 h2
  rw [tripleProduct_eq] at h
  have e0 : g 0 * (x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 +
      x 2 * y 0 * z 1 - x 2 * y 1 * z 0) = 0 := by
    linear_combination (y 1 * z 2 - y 2 * z 1) * h0 - (y 0 * z 2 - y 2 * z 0) * h1 +
      (y 0 * z 1 - y 1 * z 0) * h2
  have e1 : g 1 * (x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 +
      x 2 * y 0 * z 1 - x 2 * y 1 * z 0) = 0 := by
    linear_combination -(x 1 * z 2 - x 2 * z 1) * h0 + (x 0 * z 2 - x 2 * z 0) * h1 -
      (x 0 * z 1 - x 1 * z 0) * h2
  have e2 : g 2 * (x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 +
      x 2 * y 0 * z 1 - x 2 * y 1 * z 0) = 0 := by
    linear_combination (x 1 * y 2 - x 2 * y 1) * h0 - (x 0 * y 2 - x 2 * y 0) * h1 +
      (x 0 * y 1 - x 1 * y 0) * h2
  intro i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_right h
  · exact (mul_eq_zero.1 e1).resolve_right h
  · exact (mul_eq_zero.1 e2).resolve_right h

/-- The first two of three vectors of `ℝ³` with nonzero triple product are linearly
independent. -/
theorem linearIndependent_pair_of_tripleProduct_ne_zero {x y z : EuclideanSpace ℝ (Fin 3)}
    (h : Knot.tripleProduct x y z ≠ 0) : LinearIndependent ℝ ![x, y] := by
  have h3 := linearIndependent_of_tripleProduct_ne_zero h
  have h4 := h3.comp (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)
  convert h4 using 1
  funext i
  fin_cases i <;> rfl

/-- Three linearly independent vectors of `ℝ³` have nonzero triple product. -/
theorem tripleProduct_ne_zero_of_linearIndependent {x y z : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![x, y, z]) : Knot.tripleProduct x y z ≠ 0 := by
  intro h0
  unfold Knot.tripleProduct at h0
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  rw [Fintype.linearIndependent_iff] at h
  refine hv (funext (h v ?_))
  ext i
  have hi := congrFun hvM i
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at hi
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply]
  fin_cases i <;> simpa using hi

/-- The curve at the centre of a positive unfolding is a singular curve. -/
theorem IsPosUnfOn.isSingCurve {δ : ℝ} {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} (h : IsPosUnfOn δ X a b) (hδ : 0 < δ) : IsSingCurve (X 0) a b := by
  have h0 : ∀ j : Fin k, |(0 : Fin k → ℝ) j| < δ := fun j => by simpa using hδ
  obtain ⟨h1, h2, h3⟩ := h.2.2 0 h0
  refine ⟨?_, h1, fun s t => ?_, fun j => ?_⟩
  · have h4 : ContDiff ℝ ∞ fun t : ℝ => ((0 : Fin k → ℝ), t) := contDiff_const.prodMk contDiff_id
    exact h.1.comp h4
  · rw [h2]
    simp
  · exact linearIndependent_pair_of_tripleProduct_ne_zero (h3 j rfl).ne'

end Vassiliev
