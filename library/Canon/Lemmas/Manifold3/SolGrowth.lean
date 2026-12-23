/-
The three-torus carries no Sol geometry.
-/
import Canon.Manifold3.SolGeometry
import Canon.Lemmas.Covering.ProdMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sol grows exponentially, flat space polynomially

Two points of Sol are `r`-near when, read in the left translate of the first point, the second
lies in the box of radius `r`.  Isometries respect nearness up to a change of radius, so a group
of isometries with a compact fundamental domain follows every chain of near steps.  In `n`
vertical and horizontal steps one reaches points `(j D, 0, 0)` with `j` of order `e^n`, whereas
a group of deck transformations that is the lattice `(2π ℤ)³` offers `O(n³)` of them.

## Main results

* `Manifold3.SolNear.map`: isometries respect nearness.
* `Manifold3.not_hasSolGeometry_threeTorus`: the three-torus carries no Sol geometry.
-/

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold3

/-- The point `b` is `r`-near `a` in Sol: in the left translate of `a` it lies in the box of
radius `r`. -/
def SolNear (r : ℝ) (a b : ℝ × ℝ × ℝ) : Prop :=
  |b.1 - a.1| ≤ r * exp a.2.2 ∧ |b.2.1 - a.2.1| ≤ r * exp (-a.2.2) ∧ |b.2.2 - a.2.2| ≤ r

/-- The radius of nearness is not negative. -/
theorem SolNear.nonneg {r : ℝ} {a b : ℝ × ℝ × ℝ} (h : SolNear r a b) : 0 ≤ r :=
  (abs_nonneg _).trans h.2.2

/-- Nearness is monotone in the radius. -/
theorem SolNear.mono {r s : ℝ} {a b : ℝ × ℝ × ℝ} (h : SolNear r a b) (hrs : r ≤ s) :
    SolNear s a b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hrs (exp_pos _).le),
    h.2.1.trans (mul_le_mul_of_nonneg_right hrs (exp_pos _).le), h.2.2.trans hrs⟩

/-- Nearness is symmetric up to the radius. -/
theorem SolNear.symm {r : ℝ} {a b : ℝ × ℝ × ℝ} (h : SolNear r a b) :
    SolNear (r * exp r) b a := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : 0 ≤ r := (abs_nonneg _).trans h3
  rw [abs_le] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_sub_comm, mul_assoc, ← exp_add]
    exact h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hr)
  · rw [abs_sub_comm, mul_assoc, ← exp_add]
    exact h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hr)
  · rw [abs_sub_comm, abs_le]
    constructor <;> nlinarith [one_le_exp hr]

/-- Nearness is transitive up to the radius. -/
theorem SolNear.trans {r s : ℝ} {a b c : ℝ × ℝ × ℝ} (h : SolNear r a b) (h' : SolNear s b c) :
    SolNear (r + s * exp r) a c := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  have hr : 0 ≤ r := (abs_nonneg _).trans h3
  have hs : 0 ≤ s := (abs_nonneg _).trans k3
  rw [abs_le] at h3
  refine ⟨(abs_sub_le _ b.1 _).trans ?_, (abs_sub_le _ b.2.1 _).trans ?_,
    (abs_sub_le _ b.2.2 _).trans ?_⟩
  · rw [add_mul, add_comm, mul_assoc s, ← exp_add]
    exact add_le_add h1 (k1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hs))
  · rw [add_mul, add_comm, mul_assoc s, ← exp_add]
    exact add_le_add h2 (k2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hs))
  · rw [add_comm]
    exact add_le_add (abs_le.2 h3) (k3.trans (le_mul_of_one_le_right hs (one_le_exp hr)))

/-- The segment between near points is short: the length of its velocity is bounded by a function
of the radius. -/
theorem solNormSq_segment_le {r : ℝ} {a b : ℝ × ℝ × ℝ} (h : SolNear r a b) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    solNormSq (a + s • (b - a)) (b - a) ≤ (r * (2 * exp r + 1)) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : 0 ≤ r := (abs_nonneg _).trans h3
  set t := a.2.2 + s * (b.2.2 - a.2.2) with ht
  have hst : |t - a.2.2| ≤ r := by
    rw [ht, add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul r)
  rw [abs_le] at hst
  have e1 : exp (-2 * t) * (b.1 - a.1) ^ 2 ≤ (r * exp r) ^ 2 := by
    calc exp (-2 * t) * (b.1 - a.1) ^ 2 = (exp (-t) * |b.1 - a.1|) ^ 2 := by
          rw [mul_pow, ← exp_nat_mul, sq_abs]; congr 1; push_cast; ring_nf
      _ ≤ (r * exp r) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc exp (-t) * |b.1 - a.1| ≤ exp (-t) * (r * exp a.2.2) :=
                mul_le_mul_of_nonneg_left h1 (exp_pos _).le
            _ = r * exp (a.2.2 - t) := by rw [mul_left_comm, ← exp_add]; ring_nf
            _ ≤ r * exp r := mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hr
  have e2 : exp (2 * t) * (b.2.1 - a.2.1) ^ 2 ≤ (r * exp r) ^ 2 := by
    calc exp (2 * t) * (b.2.1 - a.2.1) ^ 2 = (exp t * |b.2.1 - a.2.1|) ^ 2 := by
          rw [mul_pow, ← exp_nat_mul, sq_abs]; congr 1
      _ ≤ (r * exp r) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc exp t * |b.2.1 - a.2.1| ≤ exp t * (r * exp (-a.2.2)) :=
                mul_le_mul_of_nonneg_left h2 (exp_pos _).le
            _ = r * exp (t - a.2.2) := by rw [mul_left_comm, ← exp_add]; ring_nf
            _ ≤ r * exp r := mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hr
  have e3 : (b.2.2 - a.2.2) ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  simp only [solNormSq, Prod.fst_sub, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    ← ht]
  nlinarith [mul_nonneg (mul_nonneg hr hr) (exp_pos r).le,
    mul_nonneg (mul_nonneg hr hr) (sq_nonneg (exp r))]

/-- **An isometry of Sol respects nearness**, up to a radius that depends only on the radius. -/
theorem SolNear.map {r : ℝ} {a b : ℝ × ℝ × ℝ} (h : SolNear r a b)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : IsSolIsometry φ) :
    SolNear (r * (2 * exp r + 1) * exp (r * (2 * exp r + 1))) (φ a) (φ b) := by
  set L := r * (2 * exp r + 1) with hL
  have hr := h.nonneg
  have hL0 : 0 ≤ L := by positivity
  set γ : ℝ → ℝ × ℝ × ℝ := fun s => φ (a + s • (b - a)) with hγ
  set γ' : ℝ → ℝ × ℝ × ℝ := fun s => fderiv ℝ φ (a + s • (b - a)) (b - a) with hγ'
  have hd : ∀ s, HasDerivAt γ (γ' s) s := fun s =>
    ((hφ.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const (b - a)).const_add a)
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, solNormSq (γ s) (γ' s) ≤ L ^ 2 := fun s hs => by
    rw [hγ, hγ']
    dsimp only
    rw [hφ.2.2]
    exact solNormSq_segment_le h hs
  have h0 : γ 0 = φ a := by simp [hγ]
  have h1 : γ 1 = φ b := by simp [hγ]
  have bound : ∀ (f : ℝ → ℝ) (f' : ℝ → ℝ) (C : ℝ), (∀ s, HasDerivAt f (f' s) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, |f' s| ≤ C) → ∀ s ∈ Icc (0 : ℝ) 1, |f s - f 0| ≤ C := by
    intro f f' C hf hC s hs
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hf u).hasDerivWithinAt) hC (left_mem_Icc.2 zero_le_one) hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at this
    exact this.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hC 0 (by simp))) hs.2)
  have hd1 : ∀ s, HasDerivAt (fun u => (γ u).1) (γ' s).1 s := fun s =>
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s)
  have hd2 : ∀ s, HasDerivAt (fun u => (γ u).2.1) (γ' s).2.1 s := fun s =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s (hd s)
  have hd3 : ∀ s, HasDerivAt (fun u => (γ u).2.2) (γ' s).2.2 s := fun s =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s (hd s)
  have ht : ∀ s ∈ Icc (0 : ℝ) 1, |(γ s).2.2 - (γ 0).2.2| ≤ L :=
    bound _ _ _ hd3 fun s hs => abs_le_of_sq_le_sq (by
      have := hn s hs
      simp only [solNormSq] at this
      nlinarith [exp_pos (-2 * (γ s).2.2), exp_pos (2 * (γ s).2.2),
        sq_nonneg (γ' s).1, sq_nonneg (γ' s).2.1]) hL0
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, exp (-(γ s).2.2) * |(γ' s).1| ≤ L ∧
      exp (γ s).2.2 * |(γ' s).2.1| ≤ L := by
    intro s hs
    have := hn s hs
    simp only [solNormSq] at this
    constructor
    · rw [← pow_le_pow_iff_left₀ (by positivity) hL0 two_ne_zero, mul_pow, ← exp_nat_mul, sq_abs]
      push_cast
      have e : (2 : ℝ) * -(γ s).2.2 = -2 * (γ s).2.2 := by ring
      rw [e]
      nlinarith [exp_pos (2 * (γ s).2.2), sq_nonneg (γ' s).2.1, sq_nonneg (γ' s).2.2]
    · rw [← pow_le_pow_iff_left₀ (by positivity) hL0 two_ne_zero, mul_pow, ← exp_nat_mul, sq_abs]
      push_cast
      nlinarith [exp_pos (-2 * (γ s).2.2), sq_nonneg (γ' s).1, sq_nonneg (γ' s).2.2]
  have hx : ∀ s ∈ Icc (0 : ℝ) 1, |(γ' s).1| ≤ L * exp L * exp (φ a).2.2 := fun s hs => by
    have ht' := abs_le.1 (ht s hs)
    rw [h0] at ht'
    calc |(γ' s).1| = exp (γ s).2.2 * (exp (-(γ s).2.2) * |(γ' s).1|) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ ≤ exp (L + (φ a).2.2) * L :=
          mul_le_mul (exp_le_exp.2 (by linarith)) (hv s hs).1 (by positivity) (exp_pos _).le
      _ = _ := by rw [exp_add]; ring
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, |(γ' s).2.1| ≤ L * exp L * exp (-(φ a).2.2) := fun s hs => by
    have ht' := abs_le.1 (ht s hs)
    rw [h0] at ht'
    calc |(γ' s).2.1| = exp (-(γ s).2.2) * (exp (γ s).2.2 * |(γ' s).2.1|) := by
          rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      _ ≤ exp (L + -(φ a).2.2) * L :=
          mul_le_mul (exp_le_exp.2 (by linarith)) (hv s hs).2 (by positivity) (exp_pos _).le
      _ = _ := by rw [exp_add]; ring
  have b1 := bound _ _ _ hd1 hx 1 (by simp)
  have b2 := bound _ _ _ hd2 hy 1 (by simp)
  have b3 := ht 1 (by simp)
  rw [h0, h1] at b1 b2 b3
  exact ⟨b1, b2, b3.trans (le_mul_of_one_le_right hL0 (one_le_exp hL0))⟩

/-- In `2 k + 1` unit steps from the origin one reaches every point `(c, 0, 0)` with
`|c| ≤ e^k`. -/
theorem exists_solNear_chain (k : ℕ) {c : ℝ} (hc : |c| ≤ exp k) :
    ∃ q : ℕ → ℝ × ℝ × ℝ, q 0 = 0 ∧ q (2 * k + 1) = (c, 0, 0) ∧
      ∀ i < 2 * k + 1, SolNear 1 (q i) (q (i + 1)) := by
  refine ⟨fun i => if i ≤ k then (0, 0, (i : ℝ)) else (c, 0, ((2 * k + 1 : ℕ) : ℝ) - i),
    by simp, ?_, fun i hi => ?_⟩
  · dsimp only
    rw [if_neg (by omega)]
    simp
  · dsimp only
    rcases lt_trichotomy i k with h | rfl | h
    · rw [if_pos h.le, if_pos (by omega)]
      refine ⟨?_, ?_, ?_⟩ <;> simp [exp_nonneg]
    · rw [if_pos le_rfl, if_neg (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · simpa using hc
      · simp [exp_nonneg]
      · push_cast
        rw [abs_le]
        constructor <;> linarith
    · rw [if_neg (by omega), if_neg (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · simp [exp_nonneg]
      · simp [exp_nonneg]
      · push_cast
        rw [abs_le]
        constructor <;> linarith

/-- The universal covering of the three-torus. -/
def torusExp : ℝ × ℝ × ℝ → Circle × Circle × Circle :=
  Prod.map Circle.exp (Prod.map Circle.exp Circle.exp)

/-- `torusExp` is a covering map. -/
theorem isCoveringMap_torusExp : IsCoveringMap torusExp :=
  Circle.isCoveringMap_exp.prodMap (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp)

/-- The points over one point of the three-torus differ by the lattice `(2π ℤ)³`. -/
theorem exists_int_of_torusExp_eq {u v : ℝ × ℝ × ℝ} (h : torusExp u = torusExp v) :
    ∃ z : ℤ × ℤ × ℤ, v - u = (z.1 * (2 * π), z.2.1 * (2 * π), z.2.2 * (2 * π)) := by
  simp only [torusExp, Prod.map, Prod.mk.injEq] at h
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h.1.symm
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h.2.1.symm
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.2.2.symm
  refine ⟨(i, j, k), ?_⟩
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The three-torus carries no Sol geometry.**  The deck transformations would form a lattice
`ℤ³` with a compact fundamental domain in Sol, whose balls grow exponentially. -/
theorem not_hasSolGeometry_threeTorus : ¬ HasSolGeometry (Circle × Circle × Circle) := by
  rintro ⟨p, hp, hs, hdeck⟩
  have hE := isCoveringMap_torusExp
  -- the two universal coverings are isomorphic
  obtain ⟨e₁, he₁⟩ : ∃ e, torusExp e = p 0 :=
    (Circle.exp_surjective.prodMap (Circle.exp_surjective.prodMap Circle.exp_surjective)) _
  obtain ⟨h, ⟨hh0, hh⟩, -⟩ :=
    hE.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ (0 : ℝ × ℝ × ℝ) e₁ he₁
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨torusExp, hE.continuous⟩ e₁ (0 : ℝ × ℝ × ℝ) he₁.symm
  replace hh : ∀ a, torusExp (h a) = p a := fun a => congrFun hh a
  replace hg : ∀ a, p (g a) = torusExp a := fun a => congrFun hg a
  have hgh : ∀ a, g (h a) = a := congrFun <| hp.eq_of_comp_eq
    (g.continuous.comp h.continuous) continuous_id
    (funext fun a => (hg (h a)).trans (hh a)) 0 (by simp [hh0, hg0])
  -- deck transformations shift `h` by a constant
  have hshift : ∀ φ, IsSolIsometry φ → p ∘ φ = p → ∀ a, h (φ a) - h a = h (φ 0) - h 0 := by
    intro φ hφ hpφ a
    obtain ⟨z, hz⟩ := exists_int_of_torusExp_eq
      (show torusExp (h 0) = torusExp (h (φ 0)) by rw [hh, hh]; exact (congrFun hpφ 0).symm)
    have hper : ∀ v : ℝ × ℝ × ℝ, torusExp (v + (h (φ 0) - h 0)) = torusExp v := fun v => by
      rw [hz]
      simp [torusExp, Prod.map, Circle.exp_add]
    have := hE.eq_of_comp_eq (h.continuous.comp hφ.1.continuous)
      (h.continuous.add (continuous_const (y := h (φ 0) - h 0)))
      (funext fun v => by
        simp only [Function.comp_apply, Pi.add_apply, hh, hper]
        exact congrFun hpφ v) 0 (by simp)
    exact sub_eq_iff_eq_add'.2 (congrFun this a)
  -- a ball meets every fibre
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, ∃ k, ‖k‖ ≤ R ∧ p k = x := by
    obtain ⟨t, ht⟩ := (isCompact_univ (X := Circle × Circle × Circle)).elim_finite_subcover
      (fun n : ℕ => p '' Metric.ball 0 n) (fun n => hp.isOpenMap _ Metric.isOpen_ball)
      (fun x _ => by
        obtain ⟨a, rfl⟩ := hs x
        exact mem_iUnion.2 ⟨⌊‖a‖⌋₊ + 1, a, by
          rw [mem_ball_zero_iff]; push_cast; exact Nat.lt_floor_add_one _, rfl⟩)
    refine ⟨(t.sup id : ℕ), fun x => ?_⟩
    obtain ⟨n, hn, k, hk, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨k, (mem_ball_zero_iff.1 hk).le.trans (Nat.cast_le.2 (Finset.le_sup (f := id) hn)), hx⟩
  -- every point is near a translate of the origin
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ a, ∃ φ, IsSolIsometry φ ∧ p ∘ φ = p ∧
      SolNear R₁ (φ 0) a := by
    refine ⟨R * (2 * exp R + 1) * exp (R * (2 * exp R + 1)), fun a => ?_⟩
    obtain ⟨k, hk, hka⟩ := hR (p a)
    obtain ⟨φ, hφ, hpφ, hφk⟩ := hdeck k a hka
    refine ⟨φ, hφ, hpφ, hφk ▸ SolNear.map ?_ hφ⟩
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    exact ⟨by simpa using k1, by simpa using k2, by simpa using k3⟩
  choose Φ hΦ hpΦ hnear using hR₁
  -- the shifts of unit steps are bounded
  set R₂ := R₁ + 1 * exp R₁ with hR₂
  set R₃ := R₂ + R₁ * exp R₁ * exp R₂ with hR₃
  set R₄ := R₃ * (2 * exp R₃ + 1) * exp (R₃ * (2 * exp R₃ + 1)) with hR₄
  obtain ⟨C, hC⟩ : ∃ C, ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R₄, ‖h q‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn h.continuous.continuousOn
  set M := C + ‖h 0‖ with hM
  have hM0 : ∀ i, ∀ q : ℕ → ℝ × ℝ × ℝ, SolNear 1 (q i) (q (i + 1)) →
      ‖h (Φ (q (i + 1)) 0) - h (Φ (q i) 0)‖ ≤ M := by
    intro i q hstep
    have n1 : SolNear R₃ (Φ (q i) 0) (Φ (q (i + 1)) 0) :=
      ((hnear (q i)).trans hstep).trans (hnear (q (i + 1))).symm
    obtain ⟨ψ, hψ, hpψ, hψ0⟩ := hdeck (Φ (q i) 0) 0 (congrFun (hpΦ (q i)) 0)
    have n2 := n1.map hψ
    rw [hψ0] at n2
    have hball : ψ (Φ (q (i + 1)) 0) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R₄ := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
      obtain ⟨m1, m2, m3⟩ := n2
      exact ⟨by simpa using m1, by simpa using m2, by simpa using m3⟩
    have e1 := hshift ψ hψ hpψ (Φ (q (i + 1)) 0)
    have e2 := hshift ψ hψ hpψ (Φ (q i) 0)
    rw [hψ0, ← e1] at e2
    have : h (Φ (q (i + 1)) 0) - h (Φ (q i) 0) = h (ψ (Φ (q (i + 1)) 0)) - h 0 :=
      sub_eq_sub_iff_sub_eq_sub.1 e2.symm ▸ rfl
    rw [this]
    exact (norm_sub_le _ _).trans (by rw [hM]; gcongr; exact hC _ hball)
  -- the separation
  set D := R₁ * exp R₁ + R₁ * exp (R₁ * exp R₁) + 1 with hD
  have hR₁0 : 0 ≤ R₁ := (hnear 0).nonneg
  have hD0 : 0 < D := by positivity
  -- too many points
  have count : ∀ k : ℕ, ∀ B : ℕ, ((2 * k + 1 : ℕ) : ℝ) * M ≤ B →
      exp k / D ≤ ((2 * B + 1) ^ 3 : ℕ) := by
    intro k B hB
    set J := ⌊exp k / D⌋₊ with hJ
    have hreach : ∀ j ≤ J, ∃ z : ℤ × ℤ × ℤ,
        z ∈ Finset.Icc ((-(B : ℤ)), (-(B : ℤ)), (-(B : ℤ))) ((B : ℤ), (B : ℤ), (B : ℤ)) ∧
        h (Φ ((j : ℝ) * D, 0, 0) 0) - h (Φ 0 0) =
          (z.1 * (2 * π), z.2.1 * (2 * π), z.2.2 * (2 * π)) := by
      intro j hj
      have hc : |(j : ℝ) * D| ≤ exp k := by
        rw [abs_of_nonneg (by positivity)]
        exact ((le_div_iff₀ hD0).1 ((Nat.cast_le.2 hj).trans (Nat.floor_le (by positivity))))
      obtain ⟨q, hq0, hq1, hq⟩ := exists_solNear_chain k hc
      have hlen : ∀ i ≤ 2 * k + 1, ‖h (Φ (q i) 0) - h (Φ (q 0) 0)‖ ≤ i * M := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          push_cast
          rw [add_mul, one_mul, add_comm ((i : ℝ) * M)]
          exact (norm_sub_le_norm_sub_add_norm_sub _ (h (Φ (q i) 0)) _).trans
            (add_le_add (hM0 i q (hq i (by omega))) (ih (by omega)))
      have hb := (hlen _ le_rfl).trans hB
      rw [hq0, hq1] at hb
      obtain ⟨z, hz⟩ := exists_int_of_torusExp_eq
        (show torusExp (h (Φ 0 0)) = torusExp (h (Φ ((j : ℝ) * D, 0, 0) 0)) by
          rw [hh, hh]; exact (congrFun (hpΦ 0) 0).trans (congrFun (hpΦ _) 0).symm)
      refine ⟨z, ?_, hz⟩
      rw [hz, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hb
      obtain ⟨b1, b2, b3⟩ := hb
      have key : ∀ n : ℤ, ‖(n : ℝ) * (2 * π)‖ ≤ (B : ℝ) → -(B : ℤ) ≤ n ∧ n ≤ (B : ℤ) := by
        intro n hn
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pi_pos] at hn
        have : |(n : ℝ)| ≤ (B : ℝ) := by nlinarith [Real.two_le_pi, abs_nonneg (n : ℝ)]
        exact abs_le.1 (by exact_mod_cast this)
      simp only [Finset.mem_Icc, Prod.le_def]
      exact ⟨⟨(key _ b1).1, (key _ b2).1, (key _ b3).1⟩, (key _ b1).2, (key _ b2).2, (key _ b3).2⟩
    choose z hz hz' using hreach
    have hinj : ∀ j (hj : j ≤ J) l (hl : l ≤ J), z j hj = z l hl → j = l := by
      intro j hj l hl hjl
      have e := (hz' j hj).trans (hjl ▸ (hz' l hl).symm)
      have e' : Φ ((j : ℝ) * D, 0, 0) 0 = Φ ((l : ℝ) * D, 0, 0) 0 := by
        have := congrArg g (sub_left_injective e)
        rwa [hgh, hgh] at this
      have n := (hnear ((j : ℝ) * D, 0, 0)).symm.trans (e' ▸ hnear ((l : ℝ) * D, 0, 0))
      have n1 : |(l : ℝ) * D - j * D| ≤ R₁ * exp R₁ + R₁ * exp (R₁ * exp R₁) := by
        simpa using n.1
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(l : ℝ) - j| := by
        have : (1 : ℤ) ≤ |(l : ℤ) - j| := Int.one_le_abs (by omega)
        exact_mod_cast this
      rw [← sub_mul, abs_mul, abs_of_pos hD0] at n1
      nlinarith [le_mul_of_one_le_left hD0.le h1]
    have hcard := Finset.card_le_card_of_injOn
      (s := Finset.range (J + 1))
      (t := Finset.Icc ((-(B : ℤ)), (-(B : ℤ)), (-(B : ℤ))) ((B : ℤ), (B : ℤ), (B : ℤ)))
      (fun j => if hj : j ≤ J then z j hj else 0)
      (fun j hj => by
        have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj))
        simp only [dif_pos hj']
        exact hz j hj')
      (fun j hj l hl hjl => by
        have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj))
        have hl' : l ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hl))
        simp only [dif_pos hj', dif_pos hl'] at hjl
        exact hinj j hj' l hl' hjl)
    have hbox : (Finset.Icc ((-(B : ℤ)), (-(B : ℤ)), (-(B : ℤ)))
        ((B : ℤ), (B : ℤ), (B : ℤ))).card = (2 * B + 1) ^ 3 := by
      rw [Finset.card_Icc_prod, Finset.card_Icc_prod, Int.card_Icc]
      have : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
      rw [this]
      ring
    rw [Finset.card_range, hbox] at hcard
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hcard)
  -- exponential against cubic
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM0 0 (fun _ => 0) ⟨by simp, by simp, by simp⟩)
  obtain ⟨k, hk, hk1⟩ := ((((tendsto_exp_div_pow_atTop 3).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (D * (6 * M + 3) ^ 3)).and
      (eventually_ge_atTop 1)).exists
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hle := count k ⌈((2 * k + 1 : ℕ) : ℝ) * M⌉₊ (Nat.le_ceil _)
  have hceil : (⌈((2 * k + 1 : ℕ) : ℝ) * M⌉₊ : ℝ) < (2 * k + 1) * M + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * M by positivity)
    push_cast at this ⊢
    linarith
  simp only [Function.comp_apply] at hk
  rw [lt_div_iff₀ (by positivity)] at hk
  rw [div_le_iff₀ hD0] at hle
  push_cast at hle
  have hcube : (2 * (⌈((2 * k + 1 : ℕ) : ℝ) * M⌉₊ : ℝ) + 1) ^ 3 ≤ ((6 * M + 3) * k) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hM' (sub_nonneg.2 hk1')]) 3
  rw [mul_pow] at hcube
  push_cast at hcube
  nlinarith [mul_le_mul_of_nonneg_right hcube hD0.le]

end Manifold3
