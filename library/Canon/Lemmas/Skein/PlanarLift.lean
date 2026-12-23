/-
Lifts of simple closed curves of a quotient of the plane by the integer lattice, and the upright
bands over them.
-/
import Canon.Lemmas.Skein.CoreSpan
import Canon.Lemmas.Skein.CheckerLattice
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lifted plane curves and their upright bands

A simple closed curve of the torus, or of a surface covered by the plane with deck group in
`ℤ²`, lifts to a curve `s ↦ (x s, y s)` of the plane which closes up modulo the lattice.  In
suitable linear coordinates of the plane the lift advances by `(d, 0)` in one turn.  The upright
band over the lift is the map `(s, t) ↦ (x s, y s, t)` into `ℝ³`.

## Main definitions and results

* `Skein.IsPlanarLift x y d`: the conditions on the lift.
* `Skein.liftBand x y`: the upright band.
* `Skein.IsPlanarLift.isBandFamilyMod_liftBand`: it is a band modulo the lattice `ℤ² × 0`.
* `Skein.IsPlanarLift.mk_mem_coreKnotSpan`: its class lies in the span of the framed knots with core
  `s ↦ (x s, y s, 0)`.
* `Skein.IsPlanarLift.exists_shear_min`: after the shear `y - ε cos (2π (x - x s₀))` the height
  has one nondegenerate lowest point in each period.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The functions `x` and `y` are the coordinates of a lift to the plane of a simple closed
curve of a quotient of the plane by `ℤ²`, advancing by `(d, 0)` in one turn: they are smooth;
`x (s + 1) = x s + d` and `y` has period `1`; the velocity `(x', y')` vanishes nowhere; and two
points of the curve differ by an integer vector only at parameters differing by an integer. -/
def IsPlanarLift (x y : ℝ → ℝ) (d : ℤ) : Prop :=
  ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ (∀ s, x (s + 1) = x s + d) ∧ (∀ s, y (s + 1) = y s) ∧
  (∀ s, deriv x s ≠ 0 ∨ deriv y s ≠ 0) ∧
  ∀ s s', (∃ m n : ℤ, x s - x s' = m ∧ y s - y s' = n) → ∃ k : ℤ, s' = s + k

/-- The upright band over the plane curve `s ↦ (x s, y s)`: the point of parameter `(s, t)` is
`(x s, y s, t)`. -/
def liftBand (x y : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x p.1, y p.1, p.2]

/-- The upright band over a smooth plane curve is smooth. -/
theorem contDiff_liftBand {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (liftBand x y) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hx.comp contDiff_fst
  · exact hy.comp contDiff_fst
  · exact contDiff_snd

/-- The differential of the upright band over a smooth plane curve `(x, y)` at `(s, t)` sends
`v` to `(x' s * v.1, y' s * v.1, v.2)`. -/
theorem fderiv_liftBand_apply {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (s t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (liftBand x y) (s, t) v = !₂[deriv x s * v.1, deriv y s * v.1, v.2] := by
  have hd : HasFDerivAt (liftBand x y) (fderiv ℝ (liftBand x y) (s, t)) (s, t) :=
    ((contDiff_liftBand hx hy).differentiable (by simp) _).hasFDerivAt
  have hd' := fun i =>
    hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_euclidean.1 (hasFDerivWithinAt_univ.2 hd)) i)
  have hx' : HasFDerivAt (fun p : ℝ × ℝ => x p.1) (deriv x s • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (s, t) :=
    (hx.differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt (s, t) hasFDerivAt_fst
  have hy' : HasFDerivAt (fun p : ℝ × ℝ => y p.1) (deriv y s • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (s, t) :=
    (hy.differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt (s, t) hasFDerivAt_fst
  have ht' : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
    hasFDerivAt_snd
  have e0 := (hd' 0).unique hx'
  have e1 := (hd' 1).unique hy'
  have e2 := (hd' 2).unique ht'
  ext i
  fin_cases i
  · simpa using congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ => f v) e0
  · simpa using congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ => f v) e1
  · simpa using congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ => f v) e2

/-- The upright band over a lifted curve is a band modulo the lattice `ℤ² × 0`. -/
theorem IsPlanarLift.isBandFamilyMod_liftBand {x y : ℝ → ℝ} {d : ℤ} (h : IsPlanarLift x y d) :
    IsBandFamilyMod gridLattice ![liftBand x y] := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' _ _ hmem => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact contDiff_liftBand hx hy
  · rw [Subsingleton.elim i 0]
    refine ⟨⟨d, ?_⟩, ⟨0, ?_⟩, ?_⟩
    · simp [liftBand, hxp]
    · simp [liftBand, hyp]
    · simp [liftBand]
  · rw [Subsingleton.elim i 0]
    intro v v' hvv
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hvv
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hvv
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hvv
    simp only [Matrix.cons_val_zero, fderiv_liftBand_apply hx hy] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have h3 : v.1 = v'.1 := by
      rcases hv s with hne | hne
      · exact mul_left_cancel₀ hne h0
      · exact mul_left_cancel₀ hne h1
    exact Prod.ext h3 h2
  · refine ⟨Subsingleton.elim i j, ?_⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hmem
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := hmem
    have ha' : x s - x s' = a := by simpa [liftBand] using ha
    have hb' : y s - y s' = b := by simpa [liftBand] using hb
    have h2' : t - t' = 0 := by simpa [liftBand] using h2
    exact ⟨sub_eq_zero.1 h2', hinj s s' ⟨a, b, ha', hb'⟩⟩

/-- The upright band over the plane curve `(x, y)` is the band along the curve `(x, y, 0)` in
the direction of the constant vertical field `(0, 0, 1)`. -/
theorem liftBand_eq_bandMap (x y : ℝ → ℝ) :
    liftBand x y = NormalBand.bandMap (fun s => !₂[x s, y s, 0]) fun _ => !₂[0, 0, 1] := by
  funext p
  ext i
  fin_cases i <;> simp [liftBand, NormalBand.bandMap]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The class of the upright band over a lifted curve lies in the span of the classes of the
framed knots whose core is the lifted curve at height `0`. -/
theorem IsPlanarLift.mk_mem_coreKnotSpan (hπ : IsLatticeCover I π gridLattice)
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {x y : ℝ → ℝ} {d : ℤ}
    (h : IsPlanarLift x y d) {L : FramedLink I M}
    (hL : (L : Set M) = π '' bandSet ![liftBand x y]) :
    SkeinModule.mk o R A L ∈ coreKnotSpan hπ o R A fun s => !₂[x s, y s, 0] := by
  have hb := h.isBandFamilyMod_liftBand
  rw [liftBand_eq_bandMap] at hb hL
  exact Skein.mk_mem_coreKnotSpan hπ o R A contDiff_const (fun _ => rfl) hb hL

/-- **A shear with one nondegenerate lowest point.**  For a lifted curve and `ε > 0` there is a
parameter `s₀` such that the sheared height `s ↦ y s - ε cos (2π (x s - x s₀))` attains its
minimum `y s₀ - ε` exactly at the points `s₀ + k`, `k ∈ ℤ`, and has positive second derivative
at `s₀`: take for `s₀` a lowest point of `y`. -/
theorem IsPlanarLift.exists_shear_min {x y : ℝ → ℝ} {d : ℤ} (h : IsPlanarLift x y d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s₀ : ℝ, (∀ s, y s₀ - ε ≤ y s - ε * Real.cos (2 * Real.pi * (x s - x s₀))) ∧
      (∀ s, y s - ε * Real.cos (2 * Real.pi * (x s - x s₀)) = y s₀ - ε → ∃ k : ℤ, s = s₀ + k) ∧
      0 < deriv (deriv fun s => y s - ε * Real.cos (2 * Real.pi * (x s - x s₀))) s₀ := by
  obtain ⟨hx, hy, hxp, hyp, hv, hinj⟩ := h
  -- a lowest point of `y`
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hy.continuous.continuousOn
  have hper : Function.Periodic y 1 := hyp
  have hmin : ∀ s, y s₀ ≤ y s := by
    intro s
    obtain ⟨s', hs', hss'⟩ := hper.exists_mem_Ico₀ zero_lt_one s
    rw [hss']
    exact hs₀ (Ico_subset_Icc_self hs')
  have hcos : ∀ s, Real.cos (2 * Real.pi * (x s - x s₀)) ≤ 1 := fun s => Real.cos_le_one _
  refine ⟨s₀, fun s => ?_, fun s hs => ?_, ?_⟩
  · nlinarith [hmin s, hcos s]
  · have h1 : y s = y s₀ := by nlinarith [hmin s, hcos s]
    have h2 : Real.cos (2 * Real.pi * (x s - x s₀)) = 1 := by
      have h3 : ε * (1 - Real.cos (2 * Real.pi * (x s - x s₀))) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hε.ne'
      · linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h2
    have h5 : x s - x s₀ = n := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have h6 : (2 * Real.pi) * (n : ℝ) = (2 * Real.pi) * (x s - x s₀) := by linarith
      exact (mul_left_cancel₀ hpi h6).symm
    exact hinj s₀ s ⟨-n, 0, by push_cast; linarith, by push_cast; linarith⟩
  · -- the derivatives of `x` and `y`
    have hdx : ∀ s, HasDerivAt x (deriv x s) s := fun s =>
      (hx.differentiable (by simp) s).hasDerivAt
    have hdy : ∀ s, HasDerivAt y (deriv y s) s := fun s =>
      (hy.differentiable (by simp) s).hasDerivAt
    have hddx : HasDerivAt (deriv x) (deriv (deriv x) s₀) s₀ :=
      (((contDiff_infty_iff_deriv.1 hx).2).differentiable (by simp) s₀).hasDerivAt
    have hddy : HasDerivAt (deriv y) (deriv (deriv y) s₀) s₀ :=
      (((contDiff_infty_iff_deriv.1 hy).2).differentiable (by simp) s₀).hasDerivAt
    -- the first derivative of the sheared height
    have hfirst : (deriv fun s => y s - ε * Real.cos (2 * Real.pi * (x s - x s₀))) =
        fun s => deriv y s +
          ε * (Real.sin (2 * Real.pi * (x s - x s₀)) * (2 * Real.pi * deriv x s)) := by
      funext s
      have hin : HasDerivAt (fun s => 2 * Real.pi * (x s - x s₀)) (2 * Real.pi * deriv x s) s :=
        ((hdx s).sub_const (x s₀)).const_mul (2 * Real.pi)
      have hc := (hin.cos).const_mul ε
      have hs : HasDerivAt (fun s => y s - ε * Real.cos (2 * Real.pi * (x s - x s₀)))
          (deriv y s - ε * (-Real.sin (2 * Real.pi * (x s - x s₀)) * (2 * Real.pi * deriv x s)))
          s := (hdy s).sub hc
      rw [hs.deriv]
      ring
    -- the second derivative at `s₀`
    have hin₀ : HasDerivAt (fun s => 2 * Real.pi * (x s - x s₀)) (2 * Real.pi * deriv x s₀) s₀ :=
      ((hdx s₀).sub_const (x s₀)).const_mul (2 * Real.pi)
    have hsecond : HasDerivAt (fun s => deriv y s +
        ε * (Real.sin (2 * Real.pi * (x s - x s₀)) * (2 * Real.pi * deriv x s)))
        (deriv (deriv y) s₀ + ε * (Real.cos (2 * Real.pi * (x s₀ - x s₀)) *
          (2 * Real.pi * deriv x s₀) * (2 * Real.pi * deriv x s₀) +
          Real.sin (2 * Real.pi * (x s₀ - x s₀)) * (2 * Real.pi * deriv (deriv x) s₀))) s₀ :=
      hddy.add (((hin₀.sin).mul (hddx.const_mul (2 * Real.pi))).const_mul ε)
    rw [hfirst, hsecond.deriv]
    simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul]
    -- the lowest point is critical, and the second derivative of `y` is nonnegative there
    have hlocmin : IsLocalMin y s₀ := Filter.Eventually.of_forall hmin
    have hy0 : deriv y s₀ = 0 := hlocmin.deriv_eq_zero
    have hx0 : deriv x s₀ ≠ 0 := (hv s₀).resolve_right (not_not.2 hy0)
    have hyy : 0 ≤ deriv (deriv y) s₀ := by
      by_contra hneg
      rw [not_le] at hneg
      have hlocmax : IsLocalMax y s₀ :=
        isLocalMax_of_deriv_deriv_neg hneg hy0 hy.continuous.continuousAt
      have hconst : y =ᶠ[nhds s₀] fun _ => y s₀ := by
        filter_upwards [hlocmin, hlocmax] with s h1 h2 using le_antisymm h2 h1
      have hd0 : deriv y =ᶠ[nhds s₀] fun _ => 0 := by
        refine hconst.deriv.trans ?_
        simp
      have := hd0.deriv_eq
      simp only [deriv_const] at this
      linarith
    have hpos : 0 < ε * (2 * Real.pi * deriv x s₀ * (2 * Real.pi * deriv x s₀)) := by
      have : 0 < 2 * Real.pi * deriv x s₀ * (2 * Real.pi * deriv x s₀) :=
        mul_self_pos.2 (mul_ne_zero (by positivity) hx0)
      positivity
    linarith

end Skein
