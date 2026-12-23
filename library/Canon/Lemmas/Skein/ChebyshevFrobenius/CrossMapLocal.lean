/-
The model map over the cross is smooth and preserves the orientation.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossMapBasic
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The model map over the cross is a local diffeomorphism

Over the cross of half-width `6 r` of the plane, the model map `Skein.KCF.crossMap` of the data of
a crossing is, near every point, one of three smooth maps followed by the ball or by one of the
two tubes: the model of the thickened crossing over the window, and over the arms the map which
keeps the variable along the tube, shifts the variable across it and replaces the height by its
level.  Each of the three has positive Jacobian determinant, because the level and the height of
the slab have positive derivative.

## Main results

* `Skein.KCF.preservesAt_of_hasFDerivAt_block`: a map of `ℝ³` whose first two coordinates have
  no derivative along the third axis preserves the orientation where the product of the planar
  Jacobian and of the derivative of the third coordinate along the third axis is positive.
* `Skein.KCF.IsCrossData.contMDiffAt_preservesAt_crossMap_of_window`: over the open window the
  model map is smooth and preserves the orientation.
* `Skein.KCF.IsCrossData.contMDiffAt_preservesAt_crossMap`: over the cross the model map is
  smooth and preserves the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.KCF

open Skein.Punctured

/-! ### A determinant criterion -/

/-- A map `f` of `ℝ³` whose coordinates have the derivatives `D₀`, `D₁`, `D₂` at `x`, the first two
vanishing on the third basis vector, preserves the standard orientation at `x` when the planar
Jacobian of the first two coordinates times the derivative of the third coordinate along the
third axis is positive. -/
theorem preservesAt_of_hasFDerivAt_block
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    {D₀ D₁ D₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h₀ : HasFDerivAt (fun q => f q 0) D₀ x) (h₁ : HasFDerivAt (fun q => f q 1) D₁ x)
    (h₂ : HasFDerivAt (fun q => f q 2) D₂ x)
    (h02 : D₀ (EuclideanSpace.single 2 1) = 0) (h12 : D₁ (EuclideanSpace.single 2 1) = 0)
    (hdet : 0 < (D₀ (EuclideanSpace.single 0 1) * D₁ (EuclideanSpace.single 1 1) -
      D₀ (EuclideanSpace.single 1 1) * D₁ (EuclideanSpace.single 0 1)) *
        D₂ (EuclideanSpace.single 2 1)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hD : ∀ i : Fin 3, HasFDerivAt (fun q => f q i) (![D₀, D₁, D₂] i) x := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have hd : DifferentiableAt ℝ f x :=
    differentiableAt_euclidean.2 fun i => (hD i).differentiableAt
  have hcomp : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ f x v i = ![D₀, D₁, D₂] i v := by
    intro i v
    have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
      hd.hasFDerivAt.hasFDerivWithinAt i).hasFDerivAt Filter.univ_mem
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.unique (hD i))
    simpa using h2
  have hM : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      (fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.of fun i j => ![D₀, D₁, D₂] i (EuclideanSpace.single j 1) := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    exact hcomp i _
  rw [Module.Basis.det_apply, hM, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, h02, h12]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A map which near `p` is a smooth map `G` of `ℝ³`, orientation-preserving at `p`, followed by a
smooth orientation-preserving map `ψ` to `M`, is smooth and preserves the orientation at `p`. -/
theorem contMDiffAt_preservesAt_of_eventuallyEq_comp {o : Manifold.Orientation I M}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff (𝓡 3) I ∞ ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G)
    (hGo : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) G p)
    {F : EuclideanSpace ℝ (Fin 3) → M} (hF : F =ᶠ[𝓝 p] ψ ∘ G) :
    ContMDiffAt (𝓡 3) I ∞ F p ∧ (Manifold.Orientation.euclidean 3).PreservesAt o F p := by
  have hGm : ContMDiff (𝓡 3) (𝓡 3) ∞ G := hG.contMDiff
  refine ⟨((hψ.comp hGm).contMDiffAt).congr_of_eventuallyEq hF, ?_⟩
  exact ((hψo (G p)).comp hGo (hψ.mdifferentiableAt (by simp))
    (hGm.mdifferentiableAt (by simp))).congr_of_eventuallyEq hF.symm

/-! ### The three local forms -/

/-- The coordinates of `ℝ³` are smooth. -/
theorem contDiff_crossCoord (j : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

/-- The derivative of a coordinate of `ℝ³`. -/
theorem hasFDerivAt_crossCoord (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

/-- The local form of the model map over the first arm is smooth. -/
theorem contDiff_armFirst (r : ℝ) (l : ℤ) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
    (!₂[q 0, q 1 - 1 / 2 - l, level r (q 2)] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_crossCoord 0
  · exact ((contDiff_crossCoord 1).sub contDiff_const).sub contDiff_const
  · exact (contDiff_level r).comp (contDiff_crossCoord 2)

/-- The local form of the model map over the second arm is smooth. -/
theorem contDiff_armSecond (r : ℝ) (k : ℤ) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
    (!₂[q 1, -(q 0 - 1 / 2 - k), level r (q 2)] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_crossCoord 1
  · exact (((contDiff_crossCoord 0).sub contDiff_const).sub contDiff_const).neg
  · exact (contDiff_level r).comp (contDiff_crossCoord 2)

/-- The local form of the model map over the window is smooth. -/
theorem contDiff_window (r : ℝ) (k l : ℤ) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
    slabPoint r (1 / 2 + (q 0 - 1 / 2 - k)) (1 / 2 + (q 1 - 1 / 2 - l)) (q 2) := by
  have hX : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      8 * (1 / 2 + (q 0 - 1 / 2 - k) - 1 / 2) :=
    contDiff_const.mul ((contDiff_const.add
      (((contDiff_crossCoord 0).sub contDiff_const).sub contDiff_const)).sub contDiff_const)
  have hY : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      8 * (1 / 2 + (q 1 - 1 / 2 - l) - 1 / 2) :=
    contDiff_const.mul ((contDiff_const.add
      (((contDiff_crossCoord 1).sub contDiff_const).sub contDiff_const)).sub contDiff_const)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hX
  · exact hY
  · exact ((contDiff_level r).comp (contDiff_crossCoord 2)).add
      ((contDiff_tilt.comp (contDiff_crossCoord 2)).mul
        ((contDiff_hill.comp hX).mul (contDiff_hill.comp hY)))

/-- The local form of the model map over the first arm preserves the orientation. -/
theorem preservesAt_armFirst {r : ℝ} (hr : 0 < r) (l : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun q : EuclideanSpace ℝ (Fin 3) =>
        (!₂[q 0, q 1 - 1 / 2 - l, level r (q 2)] : EuclideanSpace ℝ (Fin 3))) x := by
  have hpos := deriv_level_pos hr (x 2)
  rw [(hasDerivAt_level r (x 2)).deriv] at hpos
  refine preservesAt_of_hasFDerivAt_block (D₀ := EuclideanSpace.proj 0)
    (D₁ := EuclideanSpace.proj 1)
    (D₂ := (r / ((1 + x 2 * x 2) * Real.sqrt (1 + x 2 * x 2))) • EuclideanSpace.proj 2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasFDerivAt_crossCoord 0 x
  · exact ((hasFDerivAt_crossCoord 1 x).sub_const (1 / 2)).sub_const (l : ℝ)
  · exact (hasDerivAt_level r (x 2)).comp_hasFDerivAt x (hasFDerivAt_crossCoord 2 x)
  · simp
  · simp
  · simpa using hpos

/-- The local form of the model map over the second arm preserves the orientation. -/
theorem preservesAt_armSecond {r : ℝ} (hr : 0 < r) (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun q : EuclideanSpace ℝ (Fin 3) =>
        (!₂[q 1, -(q 0 - 1 / 2 - k), level r (q 2)] : EuclideanSpace ℝ (Fin 3))) x := by
  have hpos := deriv_level_pos hr (x 2)
  rw [(hasDerivAt_level r (x 2)).deriv] at hpos
  refine preservesAt_of_hasFDerivAt_block (D₀ := EuclideanSpace.proj 1)
    (D₁ := -EuclideanSpace.proj 0)
    (D₂ := (r / ((1 + x 2 * x 2) * Real.sqrt (1 + x 2 * x 2))) • EuclideanSpace.proj 2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hasFDerivAt_crossCoord 1 x
  · exact (((hasFDerivAt_crossCoord 0 x).sub_const (1 / 2)).sub_const (k : ℝ)).neg
  · exact (hasDerivAt_level r (x 2)).comp_hasFDerivAt x (hasFDerivAt_crossCoord 2 x)
  · simp
  · simp
  · simpa using hpos

/-- The local form of the model map over the window preserves the orientation. -/
theorem preservesAt_window {r : ℝ} (hr : 0 < r) (k l : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun q : EuclideanSpace ℝ (Fin 3) =>
        slabPoint r (1 / 2 + (q 0 - 1 / 2 - k)) (1 / 2 + (q 1 - 1 / 2 - l)) (q 2)) x := by
  have hpos := deriv_level_pos hr (x 2)
  rw [(hasDerivAt_level r (x 2)).deriv] at hpos
  have htilt : 0 ≤ deriv tilt (x 2) := monotone_tilt.deriv_nonneg
  have hX : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
      8 * (1 / 2 + (q 0 - 1 / 2 - k) - 1 / 2))
      ((8 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (((((hasFDerivAt_crossCoord 0 x).sub_const (1 / 2)).sub_const (k : ℝ)).const_add
      (1 / 2)).sub_const (1 / 2)).const_mul 8
  have hY : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
      8 * (1 / 2 + (q 1 - 1 / 2 - l) - 1 / 2))
      ((8 : ℝ) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (((((hasFDerivAt_crossCoord 1 x).sub_const (1 / 2)).sub_const (l : ℝ)).const_add
      (1 / 2)).sub_const (1 / 2)).const_mul 8
  have hL := (hasDerivAt_level r (x 2)).comp_hasFDerivAt x (hasFDerivAt_crossCoord 2 x)
  have hT := ((contDiff_tilt.differentiable (by simp)) (x 2)).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_crossCoord 2 x)
  have hHX := ((contDiff_hill.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x hX
  have hHY := ((contDiff_hill.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x hY
  have h2 := hL.add (hT.mul (hHX.mul hHY))
  refine preservesAt_of_hasFDerivAt_block (f := fun q : EuclideanSpace ℝ (Fin 3) =>
    slabPoint r (1 / 2 + (q 0 - 1 / 2 - k)) (1 / 2 + (q 1 - 1 / 2 - l)) (q 2)) hX hY h2 ?_ ?_ ?_
  · simp
  · simp
  · simp only [Fin.isValue, smul_apply, PiLp.proj_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
      one_ne_zero, sub_zero, Function.comp_apply, one_div, add_sub_cancel_left, smul_add,
      Pi.mul_apply, add_apply, Fin.reduceEq, add_zero, zero_add, Nat.ofNat_pos,
      mul_pos_iff_of_pos_left]
    exact add_pos_of_pos_of_nonneg hpos
      (mul_nonneg (mul_nonneg (hill_nonneg _) (hill_nonneg _)) htilt)

/-- The points near `p` have their first two coordinates near those of `p`. -/
theorem eventually_abs_sub_lt (p : EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 p, |q 0 - p 0| < ε ∧ |q 1 - p 1| < ε := by
  have hc : ∀ j : Fin 3, ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 p, |q j - p j| < ε := by
    intro j
    have := ((contDiff_crossCoord j).continuous.continuousAt (x := p)).eventually
      (Metric.ball_mem_nhds (p j) hε)
    simpa [Real.dist_eq] using this
  exact (hc 0).and (hc 1)

/-- The distance of `b` to a half-integer is at most its distance to `a` plus the distance of `a`
to the half-integer. -/
theorem abs_sub_half_sub_le (a b : ℝ) (k : ℤ) :
    |b - 1 / 2 - k| ≤ |b - a| + |a - 1 / 2 - k| := by
  have : b - 1 / 2 - k = (b - a) + (a - 1 / 2 - k) := by ring
  rw [this]
  exact abs_add_le _ _

/-! ### The model map -/

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {c₁ c₂ : ℝ × ℝ → M}
  {S₁ S₂ : ℝ → ℝ} {e₁ e₂ r : ℝ} {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M}

/-- Over the open window, the square of the points both of whose first two coordinates are at
distance less than `5/16` from the nearest half-integers, the model map is smooth and preserves
the orientation: near such a point it is the ball after the model of the thickened crossing. -/
theorem IsCrossData.contMDiffAt_preservesAt_crossMap_of_window
    (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂) (p : EuclideanSpace ℝ (Fin 3))
    (hx : |p 0 - 1 / 2 - round (p 0 - 1 / 2)| < 5 / 16)
    (hy : |p 1 - 1 / 2 - round (p 1 - 1 / 2)| < 5 / 16) :
    ContMDiffAt (𝓡 3) I ∞ (crossMap φ π₁ π₂ r) p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (crossMap φ π₁ π₂ r) p := by
  have hr := h.radius_pos
  set k : ℤ := round (p 0 - 1 / 2) with hk
  set l : ℤ := round (p 1 - 1 / 2) with hl
  refine contMDiffAt_preservesAt_of_eventuallyEq_comp h.ball.1 h.ball.2.1 (contDiff_window r k l)
    (preservesAt_window hr k l p) ?_
  have hε : 0 < min (5 / 16 - |p 0 - 1 / 2 - k|) (5 / 16 - |p 1 - 1 / 2 - l|) :=
    lt_min (by linarith) (by linarith)
  filter_upwards [eventually_abs_sub_lt p hε] with q hq
  have hqx : |q 0 - 1 / 2 - k| < 5 / 16 := by
    have := abs_sub_half_sub_le (p 0) (q 0) k
    have := min_le_left (5 / 16 - |p 0 - 1 / 2 - k|) (5 / 16 - |p 1 - 1 / 2 - l|)
    linarith [hq.1]
  have hqy : |q 1 - 1 / 2 - l| < 5 / 16 := by
    have := abs_sub_half_sub_le (p 1) (q 1) l
    have := min_le_right (5 / 16 - |p 0 - 1 / 2 - k|) (5 / 16 - |p 1 - 1 / 2 - l|)
    linarith [hq.2]
  have ex := sub_round_eq_of_abs_lt (z := q 0) (k := k) (by linarith)
  have ey := sub_round_eq_of_abs_lt (z := q 1) (k := l) (by linarith)
  rw [Function.comp_apply, crossMap_eq_ball (by rw [ex]; exact hqx.le)
    (by rw [ey]; exact hqy.le), ex, ey]

/-- Over the cross of half-width `6 r` the model map is smooth and preserves the
orientation: near every point it is one of its three formulas (they agree where two of them
apply, by `IsAdaptedTube.adapted`), and `t ↦ slabHeight r X Y t`, `t ↦ level r t` have positive
derivative. -/
theorem IsCrossData.contMDiffAt_preservesAt_crossMap
    (h : IsCrossData o φ c₁ c₂ S₁ S₂ e₁ e₂ r π₁ π₂)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : ((p 0, p 1) : ℝ × ℝ) ∈ cross (6 * r)) :
    ContMDiffAt (𝓡 3) I ∞ (crossMap φ π₁ π₂ r) p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (crossMap φ π₁ π₂ r) p := by
  have hr := h.radius_pos
  have h6 : 6 * r ≤ 1 / 32 := by linarith [h.radius_le]
  have hfar : ∀ a b : ℝ, |a - 1 / 2 - round (a - 1 / 2)| ≤
      |a - b| + |b - 1 / 2 - round (b - 1 / 2)| := by
    intro a b
    exact (abs_sub_round_le_abs_sub a (round (b - 1 / 2))).trans (abs_sub_half_sub_le b a _)
  by_cases hW : |p 0 - 1 / 2 - round (p 0 - 1 / 2)| < 5 / 16 ∧
      |p 1 - 1 / 2 - round (p 1 - 1 / 2)| < 5 / 16
  · exact h.contMDiffAt_preservesAt_crossMap_of_window p hW.1 hW.2
  set k : ℤ := round (p 0 - 1 / 2) with hk
  set l : ℤ := round (p 1 - 1 / 2) with hl
  have hcases : |p 1 - 1 / 2 - l| < 6 * r ∨ |p 0 - 1 / 2 - k| < 6 * r := by
    rcases hp with hp | hp
    · obtain ⟨m, hm⟩ := Squeeze.half_sub_lt_abs_sub_round_iff.1 hp
      refine Or.inr ((abs_sub_round_le_abs_sub (p 0) m).trans_lt ?_)
      have e : p 0 - 1 / 2 - m = p 0 - (m + 1 / 2) := by ring
      rw [e]
      exact hm
    · obtain ⟨m, hm⟩ := Squeeze.half_sub_lt_abs_sub_round_iff.1 hp
      refine Or.inl ((abs_sub_round_le_abs_sub (p 1) m).trans_lt ?_)
      have e : p 1 - 1 / 2 - m = p 1 - (m + 1 / 2) := by ring
      rw [e]
      exact hm
  rcases hcases with hy | hx
  · -- near the first line, off the window: the first tube
    have hx : 5 / 16 ≤ |p 0 - 1 / 2 - k| := by
      by_contra hlt
      exact hW ⟨not_le.1 hlt, by linarith⟩
    refine contMDiffAt_preservesAt_of_eventuallyEq_comp h.tube₁.cover.1 h.tube₁.preserves
      (contDiff_armFirst r l) (preservesAt_armFirst hr l p) ?_
    have hε : 0 < min (1 / 16) (6 * r - |p 1 - 1 / 2 - l|) := lt_min (by norm_num) (by linarith)
    filter_upwards [eventually_abs_sub_lt p hε] with q hq
    have hqy : |q 1 - 1 / 2 - l| < 6 * r := by
      have := abs_sub_half_sub_le (p 1) (q 1) l
      have := min_le_right (1 / 16 : ℝ) (6 * r - |p 1 - 1 / 2 - l|)
      linarith [hq.2]
    have hqx : 1 / 8 ≤ |q 0 - 1 / 2 - round (q 0 - 1 / 2)| := by
      have := hfar (p 0) (q 0)
      have := min_le_left (1 / 16 : ℝ) (6 * r - |p 1 - 1 / 2 - l|)
      have : |p 0 - q 0| < 1 / 16 := by
        rw [abs_sub_comm]
        linarith [hq.1]
      linarith
    have ey := sub_round_eq_of_abs_lt (z := q 1) (k := l) (by linarith)
    rw [Function.comp_apply, h.crossMap_eq_tube₁ (by rw [ey]; exact hqy.le) hqx, ey]
  · -- near the second line, off the window: the second tube
    have hy : 5 / 16 ≤ |p 1 - 1 / 2 - l| := by
      by_contra hlt
      exact hW ⟨by linarith, not_le.1 hlt⟩
    refine contMDiffAt_preservesAt_of_eventuallyEq_comp h.tube₂.cover.1 h.tube₂.preserves
      (contDiff_armSecond r k) (preservesAt_armSecond hr k p) ?_
    have hε : 0 < min (1 / 16) (6 * r - |p 0 - 1 / 2 - k|) := lt_min (by norm_num) (by linarith)
    filter_upwards [eventually_abs_sub_lt p hε] with q hq
    have hqx : |q 0 - 1 / 2 - k| < 6 * r := by
      have := abs_sub_half_sub_le (p 0) (q 0) k
      have := min_le_right (1 / 16 : ℝ) (6 * r - |p 0 - 1 / 2 - k|)
      linarith [hq.1]
    have hqy : 1 / 8 ≤ |q 1 - 1 / 2 - round (q 1 - 1 / 2)| := by
      have := hfar (p 1) (q 1)
      have := min_le_left (1 / 16 : ℝ) (6 * r - |p 0 - 1 / 2 - k|)
      have : |p 1 - q 1| < 1 / 16 := by
        rw [abs_sub_comm]
        linarith [hq.2]
      linarith
    have ex := sub_round_eq_of_abs_lt (z := q 0) (k := k) (by linarith)
    rw [Function.comp_apply, h.crossMap_eq_tube₂ (by rw [ex]; exact hqx.le) hqy, ex]

end Skein.KCF
