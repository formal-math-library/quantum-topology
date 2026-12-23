import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.VectorFieldThrough
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Canon.Lemmas.Manifold.LeviFormMaximum.Basic

/-!
# The strong maximum principle for functions with vanishing Levi form

Let `J` be a field of endomorphisms of the tangent spaces of a manifold `M` that sends smooth
vector fields to smooth vector fields, for instance an almost complex structure. For a function
`u` and a vector field `X` put

`leviForm J u X = X (X u) + (J X) (J X u) + (J [X, J X]) u`,

which is `dd^c u (X, J X)` when `J² = -1`. On a Hausdorff manifold without boundary, modelled on a
finite-dimensional inner product space, a smooth function `u` with `leviForm J u X = 0` for all
smooth vector fields `X` satisfies the strong maximum principle: it is constant near a point where
it attains its maximum. Hence it is constant if `M` is connected and the maximum is attained, for
instance if `M` is compact and connected. No holomorphic coordinates are used.

The proof is E. Hopf's. If `u` were not constant near a maximum point, a chart would contain a
closed ball touching the set `{u = max u}` at a single point `z` (`exists_closedBall_touching`).
For `ψ` the squared distance to the centre of the ball and a smooth vector field `X` with
`X ψ ≠ 0` at `z`, the barrier `h = exp (-α ψ) - exp (-α r²)` has positive Levi form on `X` near `z`
for large `α` (`Manifold.exists_leviForm_exp_pos`), by the chain rule
`leviForm J (f ∘ ψ) X = f'(ψ) leviForm J ψ X + f''(ψ) ((X ψ)² + (J X ψ)²)`
(`Manifold.leviForm_comp`). For small `ε > 0` the function `u + ε h` then has a maximum in the
interior of a small ball around `z`, where its Levi form is nonpositive by the second derivative
test along integral curves (`Manifold.leviForm_nonpos_of_isLocalMax`), a contradiction.

## Main definitions

* `Manifold.leviForm`: the value `X (X u) + (J X) (J X u) + (J [X, J X]) u`.

## Main results

* `IsLocalMax.mvfderiv_apply_eq_zero_and_nonpos`: at a local maximum of a smooth function `w`
  and for a smooth vector field `Z`, `Z w = 0` and `Z (Z w) ≤ 0`.
* `Manifold.leviForm_comp`: the chain rule for the Levi form.
* `Manifold.mem_nhds_of_leviForm_eq_zero`: the strong maximum principle, local form.
* `Manifold.eq_of_leviForm_eq_zero_of_forall_le`: on a connected manifold.
* `Manifold.exists_eq_const_of_leviForm_eq_zero`: on a compact connected manifold.
-/

open Bundle Set VectorField Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- At a local maximum `q` of a smooth function `w` on a manifold without boundary, for a smooth
vector field `Z`, the derivative `Z w` vanishes at `q` and the second derivative `Z (Z w)` is
nonpositive at `q`. -/
theorem IsLocalMax.mvfderiv_apply_eq_zero_and_nonpos [CompleteSpace E] [I.Boundaryless]
    {w : M → ℝ} {Z : Π x : M, TangentSpace I x} {q : M} (hmax : IsLocalMax w q)
    (hw : ContMDiffAt I 𝓘(ℝ) ∞ w q) (hZ : CMDiffAt ∞ (T% Z) q) :
    mvfderiv I w q (Z q) = 0 ∧ mvfderiv I (fun y => mvfderiv I w y (Z y)) q (Z q) ≤ 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (t₀ := 0)
    (hZ.of_le (by norm_num)) (BoundarylessManifold.isInteriorPoint (I := I) (x := q))
  have hcont : ContinuousAt γ 0 := hγ.self_of_nhds.continuousAt
  have hwd : ∀ᶠ y in 𝓝 q, MDifferentiableAt I 𝓘(ℝ) w y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp
      (hw.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞))).mono
      fun y hy => hy.mdifferentiableAt one_ne_zero
  have hcomp : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (w ∘ γ) (mvfderiv I w (γ t) (Z (γ t))) t := by
    have hwd' : ∀ᶠ t in 𝓝 (0 : ℝ), MDifferentiableAt I 𝓘(ℝ) w (γ t) :=
      hcont.eventually (by rwa [hγ0])
    filter_upwards [hγ, hwd'] with t h1 h2
    have h3 : HasFDerivAt (w ∘ γ) ((mvfderiv I w (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (γ t)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.mp (h2.hasMFDerivAt.comp t h1)
    have h4 := h3.hasDerivAt
    simpa using h4
  have hB : MDifferentiableAt I 𝓘(ℝ) (fun y => mvfderiv I w y (Z y)) q :=
    (Manifold.contMDiffAt_mfderiv_apply hw hZ).mdifferentiableAt (by norm_num)
  have hB' : HasDerivAt (fun t => mvfderiv I w (γ t) (Z (γ t)))
      (mvfderiv I (fun y => mvfderiv I w y (Z y)) q (Z q)) 0 := by
    have hB2 : MDifferentiableAt I 𝓘(ℝ) (fun y => mvfderiv I w y (Z y)) (γ 0) := by
      rwa [hγ0]
    have h3 : HasFDerivAt ((fun y => mvfderiv I w y (Z y)) ∘ γ)
        ((mvfderiv I (fun y => mvfderiv I w y (Z y)) (γ 0)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (γ 0)))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.mp (hB2.hasMFDerivAt.comp 0 hγ.self_of_nhds)
    have h4 := h3.hasDerivAt
    rw [hγ0] at h4
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul] at h4
    exact h4
  have hmax' : IsLocalMax (w ∘ γ) 0 := by
    have h : IsMaxFilter w (𝓝 (γ 0)) (γ 0) := by rwa [hγ0]
    exact h.comp_tendsto hcont
  have h := hmax'.eq_zero_and_nonpos_of_hasDerivAt hcomp hB'
  rwa [hγ0] at h

namespace Manifold

omit [IsManifold I ∞ M] in
/-- Functions that agree near a point have the same derivative there. -/
theorem mvfderiv_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g)
    (v : TangentSpace I x) : mvfderiv I f x v = mvfderiv I g x v := by
  have h1 : mfderiv I 𝓘(ℝ) f x = mfderiv I 𝓘(ℝ) g x := h.mfderiv_eq
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) h1

/-- The value `dd^c u (X, J X) = X (X u) + (J X) (J X u) + (J [X, J X]) u` of the Levi form of a
function `u` on a vector field `X` at the point `x`, for a field `J` of endomorphisms of the
tangent spaces. -/
def leviForm (J : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (u : M → ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) +
    mvfderiv I (fun y => mvfderiv I u y (J y (X y))) x (J x (X x)) +
    mvfderiv I u x (J x (mlieBracket I X (fun y => J y (X y)) x))

variable {J : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {X : Π x : M, TangentSpace I x}
  {x : M}

omit [IsManifold I ∞ M] in
/-- Near a point where a function is smooth it is differentiable. -/
theorem eventually_mdifferentiableAt [IsManifold I 1 M] {u : M → ℝ}
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x) : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) u y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp
    (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞))).mono
    fun y hy => hy.mdifferentiableAt one_ne_zero

omit [IsManifold I ∞ M] in
/-- The derivative of `a + ε b` for a constant `ε`. -/
theorem mvfderiv_add_const_mul {a b : M → ℝ} (ε : ℝ) {y : M}
    (ha : MDifferentiableAt I 𝓘(ℝ) a y) (hb : MDifferentiableAt I 𝓘(ℝ) b y)
    (v : TangentSpace I y) :
    mvfderiv I (fun z => a z + ε * b z) y v = mvfderiv I a y v + ε * mvfderiv I b y v := by
  have h3 : MDifferentiableAt I 𝓘(ℝ) (fun z => ε * b z) y :=
    (mdifferentiableAt_const (c := ε)).mul hb
  rw [mvfderiv_fun_add ha h3, add_apply, mvfderiv_fun_mul mdifferentiableAt_const hb,
    mvfderiv_const]
  simp

/-- The Levi form is linear in the function: `dd^c (u + ε h) = dd^c u + ε dd^c h`. -/
theorem leviForm_add_const_mul {u h : M → ℝ} (ε : ℝ) (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x)
    (hh : ContMDiffAt I 𝓘(ℝ) ∞ h x) (hX : CMDiffAt ∞ (T% X) x)
    (hJX : CMDiffAt ∞ (T% fun y => J y (X y)) x) :
    leviForm J (fun y => u y + ε * h y) X x = leviForm J u X x + ε * leviForm J h X x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hev : ∀ Z : Π y : M, TangentSpace I y,
      (fun y => mvfderiv I (fun z => u z + ε * h z) y (Z y)) =ᶠ[𝓝 x]
        fun y => mvfderiv I u y (Z y) + ε * mvfderiv I h y (Z y) := by
    intro Z
    filter_upwards [eventually_mdifferentiableAt hu, eventually_mdifferentiableAt hh]
      with y h1 h2 using mvfderiv_add_const_mul ε h1 h2 (Z y)
  have hd : ∀ Z : Π y : M, TangentSpace I y, CMDiffAt ∞ (T% Z) x → ∀ v : TangentSpace I x,
      mvfderiv I (fun y => mvfderiv I (fun z => u z + ε * h z) y (Z y)) x v =
        mvfderiv I (fun y => mvfderiv I u y (Z y)) x v +
          ε * mvfderiv I (fun y => mvfderiv I h y (Z y)) x v := by
    intro Z hZ v
    have h1 : MDifferentiableAt I 𝓘(ℝ) (fun y => mvfderiv I u y (Z y)) x :=
      (contMDiffAt_mfderiv_apply hu hZ).mdifferentiableAt (by norm_num)
    have h2 : MDifferentiableAt I 𝓘(ℝ) (fun y => mvfderiv I h y (Z y)) x :=
      (contMDiffAt_mfderiv_apply hh hZ).mdifferentiableAt (by norm_num)
    rw [mvfderiv_congr_of_eventuallyEq (hev Z) v]
    exact mvfderiv_add_const_mul ε h1 h2 v
  unfold leviForm
  rw [hd X hX, hd _ hJX, mvfderiv_add_const_mul ε (hu.mdifferentiableAt (by norm_num))
    (hh.mdifferentiableAt (by norm_num))]
  ring

omit [IsManifold I ∞ M] in
/-- The chain rule for a real function of a real function on a manifold. -/
theorem mvfderiv_comp_real {f : ℝ → ℝ} {ψ : M → ℝ} {y : M} (hf : DifferentiableAt ℝ f (ψ y))
    (hψ : MDifferentiableAt I 𝓘(ℝ) ψ y) (v : TangentSpace I y) :
    mvfderiv I (fun z => f (ψ z)) y v = deriv f (ψ y) * mvfderiv I ψ y v := by
  have h2 := mvfderiv_comp_apply y hf.mdifferentiableAt hψ v
  have h3 : ∀ s : ℝ, mvfderiv 𝓘(ℝ, ℝ) f (ψ y) s = deriv f (ψ y) * s := by
    intro s
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (ψ y) = fderiv ℝ f (ψ y) := mfderiv_eq_fderiv
    have h5 : fderiv ℝ f (ψ y) s = deriv f (ψ y) * s := by
      rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L s) h4).trans h5
  exact h2.trans (h3 _)

/-- The chain rule for the Levi form:
`dd^c (f ∘ ψ) (X, JX) = f'(ψ) dd^c ψ (X, JX) + f''(ψ) ((X ψ)² + (JX ψ)²)`. -/
theorem leviForm_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ψ : M → ℝ}
    (hψ : ContMDiffAt I 𝓘(ℝ) ∞ ψ x) (hX : CMDiffAt ∞ (T% X) x)
    (hJX : CMDiffAt ∞ (T% fun y => J y (X y)) x) :
    leviForm J (fun y => f (ψ y)) X x = deriv f (ψ x) * leviForm J ψ X x +
      deriv (deriv f) (ψ x) * (mvfderiv I ψ x (X x) ^ 2 + mvfderiv I ψ x (J x (X x)) ^ 2) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv f) :=
    (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)
  have hψd : MDifferentiableAt I 𝓘(ℝ) ψ x := hψ.mdifferentiableAt (by norm_num)
  have hev : ∀ Z : Π y : M, TangentSpace I y,
      (fun y => mvfderiv I (fun z => f (ψ z)) y (Z y)) =ᶠ[𝓝 x]
        fun y => deriv f (ψ y) * mvfderiv I ψ y (Z y) := by
    intro Z
    filter_upwards [eventually_mdifferentiableAt hψ] with y hy
      using mvfderiv_comp_real (hf1 _) hy (Z y)
  have hd : ∀ Z : Π y : M, TangentSpace I y, CMDiffAt ∞ (T% Z) x → ∀ v : TangentSpace I x,
      mvfderiv I (fun y => mvfderiv I (fun z => f (ψ z)) y (Z y)) x v =
        deriv f (ψ x) * mvfderiv I (fun y => mvfderiv I ψ y (Z y)) x v +
          mvfderiv I ψ x (Z x) * (deriv (deriv f) (ψ x) * mvfderiv I ψ x v) := by
    intro Z hZ v
    have h1 : MDifferentiableAt I 𝓘(ℝ) (fun y => mvfderiv I ψ y (Z y)) x :=
      (contMDiffAt_mfderiv_apply hψ hZ).mdifferentiableAt (by norm_num)
    have h2 : MDifferentiableAt I 𝓘(ℝ) (fun y => deriv f (ψ y)) x :=
      (hf2 _).mdifferentiableAt.comp x hψd
    rw [mvfderiv_congr_of_eventuallyEq (hev Z) v, mvfderiv_fun_mul h2 h1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [mvfderiv_comp_real (hf2 _) hψd v]
  unfold leviForm
  rw [hd X hX, hd _ hJX, mvfderiv_comp_real (hf1 _) hψd]
  ring

/-- At a local maximum of a smooth function on a manifold without boundary its Levi form is
nonpositive. -/
theorem leviForm_nonpos_of_isLocalMax [CompleteSpace E] [I.Boundaryless] {w : M → ℝ} {q : M}
    (hmax : IsLocalMax w q) (hw : ContMDiffAt I 𝓘(ℝ) ∞ w q) (hX : CMDiffAt ∞ (T% X) q)
    (hJX : CMDiffAt ∞ (T% fun y => J y (X y)) q)
    (hJB : CMDiffAt ∞ (T% fun y => J y (mlieBracket I X (fun z => J z (X z)) y)) q) :
    leviForm J w X q ≤ 0 := by
  have h1 := (hmax.mvfderiv_apply_eq_zero_and_nonpos hw hX).2
  have h2 := (hmax.mvfderiv_apply_eq_zero_and_nonpos hw hJX).2
  have h3 := (hmax.mvfderiv_apply_eq_zero_and_nonpos hw hJB).1
  unfold leviForm
  rw [h3]
  linarith

/-- The Levi form of a function on smooth vector fields is continuous at a point where the
function is smooth. -/
theorem continuousAt_leviForm {ψ : M → ℝ} (hψ : ContMDiffAt I 𝓘(ℝ) ∞ ψ x)
    (hX : CMDiffAt ∞ (T% X) x) (hJX : CMDiffAt ∞ (T% fun y => J y (X y)) x)
    (hJB : CMDiffAt ∞ (T% fun y => J y (mlieBracket I X (fun z => J z (X z)) y)) x) :
    ContinuousAt (fun y => leviForm J ψ X y) x := by
  have h1 := (contMDiffAt_mfderiv_apply (contMDiffAt_mfderiv_apply hψ hX) hX).continuousAt
  have h2 := (contMDiffAt_mfderiv_apply (contMDiffAt_mfderiv_apply hψ hJX) hJX).continuousAt
  have h3 := (contMDiffAt_mfderiv_apply hψ hJB).continuousAt
  exact (h1.add h2).add h3

end Manifold

section Barrier

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- In an inner product space, a point `p ≠ z` of the closed ball on the diameter `[x₀, z]` is
closer to `x₀` than `z` is. -/
theorem dist_lt_of_dist_midpoint_le {x₀ z p : E}
    (hp : dist p (midpoint ℝ x₀ z) ≤ dist x₀ z / 2) (hpz : p ≠ z) : dist p x₀ < dist x₀ z := by
  set c := midpoint ℝ x₀ z with hc
  have hb : z - c = c - x₀ := by
    rw [hc, right_sub_midpoint, midpoint_sub_left]
  have hbn : ‖z - c‖ = dist x₀ z / 2 := by
    rw [← dist_eq_norm, hc, dist_right_midpoint]
    simp
    ring
  have hab : p - x₀ = (p - c) + (z - c) := by rw [hb]; abel
  have hne : 0 < ‖(p - c) - (z - c)‖ := by
    rw [norm_pos_iff, sub_sub_sub_cancel_right]
    exact sub_ne_zero.mpr hpz
  have hpl := parallelogram_law_with_norm ℝ (p - c) (z - c)
  rw [dist_eq_norm] at hp
  rw [dist_eq_norm, hab]
  have h0 : 0 ≤ ‖p - c‖ := norm_nonneg _
  have h1 : ‖p - c‖ * ‖p - c‖ ≤ dist x₀ z / 2 * (dist x₀ z / 2) := mul_le_mul hp hp h0 (h0.trans hp)
  have h2 : ‖(p - c) + (z - c)‖ * ‖(p - c) + (z - c)‖ < dist x₀ z * dist x₀ z := by
    rw [hbn] at hpl
    nlinarith [mul_pos hne hne]
  exact lt_of_mul_self_lt_mul_self₀ dist_nonneg h2

/-- The squared distance to a point of the model space, read in a chart, is smooth on the source
of the chart. -/
theorem Manifold.contMDiffAt_normSq_extChartAt_sub (y₀ : M) (c : E) {y : M}
    (hy : y ∈ (extChartAt I y₀).source) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun z => ‖extChartAt I y₀ z - c‖ ^ 2) y := by
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I y₀) y :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)
  have h2 : ContDiff ℝ ∞ fun p : E => ‖p - c‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact h2.contMDiff.contMDiffAt.comp y h1

/-- The squared distance to `c`, read in a chart, has derivative `2 ‖φ y - c‖²` along some
tangent vector at `y`. -/
theorem Manifold.exists_mvfderiv_normSq_extChartAt_sub (y₀ : M) (c : E) {y : M}
    (hy : y ∈ (extChartAt I y₀).source) :
    ∃ v : TangentSpace I y, mvfderiv I (fun z => ‖extChartAt I y₀ z - c‖ ^ 2) y v =
      2 * ‖extChartAt I y₀ y - c‖ ^ 2 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) hy
  refine ⟨e.symm (extChartAt I y₀ y - c), ?_⟩
  have hg : HasFDerivAt (fun p : E => ‖p - c‖ ^ 2)
      (2 • (innerSL ℝ (extChartAt I y₀ y - c)).comp (ContinuousLinearMap.id ℝ E))
      (extChartAt I y₀ y) := ((hasFDerivAt_id (extChartAt I y₀ y)).sub_const c).norm_sq
  have h1 := mvfderiv_comp_apply (f := extChartAt I y₀) (g := fun p : E => ‖p - c‖ ^ 2)
    y hg.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy))
    (e.symm (extChartAt I y₀ y - c))
  have h2 : mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) y (e.symm (extChartAt I y₀ y - c)) =
      extChartAt I y₀ y - c := by
    rw [← he]
    exact e.apply_symm_apply _
  have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun p : E => ‖p - c‖ ^ 2) (extChartAt I y₀ y) =
      fderiv ℝ (fun p : E => ‖p - c‖ ^ 2) (extChartAt I y₀ y) := mfderiv_eq_fderiv
  have h5 : fderiv ℝ (fun p : E => ‖p - c‖ ^ 2) (extChartAt I y₀ y) (extChartAt I y₀ y - c) =
      2 * ‖extChartAt I y₀ y - c‖ ^ 2 := by
    rw [hg.fderiv]
    change (2 : ℕ) • inner ℝ (extChartAt I y₀ y - c) (extChartAt I y₀ y - c) = _
    rw [real_inner_self_eq_norm_sq, nsmul_eq_mul]
    norm_num
  refine h1.trans ?_
  rw [h2]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L (extChartAt I y₀ y - c)) h4).trans h5

end Barrier

section MaximumPrinciple

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {J : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

omit [TopologicalSpace H] in
/-- Interior touching ball. Let `ũ ≤ m` be continuous on an open subset `T` of a
finite-dimensional inner product space, with `ũ p₀ = m` at a point `p₀` of `T` that is a limit
of points where `ũ ≠ m`. Then there is a closed ball `B(c, r)` on which `ũ < m` except at one
point `z ∈ T` of its boundary, where `ũ z = m`. -/
theorem exists_closedBall_touching {ũ : E → ℝ} {m : ℝ} {T : Set E} {p₀ : E} (hT : IsOpen T)
    (hp₀ : p₀ ∈ T) (hcont : ContinuousOn ũ T) (hle : ∀ p, ũ p ≤ m) (hp₀m : ũ p₀ = m)
    (hfreq : ∃ᶠ x in 𝓝 p₀, ũ x ≠ m) :
    ∃ c z : E, ∃ r : ℝ, 0 < r ∧ z ∈ T ∧ ũ z = m ∧ dist z c = r ∧
      ∀ p, dist p c ≤ r → p ≠ z → ũ p < m := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hT p₀ hp₀
  set R := ρ / 4 with hRdef
  have hR : 0 < R := by positivity
  have hcb : Metric.closedBall p₀ (2 * R) ⊆ T :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨x₀, hx₀ne, hx₀ball⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds p₀ hR)).exists
  have hx₀lt : ũ x₀ < m := lt_of_le_of_ne (hle x₀) hx₀ne
  set S : Set E := Metric.closedBall p₀ (2 * R) ∩ ũ ⁻¹' {m} with hSdef
  have hSclosed : IsClosed S :=
    (hcont.mono hcb).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hScompact : IsCompact S :=
    (isCompact_closedBall p₀ (2 * R)).of_isClosed_subset hSclosed Set.inter_subset_left
  have hp₀S : p₀ ∈ S := ⟨Metric.mem_closedBall_self (by positivity), hp₀m⟩
  obtain ⟨z, hzS, hzd⟩ := hScompact.exists_infDist_eq_dist ⟨p₀, hp₀S⟩ x₀
  have hd_pos : 0 < dist x₀ z := dist_pos.mpr fun h => by
    rw [h] at hx₀lt
    exact hx₀lt.ne hzS.2
  have hd_lt : dist x₀ z < R :=
    calc dist x₀ z = Metric.infDist x₀ S := hzd.symm
      _ ≤ dist x₀ p₀ := Metric.infDist_le_dist_of_mem hp₀S
      _ < R := hx₀ball
  have hA : ∀ p, dist p x₀ < dist x₀ z → ũ p < m := by
    intro p hp
    have hpcb : p ∈ Metric.closedBall p₀ (2 * R) := by
      rw [Metric.mem_closedBall]
      have h1 : dist x₀ p₀ < R := hx₀ball
      linarith [dist_triangle p x₀ p₀]
    have hpS : p ∉ S := fun h => by
      have h1 := Metric.infDist_le_dist_of_mem (x := x₀) h
      rw [hzd, dist_comm x₀ p] at h1
      linarith
    exact lt_of_le_of_ne (hle p) fun h => hpS ⟨hpcb, h⟩
  refine ⟨midpoint ℝ x₀ z, z, dist x₀ z / 2, by positivity, hcb hzS.1, hzS.2, ?_,
    fun p hp hpz => hA p (dist_lt_of_dist_midpoint_le hp hpz)⟩
  rw [dist_right_midpoint]
  simp
  ring

namespace Manifold

omit [I.Boundaryless] in
/-- A barrier. Let `y'` be a point of the chart at `y₀` whose coordinates are not `c`. There are
a smooth vector field `X` and `α > 0` such that, near `y'`, the function
`exp (-α ‖φ - c‖²) - κ` of the chart coordinates `φ` has positive Levi form on `X`, for every
constant `κ`. -/
theorem exists_leviForm_exp_pos
    (hJ : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x => J x (X x)))
    (y₀ : M) (c : E) {y' : M} (hy' : y' ∈ (extChartAt I y₀).source)
    (hne : extChartAt I y₀ y' ≠ c) :
    ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧ ∃ α : ℝ, 0 < α ∧ ∀ κ : ℝ, ∀ᶠ y in 𝓝 y',
      0 < leviForm J (fun x => Real.exp (-α * ‖extChartAt I y₀ x - c‖ ^ 2) - κ) X y := by
  set ψ : M → ℝ := fun y => ‖extChartAt I y₀ y - c‖ ^ 2 with hψdef
  have hψ : ∀ y ∈ (extChartAt I y₀).source, ContMDiffAt I 𝓘(ℝ) ∞ ψ y := fun y hy =>
    contMDiffAt_normSq_extChartAt_sub y₀ c hy
  set s := ‖extChartAt I y₀ y' - c‖ ^ 2 with hs
  have hs_pos : 0 < s := by
    have : 0 < ‖extChartAt I y₀ y' - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  obtain ⟨v, hv⟩ := exists_mvfderiv_normSq_extChartAt_sub (I := I) y₀ c hy'
  obtain ⟨X, hX, hXv⟩ := exists_contMDiff_vectorField_apply_eq (I := I) y' v
  have hJX := hJ X hX
  have hJB := hJ _ (contMDiff_mlieBracket hX hJX)
  have hXψ : mvfderiv I ψ y' (X y') = 2 * s := by
    rw [hXv]
    exact hv
  have hc1 : ContinuousAt (fun y => mvfderiv I ψ y (X y)) y' :=
    (contMDiffAt_mfderiv_apply (hψ _ hy') (hX _)).continuousAt
  have hc2 : ContinuousAt (fun y => leviForm J ψ X y) y' :=
    continuousAt_leviForm (hψ _ hy') (hX _) (hJX _) (hJB _)
  set C := leviForm J ψ X y' + 1 with hC
  have hN : ∀ᶠ y in 𝓝 y', (s < mvfderiv I ψ y (X y) ∧ leviForm J ψ X y < C) ∧
      y ∈ (extChartAt I y₀).source :=
    ((hc1.eventually (lt_mem_nhds (show s < mvfderiv I ψ y' (X y') by rw [hXψ]; linarith))).and
      (hc2.eventually (gt_mem_nhds (lt_add_one _)))).and
      ((isOpen_extChartAt_source y₀).eventually_mem hy')
  set α : ℝ := (|C| + 1) / s ^ 2 with hαdef
  have hα : 0 < α := by positivity
  have hαC : C < α * s ^ 2 := by
    rw [hαdef, div_mul_cancel₀ _ (by positivity)]
    linarith [le_abs_self C]
  refine ⟨X, hX, α, hα, fun κ => hN.mono fun y hy => ?_⟩
  obtain ⟨⟨h1, h2⟩, hysrc⟩ := hy
  set f : ℝ → ℝ := fun t => Real.exp (-α * t) - κ with hfdef
  have hf : ContDiff ℝ ∞ f := ((contDiff_const.mul contDiff_id).exp).sub contDiff_const
  have hf' : ∀ t, deriv f t = -α * Real.exp (-α * t) := fun t => by
    have h1 : HasDerivAt f (Real.exp (-α * t) * (-α * 1)) t :=
      (((hasDerivAt_id t).const_mul (-α)).exp).sub_const _
    rw [h1.deriv]
    ring
  have hf'' : ∀ t, deriv (deriv f) t = α ^ 2 * Real.exp (-α * t) := fun t => by
    have h1 : HasDerivAt (fun t => -α * Real.exp (-α * t))
        (-α * (Real.exp (-α * t) * (-α * 1))) t :=
      (((hasDerivAt_id t).const_mul (-α)).exp).const_mul (-α)
    rw [show deriv f = fun t => -α * Real.exp (-α * t) from funext hf', h1.deriv]
    ring
  have hcomp := leviForm_comp (J := J) hf (hψ _ hysrc) (hX y) (hJX y)
  rw [hf', hf''] at hcomp
  refine lt_of_lt_of_eq ?_ hcomp.symm
  have he := Real.exp_pos (-α * ψ y)
  have ha2 : s ^ 2 < mvfderiv I ψ y (X y) ^ 2 := by nlinarith
  have hb2 := sq_nonneg (mvfderiv I ψ y (J y (X y)))
  have key : leviForm J ψ X y <
      α * (mvfderiv I ψ y (X y) ^ 2 + mvfderiv I ψ y (J y (X y)) ^ 2) := by nlinarith
  nlinarith [mul_pos (mul_pos hα he) (sub_pos.mpr key)]

/-- The strong maximum principle, local form: a smooth function whose Levi form vanishes on all
smooth vector fields is constant near a point where it attains its maximum. -/
theorem mem_nhds_of_leviForm_eq_zero
    (hJ : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x => J x (X x)))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hL : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → ∀ x, leviForm J u X x = 0)
    {y₀ : M} (hmax : ∀ x, u x ≤ u y₀) : {x | u x = u y₀} ∈ 𝓝 y₀ := by
  by_contra hS
  set φ := extChartAt I y₀ with hφ
  have hT : IsOpen φ.target := isOpen_extChartAt_target y₀
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source y₀
  have hy₀ : y₀ ∈ φ.source := mem_extChartAt_source y₀
  have hũcont : ContinuousOn (fun p => u (φ.symm p)) φ.target :=
    hu.continuous.comp_continuousOn (continuousOn_extChartAt_symm y₀)
  have hfreq : ∃ᶠ p in 𝓝 (φ y₀), u (φ.symm p) ≠ u y₀ := by
    intro hev
    apply hS
    have h1 : ∀ᶠ y in 𝓝 y₀, ¬ u (φ.symm (φ y)) ≠ u y₀ :=
      (continuousAt_extChartAt y₀).eventually hev
    filter_upwards [h1, hsrc.eventually_mem hy₀] with y hy hys
    rw [φ.left_inv hys, not_not] at hy
    exact hy
  -- a ball in the chart that touches the set where the maximum is attained at one point `z`
  obtain ⟨c, z, r, hr, hzT, hzm, hzc, hB⟩ := exists_closedBall_touching hT (φ.map_source hy₀)
    hũcont (fun p => hmax _) (by simp only [φ.left_inv hy₀]) hfreq
  have hne : φ (φ.symm z) ≠ c := by
    rw [φ.right_inv hzT]
    intro h
    rw [h, dist_self] at hzc
    exact hr.ne hzc
  -- the barrier, negative outside the ball and with positive Levi form near `z`
  obtain ⟨X, hX, α, hα, hpos⟩ := exists_leviForm_exp_pos hJ y₀ c (φ.map_target hzT) hne
  have hJX := hJ X hX
  have hJB := hJ _ (contMDiff_mlieBracket hX hJX)
  set f : ℝ → ℝ := fun t => Real.exp (-α * t) - Real.exp (-α * r ^ 2) with hfdef
  have hf : ContDiff ℝ ∞ f := ((contDiff_const.mul contDiff_id).exp).sub contDiff_const
  have hf_lt_one : ∀ t, 0 ≤ t → f t < 1 := fun t ht => by
    have h1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 := Real.exp_pos (-α * r ^ 2)
    simp only [hfdef]
    linarith
  have hf_neg : ∀ t, r ^ 2 < t → f t < 0 := fun t ht => by
    have h1 : Real.exp (-α * t) < Real.exp (-α * r ^ 2) := Real.exp_lt_exp.mpr (by nlinarith)
    simp only [hfdef]
    linarith
  set h : M → ℝ := fun x => f (‖φ x - c‖ ^ 2) with hhdef
  have hN' : ∀ᶠ p in 𝓝 z, p ∈ φ.target ∧ 0 < leviForm J h X (φ.symm p) :=
    (hT.eventually_mem hzT).and
      ((continuousAt_extChartAt_symm'' hzT).eventually (hpos (Real.exp (-α * r ^ 2))))
  obtain ⟨δ', hδ', hδN⟩ := Metric.eventually_nhds_iff_ball.mp hN'
  set δ := δ' / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hcbδ : Metric.closedBall z δ ⊆ Metric.ball z δ' :=
    Metric.closedBall_subset_ball (by linarith)
  have hcbT : Metric.closedBall z δ ⊆ φ.target := fun p hp => (hδN p (hcbδ hp)).1
  -- the maximum is strictly below `u y₀` on the part of the sphere inside the ball around `c`
  obtain ⟨η, hη, hηle⟩ : ∃ η > 0, ∀ p ∈ Metric.sphere z δ ∩ Metric.closedBall c r,
      u (φ.symm p) ≤ u y₀ - η := by
    have hC₁ : IsCompact (Metric.sphere z δ ∩ Metric.closedBall c r) :=
      (isCompact_sphere z δ).inter_right Metric.isClosed_closedBall
    rcases (Metric.sphere z δ ∩ Metric.closedBall c r).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact absurd hp (Set.notMem_empty p)⟩
    · obtain ⟨p₁, hp₁, hmaxp₁⟩ := hC₁.exists_isMaxOn hne
        (hũcont.mono fun p hp => hcbT (Metric.sphere_subset_closedBall hp.1))
      have h1 : u (φ.symm p₁) < u y₀ := hB p₁ hp₁.2 fun h => by
        have h2 := hp₁.1
        rw [h, Metric.mem_sphere, dist_self] at h2
        exact hδ.ne h2
      refine ⟨u y₀ - u (φ.symm p₁), by linarith, fun p hp => ?_⟩
      have h3 : u (φ.symm p) ≤ u (φ.symm p₁) := hmaxp₁ hp
      linarith
  set ε := η / 2 with hεdef
  have hε : 0 < ε := by positivity
  set w : M → ℝ := fun y => u y + ε * h y with hwdef
  have hwval : ∀ p ∈ φ.target, w (φ.symm p) = u (φ.symm p) + ε * f (‖p - c‖ ^ 2) := fun p hp => by
    simp only [hwdef, hhdef, φ.right_inv hp]
  have hwcont : ContinuousOn (fun p => w (φ.symm p)) (Metric.closedBall z δ) := by
    have h1 : ContinuousOn (fun p : E => u (φ.symm p) + ε * f (‖p - c‖ ^ 2))
        (Metric.closedBall z δ) :=
      (hũcont.mono hcbT).add (continuousOn_const.mul
        (hf.continuous.comp_continuousOn (by fun_prop)))
    exact h1.congr fun p hp => hwval p (hcbT hp)
  obtain ⟨q', hq', hq'max⟩ := (isCompact_closedBall z δ).exists_isMaxOn
    ⟨z, Metric.mem_closedBall_self hδ.le⟩ hwcont
  have hwz : w (φ.symm z) = u y₀ := by
    rw [hwval z hzT, ← dist_eq_norm, hzc]
    simp only [hfdef, sub_self, mul_zero, add_zero]
    exact hzm
  have hge : u y₀ ≤ w (φ.symm q') := by
    rw [← hwz]
    exact hq'max (Metric.mem_closedBall_self hδ.le)
  have hq'ball : q' ∈ Metric.ball z δ := by
    by_contra hnot
    have hsph : dist q' z = δ :=
      le_antisymm (Metric.mem_closedBall.mp hq') (not_lt.mp hnot)
    rw [hwval q' (hcbT hq')] at hge
    rcases le_or_gt (dist q' c) r with hle | hgt
    · have h1 := hηle q' ⟨hsph, hle⟩
      have h2 : ε * f (‖q' - c‖ ^ 2) < ε :=
        mul_lt_of_lt_one_right hε (hf_lt_one (‖q' - c‖ ^ 2) (sq_nonneg _))
      linarith
    · have h2 : ε * f (‖q' - c‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hε (hf_neg (‖q' - c‖ ^ 2) (by
          rw [← dist_eq_norm]
          exact pow_lt_pow_left₀ hgt hr.le two_ne_zero))
      have h1 := hmax (φ.symm q')
      linarith
  -- the interior maximum contradicts the positivity of the Levi form of the barrier
  have hqsrc : φ.symm q' ∈ φ.source := φ.map_target (hcbT hq')
  have hφq : φ (φ.symm q') = q' := φ.right_inv (hcbT hq')
  have hlocmax : IsLocalMax w (φ.symm q') := by
    have hnbq : φ.source ∩ φ ⁻¹' Metric.ball z δ ∈ 𝓝 (φ.symm q') :=
      ((continuousOn_extChartAt y₀).isOpen_inter_preimage hsrc Metric.isOpen_ball).mem_nhds
        ⟨hqsrc, by rw [Set.mem_preimage, hφq]; exact hq'ball⟩
    filter_upwards [hnbq] with y hy
    have h1 : w (φ.symm (φ y)) ≤ w (φ.symm q') := hq'max (Metric.ball_subset_closedBall hy.2)
    rwa [φ.left_inv hy.1] at h1
  have hhq : ContMDiffAt I 𝓘(ℝ) ∞ h (φ.symm q') :=
    hf.contMDiff.contMDiffAt.comp _ (contMDiffAt_normSq_extChartAt_sub y₀ c hqsrc)
  have hwq : ContMDiffAt I 𝓘(ℝ) ∞ w (φ.symm q') := (hu _).add (contMDiffAt_const.mul hhq)
  have h1 := leviForm_nonpos_of_isLocalMax (J := J) hlocmax hwq (hX _) (hJX _) (hJB _)
  rw [hwdef, leviForm_add_const_mul ε (hu _) hhq (hX _) (hJX _), hL X hX, zero_add] at h1
  have h2 := (hδN q' (hcbδ hq')).2
  nlinarith [mul_pos hε h2]

/-- The strong maximum principle: on a connected manifold a smooth function whose Levi form
vanishes on all smooth vector fields and which attains its maximum is constant. -/
theorem eq_of_leviForm_eq_zero_of_forall_le [PreconnectedSpace M]
    (hJ : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x => J x (X x)))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hL : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → ∀ x, leviForm J u X x = 0)
    {p : M} (hmax : ∀ x, u x ≤ u p) (x : M) : u x = u p := by
  have hopen : IsOpen {x | u x = u p} := isOpen_iff_mem_nhds.mpr fun y hy => by
    have hy' : u y = u p := hy
    have h1 := mem_nhds_of_leviForm_eq_zero hJ hu hL (y₀ := y) fun x => by
      rw [hy']
      exact hmax x
    rwa [hy'] at h1
  have hclosed : IsClosed {x | u x = u p} := isClosed_eq hu.continuous continuous_const
  have h := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p, rfl⟩
  exact (Set.eq_univ_iff_forall.mp h) x

/-- On a compact connected manifold a smooth function whose Levi form vanishes on all smooth
vector fields is constant. -/
theorem exists_eq_const_of_leviForm_eq_zero [CompactSpace M] [PreconnectedSpace M]
    (hJ : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x => J x (X x)))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hL : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → ∀ x, leviForm J u X x = 0) :
    ∃ a : ℝ, ∀ x, u x = a := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun x => isEmptyElim x⟩
  · obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.continuousOn
    exact ⟨u p, eq_of_leviForm_eq_zero_of_forall_le hJ hu hL fun x => hp (Set.mem_univ x)⟩

end Manifold

end MaximumPrinciple

end
