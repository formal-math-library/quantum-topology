/-
The frame of a crossing of two curves on a Heegaard surface of the three-sphere.
-/
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The frame of a crossing in the three-sphere

A crossing of two simple closed curves on a Heegaard surface of the oriented three-sphere comes
with a chart which straightens the two handlebodies and the two curves.  When the two curves
have velocities at the crossing, read in `ℝ⁴`, the derivatives of the chart along the first two
axes are non-negative multiples of these velocities, the second one after the sign of the
crossing; so the position vector, the two velocities and the derivative along the third axis,
which points from the lower to the upper handlebody, form a positive frame of `ℝ⁴`.

## Main results

* `Manifold3.deriv_eq_smul_of_comp`: a differentiable path which runs along a curve with a
  non-zero velocity has a velocity proportional to that of the curve.
* `Manifold3.hasDerivAt_euclidean_of_forall`: a path in a Euclidean space is differentiable as
  soon as its coordinates are.
* `Manifold3.IsHeegaardCrossing.exists_frame_of_sphere`: the positive frame of a crossing in the
  three-sphere.
* `Manifold3.IsHeegaardCrossing.pos_of_clifford`, `Manifold3.IsHeegaardCrossing.pos_of_equator`:
  on the Clifford torus with its two angles, and on the equatorial sphere with its stereographic
  coordinate, two curves which cross with sign `ε` have velocities `(x, y)` and `(x', y')`, in
  these coordinates, with `ε (x y' - x' y) > 0`.
* `Manifold3.hasDerivAt_stereographic`: the velocity of a path on the equatorial sphere given
  by its stereographic coordinate.
* `Manifold3.eventually_eq_chartAt_symm`: a continuous closed curve on a charted space is,
  near a parameter, the image of its chart coordinate under the inverse of the chart.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric

namespace Manifold3

/-- Let the path `γ` run along the curve `Γ`: `γ x = Γ (T x)` for a function `T` which is
continuous at `0`, vanishes only there and has the sign of `κ x`.  If `γ` and `Γ` are
differentiable at `0` and the velocity `g` of `Γ` is not zero, the velocity of `γ` is `l g` for
a number `l` with `κ l ≥ 0`. -/
theorem deriv_eq_smul_of_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ Γ : ℝ → F} {T : ℝ → ℝ} {d g : F} {κ : ℝ}
    (hγ : HasDerivAt γ d 0) (hΓ : HasDerivAt Γ g 0) (hg : g ≠ 0)
    (hT : ContinuousAt T 0) (hT0 : T 0 = 0) (hTinj : ∀ x, T x = 0 → x = 0)
    (hsign : ∀ x, 0 ≤ κ * x * T x) (h : ∀ x, γ x = Γ (T x)) :
    ∃ l : ℝ, 0 ≤ κ * l ∧ d = l • g := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ g (norm_ne_zero_iff.2 hg)
  have hℓg : ℓ g ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hg
  -- `T` tends to `0` through non-zero values
  have hTt : Tendsto T (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := hT.tendsto
      rw [hT0] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun h0 => hx (hTinj x h0)
  have hA : Tendsto (fun x => slope Γ 0 (T x)) (𝓝[≠] 0) (𝓝 g) :=
    (hasDerivAt_iff_tendsto_slope.1 hΓ).comp hTt
  have hB : Tendsto (slope γ 0) (𝓝[≠] 0) (𝓝 d) := hasDerivAt_iff_tendsto_slope.1 hγ
  have hslope : ∀ x, x ≠ 0 → slope γ 0 x = (T x / x) • slope Γ 0 (T x) := by
    intro x hx
    have hTx : T x ≠ 0 := fun h0 => hx (hTinj x h0)
    rw [slope_def_module, slope_def_module, h x, h 0, hT0, sub_zero, sub_zero, smul_smul]
    congr 1
    field_simp
  -- the ratio `T x / x` converges
  have hr : Tendsto (fun x => T x / x) (𝓝[≠] 0) (𝓝 (ℓ d / ℓ g)) := by
    have h1 : Tendsto (fun x => ℓ (slope γ 0 x) / ℓ (slope Γ 0 (T x))) (𝓝[≠] 0)
        (𝓝 (ℓ d / ℓ g)) :=
      ((ℓ.continuous.tendsto d).comp hB).div ((ℓ.continuous.tendsto g).comp hA) hℓg
    refine h1.congr' ?_
    have hne : ∀ᶠ x in 𝓝[≠] 0, ℓ (slope Γ 0 (T x)) ≠ 0 :=
      ((ℓ.continuous.tendsto g).comp hA).eventually_ne hℓg
    filter_upwards [hne, self_mem_nhdsWithin] with x hx hx0
    rw [hslope x hx0, map_smul, smul_eq_mul, mul_div_assoc, div_self hx, mul_one]
  refine ⟨ℓ d / ℓ g, ?_, ?_⟩
  · refine ge_of_tendsto (hr.const_mul κ) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    have e : κ * (T x / x) = κ * x * T x / x ^ 2 := by
      field_simp
    rw [e]
    exact div_nonneg (hsign x) (sq_nonneg x)
  · have h2 : Tendsto (slope γ 0) (𝓝[≠] 0) (𝓝 ((ℓ d / ℓ g) • g)) := by
      refine (hr.smul hA).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hslope x hx).symm
    exact tendsto_nhds_unique hB h2

/-- A path in a Euclidean space is differentiable at a point, with a given velocity, as soon as
each of its coordinates is differentiable there with the coordinate of the velocity as its
derivative. -/
theorem hasDerivAt_euclidean_of_forall {n : ℕ} {Γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {θ : ℝ} (h : ∀ i, HasDerivAt (fun t => Γ t i) (g i) θ) :
    HasDerivAt Γ g θ := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have e : PiLp.proj 2 (fun _ : Fin n => ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ g =
      ContinuousLinearMap.toSpanSingleton ℝ (g i) := by
    ext
    simp
  rw [e]
  exact hasDerivAt_iff_hasFDerivAt.1 (h i)

/-- **The frame of a crossing in the three-sphere.** Let the simple closed curves `a` and `b`
cross with sign `ε` at the point `a s = b t` of the Heegaard surface of a splitting `(H₁, H₂)`
of the three-sphere with its standard orientation.  Let `F` be a function on `ℝ⁴`,
differentiable at the crossing, which is `≤ 0` on `H₁` and `≥ 0` on `H₂`, and let the curves
have the non-zero velocities `g` and `g'` at the crossing, read in `ℝ⁴`.  Then there are numbers
`l, l' ≥ 0` and a vector `D`, on which the derivative of `F` is `≥ 0`, such that the position
vector of the crossing, `l g`, `ε l' g'` and `D` form a positive frame of `ℝ⁴`. -/
theorem IsHeegaardCrossing.exists_frame_of_sphere
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s t : Circle} {ε : ℤˣ}
    (h : IsHeegaardCrossing (Manifold.sphereOrientation 3) H₁ H₂ a b s t ε)
    {F : EuclideanSpace ℝ (Fin 4) → ℝ} {F' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    (hF : HasFDerivAt F F' (a s : EuclideanSpace ℝ (Fin 4)))
    (hF₁ : ∀ p ∈ H₁, F (p : EuclideanSpace ℝ (Fin 4)) ≤ 0)
    (hF₂ : ∀ p ∈ H₂, 0 ≤ F (p : EuclideanSpace ℝ (Fin 4)))
    {g g' : EuclideanSpace ℝ (Fin 4)}
    (hg : HasDerivAt (fun θ : ℝ => (a (s * Circle.exp θ) : EuclideanSpace ℝ (Fin 4))) g 0)
    (hg0 : g ≠ 0)
    (hg' : HasDerivAt (fun θ : ℝ => (b (t * Circle.exp θ) : EuclideanSpace ℝ (Fin 4))) g' 0)
    (hg'0 : g' ≠ 0) :
    ∃ (l l' : ℝ) (D : EuclideanSpace ℝ (Fin 4)), 0 ≤ l ∧ 0 ≤ l' ∧ 0 ≤ F' D ∧
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![(a s : EuclideanSpace ℝ (Fin 4)), l • g, (((ε : ℤ) : ℝ) * l') • g', D] := by
  obtain ⟨-, ha, hb, -, -, ψ, hψs, hψi, hψo, hψa, hψb, hψ1, hψ2, hψx, hψy⟩ := h
  set Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun v => (ψ v : EuclideanSpace ℝ (Fin 4)) with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Ψ :=
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (m := ∞) (n := 3)).comp hψs
    exact contMDiff_iff_contDiff.1 h1
  have hΨd : DifferentiableAt ℝ Ψ 0 := (hΨs.differentiable (by simp)) 0
  have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ 0 := (hψs 0).mdifferentiableAt (by simp)
  have hdet := (Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hmd).1 (hψo 0)
  -- the coordinate axes
  have hs0 : ∀ j : Fin 3, (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 :=
    fun j => by
      ext k
      simp
  have hcs : ∀ j : Fin 3,
      Continuous fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)) := by
    intro j
    have hsm : (fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3))) =
        fun z : ℝ => z • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
      funext z
      ext k
      simp
    rw [hsm]
    exact continuous_id.smul continuous_const
  have hsi : ∀ j : Fin 3, ∀ z : ℝ,
      (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)) = 0 → z = 0 := by
    intro j z hz
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) hz
    simpa using this
  have hline : ∀ j : Fin 3, HasDerivAt (fun z : ℝ => Ψ (EuclideanSpace.single j z))
      (fderiv ℝ Ψ 0 (EuclideanSpace.single j 1)) 0 := by
    intro j
    have hl : HasDerivAt (fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      have h1 := (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).hasFDerivAt
          (x := 0)).hasDerivAt
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        one_smul] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      ext k
      simp
    have hf' : HasFDerivAt Ψ (fderiv ℝ Ψ 0)
        (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
      rw [hs0]
      exact hΨd.hasFDerivAt
    exact hf'.comp_hasDerivAt (0 : ℝ) hl
  -- the first axis runs along `a`
  obtain ⟨l, hl0, hl⟩ : ∃ l : ℝ, 0 ≤ 1 * l ∧
      fderiv ℝ Ψ 0 (EuclideanSpace.single 0 1) = l • g := by
    have hx' : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ 1 * x * θ ∧
        ψ (EuclideanSpace.single 0 x) = a (s * Circle.exp θ) := fun x => by
      obtain ⟨θ, h1, h2, h3⟩ := hψx x
      exact ⟨θ, h1, by simpa using h2, by rw [← vec_eq_single_zero]; exact h3⟩
    choose T hTπ hTs hT using hx'
    have hTc : Continuous T :=
      continuous_angle_of_isEmbedding ha s (hψs.continuous.comp (hcs 0)) hTπ hT
    have hT0 : T 0 = 0 := by
      have h1 := hT 0
      rw [hs0, hψa] at h1
      have h2 : Circle.exp (T 0) = 1 := mul_eq_left.1 (ha.injective h1).symm
      have h4 := Circle.arg_exp (x := T 0) (by linarith [(abs_lt.1 (hTπ 0)).1])
        (abs_lt.1 (hTπ 0)).2.le
      rw [h2] at h4
      simpa using h4.symm
    refine deriv_eq_smul_of_comp (hline 0) hg hg0 hTc.continuousAt hT0 (fun x hx => ?_) hTs
      (fun x => ?_)
    · refine hsi 0 x (hψi ?_)
      rw [hT x, hx, Circle.exp_zero, mul_one, hψa]
    · change (ψ (EuclideanSpace.single 0 x) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hT x]
  -- the second axis runs along `b`, in the direction given by the sign
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ ((ε : ℤ) : ℝ) * m ∧
      fderiv ℝ Ψ 0 (EuclideanSpace.single 1 1) = m • g' := by
    have hy' : ∀ y : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ ((ε : ℤ) : ℝ) * y * θ ∧
        ψ (EuclideanSpace.single 1 y) = b (t * Circle.exp θ) := fun y => by
      obtain ⟨θ, h1, h2, h3⟩ := hψy y
      exact ⟨θ, h1, h2, by rw [← vec_eq_single_one]; exact h3⟩
    choose T hTπ hTs hT using hy'
    have hTc : Continuous T :=
      continuous_angle_of_isEmbedding hb t (hψs.continuous.comp (hcs 1)) hTπ hT
    have hT0 : T 0 = 0 := by
      have h1 := hT 0
      rw [hs0, hψb] at h1
      have h2 : Circle.exp (T 0) = 1 := mul_eq_left.1 (hb.injective h1).symm
      have h4 := Circle.arg_exp (x := T 0) (by linarith [(abs_lt.1 (hTπ 0)).1])
        (abs_lt.1 (hTπ 0)).2.le
      rw [h2] at h4
      simpa using h4.symm
    refine deriv_eq_smul_of_comp (hline 1) hg' hg'0 hTc.continuousAt hT0 (fun y hy => ?_) hTs
      (fun y => ?_)
    · refine hsi 1 y (hψi ?_)
      rw [hT y, hy, Circle.exp_zero, mul_one, hψb]
    · change (ψ (EuclideanSpace.single 1 y) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hT y]
  -- the third axis points from the lower to the upper handlebody
  have hD : 0 ≤ 1 * F' (fderiv ℝ Ψ 0 (EuclideanSpace.single 2 1)) := by
    have hF0 : HasFDerivAt F F' (Ψ (EuclideanSpace.single 2 (0 : ℝ))) := by
      rw [hs0]
      change HasFDerivAt F F' (ψ 0 : EuclideanSpace ℝ (Fin 4))
      rw [hψa]
      exact hF
    have hd := hF0.comp_hasDerivAt (0 : ℝ) (hline 2)
    refine mul_deriv_nonneg_of_eventually_mul_nonneg hd ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have hm1 : ψ (EuclideanSpace.single 2 (0 : ℝ)) ∈ H₁ := (hψ1 _).2 (by simp)
      have hm2 : ψ (EuclideanSpace.single 2 (0 : ℝ)) ∈ H₂ := (hψ2 _).2 (by simp)
      exact le_antisymm (hF₁ _ hm1) (hF₂ _ hm2)
    · have hv2 : (EuclideanSpace.single 2 z : EuclideanSpace ℝ (Fin 3)) 2 = z := by simp
      rcases le_total 0 z with hz | hz
      · have hm2 : ψ (EuclideanSpace.single 2 z) ∈ H₂ := (hψ2 _).2 (by rw [hv2]; exact hz)
        rw [one_mul]
        exact mul_nonneg hz (hF₂ _ hm2)
      · have hm1 : ψ (EuclideanSpace.single 2 z) ∈ H₁ := (hψ1 _).2 (by rw [hv2]; exact hz)
        rw [one_mul]
        exact mul_nonneg_of_nonpos_of_nonpos hz (hF₁ _ hm1)
  refine ⟨l, ((ε : ℤ) : ℝ) * m, fderiv ℝ Ψ 0 (EuclideanSpace.single 2 1), by simpa using hl0,
    hm0, by simpa using hD, ?_⟩
  have hεε : ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * m) = m := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hcons : (Fin.cons ((ψ 0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) (fun j : Fin 3 => fderiv ℝ (fun y =>
          ((ψ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) 0
            (EuclideanSpace.single j (1 : ℝ))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![(a s : EuclideanSpace ℝ (Fin 4)), l • g, (((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * m)) • g',
        fderiv ℝ Ψ 0 (EuclideanSpace.single 2 1)] := by
    rw [hεε, ← hl, ← hm, ← hψa]
    ext j : 1
    fin_cases j <;> rfl
  rw [← hcons]
  exact hdet

/-- A continuous closed curve on a charted space is, near a parameter `s`, the image of its
coordinate in the chart at `c s` under the inverse of that chart. -/
theorem eventually_eq_chartAt_symm {H S : Type*} [TopologicalSpace H] [TopologicalSpace S]
    [ChartedSpace H S] {c : Circle → S} (hc : Continuous c) (s : Circle) :
    ∀ᶠ θ : ℝ in 𝓝 0, c (s * Circle.exp θ) =
      (chartAt H (c s)).symm (chartAt H (c s) (c (s * Circle.exp θ))) := by
  have hcont : Continuous fun θ : ℝ => c (s * Circle.exp θ) :=
    hc.comp (continuous_const.mul Circle.exp.continuous)
  have h0 : c (s * Circle.exp 0) ∈ (chartAt H (c s)).source := by
    rw [Circle.exp_zero, mul_one]
    exact mem_chart_source H (c s)
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    ((chartAt H (c s)).open_source.mem_nhds h0)] with θ hθ
  exact ((chartAt H (c s)).left_inv hθ).symm

/-- The frame of two complex numbers: the imaginary part of `conj v * v'` is the determinant of
their real and imaginary parts. -/
theorem im_conj_mul (v v' : ℂ) :
    ((starRingEnd ℂ) v * v').im = v.re * v'.im - v'.re * v.im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A non-zero complex number has a non-zero real or imaginary part. -/
theorem re_ne_zero_or_im_ne_zero {v : ℂ} (hv : v ≠ 0) : v.re ≠ 0 ∨ v.im ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hv (Complex.ext hcon.1 hcon.2)

/-- **The sign of a crossing on the Clifford torus.** Let the unit sphere of `ℝ⁴` be split into
pieces `H₁ ⊆ {x₀² + x₁² ≤ x₂² + x₃²}` and `H₂ ⊆ {x₂² + x₃² ≤ x₀² + x₁²}`, and let the curves
`a` and `b` cross with sign `ε` at the point `r (A, B, C, D)`, where `A² + B² = C² + D² = 1`.
If the velocities of the curves there are `r (-B x, A x, -D y, C y)` and
`r (-B x', A x', -D y', C y')`, not zero, then `ε (x y' - x' y) > 0`. -/
theorem IsHeegaardCrossing.pos_of_clifford
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s t : Circle} {ε : ℤˣ}
    (h : IsHeegaardCrossing (Manifold.sphereOrientation 3) H₁ H₂ a b s t ε)
    (h₁ : ∀ p ∈ H₁, (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
    (h₂ : ∀ p ∈ H₂, (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2)
    {A B C D r x y x' y' : ℝ} (hr : 0 < r) (hAB : A ^ 2 + B ^ 2 = 1) (hCD : C ^ 2 + D ^ 2 = 1)
    (hp : (a s : EuclideanSpace ℝ (Fin 4)) = !₂[r * A, r * B, r * C, r * D])
    (hg : HasDerivAt (fun θ : ℝ => (a (s * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[r * (-B * x), r * (A * x), r * (-D * y), r * (C * y)] 0)
    (hg' : HasDerivAt (fun θ : ℝ => (b (t * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[r * (-B * x'), r * (A * x'), r * (-D * y'), r * (C * y')] 0)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hxy' : x' ≠ 0 ∨ y' ≠ 0) :
    0 < ((ε : ℤ) : ℝ) * (x * y' - x' * y) := by
  -- the velocities are not zero
  have hne : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      (!₂[r * (-B * x), r * (A * x), r * (-D * y), r * (C * y)] : EuclideanSpace ℝ (Fin 4)) ≠
        0 := by
    intro x y hxy h0
    have e0 : r * (-B * x) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h0
    have e1 : r * (A * x) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) h0
    have e2 : r * (-D * y) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h0
    have e3 : r * (C * y) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) h0
    have f0 := (mul_eq_zero.1 e0).resolve_left hr.ne'
    have f1 := (mul_eq_zero.1 e1).resolve_left hr.ne'
    have f2 := (mul_eq_zero.1 e2).resolve_left hr.ne'
    have f3 := (mul_eq_zero.1 e3).resolve_left hr.ne'
    have hx : x = 0 := by linear_combination (-x) * hAB + A * f1 - B * f0
    have hy : y = 0 := by linear_combination (-y) * hCD + C * f3 - D * f2
    exact hxy.elim (fun h => h hx) fun h => h hy
  have hproj : ∀ i : Fin 4, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) => w i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (a s : EuclideanSpace ℝ (Fin 4)) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have hF := ((((hproj 0).pow 2).add ((hproj 1).pow 2)).sub ((hproj 2).pow 2)).sub
    ((hproj 3).pow 2)
  obtain ⟨l, l', Dv, hl, hl', hD, hdet⟩ := h.exists_frame_of_sphere hF
    (fun p hp => by
      have := h₁ p hp
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith)
    (fun p hp => by
      have := h₂ p hp
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith) hg (hne x y hxy) hg' (hne x' y' hxy')
  rw [det_basisFun_fin_four, hp] at hdet
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hdet
  have hD' : 0 ≤ 2 * r * (A * Dv 0 + B * Dv 1 - C * Dv 2 - D * Dv 3) := by
    refine hD.trans_eq ?_
    simp only [sub_apply, add_apply, smul_apply, PiLp.proj_apply, hp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  have hK : 0 ≤ l * l' * (r ^ 2 / 2) * (2 * r * (A * Dv 0 + B * Dv 1 - C * Dv 2 - D * Dv 3)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hl hl') (by positivity)) hD'
  refine pos_of_mul_pos_right (lt_of_lt_of_eq hdet ?_) hK
  linear_combination (l * (((ε : ℤ) : ℝ) * l') * r ^ 3 * (x * y' - x' * y) *
      (A * Dv 0 + B * Dv 1)) * hCD -
    (l * (((ε : ℤ) : ℝ) * l') * r ^ 3 * (x * y' - x' * y) * (C * Dv 2 + D * Dv 3)) * hAB

/-- The velocity of a path on the equatorial sphere given by its stereographic coordinate
`X + i Y` (`σ = 1`) or by the inverse coordinate (`σ = -1`): the derivative of
`(σ (X² + Y² - 1), 0, 2 X, 2 σ Y) / (X² + Y² + 1)` along a differentiable path `(X, Y)`. -/
theorem hasDerivAt_stereographic {Xf Yf : ℝ → ℝ} {x y : ℝ} (σ : ℝ) (hX : HasDerivAt Xf x 0)
    (hY : HasDerivAt Yf y 0) :
    HasDerivAt (fun θ : ℝ => (!₂[σ * (Xf θ ^ 2 + Yf θ ^ 2 - 1) / (Xf θ ^ 2 + Yf θ ^ 2 + 1), 0,
        2 * Xf θ / (Xf θ ^ 2 + Yf θ ^ 2 + 1), σ * (2 * Yf θ) / (Xf θ ^ 2 + Yf θ ^ 2 + 1)] :
        EuclideanSpace ℝ (Fin 4)))
      !₂[σ * (4 * (Xf 0 * x + Yf 0 * y)) / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) ^ 2, 0,
        2 * x / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) -
          4 * Xf 0 * (Xf 0 * x + Yf 0 * y) / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) ^ 2,
        σ * (2 * y / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) -
          4 * Yf 0 * (Xf 0 * x + Yf 0 * y) / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) ^ 2)] 0 := by
  have hN0 : Xf 0 ^ 2 + Yf 0 ^ 2 + 1 ≠ 0 := by positivity
  have hS : HasDerivAt (fun θ => Xf θ ^ 2 + Yf θ ^ 2) (2 * Xf 0 * x + 2 * Yf 0 * y) 0 := by
    refine ((hX.pow 2).add (hY.pow 2)).congr_deriv ?_
    simp
  have hN : HasDerivAt (fun θ => Xf θ ^ 2 + Yf θ ^ 2 + 1) (2 * Xf 0 * x + 2 * Yf 0 * y) 0 :=
    hS.add_const 1
  refine hasDerivAt_euclidean_of_forall fun i => ?_
  fin_cases i
  · exact ((((hS.sub_const 1).const_mul σ).div hN hN0).congr_deriv (by field_simp; ring) :
      HasDerivAt (fun θ => σ * (Xf θ ^ 2 + Yf θ ^ 2 - 1) / (Xf θ ^ 2 + Yf θ ^ 2 + 1))
        (σ * (4 * (Xf 0 * x + Yf 0 * y)) / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) ^ 2) 0)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact (((hX.const_mul 2).div hN hN0).congr_deriv (by field_simp; ring) :
      HasDerivAt (fun θ => 2 * Xf θ / (Xf θ ^ 2 + Yf θ ^ 2 + 1))
        (2 * x / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) -
          4 * Xf 0 * (Xf 0 * x + Yf 0 * y) / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) ^ 2) 0)
  · exact ((((hY.const_mul 2).const_mul σ).div hN hN0).congr_deriv (by field_simp; ring) :
      HasDerivAt (fun θ => σ * (2 * Yf θ) / (Xf θ ^ 2 + Yf θ ^ 2 + 1))
        (σ * (2 * y / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) -
          4 * Yf 0 * (Xf 0 * x + Yf 0 * y) / (Xf 0 ^ 2 + Yf 0 ^ 2 + 1) ^ 2)) 0)

/-- **The sign of a crossing on the equatorial sphere.** Let the unit sphere of `ℝ⁴` be split
into pieces `H₁ ⊆ {0 ≤ x₁}` and `H₂ ⊆ {x₁ ≤ 0}`, and let the curves `a` and `b` cross with sign
`ε` at the point `(σ (X² + Y² - 1), 0, 2 X, 2 σ Y) / (X² + Y² + 1)` with `σ = ± 1`: the point of
the equatorial sphere with the stereographic coordinate `X + i Y` when `σ = 1`, and with the
inverse coordinate `X + i Y` when `σ = -1`.  If the velocities of the curves there are the
derivatives of this parametrisation along `(x, y)` and along `(x', y')`, not zero, then
`ε (x y' - x' y) > 0`. -/
theorem IsHeegaardCrossing.pos_of_equator
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s t : Circle} {ε : ℤˣ}
    (h : IsHeegaardCrossing (Manifold.sphereOrientation 3) H₁ H₂ a b s t ε)
    (h₁ : ∀ p ∈ H₁, 0 ≤ (p : EuclideanSpace ℝ (Fin 4)) 1)
    (h₂ : ∀ p ∈ H₂, (p : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0)
    {σ X Y x y x' y' : ℝ} (hσ : σ ^ 2 = 1)
    (hp : (a s : EuclideanSpace ℝ (Fin 4)) =
      !₂[σ * (X ^ 2 + Y ^ 2 - 1) / (X ^ 2 + Y ^ 2 + 1), 0, 2 * X / (X ^ 2 + Y ^ 2 + 1),
        σ * (2 * Y) / (X ^ 2 + Y ^ 2 + 1)])
    (hg : HasDerivAt (fun θ : ℝ => (a (s * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[σ * (4 * (X * x + Y * y)) / (X ^ 2 + Y ^ 2 + 1) ^ 2, 0,
        2 * x / (X ^ 2 + Y ^ 2 + 1) - 4 * X * (X * x + Y * y) / (X ^ 2 + Y ^ 2 + 1) ^ 2,
        σ * (2 * y / (X ^ 2 + Y ^ 2 + 1) - 4 * Y * (X * x + Y * y) / (X ^ 2 + Y ^ 2 + 1) ^ 2)]
      0)
    (hg' : HasDerivAt (fun θ : ℝ => (b (t * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[σ * (4 * (X * x' + Y * y')) / (X ^ 2 + Y ^ 2 + 1) ^ 2, 0,
        2 * x' / (X ^ 2 + Y ^ 2 + 1) - 4 * X * (X * x' + Y * y') / (X ^ 2 + Y ^ 2 + 1) ^ 2,
        σ * (2 * y' / (X ^ 2 + Y ^ 2 + 1) -
          4 * Y * (X * x' + Y * y') / (X ^ 2 + Y ^ 2 + 1) ^ 2)] 0)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hxy' : x' ≠ 0 ∨ y' ≠ 0) :
    0 < ((ε : ℤ) : ℝ) * (x * y' - x' * y) := by
  have hN : (0 : ℝ) < X ^ 2 + Y ^ 2 + 1 := by positivity
  have hσ0 : σ ≠ 0 := fun h0 => by
    rw [h0] at hσ
    norm_num at hσ
  -- the velocities are not zero
  have hne : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      (!₂[σ * (4 * (X * x + Y * y)) / (X ^ 2 + Y ^ 2 + 1) ^ 2, 0,
        2 * x / (X ^ 2 + Y ^ 2 + 1) - 4 * X * (X * x + Y * y) / (X ^ 2 + Y ^ 2 + 1) ^ 2,
        σ * (2 * y / (X ^ 2 + Y ^ 2 + 1) - 4 * Y * (X * x + Y * y) / (X ^ 2 + Y ^ 2 + 1) ^ 2)] :
        EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro x y hxy h0
    have e0 : σ * (4 * (X * x + Y * y)) / (X ^ 2 + Y ^ 2 + 1) ^ 2 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h0
    have e2 : 2 * x / (X ^ 2 + Y ^ 2 + 1) -
        4 * X * (X * x + Y * y) / (X ^ 2 + Y ^ 2 + 1) ^ 2 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h0
    have e3 : σ * (2 * y / (X ^ 2 + Y ^ 2 + 1) -
        4 * Y * (X * x + Y * y) / (X ^ 2 + Y ^ 2 + 1) ^ 2) = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) h0
    have hn : X * x + Y * y = 0 := by
      rcases div_eq_zero_iff.1 e0 with e | e
      · have := (mul_eq_zero.1 e).resolve_left hσ0
        linarith
      · exact absurd e (by positivity)
    rw [hn, mul_zero, zero_div, sub_zero] at e2
    have e3' := (mul_eq_zero.1 e3).resolve_left hσ0
    rw [hn, mul_zero, zero_div, sub_zero] at e3'
    have hx : x = 0 := by
      rcases div_eq_zero_iff.1 e2 with e | e
      · linarith
      · exact absurd e hN.ne'
    have hy : y = 0 := by
      rcases div_eq_zero_iff.1 e3' with e | e
      · linarith
      · exact absurd e hN.ne'
    exact hxy.elim (fun h => h hx) fun h => h hy
  have hF : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) => -w 1)
      (-(EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
      (a s : EuclideanSpace ℝ (Fin 4)) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.neg
  obtain ⟨l, l', Dv, hl, hl', hD, hdet⟩ := h.exists_frame_of_sphere hF
    (fun p hp => neg_nonpos.2 (h₁ p hp)) (fun p hp => neg_nonneg.2 (h₂ p hp)) hg (hne x y hxy)
    hg' (hne x' y' hxy')
  rw [det_basisFun_fin_four, hp] at hdet
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hdet
  have hD' : 0 ≤ -Dv 1 := hD
  have hK : 0 ≤ σ ^ 2 * (l * l' * (4 / (X ^ 2 + Y ^ 2 + 1) ^ 2) * -Dv 1) :=
    mul_nonneg (sq_nonneg σ)
      (mul_nonneg (mul_nonneg (mul_nonneg hl hl') (by positivity)) hD')
  refine pos_of_mul_pos_right (lt_of_lt_of_eq hdet ?_) hK
  field_simp
  ring

end Manifold3
