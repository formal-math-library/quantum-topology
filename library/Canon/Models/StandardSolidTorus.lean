import Canon.Skein.HonestTriple
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

noncomputable section

open Set Real unitInterval
open scoped Manifold ContDiff

namespace StandardSolidTorus

/-- The map `(x, y, z) ↦ ((2 - y/8) sin (x/8), -(2 - y/8) cos (x/8), z/8)` of `ℝ³`: a piece of
the round solid torus of core radius `2` about the `z`-axis, `x` running along the core.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def tubeMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((2 - p.2.1 / 8) * Real.sin (p.1 / 8), -((2 - p.2.1 / 8) * Real.cos (p.1 / 8)), p.2.2 / 8)

/-- The open set `|x| < 8, |y| < 8` of `ℝ³`, a neighbourhood of the cube on which `tubeMap` is
injective with invertible derivative.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def tubeDomain : Set (ℝ × ℝ × ℝ) := {p | |p.1| < 8 ∧ |p.2.1| < 8}

/-- `tubeDomain` is open.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem isOpen_tubeDomain : IsOpen tubeDomain :=
  (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)

/-- The cube `[-1,1]³` lies in `tubeDomain`.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem mem_tubeDomain (q : Canon.Skein.StandardBall) :
    ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) ∈ tubeDomain :=
  ⟨(abs_le.2 ⟨q.1.2.1, q.1.2.2⟩).trans_lt (by norm_num),
    (abs_le.2 ⟨q.2.1.2.1, q.2.1.2.2⟩).trans_lt (by norm_num)⟩

/-- `tubeMap` is smooth.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem contDiff_tubeMap : ContDiff ℝ ∞ tubeMap := by
  unfold tubeMap
  fun_prop

/-- `tubeMap` is injective on `tubeDomain`: the radius `2 - y/8` is positive there, and the angle
`x/8` lies in `(-π/2, π/2)`, where the sine is injective.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem injOn_tubeMap : InjOn tubeMap tubeDomain := by
  rintro ⟨x, y, z⟩ ⟨hx, hy⟩ ⟨x', y', z'⟩ ⟨hx', hy'⟩ h
  simp only [tubeMap, Prod.mk.injEq] at h hx hy hx' hy'
  obtain ⟨h1, h2, h3⟩ := h
  have h2' := neg_inj.1 h2
  have hr : 0 < 2 - y / 8 := by linarith [(abs_lt.1 hy).2]
  have hr' : 0 < 2 - y' / 8 := by linarith [(abs_lt.1 hy').2]
  have e := sin_sq_add_cos_sq (x / 8)
  have e' := sin_sq_add_cos_sq (x' / 8)
  have hsq : (2 - y / 8) ^ 2 = (2 - y' / 8) ^ 2 := by
    calc (2 - y / 8) ^ 2
        = ((2 - y / 8) * Real.sin (x / 8)) ^ 2 + ((2 - y / 8) * Real.cos (x / 8)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e, mul_one]
      _ = ((2 - y' / 8) * Real.sin (x' / 8)) ^ 2 + ((2 - y' / 8) * Real.cos (x' / 8)) ^ 2 := by
          rw [h1, h2']
      _ = (2 - y' / 8) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e', mul_one]
  have hρ : 2 - y / 8 = 2 - y' / 8 := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 hsq
  have hyy : y = y' := by linarith
  subst hyy
  have hs : Real.sin (x / 8) = Real.sin (x' / 8) := mul_left_cancel₀ hr.ne' h1
  have hpi := Real.two_le_pi
  have hb : ∀ t : ℝ, |t| < 8 → t / 8 ∈ Icc (-(π / 2)) (π / 2) := fun t ht =>
    ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  have hxx : x / 8 = x' / 8 := Real.injOn_sin (hb x hx) (hb x' hx') hs
  exact Prod.ext (show x = x' by linarith) (Prod.ext rfl (show z = z' by linarith))

/-- The first coordinate `(x, y, z) ↦ x` of `ℝ³`, a continuous linear form.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def cx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- The second coordinate `(x, y, z) ↦ y` of `ℝ³`, a continuous linear form.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def cy : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The third coordinate `(x, y, z) ↦ z` of `ℝ³`, a continuous linear form.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def cz : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The derivative of `tubeMap` at `p`: with `ρ = 2 - y/8`, `c = cos (x/8)`, `s = sin (x/8)`,
`(a, b, d) ↦ (ρ c a/8 - s b/8, ρ s a/8 + c b/8, d/8)`.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def tubeDeriv (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (((2 - p.2.1 / 8) * Real.cos (p.1 / 8) / 8) • cx - (Real.sin (p.1 / 8) / 8) • cy).prod
    ((((2 - p.2.1 / 8) * Real.sin (p.1 / 8) / 8) • cx + (Real.cos (p.1 / 8) / 8) • cy).prod
      ((1 / 8 : ℝ) • cz))

/-- `tubeMap` has derivative `tubeDeriv p` at `p`.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem hasFDerivAt_tubeMap (p : ℝ × ℝ × ℝ) : HasFDerivAt tubeMap (tubeDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1 / 8) ((1 / 8 : ℝ) • cx) p :=
    ((1 / 8 : ℝ) • cx).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [cx]; ring)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1 / 8) ((1 / 8 : ℝ) • cy) p :=
    ((1 / 8 : ℝ) • cy).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [cy]; ring)
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2 / 8) ((1 / 8 : ℝ) • cz) p :=
    ((1 / 8 : ℝ) • cz).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [cz]; ring)
  have hs := h1.sin
  have hc := h1.cos
  have hρ := h2.const_sub 2
  have key := (hρ.mul hs).prodMk ((hρ.mul hc).neg.prodMk h3)
  refine key.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [tubeDeriv, cx, cy, cz] <;> ring

/-- The determinant of `tubeDeriv p` is `(2 - y/8)/512`.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem det_tubeDeriv (p : ℝ × ℝ × ℝ) :
    LinearMap.det ((tubeDeriv p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = (2 - p.2.1 / 8) / 512 := by
  set ρ := 2 - p.2.1 / 8
  set c := Real.cos (p.1 / 8)
  set s := Real.sin (p.1 / 8)
  have key : ((tubeDeriv p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
      (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : (ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ
        (LinearMap.prodMap
          (((ρ * c / 8) • LinearMap.fst ℝ ℝ ℝ - (s / 8) • LinearMap.snd ℝ ℝ ℝ).prod
            ((ρ * s / 8) • LinearMap.fst ℝ ℝ ℝ + (c / 8) • LinearMap.snd ℝ ℝ ℝ))
          ((1 / 8 : ℝ) • LinearMap.id)) ∘ₗ
        ((LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm : ℝ × ℝ × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ) := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, b, d⟩ := v
    simp [tubeDeriv, cx, cy, cz, ρ, c, s]
    refine ⟨?_, ?_, ?_⟩ <;> rfl
  rw [key, LinearMap.det_conj, LinearMap.det_prodMap, ← LinearMap.det_toMatrix
    (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  have e := sin_sq_add_cos_sq (p.1 / 8)
  simp [LinearMap.toMatrix_apply]
  linear_combination (ρ / 512) * e

/-- `tubeDeriv p` is invertible where `2 - y/8 ≠ 0`: the continuous linear automorphism of `ℝ³`
that it is.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def tubeDerivEquiv (p : ℝ × ℝ × ℝ) (hp : 2 - p.2.1 / 8 ≠ 0) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (LinearMap.equivOfDetNeZero _ (by rw [det_tubeDeriv]; exact div_ne_zero hp (by norm_num))
    ).toContinuousLinearEquiv

/-- The restriction of `tubeMap` to the cube `[-1,1]³`.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def tubeChart : C(SkeinCube, ℝ × ℝ × ℝ) :=
  ⟨fun q => tubeMap q.1, contDiff_tubeMap.continuous.comp continuous_subtype_val⟩

/-- `tubeChart` is an oriented cube chart of `ℝ³` with its standard orientation: `tubeMap` is
smooth and injective on `tubeDomain`, and its derivative has determinant `(2 - y/8)/512 > 0`.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem tubeChart_mem_orientedCharts :
    tubeChart ∈ SkeinCube.orientedCharts Canon.Skein.HonestPort.stdOrientation := by
  refine ⟨inferInstance, tubeDomain, tubeMap, isOpen_tubeDomain, mem_tubeDomain,
    (contMDiff_iff_contDiff.2 contDiff_tubeMap).contMDiffOn, injOn_tubeMap, fun p hp => ?_,
    fun q => rfl⟩
  have hpos : 0 < 2 - p.2.1 / 8 := by linarith [(abs_lt.1 hp.2).2]
  refine ⟨tubeDerivEquiv p hpos.ne', ?_, ?_⟩
  · simp only [Canon.Skein.HonestPort.extChartAt_R3_apply]
    rw [(hasFDerivAt_tubeMap p).fderiv]
    rfl
  · have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
      rw [Fintype.card_fin]
      exact (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3).symm
    change Orientation.map (Fin 3) (tubeDerivEquiv p hpos.ne').toLinearEquiv
        Canon.Skein.StandardBall.orientation =
      Orientation.reindex ℝ (ℝ × ℝ × ℝ) (finCongr Canon.Skein.HonestPort.finrank_R3)
        (Orientation.reindex ℝ (ℝ × ℝ × ℝ) (finCongr Canon.Skein.HonestPort.finrank_R3).symm
          Canon.Skein.StandardBall.orientation)
    rw [Canon.Skein.HonestPort.orientation_reindex_reindex_symm,
      Orientation.map_eq_iff_det_pos _ _ hcard]
    change 0 < LinearMap.det ((tubeDeriv p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    rw [det_tubeDeriv]
    positivity

/-- The thickened annulus `(θ, s, u) ↦ ((5/2 - s) Im θ, -(5/2 - s) Re θ, u - 1/2)` of `ℝ³`: the
round solid torus of core radius `2` about the `z`-axis, its core the circle `s = u = 1/2`.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def torusFun : C(Circle × I × I, ℝ × ℝ × ℝ) :=
  ⟨fun p => ((5 / 2 - (p.2.1 : ℝ)) * (p.1 : ℂ).im, -((5 / 2 - (p.2.1 : ℝ)) * (p.1 : ℂ).re),
    (p.2.2 : ℝ) - 1 / 2), by fun_prop⟩

/-- `torusFun` is injective: the radius `5/2 - s` is positive, and `θ` is read off the direction.
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
theorem torusFun_injective : Function.Injective torusFun := by
  rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
  simp only [torusFun, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h2' := neg_inj.1 h2
  have hr : 0 < 5 / 2 - (s : ℝ) := by linarith [s.2.2]
  have hr' : 0 < 5 / 2 - (s' : ℝ) := by linarith [s'.2.2]
  have e := Canon.Skein.HonestPort.re_sq_add_im_sq θ
  have e' := Canon.Skein.HonestPort.re_sq_add_im_sq θ'
  have hsq : (5 / 2 - (s : ℝ)) ^ 2 = (5 / 2 - (s' : ℝ)) ^ 2 := by
    calc (5 / 2 - (s : ℝ)) ^ 2
        = ((5 / 2 - (s : ℝ)) * (θ : ℂ).re) ^ 2 + ((5 / 2 - (s : ℝ)) * (θ : ℂ).im) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, e, mul_one]
      _ = ((5 / 2 - (s' : ℝ)) * (θ' : ℂ).re) ^ 2 + ((5 / 2 - (s' : ℝ)) * (θ' : ℂ).im) ^ 2 := by
          rw [h1, h2']
      _ = (5 / 2 - (s' : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, e', mul_one]
  have hρ : 5 / 2 - (s : ℝ) = 5 / 2 - (s' : ℝ) := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 hsq
  have hss : s = s' := Subtype.ext (by linarith)
  have huu : u = u' := Subtype.ext (by linarith)
  subst hss huu
  have hre : (θ : ℂ).re = (θ' : ℂ).re := mul_left_cancel₀ hr.ne' h2'
  have him : (θ : ℂ).im = (θ' : ℂ).im := mul_left_cancel₀ hr.ne' h1
  have hθ : θ = θ' := Circle.ext (Complex.ext hre him)
  rw [hθ]

/-- The round solid torus of `ℝ³` as a one-component framed link (components `Unit`).
No printed source: library model.

Catalogue: none; auxiliary to qt-not-framing-twist-l-1. -/
def torus : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := torusFun
  injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact congrArg (Prod.mk ()) (torusFun_injective h)

end StandardSolidTorus
