/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandChart
import Canon.Lemmas.QuantumTrace.Unique.ChartTwistGerm
import Canon.Lemmas.QuantumTrace.Unique.CoreFrame
import Canon.Lemmas.QuantumTrace.Unique.CrossingChart
import Canon.Lemmas.QuantumTrace.Unique.DiagramRunsAlong
import Canon.Lemmas.QuantumTrace.Unique.WindowAngle
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Skein.Wall.WindowFraming
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# The twist of a chart is the full turn of the angle

One step of the reduction of the angle bands over a diagram to vertical bands takes place in
the chart of a window of one curve.  Along the window the angle of the first twist data is the
ramp `ε * Skein.twistRamp` of one full turn, the angle of the second one vanishes, and off the
inner window the two angles differ by full turns.  The band of the chart which makes one full
turn about its core is implanted into the angle bands of the second angle
(`Skein.IsTwistData.exists_chartTwist_germ`); this file compares the result with the angle
bands of the first angle: the two germs coincide off the inner window, have the same cores,
and along the window their transversals are never opposite modulo the velocity of the core,
because the Jacobian of the chart of the window is positive.  Hence their thin bands are
isotopic.

## Main results

* `Skein.pos_of_chartTwist_frame`: the linear algebra of the frames of a window.
* `Skein.IsWindowChart.fderiv_axis`: the first partial derivative of the chart of a window
  along its axis is the scaled velocity of the curve.
* `Skein.IsTwistData.framingHomotopic_chartTwist`: a germ which is the chart twist along the
  window and the angle bands of the second angle off the inner window is a framing of the cores
  of the angle bands of the first angle, in the same class.
* `Skein.IsTwistData.exists_chartTwist`: the chart twist is implanted, with thin bands isotopic
  to those of the angle bands of the first angle.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v t

noncomputable section

namespace Skein

/-! ### The linear algebra of the frames of a window -/

/-- **The chart twist is on the side of the quarter turn.**  Linear algebra of the frames of a
window: `w` is the velocity of the curve in barycentric coordinates, `ℓ • w` and `b` the two
partial derivatives of the chart of the window, with a positive Jacobian, and `(J₀, J₁)` the
coordinates in this frame of the multiple `s μ`, `μ > 0`, of the quarter turn of `w`.  If the
vector `(0, s, c)`, with `s² + c² = 1`, is `α (1, 0, d) + β (J₀, J₁, c)`, then `β > 0`. -/
theorem pos_of_chartTwist_frame {w b : Fin 3 → ℝ} {ℓ μ s c d J₀ J₁ α β : ℝ} (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hsum : w 0 + w 1 + w 2 = 0) (hne : w ≠ 0)
    (hjac : 0 < ℓ * w 1 * b 2 - ℓ * w 2 * b 1)
    (hJ : J₀ • ℓ • w + J₁ • b = (s * μ) • baryTurn w) (hsc : s ^ 2 + c ^ 2 = 1)
    (h0 : 0 = α + β * J₀) (h1 : s = β * J₁) (h2 : c = α * d + β * c) : 0 < β := by
  have e1 := congrFun hJ 1
  have e2 := congrFun hJ 2
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baryTurn, h12, h11, h22, h21] at e1 e2
  have hw0 : w 0 = -(w 1 + w 2) := by linarith
  rw [hw0] at e1 e2
  have hq : 0 < w 1 ^ 2 + w 2 ^ 2 + (w 1 + w 2) ^ 2 := by
    by_contra hq
    have h1' : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 1 + w 2)]
    have h2' : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 1 + w 2)]
    refine hne (funext fun i => ?_)
    fin_cases i
    · show w 0 = 0
      rw [hw0, h1', h2']
      simp
    · exact h1'
    · exact h2'
  have key : J₁ * (ℓ * w 1 * b 2 - ℓ * w 2 * b 1) =
      s * μ * ℓ * (w 1 ^ 2 + w 2 ^ 2 + (w 1 + w 2) ^ 2) := by
    linear_combination (ℓ * w 1) * e2 - (ℓ * w 2) * e1
  by_cases hs : s = 0
  · have hJ1 : J₁ = 0 := by
      rw [hs, zero_mul, zero_mul, zero_mul] at key
      rcases mul_eq_zero.1 key with h | h
      · exact h
      · exact absurd h hjac.ne'
    rw [hJ1, hs] at e1 e2
    have hJ0 : J₀ = 0 := by
      by_contra hne0
      have h1' : w 1 = 0 := by
        have : J₀ * ℓ * w 1 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (mul_ne_zero hne0 hℓ.ne')
        · exact h
      have h2' : w 2 = 0 := by
        have : J₀ * ℓ * w 2 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (mul_ne_zero hne0 hℓ.ne')
        · exact h
      rw [h1', h2'] at hq
      norm_num at hq
    have hα : α = 0 := by
      rw [hJ0] at h0
      linarith
    have hc : c ≠ 0 := by
      rintro rfl
      rw [hs] at hsc
      norm_num at hsc
    have hβ : β = 1 := by
      have : c * (β - 1) = 0 := by
        rw [hα] at h2
        linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hc
      · linarith
    rw [hβ]
    exact one_pos
  · have hβ : ℓ * w 1 * b 2 - ℓ * w 2 * b 1 =
        β * (μ * ℓ * (w 1 ^ 2 + w 2 ^ 2 + (w 1 + w 2) ^ 2)) := by
      apply mul_left_cancel₀ hs
      linear_combination (h1 : s = β * J₁) * (ℓ * w 1 * b 2 - ℓ * w 2 * b 1) + β * key
    by_contra hneg
    have h3 : 0 < μ * ℓ * (w 1 ^ 2 + w 2 ^ 2 + (w 1 + w 2) ^ 2) := by positivity
    nlinarith

/-! ### Angle bands whose angles differ by full turns -/

section Bands

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- Angle bands whose angles differ by full turns at a time coincide along the transversal at
this time. -/
theorem angleBand_eq_of_angle_eq_add (lam : Surface.IdealTriangulation S F E) (f : F)
    (y : ℝ → Fin 3 → ℝ) (η : ℝ → ℝ) {φ φ' : ℝ → ℝ} {τ : ℝ} {N : ℤ}
    (h : φ τ = φ' τ + N * (2 * Real.pi)) (t : ℝ) :
    angleBand lam f y η φ (τ, t) = angleBand lam f y η φ' (τ, t) := by
  have hs : Real.sin (φ τ) = Real.sin (φ' τ) := by rw [h, Real.sin_add_int_mul_two_pi]
  have hc : Real.cos (φ τ) = Real.cos (φ' τ) := by rw [h, Real.cos_add_int_mul_two_pi]
  simp only [angleBand, angleShadow, hs, hc]

end Bands

/-! ### The chart of a window along its axis -/

section Window

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}

/-- The times strictly between `0` and `1` are inner parameters of every component. -/
theorem Ioo_subset_interior_coreDom (k : Fin n ⊕ Fin m) :
    Ioo (0 : ℝ) 1 ⊆ interior (KRel.coreDom (n := n) (m := m) k) := by
  rcases k with i | j
  · simp
  · rw [KRel.coreDom_inr, interior_Icc]

/-- The times of a window of a curve of a diagram lie strictly between `0` and `1`. -/
theorem IsWindowChart.mem_Ioo (hκ : IsWindowChart y x κ k₀ s₀ ℓ) {u : ℝ}
    (hu : u ∈ Icc (-4 : ℝ) 4) : s₀ + ℓ * u ∈ Ioo (0 : ℝ) 1 := by
  have hℓ := hκ.pos_scale
  constructor
  · nlinarith [hκ.window.1, hu.1]
  · nlinarith [hκ.window.2, hu.2]

/-- The chart of a window, along the first axis: the points over the curve of the window. -/
theorem IsWindowChart.chart_axis (hκ : IsWindowChart y x κ k₀ s₀ ℓ)
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z))
    {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) (z : ℝ) :
    ψ !₂[u, 0, z] =
      (lam.arcCurve (diagramFace g f k₀) (diagramCurve y x k₀) (s₀ + ℓ * u), z) := by
  rw [hψκ u hu 0 ⟨by norm_num, by norm_num⟩ z]
  exact congrArg (fun p => (p, z)) (lam.arcCurve_congr rfl
    (hκ.axis u ⟨by linarith [hu.1], by linarith [hu.2]⟩))

/-- The first partial derivative of the chart of a window along the first axis is the velocity
of the curve, scaled by the scale of the window. -/
theorem IsWindowChart.fderiv_axis (hκ : IsWindowChart y x κ k₀ s₀ ℓ) {u : ℝ}
    (hu : u ∈ Ioo (-4 : ℝ) 4) :
    fderiv ℝ κ (u, 0) (1, 0) = ℓ • deriv (diagramCurve y x k₀) (s₀ + ℓ * u) := by
  have hℓ := hκ.pos_scale
  have hκd : HasFDerivAt κ (fderiv ℝ κ (u, 0)) ((s₀ + ℓ * u - s₀) / ℓ, 0) := by
    have e : (s₀ + ℓ * u - s₀) / ℓ = u := by field_simp; ring
    rw [e]
    exact (hκ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ => ((τ - s₀) / ℓ, (0 : ℝ))) (1 / ℓ, 0) (s₀ + ℓ * u) :=
    (((hasDerivAt_id (s₀ + ℓ * u)).sub_const s₀).div_const ℓ).prodMk
      (hasDerivAt_const (s₀ + ℓ * u) (0 : ℝ))
  have h1 : HasDerivAt (fun τ : ℝ => κ ((τ - s₀) / ℓ, 0)) (fderiv ℝ κ (u, 0) (1 / ℓ, 0))
      (s₀ + ℓ * u) := hκd.comp_hasDerivAt (s₀ + ℓ * u) hline
  have hev : diagramCurve y x k₀ =ᶠ[𝓝 (s₀ + ℓ * u)] fun τ : ℝ => κ ((τ - s₀) / ℓ, 0) := by
    have hcont : ContinuousAt (fun τ : ℝ => (τ - s₀) / ℓ) (s₀ + ℓ * u) := by fun_prop
    have hmem : (fun τ : ℝ => (τ - s₀) / ℓ) (s₀ + ℓ * u) ∈ Ioo (-4 : ℝ) 4 := by
      have e : (s₀ + ℓ * u - s₀) / ℓ = u := by field_simp; ring
      show (s₀ + ℓ * u - s₀) / ℓ ∈ Ioo (-4 : ℝ) 4
      rw [e]
      exact hu
    filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem)] with τ hτ
    rw [hκ.axis _ ⟨hτ.1.le, hτ.2.le⟩]
    congr 1
    field_simp
    ring
  have h2 := (h1.congr_of_eventuallyEq hev).deriv
  have e1 : ((1 : ℝ) / ℓ, (0 : ℝ)) = (1 / ℓ) • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [h2, e1, ContinuousLinearMap.map_smul, smul_smul, mul_one_div_cancel hℓ.ne', one_smul]

end Window

/-! ### The chart twist against the angle bands -/

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} {kc : Fin n → ℤ} {ka : Fin m → ℤ}

/-- **The chart twist and the full turn of the angle are framings in the same class.**  Let the
angle of the component `k₀` of twist data over a diagram be the ramp `ε * twistRamp` of one
full turn along the window of a window chart `κ`, and let `ψ` be a wall chart which over the
rectangle `[-3, 3] × [-2, 2]` is the chart `κ` with true heights.  A germ of a tangle which off
the inner window is the angle bands of angles which differ from the given ones by full turns,
and which along the window is, near its core, the band of the chart which makes one full turn
about its core in the direction `ε`, is joined to the angle bands of the given angles by a
family of germs of tangles with constant cores: along the window the two transversals are read
in the chart, and the positive Jacobian of `κ` puts them on the same side of the velocity of
the core. -/
theorem IsTwistData.framingHomotopic_chartTwist
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {φc₁ φc₂ : Fin n → ℝ → ℝ} {φa₁ φa₂ : Fin m → ℝ → ℝ}
    (hT₁ : IsTwistData lam g y f x ηc ηa φc₁ φa₁ kc ka)
    {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}
    (hκ : IsWindowChart y x κ k₀ s₀ ℓ)
    {W : Set S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : KRel.IsWallChart o W e ψ)
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw₁ : ∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc₁ φa₁ k₀ (s₀ + ℓ * u) = ε * twistRamp u)
    (hoff : ∀ (k : Fin n ⊕ Fin m) (τ : ℝ),
      (¬∃ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), KRel.SameParam k k₀ τ s') →
      ∃ N : ℤ, Sum.elim φc₁ φa₁ k τ = Sum.elim φc₂ φa₂ k τ + N * (2 * Real.pi))
    {c₁ : Fin n → ℝ × ℝ → S × ℝ} {a₁ : Fin m → ℝ × ℝ → S × ℝ} {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hg₁ : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₁ a₁)
    (hoff₁ : KRel.EqOffArc c₁ (loopAngleBands lam g y ηc φc₂) a₁
      (arcAngleBands lam f x ηa φa₂) k₀ (s₀ - 2 * ℓ) (s₀ + 2 * ℓ))
    (hwin₁ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ τ₁ → Sum.elim c₁ a₁ k₀ (s₀ + ℓ * u, t) =
      ψ !₂[u, ε * t * Real.sin (twistRamp u),
        diagramHeight ηc ηa k₀ (s₀ + ℓ * u) + t * Real.cos (twistRamp u)]) :
    KRel.FramingHomotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) (loopAngleBands lam g y ηc φc₁) c₁
      (arcAngleBands lam f x ηa φa₁) a₁ := by
  have hℓ := hκ.pos_scale
  have hd := hT₁.isTangleDiagram
  have hg := hT₁.isTangleGerm
  have hG := sumElim_angleBands lam g y f x ηc φc₁ ηa φa₁ k₀
  have hηs : ContDiff ℝ ∞ (diagramHeight ηc ηa k₀) := by
    rcases k₀ with i | j
    · exact hT₁.contDiff_loopHeight i
    · exact hT₁.contDiff_arcHeight j
  -- the window lies inside the domain of the component
  have hint : ∀ u ∈ Icc (-3 : ℝ) 3,
      s₀ + ℓ * u ∈ interior (KRel.coreDom (n := n) (m := m) k₀) := fun u hu =>
    Ioo_subset_interior_coreDom k₀ (hκ.mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  -- the cores of the angle bands along the window, in the chart
  have hcoreG : ∀ u ∈ Icc (-3 : ℝ) 3,
      Sum.elim (loopAngleBands lam g y ηc φc₁) (arcAngleBands lam f x ηa φa₁) k₀
        (s₀ + ℓ * u, 0) = ψ !₂[u, 0, diagramHeight ηc ηa k₀ (s₀ + ℓ * u)] := fun u hu => by
    rw [hG, angleBand_core, hκ.chart_axis hψκ hu]
  -- the two readings in the chart
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), M = fun p =>
      Fibred.fibreInv ψ (Sum.elim (loopAngleBands lam g y ηc φc₁)
        (arcAngleBands lam f x ηa φa₁) k₀ (s₀ + ℓ * p.1, p.2)) := ⟨_, rfl⟩
  obtain ⟨M', hM'def⟩ : ∃ M' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), M' = fun p =>
      !₂[p.1, ε * p.2 * Real.sin (twistRamp p.1),
        diagramHeight ηc ηa k₀ (s₀ + ℓ * p.1) + p.2 * Real.cos (twistRamp p.1)] := ⟨_, rfl⟩
  have hMcore : ∀ u ∈ Icc (-3 : ℝ) 3,
      M (u, 0) = !₂[u, 0, diagramHeight ηc ηa k₀ (s₀ + ℓ * u)] := fun u hu => by
    rw [hMdef]
    show Fibred.fibreInv ψ (Sum.elim (loopAngleBands lam g y ηc φc₁)
        (arcAngleBands lam f x ηa φa₁) k₀ (s₀ + ℓ * u, 0)) = _
    rw [hcoreG u hu, hψ.isFibreChart.fibreInv_apply]
  have hMsm : ∀ u ∈ Icc (-3 : ℝ) 3, ContDiffAt ℝ ∞ M (u, 0) := fun u hu => by
    have hsrc : (Sum.elim (loopAngleBands lam g y ηc φc₁) (arcAngleBands lam f x ηa φa₁) k₀
        (s₀ + ℓ * u, 0)).1 ∈ e.source := by
      rw [hcoreG u hu]
      exact hψ.isFibreChart.proj_mem_source _
    have h1 := hψ.contDiffAt_fibreInv_elim_of_mem hg k₀ (q := (s₀ + ℓ * u, 0)) (hint u hu) hsrc
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (s₀ + ℓ * p.1, p.2)) (u, 0) := by fun_prop
    rw [hMdef]
    exact ContDiffAt.comp (g := fun q : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim
      (loopAngleBands lam g y ηc φc₁) (arcAngleBands lam f x ηa φa₁) k₀ q))
      (f := fun p : ℝ × ℝ => (s₀ + ℓ * p.1, p.2)) (u, 0) h1 h2
  have hM'sm : ContDiff ℝ ∞ M' := by
    rw [hM'def]
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => twistRamp p.1 := contDiff_twistRamp.comp contDiff_fst
    refine KRel.contDiff_vec3 contDiff_fst ?_ ?_
    · exact (contDiff_const.mul contDiff_snd).mul (Real.contDiff_sin.comp hr)
    · exact (hηs.comp (by fun_prop)).add (contDiff_snd.mul (Real.contDiff_cos.comp hr))
  have hMev : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ᶠ p in 𝓝 ((u, 0) : ℝ × ℝ),
      Sum.elim (loopAngleBands lam g y ηc φc₁) (arcAngleBands lam f x ηa φa₁) k₀
        (s₀ + ℓ * p.1, p.2) = ψ (M p) := fun u hu => by
    have hcont : ContinuousAt (fun p : ℝ × ℝ => Sum.elim (loopAngleBands lam g y ηc φc₁)
        (arcAngleBands lam f x ηa φa₁) k₀ (s₀ + ℓ * p.1, p.2)) (u, 0) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => (s₀ + ℓ * p.1, p.2))
        (hg.contMDiffAt_elim_of_mem_interior k₀ (q := (s₀ + ℓ * u, 0)) (hint u hu)).continuousAt
        (by fun_prop)
    have hr : (fun p : ℝ × ℝ => Sum.elim (loopAngleBands lam g y ηc φc₁)
        (arcAngleBands lam f x ηa φa₁) k₀ (s₀ + ℓ * p.1, p.2)) (u, 0) ∈ range ψ := by
      show Sum.elim (loopAngleBands lam g y ηc φc₁) (arcAngleBands lam f x ηa φa₁) k₀
        (s₀ + ℓ * u, 0) ∈ range ψ
      rw [hcoreG u hu]
      exact mem_range_self _
    filter_upwards [hcont.preimage_mem_nhds (hψ.isFibreChart.isOpen_range.mem_nhds hr)]
      with p hp
    rw [hMdef]
    exact (hψ.isFibreChart.apply_fibreInv hp).symm
  -- the germ `(c₁, a₁)` is the angle bands of `φ₁` off the inner window
  have e1 : s₀ + ℓ * (-2) = s₀ - 2 * ℓ := by ring
  have e2 : s₀ + ℓ * 2 = s₀ + 2 * ℓ := by ring
  have hoffφ : KRel.EqOffArc c₁ (loopAngleBands lam g y ηc φc₁) a₁
      (arcAngleBands lam f x ηa φa₁) k₀ (s₀ + ℓ * (-2)) (s₀ + ℓ * 2) := by
    rw [e1, e2]
    intro k s hs hin t
    obtain ⟨N, hN⟩ := hoff k s hin
    rw [hoff₁ k s hs hin t, sumElim_angleBands, sumElim_angleBands]
    exact (angleBand_eq_of_angle_eq_add lam _ _ _ hN t).symm
  have h23 : ∀ {u : ℝ}, u ∈ Icc (-2 : ℝ) 2 → u ∈ Icc (-3 : ℝ) 3 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine KRel.framingHomotopic_of_window hψ hg hg₁ hℓ (y₁ := -2) (y₂ := 2) ?_ hoffφ
    (M := M) (M' := M') (fun u hu => (hMsm u (h23 hu)).differentiableAt (by simp))
    (fun u _ => (hM'sm.differentiable (by simp)).differentiableAt)
    (fun u hu => hMev u (h23 hu)) ?_ ?_ ?_
  · intro s hs
    refine Ioo_subset_interior_coreDom k₀ ?_
    have h1 := hκ.mem_Ioo (u := -2) ⟨by norm_num, by norm_num⟩
    have h2 := hκ.mem_Ioo (u := 2) ⟨by norm_num, by norm_num⟩
    exact ⟨lt_of_lt_of_le h1.1 hs.1, lt_of_le_of_lt hs.2 h2.2⟩
  · intro u hu
    have h1 : Icc (-3 : ℝ) 3 ×ˢ Icc (-τ₁) τ₁ ∈ 𝓝 ((u, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2]))
        (Icc_mem_nhds (by linarith) hτ₁)
    filter_upwards [h1] with p hp
    rw [hM'def]
    exact hwin₁ p.1 hp.1 p.2 (abs_le.2 hp.2)
  · intro u hu
    rw [hMcore u (h23 hu), hM'def]
    simp
  · intro u hu α β hαβ
    have hu3 := h23 hu
    have hu4 : u ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hMd := ((hMsm u hu3).differentiableAt (by simp)).hasFDerivAt
    -- the transversal derivative of the chart twist
    have hJ' : fderiv ℝ M' (u, 0) (0, 1) =
        !₂[0, ε * Real.sin (twistRamp u), Real.cos (twistRamp u)] := by
      have h1 : HasDerivAt (fun t : ℝ => M' (u, t)) (fderiv ℝ M' (u, 0) (0, 1)) 0 :=
        ((hM'sm.differentiable (by simp)).differentiableAt.hasFDerivAt
          (x := (u, 0))).comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)))
      have h3 : HasDerivAt (fun t : ℝ =>
          (!₂[u, 0, diagramHeight ηc ηa k₀ (s₀ + ℓ * u)] : EuclideanSpace ℝ (Fin 3)) +
            t • !₂[0, ε * Real.sin (twistRamp u), Real.cos (twistRamp u)])
          !₂[0, ε * Real.sin (twistRamp u), Real.cos (twistRamp u)] 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[0, ε * Real.sin (twistRamp u),
          Real.cos (twistRamp u)] : EuclideanSpace ℝ (Fin 3))).const_add
            (!₂[u, 0, diagramHeight ηc ηa k₀ (s₀ + ℓ * u)] : EuclideanSpace ℝ (Fin 3))
      refine h1.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
      rw [hM'def]
      ext i
      fin_cases i <;> simp
      ring
    -- the velocity of the core in the chart
    have hv : HasDerivAt (fun u' : ℝ => M (u', 0)) (fderiv ℝ M (u, 0) (1, 0)) u :=
      hMd.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ)))
    have hnhds : Icc (-3 : ℝ) 3 ∈ 𝓝 u := Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])
    have hv0 : fderiv ℝ M (u, 0) (1, 0) 0 = 1 := by
      have h1 := (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hv
      have hev : (fun u' : ℝ => u') =ᶠ[𝓝 u]
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘
            fun u' : ℝ => M (u', 0) := by
        filter_upwards [hnhds] with u' hu'
        simp [hMcore u' hu']
      exact (h1.congr_of_eventuallyEq hev).unique (hasDerivAt_id u)
    have hv1 : fderiv ℝ M (u, 0) (1, 0) 1 = 0 := by
      have h1 := (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hv
      have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 u]
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘
            fun u' : ℝ => M (u', 0) := by
        filter_upwards [hnhds] with u' hu'
        simp [hMcore u' hu']
      exact (h1.congr_of_eventuallyEq hev).unique (hasDerivAt_const u (0 : ℝ))
    -- the transversal derivative of the angle band in the chart
    have hJd : HasDerivAt (fun t : ℝ => M (u, t)) (fderiv ℝ M (u, 0) (0, 1)) 0 :=
      hMd.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)))
    have hevJ : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (M (u, t)) =
        angleBand lam (diagramFace g f k₀) (diagramCurve y x k₀) (diagramHeight ηc ηa k₀)
          (Sum.elim φc₁ φa₁ k₀) (s₀ + ℓ * u, t) := by
      have hc : Continuous fun t : ℝ => ((u, t) : ℝ × ℝ) := by fun_prop
      filter_upwards [(hc.tendsto' 0 (u, 0) rfl).eventually (hMev u hu3)] with t ht
      rw [← ht, hG]
    obtain ⟨hJ2, hJκ⟩ := hκ.hasDerivAt_chart_angleBand hside hψκ (diagramHeight ηc ηa k₀)
      (Sum.elim φc₁ φa₁ k₀) (u₀ := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ hJd
      (hMcore u hu3) hevJ
    have hsin : Real.sin (ε * twistRamp u) = ε * Real.sin (twistRamp u) := by
      rcases hε with rfl | rfl <;> simp
    have hcos : Real.cos (ε * twistRamp u) = Real.cos (twistRamp u) := by
      rcases hε with rfl | rfl <;> simp
    rw [hw₁ u hu3, hcos] at hJ2
    rw [hw₁ u hu3, hsin, hκ.fderiv_axis ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      mul_div_assoc] at hJκ
    -- the coordinates of the relation
    rw [hJ'] at hαβ
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hαβ
    have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hαβ
    have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hαβ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at c0 c1 c2
    rw [hv0] at c0
    rw [hv1] at c1
    rw [hJ2] at c2
    -- the frame of the chart of the window
    have hpos : ∀ i, 0 < diagramCurve y x k₀ (s₀ + ℓ * u) i := fun i => by
      rw [← hκ.axis u hu4]
      exact hκ.pos u hu4 0 ⟨by norm_num, by norm_num⟩ i
    have hjac := hκ.jac_pos u hu4 0 ⟨by norm_num, by norm_num⟩
    rw [planeJac, hκ.fderiv_axis ⟨by linarith [hu.1], by linarith [hu.2]⟩] at hjac
    simp only [Pi.smul_apply, smul_eq_mul] at hjac
    have hdom : s₀ + ℓ * u ∈ diagramDom n m k₀ := by
      have h01 := hκ.mem_Ioo hu4
      rcases k₀ with i | j
      · exact ⟨h01.1.le, h01.2⟩
      · exact ⟨h01.1.le, h01.2.le⟩
    refine pos_of_chartTwist_frame hℓ (d := fderiv ℝ M (u, 0) (1, 0) 2) (α := α)
      (c := Real.cos (twistRamp u)) ?_
      (sum_deriv_baryCurve (contDiff_pi.1 (hd.contDiff_diagramCurve k₀))
        (hd.sum_diagramCurve k₀) (s₀ + ℓ * u))
      (deriv_diagramCurve_ne_zero hd.isFaceLoop hd.isFaceStrand k₀ hdom) hjac hJκ ?_ ?_ ?_ ?_
    · have h0 := hpos 0
      have h1 := hpos 1
      have h2 := hpos 2
      have hQ : 0 ≤ ∑ i, deriv (diagramCurve y x k₀) (s₀ + ℓ * u) i ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      positivity
    · rcases hε with rfl | rfl
      · simp
      · simp
    · simpa using c0
    · simpa using c1
    · simpa [mul_comm] using c2

/-- **The chart twist is implanted and compared.**  Let `φ₁` and `φ₂` be the angles of twist
data over one diagram with the same heights: along the window of a window chart `κ` of the
curve `k₀` the angle `φ₁` is the ramp `ε * twistRamp` of one full turn and the angle `φ₂`
vanishes, and off the inner window the two differ by full turns; let `ψ` be a wall chart which
over the rectangle `[-3, 3] × [-2, 2]` is the chart `κ` with true heights.  Then there is a
germ of a tangle which is the angle bands of `φ₂` off the inner window, which along the window
is, near its core, the band of the chart which makes one full turn about its core in the
direction `ε`, which has the cores of the diagram with the given heights, and whose thin bands
are isotopic to those of the angle bands of `φ₁`. -/
theorem IsTwistData.exists_chartTwist
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {φc₁ φc₂ : Fin n → ℝ → ℝ} {φa₁ φa₂ : Fin m → ℝ → ℝ} {kc' : Fin n → ℤ} {ka' : Fin m → ℤ}
    (hT₁ : IsTwistData lam g y f x ηc ηa φc₁ φa₁ kc ka)
    (hT₂ : IsTwistData lam g y f x ηc ηa φc₂ φa₂ kc' ka')
    {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}
    (hκ : IsWindowChart y x κ k₀ s₀ ℓ)
    {W : Set S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : KRel.IsWallChart o W e ψ)
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw₁ : ∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc₁ φa₁ k₀ (s₀ + ℓ * u) = ε * twistRamp u)
    (hw₂ : ∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc₂ φa₂ k₀ (s₀ + ℓ * u) = 0)
    (hoff : ∀ (k : Fin n ⊕ Fin m) (τ : ℝ),
      (¬∃ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), KRel.SameParam k k₀ τ s') →
      ∃ N : ℤ, Sum.elim φc₁ φa₁ k τ = Sum.elim φc₂ φa₂ k τ + N * (2 * Real.pi)) :
    ∃ (c₁ : Fin n → ℝ × ℝ → S × ℝ) (a₁ : Fin m → ℝ × ℝ → S × ℝ) (τ₁ : ℝ), 0 < τ₁ ∧
      KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₁ a₁ ∧
      KRel.EqOffArc c₁ (loopAngleBands lam g y ηc φc₂) a₁ (arcAngleBands lam f x ηa φa₂) k₀
        (s₀ - 2 * ℓ) (s₀ + 2 * ℓ) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ τ₁ → Sum.elim c₁ a₁ k₀ (s₀ + ℓ * u, t) =
        ψ !₂[u, ε * t * Real.sin (twistRamp u),
          diagramHeight ηc ηa k₀ (s₀ + ℓ * u) + t * Real.cos (twistRamp u)]) ∧
      (∀ k, ∀ s ∈ KRel.coreDom (n := n) (m := m) k, KRel.core c₁ a₁ k s =
        (lam.arcCurve (diagramFace g f k) (diagramCurve y x k) s, diagramHeight ηc ηa k s)) ∧
      KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ (loopAngleBands lam g y ηc φc₁) c₁
        (arcAngleBands lam f x ηa φa₁) a₁ := by
  have := lam.t2Space
  obtain ⟨c₁, a₁, τ₁, hτ₁, hg₁, hoff₁, hwin₁, hcore₁⟩ :=
    hT₂.exists_chartTwist_germ hside hκ hψ hψκ hε hw₂
  exact ⟨c₁, a₁, τ₁, hτ₁, hg₁, hoff₁, hwin₁, hcore₁,
    (hT₁.framingHomotopic_chartTwist hside hκ hψ hψκ hε hw₁ hoff hτ₁ hg₁ hoff₁
      hwin₁).thinIsotopic⟩

end Skein
