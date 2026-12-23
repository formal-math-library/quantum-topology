/-
Local analysis of a nondegenerate triple point in a smooth family of plane curves.
-/
import Canon.Diagram.Plane
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Local form of a nondegenerate triple point

For the smooth proof of the hard direction of Reidemeister's theorem, the plane projections of an
isotopy are put in general position with respect to the time parameter; the projection then fails
to be a regular diagram at finitely many times only, in one of three ways.  This file treats the
third one, three arcs passing through one point: pure calculus, no knots.

Two transversal arcs of jointly smooth families `c₁ u`, `c₂ u` keep exactly one common point in
a small parameter box for times `u` near `e`, by the inverse function theorem applied to
`(u, a, b) ↦ (u, c₁ u a - c₂ u b)`; its parameters are differentiable in `u` at `e`.  For three
arcs through one point this gives three crossings.  If two of them, lying on a common arc, had the
same derivative of their parameter on that arc at `e`, the derivative of the triple point system
`(u, a, b, d) ↦ (c₁ u a - c₂ u b, c₂ u b - c₃ u d)` would vanish on a vector with first entry
`1`; so under the nondegeneracy hypothesis the difference of the two parameters has a simple zero
at `e` and changes sign there.

## Main results

* `Reidemeister.Smooth.exists_crossing_family`: persistence of a transversal crossing in a family,
  with uniqueness in a parameter box and the derivative of the crossing parameters.
* `Reidemeister.Smooth.exists_sign_mul_pos_of_hasDerivAt`: a simple zero of a real function is a
  sign change.
* `Reidemeister.Smooth.exists_local_triple`: the local form of a nondegenerate triple point.
-/

open scoped Topology ContDiff
open Set Filter Diagram

namespace Reidemeister.Smooth

variable {c c₁ c₂ c₃ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The velocity of a curve of a jointly smooth family is the value of the derivative of the family
on the second basis vector. -/
theorem deriv_eq_fderiv_uncurry (hc : ContDiff ℝ ∞ (Function.uncurry c)) (e t : ℝ) :
    deriv (c e) t = fderiv ℝ (Function.uncurry c) (e, t) (0, 1) := by
  have h := (hc.differentiable (by simp) (e, t)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (e, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t e).prodMk (hasDerivAt_id t)
  exact (h.comp_hasDerivAt t h2).deriv

/-- Two vectors of the plane with nonzero determinant are linearly independent. -/
theorem eq_zero_of_smul_eq_smul_of_planeDet_ne_zero {v w : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet v w ≠ 0) {α β : ℝ} (hαβ : α • v = β • w) : α = 0 ∧ β = 0 := by
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hαβ
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hαβ
  simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
  unfold planeDet at h
  constructor
  · by_contra hα
    apply h
    have : α * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * h0 - w 0 * h1
    exact (mul_eq_zero.1 this).resolve_left hα
  · by_contra hβ
    apply h
    have : β * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
    exact (mul_eq_zero.1 this).resolve_left hβ

/-- A real function vanishing at `e` with nonzero derivative there has, near `e`, the sign of
`u - e` or the opposite sign. -/
theorem exists_sign_mul_pos_of_hasDerivAt {f : ℝ → ℝ} {f' e : ℝ} (hf : HasDerivAt f f' e)
    (h0 : f e = 0) (hf' : f' ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ δ > 0, ∀ u, u ≠ e → |u - e| < δ → 0 < σ * (u - e) * f u := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 hf
  have key : ∀ u, u ≠ e → f u = (u - e) * slope f e u := by
    intro u hu
    have : u - e ≠ 0 := sub_ne_zero.2 hu
    rw [slope_def_field, h0, sub_zero]
    field_simp
  rcases lt_or_gt_of_ne hf' with hneg | hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have h1 : ∀ᶠ u in 𝓝[≠] e, slope f e u < 0 := hslope.eventually (eventually_lt_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, H⟩ := h1
    refine ⟨δ, hδ, fun u hu hud => ?_⟩
    have hs := H (by rwa [Real.dist_eq]) hu
    have hpos : 0 < (u - e) ^ 2 := by positivity [sub_ne_zero.2 hu]
    rw [key u hu]
    nlinarith
  · refine ⟨1, Or.inl rfl, ?_⟩
    have h1 : ∀ᶠ u in 𝓝[≠] e, 0 < slope f e u := hslope.eventually (eventually_gt_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, H⟩ := h1
    refine ⟨δ, hδ, fun u hu hud => ?_⟩
    have hs := H (by rwa [Real.dist_eq]) hu
    have hpos : 0 < (u - e) ^ 2 := by positivity [sub_ne_zero.2 hu]
    rw [key u hu]
    nlinarith

/-- The crossing of two transversal arcs of jointly smooth families persists: near the time `e`
the arcs `c₁ u`, `c₂ u` have exactly one common point in every small parameter box round
`(a₀, b₀)`, at parameters `x u` which are differentiable in `u` at `e`; the derivative `x'` there
is determined by the vanishing of the derivative of `c₁ u a - c₂ u b` on `(1, x')`. -/
theorem exists_crossing_family (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁))
    (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂)) {e a₀ b₀ : ℝ} (h0 : c₁ e a₀ = c₂ e b₀)
    (ht : planeDet (deriv (c₁ e) a₀) (deriv (c₂ e) b₀) ≠ 0) :
    ∃ (x : ℝ → ℝ × ℝ) (x' : ℝ × ℝ), x e = (a₀, b₀) ∧ HasDerivAt x x' e ∧
      fderiv ℝ (Function.uncurry c₁) (e, a₀) (1, x'.1) =
        fderiv ℝ (Function.uncurry c₂) (e, b₀) (1, x'.2) ∧
      ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∃ δ > 0, ∀ u, |u - e| < δ →
        (x u).1 ∈ Ioo (a₀ - ρ) (a₀ + ρ) ∧ (x u).2 ∈ Ioo (b₀ - ρ) (b₀ + ρ) ∧
        c₁ u (x u).1 = c₂ u (x u).2 ∧
        ∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), ∀ b ∈ Icc (b₀ - ρ) (b₀ + ρ), c₁ u a = c₂ u b →
          (a, b) = x u := by
  set D₁ := fderiv ℝ (Function.uncurry c₁) (e, a₀) with hD₁
  set D₂ := fderiv ℝ (Function.uncurry c₂) (e, b₀) with hD₂
  -- the map `(u, a, b) ↦ (u, c₁ u a - c₂ u b)` and its derivative
  let Ψ : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun p => (p.1, c₁ p.1 p.2.1 - c₂ p.1 p.2.2)
  let L₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let L₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let Ψ' : ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (D₁.comp L₁ - D₂.comp L₂)
  have hΨ : HasStrictFDerivAt Ψ Ψ' (e, a₀, b₀) := by
    have e₁ : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ => c₁ p.1 p.2.1) (D₁.comp L₁) (e, a₀, b₀) :=
      (h₁.hasStrictFDerivAt (x := (e, a₀)) (by simp)).comp (e, a₀, b₀) L₁.hasStrictFDerivAt
    have e₂ : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ => c₂ p.1 p.2.2) (D₂.comp L₂) (e, a₀, b₀) :=
      (h₂.hasStrictFDerivAt (x := (e, b₀)) (by simp)).comp (e, a₀, b₀) L₂.hasStrictFDerivAt
    exact hasStrictFDerivAt_fst.prodMk (e₁.sub e₂)
  have hΨ'apply : ∀ p : ℝ × ℝ × ℝ, Ψ' p = (p.1, D₁ (p.1, p.2.1) - D₂ (p.1, p.2.2)) := fun p => rfl
  have hinj : Function.Injective Ψ' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, da, db⟩ h
    rw [hΨ'apply] at h
    have h1 : du = 0 := congrArg Prod.fst h
    have h2 : D₁ (du, da) - D₂ (du, db) = 0 := congrArg Prod.snd h
    subst h1
    have e₁ : D₁ (0, da) = da • deriv (c₁ e) a₀ := by
      rw [deriv_eq_fderiv_uncurry h₁, ← hD₁, ← map_smul]; simp
    have e₂ : D₂ (0, db) = db • deriv (c₂ e) b₀ := by
      rw [deriv_eq_fderiv_uncurry h₂, ← hD₂, ← map_smul]; simp
    rw [e₁, e₂, sub_eq_zero] at h2
    obtain ⟨ha, hb⟩ := eq_zero_of_smul_eq_smul_of_planeDet_ne_zero ht h2
    simp [ha, hb]
  have hsurj : Function.Surjective Ψ' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ψ'.toLinearMap)
      (by simp)).1 hinj
  let Ψe : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofBijective Ψ' (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 hsurj)
  have hΨe : HasStrictFDerivAt Ψ (Ψe : ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2))
      (e, a₀, b₀) := hΨ
  have hΨe_apply : ∀ p, Ψe p = Ψ' p := fun p => rfl
  set φ := hΨe.toOpenPartialHomeomorph Ψ with hφ
  have hφ_apply : ∀ p, φ p = Ψ p := fun p => rfl
  have hsrc : (e, a₀, b₀) ∈ φ.source := hΨe.mem_toOpenPartialHomeomorph_source
  have hΨ0 : Ψ (e, a₀, b₀) = (e, 0) := by simp [Ψ, h0]
  have htgt : (e, (0 : EuclideanSpace ℝ (Fin 2))) ∈ φ.target := by
    rw [← hΨ0]; exact φ.map_source hsrc
  have hsymm0 : φ.symm (e, 0) = (e, a₀, b₀) := by
    rw [← hΨ0]; exact φ.left_inv hsrc
  have hpair : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (u, (0 : EuclideanSpace ℝ (Fin 2))))
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) u := fun u =>
    (hasDerivAt_id u).prodMk (hasDerivAt_const u 0)
  refine ⟨fun u => (φ.symm (u, 0)).2, (Ψe.symm (1, 0)).2, ?_, ?_, ?_, ?_⟩
  · simp [hsymm0]
  · have hinv : HasStrictFDerivAt φ.symm
        (Ψe.symm : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ) (e, 0) := by
      have := hΨe.to_localInverse
      rwa [hΨ0] at this
    have h3 : HasDerivAt (φ.symm ∘ fun u : ℝ => (u, (0 : EuclideanSpace ℝ (Fin 2))))
        (Ψe.symm (1, 0)) e :=
      HasFDerivAt.comp_hasDerivAt e hinv.hasFDerivAt (hpair e)
    exact (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt e h3
  · have h4 : Ψ' (Ψe.symm (1, 0)) = (1, 0) := by
      rw [← hΨe_apply]; exact Ψe.apply_symm_apply _
    rw [hΨ'apply] at h4
    have h5 : (Ψe.symm (1, 0)).1 = 1 := congrArg Prod.fst h4
    have h6 := congrArg Prod.snd h4
    simp only [h5] at h6
    exact sub_eq_zero.1 h6
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_source _ hsrc
    refine ⟨r / 2, by positivity, fun ρ hρ hρr => ?_⟩
    have hcont : ContinuousAt (fun u : ℝ => (φ.symm (u, 0)).2) e := by
      have h7 : ContinuousAt φ.symm (e, 0) := φ.continuousAt_symm htgt
      have h8 : ContinuousAt (fun u : ℝ => φ.symm (u, 0)) e :=
        ContinuousAt.comp (f := fun u : ℝ => (u, (0 : EuclideanSpace ℝ (Fin 2)))) h7
          (hpair e).continuousAt
      exact continuousAt_snd.comp h8
    have hbox : Ioo (a₀ - ρ) (a₀ + ρ) ×ˢ Ioo (b₀ - ρ) (b₀ + ρ) ∈
        𝓝 ((fun u : ℝ => (φ.symm (u, 0)).2) e) := by
      simp only [hsymm0]
      exact prod_mem_nhds (Ioo_mem_nhds (sub_lt_self _ hρ) (lt_add_of_pos_right _ hρ))
        (Ioo_mem_nhds (sub_lt_self _ hρ) (lt_add_of_pos_right _ hρ))
    have htgt' : ∀ᶠ u in 𝓝 e, (u, (0 : EuclideanSpace ℝ (Fin 2))) ∈ φ.target :=
      (hpair e).continuousAt.eventually (φ.open_target.mem_nhds htgt)
    have hnear : ∀ᶠ u in 𝓝 e, |u - e| < r / 2 := by
      have : Metric.ball e (r / 2) ∈ 𝓝 e := Metric.ball_mem_nhds e (by positivity)
      filter_upwards [this] with u hu
      rwa [Metric.mem_ball, Real.dist_eq] at hu
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1
      ((hcont.eventually hbox).and (htgt'.and hnear))
    refine ⟨δ, hδ, fun u hu => ?_⟩
    obtain ⟨hmem, hut, hur⟩ := H (by rwa [Real.dist_eq])
    have hright : Ψ (φ.symm (u, 0)) = (u, 0) := φ.right_inv hut
    have hfst : (φ.symm (u, 0)).1 = u := congrArg Prod.fst hright
    refine ⟨hmem.1, hmem.2, ?_, fun a ha b hb hab => ?_⟩
    · have h9 := congrArg Prod.snd hright
      simp only [Ψ, hfst] at h9
      exact sub_eq_zero.1 h9
    · have hin : (u, a, b) ∈ φ.source := by
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        have hA : |a - a₀| ≤ ρ := abs_le.2 ⟨le_sub_iff_add_le'.2 ha.1, sub_le_iff_le_add'.2 ha.2⟩
        have hB : |b - b₀| ≤ ρ := abs_le.2 ⟨le_sub_iff_add_le'.2 hb.1, sub_le_iff_le_add'.2 hb.2⟩
        exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
      have h10 : φ (u, a, b) = (u, 0) := by
        rw [hφ_apply]; simp [Ψ, hab]
      have h11 := φ.left_inv hin
      rw [h10] at h11
      simp [h11]

/-- The derivative of the triple point system `(u, a, b, d) ↦ (c₁ u a - c₂ u b, c₂ u b - c₃ u d)`
in terms of the derivatives of the three families. -/
theorem fderiv_tripleSystem_apply (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁))
    (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂)) (h₃ : ContDiff ℝ ∞ (Function.uncurry c₃))
    (e a₀ b₀ d₀ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
        (c₁ x.1 x.2.1 - c₂ x.1 x.2.2.1, c₂ x.1 x.2.2.1 - c₃ x.1 x.2.2.2)) (e, a₀, b₀, d₀) w =
      (fderiv ℝ (Function.uncurry c₁) (e, a₀) (w.1, w.2.1) -
          fderiv ℝ (Function.uncurry c₂) (e, b₀) (w.1, w.2.2.1),
        fderiv ℝ (Function.uncurry c₂) (e, b₀) (w.1, w.2.2.1) -
          fderiv ℝ (Function.uncurry c₃) (e, d₀) (w.1, w.2.2.2)) := by
  let L₁ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  let L₂ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  let L₃ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  have e₁ : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => c₁ x.1 x.2.1)
      ((fderiv ℝ (Function.uncurry c₁) (e, a₀)).comp L₁) (e, a₀, b₀, d₀) :=
    ((h₁.hasStrictFDerivAt (x := (e, a₀)) (by simp)).comp (e, a₀, b₀, d₀)
      L₁.hasStrictFDerivAt).hasFDerivAt
  have e₂ : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => c₂ x.1 x.2.2.1)
      ((fderiv ℝ (Function.uncurry c₂) (e, b₀)).comp L₂) (e, a₀, b₀, d₀) :=
    ((h₂.hasStrictFDerivAt (x := (e, b₀)) (by simp)).comp (e, a₀, b₀, d₀)
      L₂.hasStrictFDerivAt).hasFDerivAt
  have e₃ : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => c₃ x.1 x.2.2.2)
      ((fderiv ℝ (Function.uncurry c₃) (e, d₀)).comp L₃) (e, a₀, b₀, d₀) :=
    ((h₃.hasStrictFDerivAt (x := (e, d₀)) (by simp)).comp (e, a₀, b₀, d₀)
      L₃.hasStrictFDerivAt).hasFDerivAt
  have key : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ =>
      (c₁ x.1 x.2.1 - c₂ x.1 x.2.2.1, c₂ x.1 x.2.2.1 - c₃ x.1 x.2.2.2))
      ((((fderiv ℝ (Function.uncurry c₁) (e, a₀)).comp L₁) -
          ((fderiv ℝ (Function.uncurry c₂) (e, b₀)).comp L₂)).prod
        (((fderiv ℝ (Function.uncurry c₂) (e, b₀)).comp L₂) -
          ((fderiv ℝ (Function.uncurry c₃) (e, d₀)).comp L₃))) (e, a₀, b₀, d₀) :=
    (e₁.sub e₂).prodMk (e₂.sub e₃)
  rw [key.fderiv]
  rfl

/-- **Local form of a nondegenerate triple point.**  Three jointly smooth families of plane arcs
pass through one point at the time `e`, at the parameters `a₀`, `b₀`, `d₀`, pairwise
transversally, and the derivative of the triple point system
`(u, a, b, d) ↦ (c₁ u a - c₂ u b, c₂ u b - c₃ u d)` is injective there.  Then in every small
parameter box and for times `u` near `e` each pair of arcs has exactly one common point, at the
parameters `x u` (first and second arc), `y u` (first and third), `z u` (second and third), and
along each arc the order of its two crossings is reversed when `u` passes `e`. -/
theorem exists_local_triple (h₁ : ContDiff ℝ ∞ (Function.uncurry c₁))
    (h₂ : ContDiff ℝ ∞ (Function.uncurry c₂)) (h₃ : ContDiff ℝ ∞ (Function.uncurry c₃))
    {e a₀ b₀ d₀ : ℝ} (h12 : c₁ e a₀ = c₂ e b₀) (h23 : c₂ e b₀ = c₃ e d₀)
    (ht12 : planeDet (deriv (c₁ e) a₀) (deriv (c₂ e) b₀) ≠ 0)
    (ht13 : planeDet (deriv (c₁ e) a₀) (deriv (c₃ e) d₀) ≠ 0)
    (ht23 : planeDet (deriv (c₂ e) b₀) (deriv (c₃ e) d₀) ≠ 0)
    (hnd : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (c₁ x.1 x.2.1 - c₂ x.1 x.2.2.1, c₂ x.1 x.2.2.1 - c₃ x.1 x.2.2.2)) (e, a₀, b₀, d₀))) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∃ δ > 0, ∃ (x y z : ℝ → ℝ × ℝ) (σ₁ σ₂ σ₃ : ℝ),
      (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧ (σ₃ = 1 ∨ σ₃ = -1) ∧
      (∀ u, |u - e| < δ →
        (x u).1 ∈ Ioo (a₀ - ρ) (a₀ + ρ) ∧ (x u).2 ∈ Ioo (b₀ - ρ) (b₀ + ρ) ∧
        c₁ u (x u).1 = c₂ u (x u).2 ∧
        (∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), ∀ b ∈ Icc (b₀ - ρ) (b₀ + ρ), c₁ u a = c₂ u b →
          (a, b) = x u) ∧
        (y u).1 ∈ Ioo (a₀ - ρ) (a₀ + ρ) ∧ (y u).2 ∈ Ioo (d₀ - ρ) (d₀ + ρ) ∧
        c₁ u (y u).1 = c₃ u (y u).2 ∧
        (∀ a ∈ Icc (a₀ - ρ) (a₀ + ρ), ∀ d ∈ Icc (d₀ - ρ) (d₀ + ρ), c₁ u a = c₃ u d →
          (a, d) = y u) ∧
        (z u).1 ∈ Ioo (b₀ - ρ) (b₀ + ρ) ∧ (z u).2 ∈ Ioo (d₀ - ρ) (d₀ + ρ) ∧
        c₂ u (z u).1 = c₃ u (z u).2 ∧
        (∀ b ∈ Icc (b₀ - ρ) (b₀ + ρ), ∀ d ∈ Icc (d₀ - ρ) (d₀ + ρ), c₂ u b = c₃ u d →
          (b, d) = z u)) ∧
      ∀ u, u ≠ e → |u - e| < δ →
        0 < σ₁ * (u - e) * ((x u).1 - (y u).1) ∧ 0 < σ₂ * (u - e) * ((x u).2 - (z u).1) ∧
          0 < σ₃ * (u - e) * ((y u).2 - (z u).2) := by
  intro ρ₀ hρ₀
  by_contra hG
  obtain ⟨x, x', hxe, hx, hxk, ρx, hρx, Hx⟩ := exists_crossing_family h₁ h₂ h12 ht12
  obtain ⟨y, y', hye, hy, hyk, ρy, hρy, Hy⟩ :=
    exists_crossing_family h₁ h₃ (h12.trans h23) ht13
  obtain ⟨z, z', hze, hz, hzk, ρz, hρz, Hz⟩ := exists_crossing_family h₂ h₃ h23 ht23
  -- a vector `(1, α, β, γ)` is not killed by the derivative of the triple point system
  have hker : ∀ α β γ : ℝ,
      fderiv ℝ (Function.uncurry c₁) (e, a₀) (1, α) =
        fderiv ℝ (Function.uncurry c₂) (e, b₀) (1, β) →
      fderiv ℝ (Function.uncurry c₂) (e, b₀) (1, β) =
        fderiv ℝ (Function.uncurry c₃) (e, d₀) (1, γ) → False := by
    intro α β γ hαβ hβγ
    have h0 : fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
        (c₁ x.1 x.2.1 - c₂ x.1 x.2.2.1, c₂ x.1 x.2.2.1 - c₃ x.1 x.2.2.2)) (e, a₀, b₀, d₀)
        (1, α, β, γ) = 0 := by
      rw [fderiv_tripleSystem_apply h₁ h₂ h₃]
      simp [hαβ, hβγ]
    have h1 : ((1 : ℝ), α, β, γ) = 0 := hnd (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h1)
  have hfst : ∀ {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ}, HasDerivAt f f' e →
      HasDerivAt (fun u => (f u).1) f'.1 e := fun hf =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt e hf
  have hsnd : ∀ {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ}, HasDerivAt f f' e →
      HasDerivAt (fun u => (f u).2) f'.2 e := fun hf =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt e hf
  -- the three differences of crossing parameters change sign at `e`
  obtain ⟨σ₁, hσ₁, δ₁, hδ₁, S₁⟩ := exists_sign_mul_pos_of_hasDerivAt
    (f := fun u => (x u).1 - (y u).1) ((hfst hx).sub (hfst hy)) (by simp [hxe, hye])
    (fun h => hker x'.1 x'.2 y'.2 hxk (by rw [← hxk, sub_eq_zero.1 h, hyk]))
  obtain ⟨σ₂, hσ₂, δ₂, hδ₂, S₂⟩ := exists_sign_mul_pos_of_hasDerivAt
    (f := fun u => (x u).2 - (z u).1) ((hsnd hx).sub (hfst hz)) (by simp [hxe, hze])
    (fun h => hker x'.1 x'.2 z'.2 hxk (by rw [sub_eq_zero.1 h, hzk]))
  obtain ⟨σ₃, hσ₃, δ₃, hδ₃, S₃⟩ := exists_sign_mul_pos_of_hasDerivAt
    (f := fun u => (y u).2 - (z u).2) ((hsnd hy).sub (hsnd hz)) (by simp [hye, hze])
    (fun h => hker y'.1 z'.1 z'.2 (by rw [hyk, sub_eq_zero.1 h, hzk]) hzk)
  -- the common box and the common time interval
  set ρ := min ρ₀ (min ρx (min ρy ρz)) with hρ
  have hρpos : 0 < ρ := lt_min hρ₀ (lt_min hρx (lt_min hρy hρz))
  have hρ0 : ρ ≤ ρ₀ := min_le_left _ _
  have hρ1 : ρ ≤ ρx := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρy := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ ≤ ρz := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δx, hδx, Bx⟩ := Hx ρ hρpos hρ1
  obtain ⟨δy, hδy, By⟩ := Hy ρ hρpos hρ2
  obtain ⟨δz, hδz, Bz⟩ := Hz ρ hρpos hρ3
  refine hG ⟨ρ, hρpos, hρ0, min (min δx (min δy δz)) (min δ₁ (min δ₂ δ₃)),
    lt_min (lt_min hδx (lt_min hδy hδz)) (lt_min hδ₁ (lt_min hδ₂ hδ₃)),
    x, y, z, σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, fun u hu => ?_, fun u hue hu => ?_⟩
  · obtain ⟨hx1, hx2, hx3, hx4⟩ := Bx u (lt_of_lt_of_le hu
      ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨hy1, hy2, hy3, hy4⟩ := By u (lt_of_lt_of_le hu
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    obtain ⟨hz1, hz2, hz3, hz4⟩ := Bz u (lt_of_lt_of_le hu
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    exact ⟨hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, hz1, hz2, hz3, hz4⟩
  · exact ⟨S₁ u hue (lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))),
      S₂ u hue (lt_of_lt_of_le hu
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      S₃ u hue (lt_of_lt_of_le hu
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩

end Reidemeister.Smooth
