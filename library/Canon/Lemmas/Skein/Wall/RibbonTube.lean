/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Ribbon moves and their tubes

A *ribbon* is the vertical ribbon of half-width `1/4` over a curve `γ` of the plane, with its
middle line at the height `m`: the image of the strip `|σ| ≤ 1` under
`(τ, σ) ↦ (γ τ, m τ + σ / 4)`.  A *ribbon move* is a smooth family of such ribbons which changes
only over a segment `[a, b]` of parameters, inside an open set `Ω` of the thickened plane.  This
file defines them and the *tube* of a ribbon move, the family of maps
`(ν, τ, σ) ↦ (γ u τ + ν • n u τ, m u τ + σ / 4)`, `n u τ` the derivative of `γ u` at `τ` turned
by a right angle, which thickens the ribbons to open sets of the thickened plane.

## Main definitions

* `Skein.ribbonMap γ m`, `Skein.ribbon γ m`: the parametrisation of the ribbon, and the ribbon.
* `Skein.IsRibbonMove Ω γ m A a b B`: the family `γ u`, `m u` is a ribbon move in `Ω`.
* `Skein.ribbonTube γ m u`: the tube at the time `u`.

## Main results

* `Skein.contDiff_ribbonTube`: the tube is smooth in the time and the point together.
* `Skein.isLocalDiffeomorphAt_ribbonTube`: the tube is a local diffeomorphism at the points of
  the ribbon over the regular parameters.
* `Skein.IsRibbonMove.exists_tube`: a neighbourhood of the moving part of the ribbon on which
  the tube at the time `0` is an injective local diffeomorphism, carried into `Ω` at all times.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- The parametrisation of the vertical ribbon of half-width `1/4` over the plane curve `γ`
with middle line at height `m`: `(τ, σ) ↦ (γ τ, m τ + σ / 4)`; the ribbon is the image of
`|σ| ≤ 1`. -/
def ribbonMap (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (γ p.1, m p.1 + p.2 / 4)

/-- The vertical ribbon of half-width `1/4` over the plane curve `γ` with middle line at height
`m`, over all parameters. -/
def ribbon (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {z | ∃ τ, z.1 = γ τ ∧ |z.2 - m τ| ≤ 1 / 4}

/-- **A ribbon move** in the open set `Ω` of the chart: a jointly smooth family of plane curves
`γ u` and heights `m u` which agrees with the ribbon at the time `0` outside the parameters
`[a, b]`; at all times of `[0, 1]` the curves are regular and injective on `[A, B] ⊇ [a, b]`,
the moving part of the ribbon stays in `Ω`, and the parameters of the points of the ribbon at
the time `0` which lie in `Ω` are in `[A, B]`. -/
structure IsRibbonMove (Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
    (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → ℝ → ℝ) (A a b B : ℝ) : Prop where
  /-- The region is open. -/
  isOpen : IsOpen Ω
  /-- The curves depend smoothly on the time and the parameter. -/
  contDiff_curve : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2
  /-- The heights depend smoothly on the time and the parameter. -/
  contDiff_height : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2
  /-- The moving parameters lie among the parameters of the region. -/
  le : A ≤ a ∧ a ≤ b ∧ b ≤ B
  /-- Outside `[a, b]` nothing moves. -/
  eq_zero : ∀ u τ, τ ∉ Icc a b → γ u τ = γ 0 τ ∧ m u τ = m 0 τ
  /-- The curves are regular. -/
  deriv_ne_zero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc A B, deriv (γ u) τ ≠ 0
  /-- The curves are injective. -/
  injOn : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (γ u) (Icc A B)
  /-- The moving part of the ribbon stays in the region. -/
  mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, ∀ σ ∈ Icc (-1 : ℝ) 1,
    ribbonMap (γ u) (m u) (τ, σ) ∈ Ω
  /-- The points of the ribbon in the region have their parameters in `[A, B]`. -/
  param_mem : ∀ τ σ, σ ∈ Icc (-1 : ℝ) 1 → ribbonMap (γ 0) (m 0) (τ, σ) ∈ Ω → τ ∈ Icc A B

/-- A point of a ribbon is a point of its parametrisation. -/
theorem exists_eq_ribbonMap {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {m : ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin 2) × ℝ} (hy : y ∈ ribbon γ m) :
    ∃ τ, ∃ σ ∈ Icc (-1 : ℝ) 1, y = ribbonMap γ m (τ, σ) := by
  obtain ⟨τ, hτ1, hτ2⟩ := hy
  rw [abs_le] at hτ2
  refine ⟨τ, 4 * (y.2 - m τ), ⟨by linarith, by linarith⟩, Prod.ext hτ1 ?_⟩
  simp only [ribbonMap]
  ring

/-- A point of the parametrisation of a ribbon is a point of the ribbon. -/
theorem ribbonMap_mem_ribbon (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → ℝ)
    (τ : ℝ) {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) : ribbonMap γ m (τ, σ) ∈ ribbon γ m := by
  refine ⟨τ, rfl, ?_⟩
  simp only [ribbonMap, add_sub_cancel_left]
  rw [abs_le]
  constructor <;> linarith [hσ.1, hσ.2]

/-- The vector `w` of the plane turned by a right angle. -/
def ribbonNormal (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[w 1, -w 0]

/-- The tube of the family of ribbons over the plane curves `γ v` with middle lines at the
heights `m v`, at the time `v`: the map `(ν, τ, σ) ↦ (γ v τ + ν • n, m v τ + σ / 4)`, where `n`
is the derivative of `γ v` at `τ` turned by a right angle.  Its restriction to `ν = 0` is the
parametrisation of the ribbon. -/
def ribbonTube (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → ℝ → ℝ) (v : ℝ)
    (z : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (γ v z.2.1 + z.1 • ribbonNormal (deriv (γ v) z.2.1), m v z.2.1 + z.2.2 / 4)

variable {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {m : ℝ → ℝ → ℝ}

/-- On `ν = 0` the tube is the parametrisation of the ribbon. -/
theorem ribbonTube_zero (v τ σ : ℝ) :
    ribbonTube γ m v (0, τ, σ) = ribbonMap (γ v) (m v) (τ, σ) := by
  simp [ribbonTube, ribbonMap]

/-- The right angle turn of a smooth family of vectors of the plane is smooth. -/
theorem contDiff_ribbonNormal_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : F → EuclideanSpace ℝ (Fin 2)} (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ fun x => ribbonNormal (d x) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa [ribbonNormal] using ((contDiff_piLp 2).1 hd 1)
  · simpa [ribbonNormal] using ((contDiff_piLp 2).1 hd 0).neg

/-- The derivative of a curve of a jointly smooth family of curves is a partial derivative of
the family. -/
theorem deriv_eq_fderiv_uncurry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ → F} (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2) (v τ : ℝ) :
    deriv (g v) τ = fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (v, τ) (0, 1) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (v, τ)) (v, τ) :=
    (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (v, t)) ((0 : ℝ), (1 : ℝ)) τ :=
    (hasDerivAt_const τ v).prodMk (hasDerivAt_id τ)
  exact (h1.comp_hasDerivAt τ h2).deriv

/-- The derivatives of the curves of a jointly smooth family of curves are jointly smooth. -/
theorem contDiff_deriv_uncurry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ → F} (hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (g p.1) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (g p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) p (0, 1) := by
    funext p
    exact deriv_eq_fderiv_uncurry hg p.1 p.2
  rw [h]
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The tube of a jointly smooth family of curves and heights is smooth in the time and the
point together. -/
theorem contDiff_ribbonTube (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => ribbonTube γ m p.1 p.2 := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => γ p.1 p.2.2.1 := hγ.comp hp
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => deriv (γ p.1) p.2.2.1 :=
    (contDiff_deriv_uncurry hγ).comp hp
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => m p.1 p.2.2.1 := hm.comp hp
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h5 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (h1.add (h4.smul (contDiff_ribbonNormal_comp h2))).prodMk (h3.add (h5.div_const 4))

/-- For a fixed time the tube is smooth. -/
theorem contDiff_ribbonTube_apply (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2) (v : ℝ) :
    ContDiff ℝ ∞ (ribbonTube γ m v) :=
  (contDiff_ribbonTube hγ hm).comp (contDiff_const.prodMk contDiff_id)

/-- The differential of the tube at a point `ν = 0`, in coordinates. -/
theorem fderiv_ribbonTube_apply (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2) (v τ σ : ℝ) (x : ℝ × ℝ × ℝ) :
    fderiv ℝ (ribbonTube γ m v) (0, τ, σ) x =
      (x.1 • ribbonNormal (deriv (γ v) τ) + x.2.1 • deriv (γ v) τ,
        x.2.1 * deriv (m v) τ + x.2.2 / 4) := by
  have hD : HasFDerivAt (ribbonTube γ m v) (fderiv ℝ (ribbonTube γ m v) (0, τ, σ)) (0, τ, σ) :=
    ((contDiff_ribbonTube_apply hγ hm v).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hγv : HasDerivAt (γ v) (deriv (γ v) τ) τ :=
    (((hγ.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (γ v)).differentiable
      (by simp)).differentiableAt).hasDerivAt
  have hmv : HasDerivAt (m v) (deriv (m v) τ) τ :=
    (((hm.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (m v)).differentiable
      (by simp)).differentiableAt).hasDerivAt
  have e1 : fderiv ℝ (ribbonTube γ m v) (0, τ, σ) (1, 0, 0) =
      (ribbonNormal (deriv (γ v) τ), 0) := by
    have hc : HasDerivAt (fun t : ℝ => ((t, τ, σ) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (τ, σ))
    have h1 := hD.comp_hasDerivAt_of_eq 0 hc rfl
    have h2 : HasDerivAt (fun t : ℝ => ribbonTube γ m v (t, τ, σ))
        (ribbonNormal (deriv (γ v) τ), 0) 0 := by
      have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const (ribbonNormal (deriv (γ v) τ))).const_add
        (γ v τ)
      rw [one_smul] at h3
      exact HasDerivAt.prodMk h3 (hasDerivAt_const (0 : ℝ) (m v τ + σ / 4))
    exact h1.unique h2
  have e2 : fderiv ℝ (ribbonTube γ m v) (0, τ, σ) (0, 1, 0) =
      (deriv (γ v) τ, deriv (m v) τ) := by
    have hc : HasDerivAt (fun t : ℝ => ((0, τ + t, σ) : ℝ × ℝ × ℝ)) (0, 1, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        (HasDerivAt.prodMk ((hasDerivAt_id (0 : ℝ)).const_add τ) (hasDerivAt_const (0 : ℝ) σ))
    have h1 := hD.comp_hasDerivAt_of_eq 0 hc (by simp)
    have h2 : HasDerivAt (fun t : ℝ => ribbonTube γ m v (0, τ + t, σ))
        (deriv (γ v) τ, deriv (m v) τ) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => γ v (τ + t)) (deriv (γ v) τ) 0 :=
        HasDerivAt.comp_const_add τ 0 (by simpa using hγv)
      have h4 : HasDerivAt (fun t : ℝ => m v (τ + t)) (deriv (m v) τ) 0 :=
        HasDerivAt.comp_const_add τ 0 (by simpa using hmv)
      have h5 := HasDerivAt.prodMk h3 (h4.add_const (σ / 4))
      refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp [ribbonTube]
    exact h1.unique h2
  have e3 : fderiv ℝ (ribbonTube γ m v) (0, τ, σ) (0, 0, 1) = (0, 1 / 4) := by
    have hc : HasDerivAt (fun t : ℝ => ((0, τ, σ + t) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) τ) ((hasDerivAt_id (0 : ℝ)).const_add σ))
    have h1 := hD.comp_hasDerivAt_of_eq 0 hc (by simp)
    have h2 : HasDerivAt (fun t : ℝ => ribbonTube γ m v (0, τ, σ + t)) (0, 1 / 4) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => m v τ + (σ + t) / 4) (1 / 4) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add σ).div_const 4).const_add (m v τ)
      have h5 := HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (γ v τ)) h3
      refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp [ribbonTube]
    exact h1.unique h2
  have hx : x = x.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + x.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      x.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, map_smul, e1, e2, e3]
  ext <;> simp [div_eq_mul_inv]

/-- A nonzero vector of the plane and the vector turned by a right angle are linearly
independent. -/
theorem eq_zero_of_smul_ribbonNormal_add_smul {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0)
    {x y : ℝ} (h : x • ribbonNormal w + y • w = 0) : x = 0 ∧ y = 0 := by
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
  simp only [ribbonNormal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  simp at h0 h1
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra hn
    have h2 : w 0 = 0 ∧ w 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    apply hw
    ext i
    fin_cases i <;> simp [h2.1, h2.2]
  have hx : x * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination w 1 * h0 - w 0 * h1
  have hy : y * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination w 0 * h0 + w 1 * h1
  exact ⟨(mul_eq_zero.1 hx).resolve_right hpos.ne', (mul_eq_zero.1 hy).resolve_right hpos.ne'⟩

/-- At a point `ν = 0` over a regular parameter the differential of the tube is injective. -/
theorem injective_fderiv_ribbonTube (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2) {v τ : ℝ} (σ : ℝ)
    (hw : deriv (γ v) τ ≠ 0) :
    Function.Injective (fderiv ℝ (ribbonTube γ m v) (0, τ, σ)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [fderiv_ribbonTube_apply hγ hm, Prod.mk_eq_zero] at hx
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_ribbonNormal_add_smul hw hx.1
  have h3 : x.2.2 = 0 := by
    have := hx.2
    rw [h2] at this
    linarith
  ext <;> simp [h1, h2, h3]

/-- At a point `ν = 0` over a regular parameter the tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_ribbonTube (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => m p.1 p.2) {v τ : ℝ} (σ : ℝ)
    (hw : deriv (γ v) τ ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (ribbonTube γ m v) (0, τ, σ) := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint) (Filter.Eventually.of_forall fun y =>
      (contDiff_ribbonTube_apply hγ hm v).contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have hinj := injective_fderiv_ribbonTube hγ hm σ hw
  refine ⟨hinj, ?_⟩
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ (ribbonTube γ m v) (0, τ, σ)).toLinearMap)).1 hinj

variable {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} {A a b B : ℝ}

/-- Over the parameters at which nothing moves the tube is the tube at the time `0`. -/
theorem IsRibbonMove.ribbonTube_eq (h : IsRibbonMove Ω γ m A a b B) (v : ℝ) {z : ℝ × ℝ × ℝ}
    (hz : z.2.1 ∉ Icc a b) : ribbonTube γ m v z = ribbonTube γ m 0 z := by
  have h1 := h.eq_zero v z.2.1 hz
  have h2 : deriv (γ v) z.2.1 = deriv (γ 0) z.2.1 := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with τ hτ
    exact (h.eq_zero v τ hτ).1
  simp [ribbonTube, h1.1, h1.2, h2]

/-- **The tube of a ribbon move.**  There are an open neighbourhood `W` of the moving part
`{0} × [a, b] × [-1, 1]` of the ribbon in the space of the tube and a `δ > 0` such that the
tube at the time `0` is a local diffeomorphism at the points of `W` and injective on `W`
together with the whole ribbon `{0} × [A, B] × [-1, 1]`, and the tubes at the times of
`[-δ, 1 + δ]` carry `W` into `Ω`. -/
theorem IsRibbonMove.exists_tube (h : IsRibbonMove Ω γ m A a b B) :
    ∃ (W : Set (ℝ × ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ IsOpen W ∧
      {0} ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1 ⊆ W ∧
      InjOn (ribbonTube γ m 0) (W ∪ {0} ×ˢ Icc A B ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (ribbonTube γ m 0) z) ∧
      ∀ v ∈ Icc (-δ) (1 + δ), ∀ z ∈ W, ribbonTube γ m v z ∈ Ω := by
  set K₁ : Set (ℝ × ℝ × ℝ) := {0} ×ˢ Icc A B ×ˢ Icc (-1 : ℝ) 1 with hK₁
  set K₀ : Set (ℝ × ℝ × ℝ) := {0} ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1 with hK₀
  have hK₁c : IsCompact K₁ := isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  have hK₀c : IsCompact K₀ := isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  have hK01 : K₀ ⊆ K₁ :=
    prod_mono subset_rfl (prod_mono (Icc_subset_Icc h.le.1 h.le.2.2) subset_rfl)
  have hA0 : ContDiff ℝ ∞ (ribbonTube γ m 0) :=
    contDiff_ribbonTube_apply h.contDiff_curve h.contDiff_height 0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hloc : ∀ z ∈ K₁, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (ribbonTube γ m 0) z := by
    rintro ⟨ν, τ, σ⟩ ⟨hν, hτ, hσ⟩
    obtain rfl : ν = 0 := hν
    exact isLocalDiffeomorphAt_ribbonTube h.contDiff_curve h.contDiff_height σ
      (h.deriv_ne_zero 0 h0 τ hτ)
  have hinj : InjOn (ribbonTube γ m 0) K₁ := by
    rintro ⟨ν, τ, σ⟩ ⟨hν, hτ, hσ⟩ ⟨ν', τ', σ'⟩ ⟨hν', hτ', hσ'⟩ heq
    obtain rfl : ν = 0 := hν
    obtain rfl : ν' = 0 := hν'
    rw [ribbonTube_zero, ribbonTube_zero] at heq
    simp only [ribbonMap, Prod.mk.injEq] at heq
    obtain rfl : τ = τ' := h.injOn 0 h0 hτ hτ' heq.1
    have h1 : σ = σ' := by linarith [heq.2]
    rw [h1]
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hK₁c
    (fun z _ => hA0.continuous.continuousAt) (fun z hz => by
      obtain ⟨Φ, hzΦ, hΦ⟩ := hloc z hz
      exact ⟨Φ.source, Φ.open_source.mem_nhds hzΦ, fun x hx y hy hxy =>
        Φ.injOn hx hy (by rw [← hΦ hx, ← hΦ hy]; exact hxy)⟩)
  set D : Set (ℝ × ℝ × ℝ) := {z | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (ribbonTube γ m 0) z} with hDdef
  have hD : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨Φ, hzΦ, hΦ⟩
    exact Filter.mem_of_superset (Φ.open_source.mem_nhds hzΦ) fun z' hz' => ⟨Φ, hz', hΦ⟩
  have hopen : IsOpen {p : ℝ × ℝ × ℝ × ℝ | ribbonTube γ m p.1 p.2 ∈ Ω} :=
    h.isOpen.preimage (contDiff_ribbonTube h.contDiff_curve h.contDiff_height).continuous
  have hsub : Icc (0 : ℝ) 1 ×ˢ K₀ ⊆ {p : ℝ × ℝ × ℝ × ℝ | ribbonTube γ m p.1 p.2 ∈ Ω} := by
    rintro ⟨u, ν, τ, σ⟩ ⟨hu, hν, hτ, hσ⟩
    obtain rfl : ν = 0 := hν
    show ribbonTube γ m u (0, τ, σ) ∈ Ω
    rw [ribbonTube_zero]
    exact h.mem u hu τ hτ σ hσ
  obtain ⟨U, V, hU, hV, hIU, hKV, hUV⟩ := generalized_tube_lemma isCompact_Icc hK₀c hopen hsub
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_cthickening_subset_open hU hIU
  have hδ' : Icc (-δ) (1 + δ) ⊆ U := by
    intro x hx
    apply hδU
    refine Metric.mem_cthickening_of_dist_le x (max 0 (min 1 x)) δ _
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_total x 0 with h1 | h1
    · rw [max_eq_left (le_trans (min_le_right _ _) h1)]
      constructor <;> linarith [hx.1]
    · rcases le_total x 1 with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
        constructor <;> linarith
      · rw [min_eq_left h2, max_eq_right zero_le_one]
        constructor <;> linarith [hx.2]
  refine ⟨interior t ∩ D ∩ V, δ, hδ, (isOpen_interior.inter hD).inter hV, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨⟨subset_interior_iff_mem_nhdsSet.2 ht (hK01 hz), hloc z (hK01 hz)⟩, hKV hz⟩
  · exact htinj.mono (union_subset (fun z hz => interior_subset hz.1.1)
      (subset_of_mem_nhdsSet ht))
  · exact fun z hz => hz.1.2
  · exact fun v hv z hz => hUV (mk_mem_prod (hδ' hv) hz.2)

end Skein
