/-
Integrals over the seam of families smooth in polar coordinates around a seam point.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.PolarKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FaceValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Integrals of polar families over the seam

Let `P (v, ρ, θ)` be smooth for `0 ≤ ρ` and `θ ≠ 0` in the closed half-space, and zero for
`R v < ρ`.  Then the integral over the seam points `a` of `ρ ^ (-k) • P (v, ρ, θ)`, where
`ρ θ = (t, a)`, is smooth for `0 < t` and grows at `t = 0` of every order greater than `k - n`, with
all its derivatives: a derivative in `t` raises `k` by one and one in `v` leaves it.  If `k = n`
and `P` vanishes on the face `θ 0 = 0`, then the derivative in `t` grows of every positive order
and the integral has a limit at `t = 0`, given by `P` at `ρ = 0`.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsPolarFamily`: the hypotheses on `P`.
* `QuantisationTheory.BVBFV.SeamRegularisation.polarIntegral`: the integral.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_polarIntegral`: the growth.
* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_heightDeriv_polarIntegral`: that of the
  derivative in the height.
* `QuantisationTheory.BVBFV.SeamRegularisation.tendsto_polarIntegral`: the limit.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Metric Module Function
open QuantisationTheory.BVBFV.CrossPropagator
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n k : ℕ} {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set X} {R : X → ℝ}

/-- Parameters, a radius and a direction. -/
abbrev PolarArgument (n : ℕ) (X : Type*) : Type _ :=
  X × (ℝ × EuclideanSpace ℝ (Fin (n + 1)))

/-- The radii from zero on and the nonzero directions into the closed half-space, over `U`. -/
def polarFamilyDomain (n : ℕ) (U : Set X) : Set (PolarArgument n X) :=
  U ×ˢ (Ici 0 ×ˢ {θ | θ ≠ 0 ∧ 0 ≤ θ 0})

/-- **A polar family**: smooth on the closed domain and zero beyond the radius `R`. -/
structure IsPolarFamily (U : Set X) (R : X → ℝ) (P : PolarArgument n X → W) : Prop where
  smooth : ContDiffOn ℝ ∞ P (polarFamilyDomain n U)
  continuous_radius : ContinuousOn R U
  support : ∀ p ∈ polarFamilyDomain n U, R p.1 < p.2.1 → P p = 0

/-- The vector of height `t` over the seam vector `a`. -/
def polarPoint (t : ℝ) (a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  t • normalVector + seamInclusion a

/-- The family as a function of the vector `d`, with the power `-k` of its length. -/
def polarFunction (k : ℕ) (P : PolarArgument n X → W) (v : X)
    (d : EuclideanSpace ℝ (Fin (n + 1))) : W :=
  (‖d‖ ^ k)⁻¹ • P (v, ‖d‖, ‖d‖⁻¹ • d)

/-- **The integral over the seam.** -/
def polarIntegral (k : ℕ) (P : PolarArgument n X → W) (p : X × (Unit → ℝ)) : W :=
  ∫ a : EuclideanSpace ℝ (Fin n), polarFunction k P p.1 (polarPoint (p.2 ()) a)

/-- The derivative in the parameters. -/
def parameterPart (U : Set X) (P : PolarArgument n X → W) (v : X) (p : PolarArgument n X) : W :=
  fderivWithin ℝ P (polarFamilyDomain n U) p (v, 0, 0)

/-- The derivative in the radius. -/
def radialPart (U : Set X) (P : PolarArgument n X → W) (p : PolarArgument n X) : W :=
  fderivWithin ℝ P (polarFamilyDomain n U) p (0, 1, 0)

/-- The derivative in the vector, with one more power of the length in the denominator. -/
def pointPart (U : Set X) (k : ℕ) (P : PolarArgument n X → W)
    (e : EuclideanSpace ℝ (Fin (n + 1))) (p : PolarArgument n X) : W :=
  (p.2.1 * ⟪p.2.2, e⟫) • radialPart U P p +
    fderivWithin ℝ P (polarFamilyDomain n U) p (0, 0, e - ⟪p.2.2, e⟫ • p.2.2) -
      (k * ⟪p.2.2, e⟫) • P p

/-- The family times the radius. -/
def radialMul (P : PolarArgument n X → W) (p : PolarArgument n X) : W :=
  p.2.1 • P p

/-! ### Points -/

/-- The height of a point. -/
@[simp] theorem polarPoint_zero (t : ℝ) (a : EuclideanSpace ℝ (Fin n)) : polarPoint t a 0 = t := by
  simp [polarPoint]

/-- The seam part of a point. -/
@[simp] theorem horizontal_polarPoint (t : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    horizontal (polarPoint t a) = a := by
  ext i
  simp [polarPoint]

/-- The height is at most the length. -/
theorem le_norm_polarPoint (t : ℝ) (a : EuclideanSpace ℝ (Fin n)) : t ≤ ‖polarPoint t a‖ := by
  simpa using (le_abs_self _).trans (abs_apply_zero_le (polarPoint t a))

/-- The seam part is at most the length. -/
theorem norm_le_norm_polarPoint (t : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    ‖a‖ ≤ ‖polarPoint t a‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_height_horizontal, horizontal_polarPoint]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Points scale. -/
theorem smul_polarPoint (s t : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    s • polarPoint t a = polarPoint (s * t) (s • a) := by
  simp [polarPoint, smul_add, smul_smul]

/-- A point with positive height is not zero. -/
theorem norm_polarPoint_pos {t : ℝ} (ht : 0 < t) (a : EuclideanSpace ℝ (Fin n)) :
    0 < ‖polarPoint t a‖ :=
  ht.trans_le (le_norm_polarPoint t a)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- A vector into the half-space in polar coordinates lies in the domain. -/
theorem mem_polarFamilyDomain {v : X} (hv : v ∈ U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {d : EuclideanSpace ℝ (Fin (n + 1))} (hd : d ≠ 0) (hd0 : 0 ≤ d 0) :
    ((v, ρ, ‖d‖⁻¹ • d) : PolarArgument n X) ∈ polarFamilyDomain n U :=
  ⟨hv, hρ, smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hd)) hd, by simp; positivity⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- A point with positive height in polar coordinates lies in the domain. -/
theorem polarPoint_mem {v : X} (hv : v ∈ U) {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t)
    (a : EuclideanSpace ℝ (Fin n)) :
    ((v, ρ, ‖polarPoint t a‖⁻¹ • polarPoint t a) : PolarArgument n X) ∈ polarFamilyDomain n U :=
  mem_polarFamilyDomain hv hρ (norm_pos_iff.1 (norm_polarPoint_pos ht a)) (by simpa using ht.le)

/-- The domain has unique derivatives. -/
theorem uniqueDiffOn_polarFamilyDomain (hU : IsOpen U) :
    UniqueDiffOn ℝ (polarFamilyDomain n U) := by
  refine hU.uniqueDiffOn.prod ((uniqueDiffOn_Ici 0).prod ?_)
  set p := (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
  have hc : Convex ℝ {θ : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ θ 0} :=
    convex_halfSpace_ge p.toLinearMap.isLinear 0
  have hi : (interior {θ : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ θ 0}).Nonempty :=
    ⟨normalVector, interior_maximal (t := {θ : EuclideanSpace ℝ (Fin (n + 1)) | 0 < θ 0})
      (fun θ h => le_of_lt (show 0 < θ 0 from h))
      (isOpen_Ioi.preimage p.continuous : IsOpen (p ⁻¹' Ioi 0))
      (show (0 : ℝ) < normalVector 0 by simp)⟩
  rw [show {θ : EuclideanSpace ℝ (Fin (n + 1)) | θ ≠ 0 ∧ 0 ≤ θ 0} = {θ | 0 ≤ θ 0} ∩ {0}ᶜ from
    by ext; simp [and_comm]]
  exact (uniqueDiffOn_convex hc hi).inter isOpen_compl_singleton

omit [NormedSpace ℝ X] in
/-- Where the radius and the height are positive the domain is a neighbourhood. -/
theorem polarFamilyDomain_mem_nhds (hU : IsOpen U) {p : PolarArgument n X} (hv : p.1 ∈ U)
    (hρ : 0 < p.2.1) (hθ : 0 < p.2.2 0) : polarFamilyDomain n U ∈ 𝓝 p := by
  set q := (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
  refine mem_of_superset ((hU.prod (isOpen_Ioi.prod (isOpen_Ioi.preimage q.continuous))).mem_nhds
    (show p ∈ U ×ˢ (Ioi (0 : ℝ) ×ˢ (q ⁻¹' Ioi 0)) from ⟨hv, hρ, hθ⟩)) ?_
  rintro ⟨v, ρ, θ⟩ ⟨h1, h2, h3⟩
  replace h3 : 0 < θ 0 := h3
  exact ⟨h1, le_of_lt (show 0 < ρ from h2), fun h => by simp [show θ = 0 from h] at h3, h3.le⟩

/-! ### Families made from a family -/

variable {P Q : PolarArgument n X → W}

namespace IsPolarFamily

variable (hU : IsOpen U) (h : IsPolarFamily U R P)
include hU h

/-- The derivative of a family is smooth. -/
theorem contDiffOn_fderivWithin :
    ContDiffOn ℝ ∞ (fderivWithin ℝ P (polarFamilyDomain n U)) (polarFamilyDomain n U) :=
  h.smooth.fderivWithin (uniqueDiffOn_polarFamilyDomain hU) (by simp)

/-- The derivative vanishes beyond the radius. -/
theorem fderivWithin_eq_zero {p : PolarArgument n X} (hp : p ∈ polarFamilyDomain n U)
    (hR : R p.1 < p.2.1) : fderivWithin ℝ P (polarFamilyDomain n U) p = 0 := by
  have hev : ∀ᶠ q in 𝓝[polarFamilyDomain n U] p, P q = 0 := by
    have hc : ContinuousAt (fun q : PolarArgument n X => R q.1) p :=
      (h.continuous_radius.continuousAt (hU.mem_nhds hp.1)).comp continuous_fst.continuousAt
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hc.eventually_lt (continuous_fst.comp continuous_snd).continuousAt hR)] with q hq hlt
      using h.support q hq hlt
  rw [Filter.EventuallyEq.fderivWithin_eq (f := fun _ => (0 : W)) hev (h.support p hp hR),
    fderivWithin_const_apply]

/-- The derivative in the parameters is a family. -/
theorem parameterPart (v : X) :
    IsPolarFamily U R (SeamRegularisation.parameterPart U P v) where
  smooth := (h.contDiffOn_fderivWithin hU).clm_apply contDiffOn_const
  continuous_radius := h.continuous_radius
  support p hp hR := by simp [SeamRegularisation.parameterPart, h.fderivWithin_eq_zero hU hp hR]

/-- The derivative in the radius is a family. -/
theorem radialPart : IsPolarFamily U R (SeamRegularisation.radialPart U P) where
  smooth := (h.contDiffOn_fderivWithin hU).clm_apply contDiffOn_const
  continuous_radius := h.continuous_radius
  support p hp hR := by simp [SeamRegularisation.radialPart, h.fderivWithin_eq_zero hU hp hR]

/-- The derivative in the vector is a family. -/
theorem pointPart (k : ℕ) (e : EuclideanSpace ℝ (Fin (n + 1))) :
    IsPolarFamily U R (SeamRegularisation.pointPart U k P e) where
  smooth := by
    have hθ : ContDiff ℝ ∞ fun p : PolarArgument n X => ⟪p.2.2, e⟫ :=
      (contDiff_snd.comp contDiff_snd).inner ℝ contDiff_const
    refine (((contDiff_fst.comp contDiff_snd).mul hθ).contDiffOn.smul
      (h.radialPart hU).smooth |>.add ((h.contDiffOn_fderivWithin hU).clm_apply
        (contDiffOn_const.prodMk (contDiffOn_const.prodMk (contDiff_const.sub
          (hθ.smul (contDiff_snd.comp contDiff_snd))).contDiffOn)))).sub
      ((contDiff_const.mul hθ).contDiffOn.smul h.smooth)
  continuous_radius := h.continuous_radius
  support p hp hR := by
    simp [SeamRegularisation.pointPart, SeamRegularisation.radialPart,
      h.fderivWithin_eq_zero hU hp hR, h.support p hp hR]

omit hU in
/-- The family times the radius is a family. -/
theorem radialMul : IsPolarFamily U R (SeamRegularisation.radialMul P) where
  smooth := (contDiff_fst.comp contDiff_snd).contDiffOn.smul h.smooth
  continuous_radius := h.continuous_radius
  support p hp hR := by simp [SeamRegularisation.radialMul, h.support p hp hR]

/-- On the face the derivative in the parameters vanishes if the family does. -/
theorem parameterPart_eq_zero (hface : ∀ p ∈ polarFamilyDomain n U, p.2.2 0 = 0 → P p = 0)
    (v : X) {p : PolarArgument n X} (hp : p ∈ polarFamilyDomain n U) (h0 : p.2.2 0 = 0) :
    SeamRegularisation.parameterPart U P v p = 0 := by
  set γ : ℝ → PolarArgument n X := fun s => (p.1 + s • v, p.2)
  have hγ : HasDerivAt γ (v, 0, 0) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1).congr_deriv (one_smul ℝ v)).prodMk
      (hasDerivAt_const (0 : ℝ) p.2)
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ polarFamilyDomain n U := by
    filter_upwards [(hU.preimage (by fun_prop : Continuous fun s : ℝ => p.1 + s • v)).mem_nhds
      (show (0 : ℝ) ∈ (fun s : ℝ => p.1 + s • v) ⁻¹' U by simpa using hp.1)] with s hs
      using ⟨hs, hp.2⟩
  have hd : HasDerivWithinAt (fun s => P (γ s)) (SeamRegularisation.parameterPart U P v p)
      {s | γ s ∈ polarFamilyDomain n U} 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0
      (h.smooth.differentiableOn (by simp) p hp).hasFDerivWithinAt hγ.hasDerivWithinAt
      (fun s hs => hs) (by simp [γ])
  exact ((hd.hasDerivAt hmem).congr_of_eventuallyEq
    (hmem.mono fun s hs => (hface _ hs h0).symm)).unique (hasDerivAt_const 0 (0 : W))

omit hU in
/-- On the face the derivative in the radius vanishes if the family does. -/
theorem radialPart_eq_zero (hface : ∀ p ∈ polarFamilyDomain n U, p.2.2 0 = 0 → P p = 0)
    {p : PolarArgument n X} (hp : p ∈ polarFamilyDomain n U) (h0 : p.2.2 0 = 0) :
    SeamRegularisation.radialPart U P p = 0 := by
  set γ : ℝ → PolarArgument n X := fun s => (p.1, s, p.2.2)
  have hγ : HasDerivAt γ (0, 1, 0) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have hmem : ∀ s ∈ Ici (0 : ℝ), γ s ∈ polarFamilyDomain n U := fun s hs => ⟨hp.1, hs, hp.2.2⟩
  have hd : HasDerivWithinAt (fun s => P (γ s)) (SeamRegularisation.radialPart U P p)
      (Ici 0) p.2.1 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq p.2.1
      (h.smooth.differentiableOn (by simp) p hp).hasFDerivWithinAt hγ.hasDerivWithinAt hmem rfl
  exact (uniqueDiffOn_Ici (0 : ℝ) p.2.1 hp.2.1).eq_deriv _ hd
    ((hasDerivWithinAt_const p.2.1 _ (0 : W)).congr
      (fun s hs => hface _ (hmem s hs) h0) (hface _ (hmem _ hp.2.1) h0))

/-- The derivative in the parameters of a multiple of the radius. -/
theorem parameterPart_radialMul (v : X) : EqOn
    (SeamRegularisation.parameterPart U (SeamRegularisation.radialMul P) v)
    (SeamRegularisation.radialMul (SeamRegularisation.parameterPart U P v))
    (polarFamilyDomain n U) := fun p hp => by
  have hr : HasFDerivWithinAt (fun q : PolarArgument n X => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ X _))
      (polarFamilyDomain n U) p :=
    hasFDerivAt_snd.fst.hasFDerivWithinAt
  have := hr.smul (h.smooth.differentiableOn (by simp) p hp).hasFDerivWithinAt
  rw [SeamRegularisation.parameterPart, show SeamRegularisation.radialMul P =
    (fun q : PolarArgument n X => q.2.1) • P from rfl,
    this.fderivWithin (uniqueDiffOn_polarFamilyDomain hU p hp)]
  simp [SeamRegularisation.radialMul, SeamRegularisation.parameterPart]

/-- The derivative in the vector of a multiple of the radius. -/
theorem pointPart_radialMul (k : ℕ) (e : EuclideanSpace ℝ (Fin (n + 1))) : EqOn
    (SeamRegularisation.pointPart U k (SeamRegularisation.radialMul P) e)
    (SeamRegularisation.radialMul fun p =>
      ⟪p.2.2, e⟫ • P p + SeamRegularisation.pointPart U k P e p)
    (polarFamilyDomain n U) := fun p hp => by
  have hr : HasFDerivWithinAt (fun q : PolarArgument n X => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ X _))
      (polarFamilyDomain n U) p :=
    hasFDerivAt_snd.fst.hasFDerivWithinAt
  have := hr.smul (h.smooth.differentiableOn (by simp) p hp).hasFDerivWithinAt
  simp only [SeamRegularisation.pointPart, SeamRegularisation.radialPart]
  rw [show SeamRegularisation.radialMul P = (fun q : PolarArgument n X => q.2.1) • P from rfl,
    this.fderivWithin (uniqueDiffOn_polarFamilyDomain hU p hp)]
  simp only [SeamRegularisation.radialMul, Pi.smul_apply', add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  module

end IsPolarFamily

/-! ### Smoothness and derivatives of the integral -/

/-- The vectors with positive height and the parameters in `U`. -/
theorem contDiffOn_polarFunction (h : IsPolarFamily U R P) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun q : X × EuclideanSpace ℝ (Fin (n + 1)) => polarFunction k P q.1 q.2)
      (U ×ˢ {d | 0 < d 0}) := by
  have hne : ∀ q ∈ U ×ˢ {d : EuclideanSpace ℝ (Fin (n + 1)) | 0 < d 0}, q.2 ≠ 0 := fun q hq h0 =>
    by simp [h0] at hq
  have hn : ContDiffOn ℝ ∞ (fun q : X × EuclideanSpace ℝ (Fin (n + 1)) => ‖q.2‖)
      (U ×ˢ {d | 0 < d 0}) :=
    contDiffOn_snd.norm ℝ hne
  refine ((hn.pow k).inv fun q hq => pow_ne_zero k (norm_ne_zero_iff.2 (hne q hq))).smul
    (h.smooth.comp (contDiffOn_fst.prodMk (hn.prodMk
      ((hn.inv fun q hq => norm_ne_zero_iff.2 (hne q hq)).smul contDiffOn_snd))) fun q hq =>
        mem_polarFamilyDomain hq.1 (norm_nonneg _) (hne q hq) (le_of_lt hq.2))

/-- The derivative of the family as a function of the vector. -/
theorem fderiv_polarFunction (hU : IsOpen U) (h : IsPolarFamily U R P) (k : ℕ) {v : X}
    (hv : v ∈ U) {d : EuclideanSpace ℝ (Fin (n + 1))} (hd : 0 < d 0) (v' : X)
    (e : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fun q : X × EuclideanSpace ℝ (Fin (n + 1)) => polarFunction k P q.1 q.2) (v, d)
        (v', e) =
      polarFunction k (parameterPart U P v') v d +
        polarFunction (k + 1) (pointPart U k P e) v d := by
  have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hd
  have hρ : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set θ := ‖d‖⁻¹ • d
  have hO : IsOpen (U ×ˢ {d : EuclideanSpace ℝ (Fin (n + 1)) | 0 < d 0}) := hU.prod
    (isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous)
  have hline : HasDerivAt (fun s : ℝ => d + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add d
  have hf := (((contDiffOn_polarFunction h k).contDiffAt (hO.mem_nhds (show (v, d) ∈ _ from
    ⟨hv, hd⟩))).differentiableAt (by simp)).hasFDerivAt
  have hleft := hf.comp_hasDerivAt_of_eq (0 : ℝ)
    ((((hasDerivAt_id (0 : ℝ)).smul_const v').const_add v).prodMk hline) (by simp)
  have hnorm : HasDerivAt (fun s : ℝ => ‖d + s • e‖) ⟪θ, e⟫ 0 := by
    have := hline.norm_sq.sqrt (by simp [hd0])
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at this
    refine this.congr_deriv ?_
    rw [real_inner_smul_left]
    field_simp
  have hne0 : ‖d + (0 : ℝ) • e‖ ≠ 0 := by simp [hd0]
  have hθ : HasDerivAt (fun s : ℝ => ‖d + s • e‖⁻¹ • (d + s • e))
      (‖d‖⁻¹ • (e - ⟪θ, e⟫ • θ)) 0 := by
    refine ((hnorm.inv hne0).smul hline).congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.inv_apply, θ]
    match_scalars <;> field_simp
  have hP : HasFDerivAt P (fderivWithin ℝ P (polarFamilyDomain n U) (v, ‖d‖, θ))
      (v, ‖d‖, θ) :=
    (h.smooth.differentiableOn (by simp) _ (mem_polarFamilyDomain hv hρ.le hd0 hd.le)
      ).hasFDerivWithinAt.hasFDerivAt (polarFamilyDomain_mem_nhds hU hv hρ
        (show 0 < θ 0 by simpa [θ] using mul_pos (inv_pos.2 hρ) hd))
  have hright := ((hnorm.pow k).inv (pow_ne_zero k hne0)).smul
    (hP.comp_hasDerivAt_of_eq (0 : ℝ) (((((hasDerivAt_id (0 : ℝ)).smul_const v').const_add v)
      ).prodMk (hnorm.prodMk hθ)) (by simp [θ]))
  have heq := hleft.unique (f₁' := _) (hright.congr_of_eventuallyEq (Eventually.of_forall
    fun s => by simp [polarFunction]))
  simp only [id_eq, one_smul] at heq
  rw [heq]
  set T := fderivWithin ℝ P (polarFamilyDomain n U) (v, ‖d‖, θ)
  rw [show ((v', ⟪θ, e⟫, ‖d‖⁻¹ • (e - ⟪θ, e⟫ • θ)) : PolarArgument n X) =
    (v', 0, 0) + ⟪θ, e⟫ • ((0 : X), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1)))) +
      ‖d‖⁻¹ • ((0 : X), (0 : ℝ), e - ⟪θ, e⟫ • θ) by simp, map_add, map_add, map_smul, map_smul]
  simp only [polarFunction, parameterPart, pointPart, radialPart, Pi.inv_apply, Pi.pow_apply,
    comp_apply, zero_smul, add_zero]
  simp only [show ‖d‖⁻¹ • d = θ from rfl, smul_add, smul_sub, smul_smul]
  rcases k with _ | k
  · simp only [CharP.cast_eq_zero, zero_mul, neg_zero, zero_div, pow_zero, zero_add, pow_one]
    match_scalars <;> field_simp
    ring_nf
  · simp only [Nat.add_sub_cancel, pow_succ]
    match_scalars <;> field_simp

section Integral

variable (hU : IsOpen U) (h : IsPolarFamily U R P)
include hU h

omit hU in
/-- The integrand is smooth. -/
theorem contDiffOn_polarIntegrand (k : ℕ) :
    ContDiffOn ℝ ∞ (↿fun (p : X × (Unit → ℝ)) (a : EuclideanSpace ℝ (Fin n)) =>
      polarFunction k P p.1 (polarPoint (p.2 ()) a))
      ((U ×ˢ univ.pi fun _ => Ioi 0) ×ˢ univ) := by
  have hπ : ContDiff ℝ ∞ fun q : (X × (Unit → ℝ)) × EuclideanSpace ℝ (Fin n) =>
      (q.1.1, polarPoint (q.1.2 ()) q.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((((contDiff_apply ℝ ℝ ()).comp
      (contDiff_snd.comp contDiff_fst)).smul contDiff_const).add
        (seamInclusion.contDiff.comp contDiff_snd))
  refine ((contDiffOn_polarFunction h k).comp hπ.contDiffOn ?_).congr fun q _ => rfl
  rintro ⟨⟨v, t⟩, a⟩ ⟨⟨hv, ht⟩, -⟩
  exact ⟨hv, by simpa using ht () (mem_univ _)⟩

omit hU in
/-- The integrand has bounded support. -/
theorem norm_le_of_polarIntegrand_ne_zero (k : ℕ) {p : X × (Unit → ℝ)}
    (hp : p ∈ U ×ˢ univ.pi fun _ => Ioi 0) {a : EuclideanSpace ℝ (Fin n)}
    (ha : polarFunction k P p.1 (polarPoint (p.2 ()) a) ≠ 0) : ‖a‖ ≤ R p.1 := by
  refine (norm_le_norm_polarPoint (p.2 ()) a).trans (not_lt.1 fun hlt => ha ?_)
  have := h.support _ (polarPoint_mem hp.1 (norm_nonneg (polarPoint (p.2 ()) a))
    (hp.2 () (mem_univ _)) a) hlt
  simp [polarFunction, this]

omit hU in
/-- The bound of the supports is continuous. -/
theorem continuousOn_radius_fst :
    ContinuousOn (fun p : X × (Unit → ℝ) => R p.1) (U ×ˢ univ.pi fun _ => Ioi 0) :=
  h.continuous_radius.comp continuousOn_fst fun _ hp => hp.1

/-- **The integral is smooth** at positive heights. -/
theorem contDiffOn_polarIntegral (k : ℕ) :
    ContDiffOn ℝ ∞ (polarIntegral k P) (U ×ˢ univ.pi fun _ => Ioi 0) :=
  AngularForm.contDiffOn_integral (hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi))
    (contDiffOn_polarIntegrand h k) (continuousOn_radius_fst h)
    fun _ hp _ ha => norm_le_of_polarIntegrand_ne_zero h k hp ha

/-- Its derivative. -/
theorem fderiv_polarIntegral (k : ℕ) {p : X × (Unit → ℝ)}
    (hp : p ∈ U ×ˢ univ.pi fun _ => Ioi 0) (w : X × (Unit → ℝ)) :
    fderiv ℝ (polarIntegral k P) p w = ∫ a : EuclideanSpace ℝ (Fin n),
      (polarFunction k (parameterPart U P w.1) p.1 (polarPoint (p.2 ()) a) +
        polarFunction (k + 1) (pointPart U k P (w.2 () • normalVector)) p.1
          (polarPoint (p.2 ()) a)) := by
  refine (AngularForm.fderiv_integral_apply (μ := volume)
    (f := fun (p : X × (Unit → ℝ)) (a : EuclideanSpace ℝ (Fin n)) =>
      polarFunction k P p.1 (polarPoint (p.2 ()) a))
    (hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi))
    (contDiffOn_polarIntegrand h k) (continuousOn_radius_fst h)
    (fun _ hq _ ha => norm_le_of_polarIntegrand_ne_zero h k hq ha) hp w).trans
    (integral_congr_ae (Eventually.of_forall fun a => ?_))
  have hd : 0 < polarPoint (p.2 ()) a 0 := by simpa using hp.2 () (mem_univ _)
  have hO : IsOpen (U ×ˢ {d : EuclideanSpace ℝ (Fin (n + 1)) | 0 < d 0}) := hU.prod
    (isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous)
  have hf := (((contDiffOn_polarFunction h k).contDiffAt (hO.mem_nhds
    (show (p.1, polarPoint (p.2 ()) a) ∈ _ from ⟨hp.1, hd⟩))).differentiableAt
    (by simp)).hasFDerivAt
  have hg : HasFDerivAt (fun q : X × (Unit → ℝ) => (q.1, polarPoint (q.2 ()) a))
      ((ContinuousLinearMap.fst ℝ X (Unit → ℝ)).prod ((((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Unit => ℝ) ()).comp (ContinuousLinearMap.snd ℝ X (Unit → ℝ)))).smulRight
          (normalVector : EuclideanSpace ℝ (Fin (n + 1))))) p :=
    hasFDerivAt_fst.prodMk ((((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Unit => ℝ) ()).comp (ContinuousLinearMap.snd ℝ X (Unit → ℝ))).smulRight
        (normalVector : EuclideanSpace ℝ (Fin (n + 1)))).hasFDerivAt.add_const _)
  show fderiv ℝ ((fun q : X × EuclideanSpace ℝ (Fin (n + 1)) => polarFunction k P q.1 q.2) ∘
    fun q : X × (Unit → ℝ) => (q.1, polarPoint (q.2 ()) a)) p w = _
  rw [(hf.comp p hg).fderiv]
  exact fderiv_polarFunction hU h k hp.1 hd w.1 _

/-- The derivative in the parameters. -/
theorem fderiv_polarIntegral_parameter (k : ℕ) (v : X) :
    EqOn (fun p => fderiv ℝ (polarIntegral k P) p (v, 0))
      (polarIntegral k (parameterPart U P v)) (U ×ˢ univ.pi fun _ => Ioi 0) := fun p hp => by
  refine (fderiv_polarIntegral hU h k hp _).trans (integral_congr_ae
    (Eventually.of_forall fun a => ?_))
  simp [polarFunction, pointPart, Prod.mk_zero_zero]

/-- The derivative in the height. -/
theorem fderiv_polarIntegral_height (k : ℕ) :
    EqOn (heightDeriv (polarIntegral k P))
      (polarIntegral (k + 1) (pointPart U k P normalVector))
      (U ×ˢ univ.pi fun _ => Ioi 0) := fun p hp => by
  refine (fderiv_polarIntegral hU h k hp _).trans (integral_congr_ae
    (Eventually.of_forall fun a => ?_))
  simp [polarFunction, parameterPart, Prod.mk_zero_zero]

end Integral

/-! ### Bounds -/

/-- The power of the length that is integrable over the seam, with a bound for small powers. -/
def radialWeight (R₀ δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (ball 0 R₀).indicator (fun a => ‖a‖ ^ (δ - n) + R₀ ^ (δ - n)) a

/-- It is integrable. -/
theorem integrable_radialWeight (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (radialWeight (n := n) R₀ δ) := by
  refine IntegrableOn.integrable_indicator (IntegrableOn.add ?_ ?_) measurableSet_ball
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine (integrableOn_const (C := (0 : ℝ) ^ δ) measure_ball_lt_top.ne).congr_fun
        (fun a _ => ?_) measurableSet_ball
      simp [Subsingleton.elim a 0]
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
    rw [integrableOn_fun_norm_addHaar volume (f := fun y => y ^ (δ - n))]
    refine (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R₀)
      (show -1 < δ - 1 by linarith)).1).mono_set Ioo_subset_Ioc_self).congr_fun
      (fun y hy => ?_) measurableSet_Ioo
    rw [finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast y (n - 1),
      ← Real.rpow_add hy.1, Nat.cast_sub hn]
    push_cast
    ring_nf
  · exact integrableOn_const measure_ball_lt_top.ne

/-- A bound for the family gives one for the integral. -/
theorem norm_polarIntegral_le (h : IsPolarFamily U R P) {k : ℕ} {δ R₀ t M : ℝ} (hδ : 0 < δ)
    (hnk : n ≤ k) {v : X} (hv : v ∈ U) (hR : R v < R₀) (ht : 0 < t) (hM : 0 ≤ M)
    (hb : ∀ a, ‖polarPoint (n := n) t a‖ ≤ R₀ →
      ‖P (v, ‖polarPoint t a‖, ‖polarPoint t a‖⁻¹ • polarPoint t a)‖ ≤ M) :
    ‖polarIntegral k P (v, fun _ => t)‖ ≤
      M * (∫ a, radialWeight (n := n) R₀ δ a) * t ^ (-((k : ℝ) - n + δ)) := by
  have hae : ∀ᵐ a : EuclideanSpace ℝ (Fin n), δ < n → a ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun a h => absurd hδ (not_lt.2 (by simpa using h.le))
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
    filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin n))] with a ha using fun _ => ha
  have he : 0 ≤ (k : ℝ) - n + δ := by
    have : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
    linarith
  rw [mul_assoc, mul_comm (∫ _, _), ← mul_assoc, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_radialWeight R₀ hδ).const_mul _)
    (hae.mono fun a ha => ?_)
  have hR₀ : ‖polarPoint t a‖ ≤ R₀ → 0 ≤ R₀ := (norm_nonneg _).trans
  have hw : 0 ≤ radialWeight R₀ δ a := indicator_nonneg (fun b hb => add_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg
      ((norm_nonneg b).trans (mem_ball_zero_iff.1 hb).le) _)) a
  by_cases h0 : P (v, ‖polarPoint t a‖, ‖polarPoint t a‖⁻¹ • polarPoint t a) = 0
  · simpa [polarFunction, h0] using mul_nonneg (mul_nonneg hM (Real.rpow_nonneg ht.le _)) hw
  have hρ := norm_polarPoint_pos ht a
  have hρR : ‖polarPoint t a‖ < R₀ := (not_lt.1 fun hlt => h0
    (h.support _ (polarPoint_mem hv hρ.le ht a) hlt)).trans_lt hR
  rw [polarFunction, norm_smul, norm_inv, norm_pow, norm_norm, radialWeight,
    indicator_of_mem (mem_ball_zero_iff.2 ((norm_le_norm_polarPoint t a).trans_lt hρR))]
  refine (mul_le_mul_of_nonneg_left (hb a hρR.le) (by positivity)).trans ?_
  rw [mul_comm _ M, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM
  set ρ := ‖polarPoint t a‖
  have hsplit : (ρ ^ k)⁻¹ = ρ ^ (-((k : ℝ) - n + δ)) * ρ ^ (δ - n) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_natCast, ← Real.rpow_neg hρ.le]
    congr 1
    ring
  rw [hsplit]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos ht (le_norm_polarPoint t a) (neg_nonpos.2 he)) ?_
    (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg ht.le _)
  rcases le_or_gt (n : ℝ) δ with hn | hn
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_le_rpow hρ.le hρR.le (sub_nonneg.2 hn))
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 (ha hn))
      (norm_le_norm_polarPoint t a) (sub_neg.2 hn).le) (Real.rpow_nonneg (hρ.trans hρR).le _)

omit [NormedSpace ℝ X] in
/-- A continuous function of the arguments is bounded near a parameter on a compact set. -/
theorem exists_bound_nhds {Y : Type*} [SeminormedAddCommGroup Y] {g : PolarArgument n X → Y}
    (hg : ContinuousOn g (polarFamilyDomain n U)) {x : X}
    {K : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKD : ∀ q ∈ K, (x, q) ∈ polarFamilyDomain n U) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ v in 𝓝 x, ∀ q ∈ K, (v, q) ∈ polarFamilyDomain n U → ‖g (v, q)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn hKD)
  refine ⟨|M| + 1, by positivity, hK.eventually_forall_of_forall_eventually fun q hq => ?_⟩
  exact eventually_nhdsWithin_iff.1 (((hg (x, q) (hKD q hq)).norm.eventually_lt
    continuousWithinAt_const (((hM q hq).trans (le_abs_self M)).trans_lt (lt_add_one _))).mono
      fun z hz => hz.le)

/-- Directions into the half-space with a length between one half and one are a compact set. -/
theorem isCompact_directions :
    IsCompact {θ : EuclideanSpace ℝ (Fin (n + 1)) | ‖θ‖ ≤ 1 ∧ 1 / 2 ≤ ‖θ‖ ∧ 0 ≤ θ 0} := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin (n + 1)) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous))) fun θ hθ => ?_
  simpa using hθ.1

/-- A family is bounded near a parameter. -/
theorem IsPolarFamily.exists_bound (h : IsPolarFamily U R P) {x : X} (hx : x ∈ U) (R₀ : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ v in 𝓝 x, v ∈ U → ∀ ρ ∈ Icc 0 R₀,
      ∀ θ : EuclideanSpace ℝ (Fin (n + 1)), ‖θ‖ = 1 → 0 ≤ θ 0 → ‖P (v, ρ, θ)‖ ≤ M := by
  have hne : ∀ θ : EuclideanSpace ℝ (Fin (n + 1)), 1 / 2 ≤ ‖θ‖ → θ ≠ 0 := fun θ hθ h0 => by
    rw [h0, norm_zero] at hθ; linarith
  obtain ⟨M, hM, hev⟩ := exists_bound_nhds h.smooth.continuousOn
    (isCompact_Icc.prod isCompact_directions)
    fun q (hq : q ∈ Icc 0 R₀ ×ˢ {θ : EuclideanSpace ℝ (Fin (n + 1)) |
      ‖θ‖ ≤ 1 ∧ 1 / 2 ≤ ‖θ‖ ∧ 0 ≤ θ 0}) => ⟨hx, hq.1.1, hne _ hq.2.2.1, hq.2.2.2⟩
  refine ⟨M, hM, hev.mono fun v hv hvU ρ hρ θ hθ hθ0 => hv (ρ, θ)
    ⟨hρ, hθ.le, by rw [hθ]; norm_num, hθ0⟩ ⟨hvU, hρ.1, hne _ (by rw [hθ]; norm_num), hθ0⟩⟩

/-- **A family zero on the face is bounded by the height of the direction.** -/
theorem IsPolarFamily.exists_face_bound (hU : IsOpen U) (h : IsPolarFamily U R P)
    (hface : ∀ p ∈ polarFamilyDomain n U, p.2.2 0 = 0 → P p = 0) {x : X} (hx : x ∈ U) (R₀ : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ᶠ v in 𝓝 x, v ∈ U → ∀ ρ ∈ Icc 0 R₀,
      ∀ θ : EuclideanSpace ℝ (Fin (n + 1)), ‖θ‖ = 1 → 0 ≤ θ 0 → ‖P (v, ρ, θ)‖ ≤ L * θ 0 := by
  obtain ⟨M₀, hM₀, hev₀⟩ := h.exists_bound hx R₀
  set S := {θ : EuclideanSpace ℝ (Fin (n + 1)) | ‖θ‖ ≤ 1 ∧ 1 / 2 ≤ ‖θ‖ ∧ 0 ≤ θ 0}
  have hne : ∀ θ ∈ S, θ ≠ 0 := fun θ hθ h0 => by
    have := hθ.2.1; rw [h0, norm_zero] at this; linarith
  obtain ⟨M₁, hM₁, hev₁⟩ := exists_bound_nhds (h.contDiffOn_fderivWithin hU).continuousOn (x := x)
    ((isCompact_Icc (a := (0 : ℝ)) (b := R₀)).prod isCompact_directions)
    fun q (hq : q ∈ Icc 0 R₀ ×ˢ S) => ⟨hx, hq.1.1, hne _ hq.2, hq.2.2.2⟩
  refine ⟨max (4 * M₀) (2 * M₁), le_max_of_le_left (by positivity),
    (hev₀.and hev₁).mono fun v hv hvU ρ hρ θ hθ hθ0 => ?_⟩
  rcases le_or_gt (1 / 4) (θ 0) with hbig | hsmall
  · refine (hv.1 hvU ρ hρ θ hθ hθ0).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ0))
    nlinarith
  obtain ⟨hhor, hnear⟩ := norm_sub_faceDirection_le hθ hθ0 (hsmall.trans (by norm_num))
  set θ' := seamInclusion (‖horizontal θ‖⁻¹ • horizontal θ) with hθ'
  have hθ'1 : ‖θ'‖ = 1 := by simp [hθ', norm_smul, hhor]
  have hθ'0 : θ' 0 = 0 := by simp [hθ']
  have hseg : segment ℝ θ' θ ⊆ S := fun z hz => by
    have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 ((convex_closedBall (0 : EuclideanSpace ℝ
      (Fin (n + 1))) 1).segment_subset (by simp [hθ'1]) (by simp [hθ]) hz)
    have h2 : ‖z - θ'‖ ≤ 1 / 2 := by
      refine (norm_sub_le_of_mem_segment hz).trans (hnear.trans ?_)
      linarith
    refine ⟨h1, ?_, (convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap.isLinear 0).segment_subset
        hθ'0.ge hθ0 hz⟩
    linarith [norm_le_norm_add_norm_sub' θ' z, norm_sub_rev θ' z]
  have hD : ∀ z ∈ segment ℝ θ' θ, ((v, ρ, z) : PolarArgument n X) ∈ polarFamilyDomain n U :=
    fun z hz => ⟨hvU, hρ.1, hne _ (hseg hz), (hseg hz).2.2⟩
  have key := (convex_segment θ' θ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => P (v, ρ, z))
    (f' := fun z => (fderivWithin ℝ P (polarFamilyDomain n U) (v, ρ, z)).comp
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] X).prod
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))))
    (fun z hz => (h.smooth.differentiableOn (by simp) _ (hD z hz)).hasFDerivWithinAt.comp z
      ((hasFDerivWithinAt_const v z _).prodMk
        ((hasFDerivWithinAt_const ρ z _).prodMk (hasFDerivWithinAt_id z _))) hD)
    (C := M₁) (fun z hz => ?_) (left_mem_segment ℝ θ' θ) (right_mem_segment ℝ θ' θ)
  · rw [hface _ (hD θ' (left_mem_segment ℝ θ' θ)) hθ'0, sub_zero] at key
    refine key.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hθ0))
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ hM₁ fun w => ?_
    refine ((fderivWithin ℝ P _ _).le_opNorm _).trans (mul_le_mul
      (hv.2 (ρ, z) ⟨hρ, hseg hz⟩ (hD z hz)) (le_of_eq ?_) (norm_nonneg _) hM₁)
    simp [Prod.norm_def]

/-! ### Growth -/

variable {r : ℕ} {δ : ℝ}

/-- **The growth of the integral.** -/
theorem hasOrder_polarIntegral (hU : IsOpen U) (hδ : 0 < δ) :
    ∀ {r k : ℕ} {P : PolarArgument n X → W}, n ≤ k → IsPolarFamily U R P →
      HasOrder U r (fun _ => (k : ℝ) - n + δ) (polarIntegral k P)
  | 0, k, P, hnk, h => hasOrder_zero.2 fun x hx b => by
    obtain ⟨M, hM, hev⟩ := h.exists_bound hx (R x + 1)
    refine ⟨M * ∫ a, radialWeight (n := n) (R x + 1) δ a, ?_⟩
    filter_upwards [hev, hU.eventually_mem hx, (h.continuous_radius.continuousAt
      (hU.mem_nhds hx)).eventually (gt_mem_nhds (lt_add_one (R x)))] with v hv hvU hR t ht
    rw [show t = fun _ : Unit => t () from rfl, Finset.univ_unique, Finset.prod_singleton]
    exact norm_polarIntegral_le h hδ hnk hvU hR (ht ()).1 hM fun a ha =>
      hv hvU _ ⟨norm_nonneg _, ha⟩ _ (norm_smul_inv_norm
        (norm_pos_iff.1 (norm_polarPoint_pos (ht ()).1 a))) (by
          simpa using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (ht ()).1.le)
  | r + 1, k, P, hnk, h => by
    refine hasOrder_succ.2 ⟨(hasOrder_polarIntegral hU hδ (r := 0) hnk h).zero, fun v => ?_,
      fun j => ?_⟩
    · exact (hasOrder_polarIntegral hU hδ hnk (h.parameterPart hU v)).congr hU
        (fderiv_polarIntegral_parameter hU h k v).symm
    · rcases j
      rw [show (fun _ : Unit => (k : ℝ) - n + δ) + Pi.single () 1 =
        fun _ => ((k + 1 : ℕ) : ℝ) - n + δ by funext i; simp; ring]
      exact (hasOrder_polarIntegral hU hδ (hnk.trans k.le_succ)
        (h.pointPart hU k normalVector)).congr hU (fderiv_polarIntegral_height hU h k).symm

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The integrals of two families agreeing on the domain agree. -/
theorem polarIntegral_congr (k : ℕ) (he : EqOn P Q (polarFamilyDomain n U)) :
    EqOn (polarIntegral k P) (polarIntegral k Q) (U ×ˢ univ.pi fun _ => Ioi 0) := fun _ hp =>
  integral_congr_ae (Eventually.of_forall fun a => congrArg (_ • ·)
    (he (polarPoint_mem hp.1 (norm_nonneg _) (hp.2 () (mem_univ _)) a)))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- A factor `ρ` lowers the power. -/
theorem polarIntegral_succ_radialMul (k : ℕ) (P : PolarArgument n X → W) :
    EqOn (polarIntegral (k + 1) (radialMul P)) (polarIntegral k P)
      (U ×ˢ univ.pi fun _ => Ioi 0) := fun p hp =>
  integral_congr_ae (Eventually.of_forall fun a => by
    have hρ := (norm_polarPoint_pos (hp.2 () (mem_univ _)) a).ne'
    simp only [polarFunction, radialMul, smul_smul, pow_succ]
    congr 1
    field_simp)

/-- **The growth for a family with a factor `ρ` that vanishes on the face.** -/
theorem hasOrder_polarIntegral_radialMul (hU : IsOpen U) (hδ : 0 < δ) :
    ∀ {r : ℕ} {P : PolarArgument n X → W}, IsPolarFamily U R P →
      (∀ p ∈ polarFamilyDomain n U, p.2.2 0 = 0 → P p = 0) →
        HasOrder U r (fun _ => δ - 1) (polarIntegral n (radialMul P))
  | 0, P, h, hface => hasOrder_zero.2 fun x hx b => by
    obtain ⟨L, hL, hev⟩ := h.exists_face_bound hU hface hx (R x + 1)
    refine ⟨L * ∫ a, radialWeight (n := n) (R x + 1) δ a, ?_⟩
    filter_upwards [hev, hU.eventually_mem hx, (h.continuous_radius.continuousAt
      (hU.mem_nhds hx)).eventually (gt_mem_nhds (lt_add_one (R x)))] with v hv hvU hR t ht
    rw [show t = fun _ : Unit => t () from rfl, Finset.univ_unique, Finset.prod_singleton]
    have ht0 := (ht ()).1
    refine (norm_polarIntegral_le h.radialMul hδ le_rfl hvU hR ht0
      (mul_nonneg hL ht0.le) fun a ha => ?_).trans_eq ?_
    · rw [radialMul, norm_smul, norm_norm]
      refine (mul_le_mul_of_nonneg_left (hv hvU _ ⟨norm_nonneg _, ha⟩ _ (norm_smul_inv_norm
        (norm_pos_iff.1 (norm_polarPoint_pos ht0 a))) (by
          simpa using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) ht0.le))
        (norm_nonneg _)).trans_eq ?_
      have hρ := (norm_polarPoint_pos ht0 a).ne'
      simp
      field_simp
    · show L * t () * _ * t () ^ _ = L * _ * t () ^ (-(δ - 1))
      rw [sub_self, zero_add, show -(δ - 1) = -δ + 1 by ring, Real.rpow_add_one ht0.ne']
      ring
  | r + 1, P, h, hface => by
    refine hasOrder_succ.2 ⟨(hasOrder_polarIntegral_radialMul hU hδ (r := 0) h hface).zero,
      fun v => ?_, fun j => ?_⟩
    · exact (hasOrder_polarIntegral_radialMul hU hδ (h.parameterPart hU v) fun p hp h0 =>
        h.parameterPart_eq_zero hU hface v hp h0).congr hU
        ((fderiv_polarIntegral_parameter hU h.radialMul n v).trans
          (polarIntegral_congr n (h.parameterPart_radialMul hU v))).symm
    · rcases j
      set P' : PolarArgument n X → W := fun p =>
        ⟪p.2.2, normalVector⟫ • P p + pointPart U n P normalVector p
      have hP' : IsPolarFamily U R P' :=
        ⟨(((contDiff_snd.comp contDiff_snd).inner ℝ contDiff_const).contDiffOn.smul h.smooth).add
          (h.pointPart hU n normalVector).smooth, h.continuous_radius, fun p hp hR => by
            simp [P', h.support p hp hR, (h.pointPart hU n normalVector).support p hp hR]⟩
      rw [show (fun _ : Unit => δ - 1) + Pi.single () 1 = fun _ => (n : ℝ) - n + δ by
        funext i; simp]
      exact (hasOrder_polarIntegral hU hδ le_rfl hP').congr hU
        ((fderiv_polarIntegral_height hU h.radialMul n).trans
          ((polarIntegral_congr (n + 1) (h.pointPart_radialMul hU n normalVector)).trans
            (polarIntegral_succ_radialMul n P'))).symm

/-- Growth adds. -/
theorem HasOrder.add {ι : Type*} [Fintype ι] [DecidableEq ι] (hU : IsOpen U) :
    ∀ {r : ℕ} {c : ι → ℝ} {G H : X × (ι → ℝ) → W},
    ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0) →
      ContDiffOn ℝ ∞ H (U ×ˢ univ.pi fun _ => Ioi 0) →
        HasOrder U r c G → HasOrder U r c H → HasOrder U r c fun p => G p + H p
  | 0, c, G, H, _, _, hG, hH => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 hG x hx b
    obtain ⟨C', hC'⟩ := hasOrder_zero.1 hH x hx b
    exact ⟨C + C', (hC.and hC').mono fun u hu t ht =>
      (norm_add_le _ _).trans ((add_le_add (hu.1 t ht) (hu.2 t ht)).trans_eq (add_mul _ _ _).symm)⟩
  | r + 1, c, G, H, hG, hH, h, h' => by
    have hO : IsOpen (U ×ˢ univ.pi fun _ : ι => Ioi (0 : ℝ)) :=
      hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hd : ∀ {F : X × (ι → ℝ) → W}, ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => Ioi 0) →
        ∀ v, ContDiffOn ℝ ∞ (fun p => fderiv ℝ F p v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun hF v => (hF.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have he : ∀ v, EqOn (fun p => fderiv ℝ G p v + fderiv ℝ H p v)
        (fun p => fderiv ℝ (fun p => G p + H p) p v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v p hp => by
        simp only [fderiv_fun_add ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
          ((hH.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)), add_apply]
    exact hasOrder_succ.2 ⟨HasOrder.add hU hG hH h.zero h'.zero,
      fun v => (HasOrder.add hU (hd hG _) (hd hH _) ((hasOrder_succ.1 h).2.1 v)
        ((hasOrder_succ.1 h').2.1 v)).congr hU (he _),
      fun j => (HasOrder.add hU (hd hG _) (hd hH _) ((hasOrder_succ.1 h).2.2 j)
        ((hasOrder_succ.1 h').2.2 j)).congr hU (he _)⟩

/-- A power of `1 / t` raises the growth by that power. -/
theorem hasOrder_invPow_smul (hU : IsOpen U) :
    ∀ {r : ℕ} {c : ℝ} (a : ℝ) (m : ℕ) {G : X × (Unit → ℝ) → W},
      ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0) → HasOrder U r (fun _ => c) G →
        HasOrder U r (fun _ => c + m) fun p => (a * (p.2 () ^ m)⁻¹) • G p
  | 0, c, a, m, G, _, h => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h x hx b
    refine ⟨|a| * C, hC.mono fun u hu t ht => ?_⟩
    have ht0 := (ht ()).1
    have := hu t ht
    rw [Finset.univ_unique, Finset.prod_singleton] at this ⊢
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg ht0.le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [show -(c + m : ℝ) = -c - (m : ℝ) by ring, Real.rpow_sub ht0, Real.rpow_natCast]
    field_simp
  | r + 1, c, a, m, G, hG, h => by
    have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
      hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v => (hG.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have hne : ∀ p ∈ U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ), p.2 () ≠ 0 :=
      fun p hp => (show 0 < p.2 () from hp.2 () (mem_univ _)).ne'
    have hw : ∀ (a : ℝ) (m : ℕ), ContDiffOn ℝ ∞ (fun p : X × (Unit → ℝ) => a * (p.2 () ^ m)⁻¹)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun a m => contDiffOn_const.mul
      ((((contDiff_apply ℝ ℝ ()).comp contDiff_snd).contDiffOn.pow m).inv
        fun p hp => pow_ne_zero m (hne p hp))
    have hder : ∀ w, EqOn (fun p => (a * (p.2 () ^ m)⁻¹) • fderiv ℝ G p w +
          (-(a * m * w.2 ()) * (p.2 () ^ (m + 1))⁻¹) • G p)
        (fun p => fderiv ℝ (fun p => (a * (p.2 () ^ m)⁻¹) • G p) p w)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun w p hp => by
      have h1 : HasFDerivAt (fun p : X × (Unit → ℝ) => p.2 ())
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).comp
            (ContinuousLinearMap.snd ℝ X (Unit → ℝ))) p :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).comp
          (ContinuousLinearMap.snd ℝ X (Unit → ℝ))).hasFDerivAt
      have h2 := (((hasDerivAt_pow (𝕜 := ℝ) m (p.2 ())).inv
        (pow_ne_zero m (hne p hp))).const_mul a).comp_hasFDerivAt p h1
      have h3 := h2.smul ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      show _ = fderiv ℝ ((fun p : X × (Unit → ℝ) => a * (p.2 () ^ m)⁻¹) • G) p w
      rw [(h3.congr_of_eventuallyEq (f₁ := (fun p : X × (Unit → ℝ) => a * (p.2 () ^ m)⁻¹) • G)
        (Eventually.of_forall fun _ => rfl)).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_snd', comp_apply, Pi.inv_apply, smul_eq_mul]
      congr 2
      rcases m with _ | m
      · simp
      · have := hne p hp
        rw [Nat.add_sub_cancel]
        field_simp
        ring
    refine hasOrder_succ.2 ⟨(hasOrder_invPow_smul hU a m hG h.zero), fun v => ?_, fun j => ?_⟩
    · exact (hasOrder_invPow_smul hU a m (hd _) ((hasOrder_succ.1 h).2.1 v)).congr hU
        fun p hp => by simpa using hder (v, 0) hp
    · rcases j
      have hj : HasOrder U r (fun _ => c + 1) fun p => fderiv ℝ G p (0, Pi.single () 1) := by
        convert (hasOrder_succ.1 h).2.2 () using 1
        funext i; simp
      rw [show (fun _ : Unit => c + m) + Pi.single () 1 = fun _ => c + 1 + m by
        funext i; simp; ring]
      refine (HasOrder.add hU ((hw a m).smul (hd _)) ((hw _ (m + 1)).smul hG)
        (hasOrder_invPow_smul hU a m (hd _) hj) ?_).congr hU (hder (0, Pi.single () 1))
      convert hasOrder_invPow_smul hU (-(a * m * (Pi.single () 1 : Unit → ℝ) ())) (m + 1) hG
        h.of_succ using 2 <;> first | rfl | (push_cast; ring)

/-! ### The derivative in the height and the limit -/

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- **Scaling the seam** to height one. -/
theorem polarIntegral_eq_scaled (P : PolarArgument n X → W) (v : X) {s : ℝ} (hs : 0 < s) :
    polarIntegral n P (v, fun _ => s) = ∫ b : EuclideanSpace ℝ (Fin n),
      (‖polarPoint 1 b‖ ^ n)⁻¹ •
        P (v, s * ‖polarPoint 1 b‖, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b) := by
  have he : ∀ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ •
      P (v, s * ‖polarPoint 1 b‖, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b) =
        (s ^ n) • polarFunction n P v (polarPoint s (s • b)) := fun b => by
    have hd : polarPoint s (s • b) = s • polarPoint 1 b := by rw [smul_polarPoint, mul_one]
    have := (norm_polarPoint_pos one_pos b).ne'
    rw [polarFunction, hd, norm_smul, Real.norm_of_nonneg hs.le, smul_smul, smul_smul, mul_pow]
    congr 1
    · field_simp
    · congr 3
      field_simp
  simp only [he, integral_smul]
  rw [Measure.integral_comp_smul volume (fun a => polarFunction n P v (polarPoint s a)),
    finrank_euclideanSpace_fin, smul_smul, abs_of_pos (by positivity),
    mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_smul]
  rfl

/-- **The derivative in the height** is `1 / t` times the integral of `ρ ∂ρ P`. -/
theorem heightDeriv_polarIntegral (hU : IsOpen U) (h : IsPolarFamily U R P) :
    EqOn (fun p => (p.2 ())⁻¹ • polarIntegral n (radialMul (radialPart U P)) p)
      (heightDeriv (polarIntegral n P)) (U ×ˢ univ.pi fun _ => Ioi 0) := by
  rintro ⟨v, t⟩ ⟨hv, ht⟩
  have ht0 : 0 < t () := ht () (mem_univ _)
  rw [show t = fun _ : Unit => t () from rfl]
  generalize t () = s at ht0 ⊢
  set d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun b => polarPoint 1 b
  let f : ℝ → EuclideanSpace ℝ (Fin n) → W := fun s b =>
    (‖d b‖ ^ n)⁻¹ • P (v, s * ‖d b‖, ‖d b‖⁻¹ • d b)
  have hd : ∀ b, d b ≠ 0 := fun b => norm_pos_iff.1 (norm_polarPoint_pos one_pos b)
  have hdc : ContDiff ℝ ∞ d := contDiff_const.add seamInclusion.contDiff
  have hn : ContDiff ℝ ∞ fun b => ‖d b‖ := hdc.norm ℝ hd
  have hn' : ∀ b, ‖d b‖ ≠ 0 := fun b => norm_ne_zero_iff.2 (hd b)
  have hf : ContDiffOn ℝ ∞ (↿f) (Ioi (0 : ℝ) ×ˢ univ) := by
    refine ((((hn.pow n).inv fun b => pow_ne_zero n (hn' b)).comp contDiff_snd).contDiffOn.smul
      (h.smooth.comp (contDiff_const.prodMk ((contDiff_fst.mul (hn.comp contDiff_snd)).prodMk
        (((hn.inv hn').smul hdc).comp contDiff_snd))).contDiffOn
        fun q hq => polarPoint_mem hv (mul_nonneg (le_of_lt (show 0 < q.1 from hq.1))
          (norm_nonneg _)) one_pos q.2)).congr fun q _ => rfl
  have hsupp : ∀ s ∈ Ioi (0 : ℝ), ∀ b, f s b ≠ 0 → ‖b‖ ≤ R v / s := fun s (hs : 0 < s) b hb => by
    rw [le_div_iff₀ hs, mul_comm]
    refine (mul_le_mul_of_nonneg_left (norm_le_norm_polarPoint 1 b) hs.le).trans
      (not_lt.1 fun hlt => hb ?_)
    have := h.support _ (polarPoint_mem hv (mul_nonneg hs.le (norm_nonneg _)) one_pos b) hlt
    simp [f, d, this]
  have hR : ContinuousOn (fun s : ℝ => R v / s) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun s hs => ne_of_gt hs
  have hF : HasDerivAt (fun s => ∫ b, f s b) (fderiv ℝ (fun s => ∫ b, f s b) s 1) s :=
    (((AngularForm.contDiffOn_integral (μ := volume) isOpen_Ioi hf hR hsupp).contDiffAt
      (isOpen_Ioi.mem_nhds ht0)).differentiableAt (by simp)).hasDerivAt
  have hev : (fun s => polarIntegral n P (v, fun _ => s)) =ᶠ[𝓝 s] fun s => ∫ b, f s b :=
    (isOpen_Ioi.eventually_mem ht0).mono fun s hs => polarIntegral_eq_scaled P v hs
  rw [(hasDerivAt_height hU (contDiffOn_polarIntegral hU h n) hv ht0).unique
    (hF.congr_of_eventuallyEq hev),
    AngularForm.fderiv_integral_apply isOpen_Ioi hf hR hsupp ht0]
  show s⁻¹ • _ = _
  rw [polarIntegral_eq_scaled _ v ht0, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  have hb := norm_pos_iff.2 (hd b)
  have hθ : 0 < (‖d b‖⁻¹ • d b) 0 := by
    simpa [d] using inv_pos.2 hb
  have hP : HasFDerivAt P (fderivWithin ℝ P (polarFamilyDomain n U)
      (v, s * ‖d b‖, ‖d b‖⁻¹ • d b)) (v, s * ‖d b‖, ‖d b‖⁻¹ • d b) :=
    (h.smooth.differentiableOn (by simp) _ (polarPoint_mem hv (mul_nonneg ht0.le hb.le) one_pos b)
      ).hasFDerivWithinAt.hasFDerivAt
        (polarFamilyDomain_mem_nhds hU hv (mul_pos ht0 hb) hθ)
  have hder := (hP.comp_hasDerivAt s ((hasDerivAt_const s v).prodMk
    (((hasDerivAt_id s).mul_const ‖d b‖).prodMk
      (hasDerivAt_const s (‖d b‖⁻¹ • d b))))).const_smul ((‖d b‖ ^ n)⁻¹)
  show s⁻¹ • _ = fderiv ℝ (fun s => f s b) s 1
  rw [(hder.congr_of_eventuallyEq (f₁ := fun s => f s b)
      (Eventually.of_forall fun s => rfl)).hasFDerivAt.fderiv,
    show ((0 : X), (1 : ℝ) * ‖d b‖, (0 : EuclideanSpace ℝ (Fin (n + 1)))) =
      ‖d b‖ • ((0 : X), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1)))) by simp]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, map_smul, radialMul,
    radialPart, d, smul_smul]
  congr 1
  field_simp

/-- **The derivative in the height grows of every positive order** if the family vanishes on the
face. -/
theorem hasOrder_heightDeriv_polarIntegral (hU : IsOpen U) (hδ : 0 < δ) (h : IsPolarFamily U R P)
    (hface : ∀ p ∈ polarFamilyDomain n U, p.2.2 0 = 0 → P p = 0) :
    HasOrder U r (fun _ => δ) (heightDeriv (polarIntegral n P)) := by
  have := hasOrder_invPow_smul hU 1 1
    (contDiffOn_polarIntegral hU (h.radialPart hU).radialMul n)
    (hasOrder_polarIntegral_radialMul (r := r) hU hδ (h.radialPart hU)
      fun p hp h0 => h.radialPart_eq_zero hface hp h0)
  simp only [one_mul, pow_one, Nat.cast_one, sub_add_cancel] at this
  exact this.congr hU (heightDeriv_polarIntegral hU h)

/-- **The limit at the seam** of a family that vanishes on the face. -/
theorem tendsto_polarIntegral (hU : IsOpen U) (h : IsPolarFamily U R P)
    (hface : ∀ p ∈ polarFamilyDomain n U, p.2.2 0 = 0 → P p = 0) {v : X} (hv : v ∈ U) :
    Tendsto (fun s => polarIntegral n P (v, fun _ => s)) (𝓝[>] 0)
      (𝓝 (∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ •
        P (v, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b))) := by
  obtain ⟨L, hL, hev⟩ := h.exists_face_bound hU hface hv (R v)
  have hbound : Integrable fun b : EuclideanSpace ℝ (Fin n) =>
      L * (‖polarPoint 1 b‖ ^ (n + 1))⁻¹ := by
    refine ((integrable_rpow_neg_one_add_norm_sq (μ := volume)
      (show (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < n + 1 by simp)).const_mul L).congr
      (Eventually.of_forall fun b => ?_)
    have hσ : ‖polarPoint 1 b‖ ^ 2 = 1 + ‖b‖ ^ 2 := by
      rw [norm_sq_height_horizontal, horizontal_polarPoint, polarPoint_zero, one_pow]
    show L * _ = L * _
    congr 1
    rw [← hσ, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast _ (n + 1), ← Real.rpow_neg (norm_nonneg _)]
    congr 1
    push_cast
    ring
  refine (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound ?_).congr'
    (eventually_mem_nhdsWithin.mono fun s hs => (polarIntegral_eq_scaled P v hs).symm)
  · refine eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => Continuous.aestronglyMeasurable ?_
    have hd : Continuous fun b : EuclideanSpace ℝ (Fin n) => polarPoint 1 b :=
      continuous_const.add seamInclusion.continuous
    have hn' : ∀ b : EuclideanSpace ℝ (Fin n), ‖polarPoint 1 b‖ ≠ 0 :=
      fun b => (norm_polarPoint_pos one_pos b).ne'
    exact ((hd.norm.pow n).inv₀ fun b => pow_ne_zero n (hn' b)).smul
      (h.smooth.continuousOn.comp_continuous (continuous_const.prodMk
        ((continuous_const.mul hd.norm).prodMk ((hd.norm.inv₀ hn').smul hd)))
        fun b => polarPoint_mem hv (mul_nonneg hs.le (norm_nonneg _)) one_pos b)
  · refine eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => Eventually.of_forall fun b => ?_
    have hb := norm_polarPoint_pos one_pos b
    by_cases hlt : R v < s * ‖polarPoint 1 b‖
    · rw [h.support _ (polarPoint_mem hv (by positivity) one_pos b) hlt]
      simp only [smul_zero, norm_zero]
      positivity
    rw [norm_smul, norm_inv, norm_pow, norm_norm, pow_succ]
    refine (mul_le_mul_of_nonneg_left (hev.self_of_nhds hv _ ⟨by positivity, not_lt.1 hlt⟩ _
      (norm_smul_inv_norm (norm_pos_iff.1 hb)) (by simp)) (by positivity)).trans_eq ?_
    simp
    ring_nf
  · refine Eventually.of_forall fun b => ((h.smooth.continuousOn _
      (polarPoint_mem hv le_rfl one_pos b)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).const_smul _
    · refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
      simpa using (tendsto_id.mul_const ‖polarPoint 1 b‖).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    · exact eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) =>
        polarPoint_mem hv (mul_nonneg hs.le (norm_nonneg _)) one_pos b

end QuantisationTheory.BVBFV.SeamRegularisation
