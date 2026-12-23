/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.TwistDensity

/-!
# Integrals of the twist density of a band

The twist density of a band of a family of bands of Euclidean 3-space whose cores project
regularly is a smooth function of period `1` along the core.  Its integral over a piece of the
core does not change when the piece is reparametrised, reversed or turned over.

## Main results

* `Skein.KauffmanSphere.contDiff_twistDensity`, `twistDensity_add_one`: smoothness and period of
  the twist density of a band of a family whose cores project regularly.
* `Skein.KauffmanSphere.integral_twistDensity_comp_of_pos`,
  `integral_twistDensity_comp_of_neg`: the integral of the twist density over a piece of a band
  which is a reparametrised piece of another band.
* `Skein.KauffmanSphere.intervalIntegrable_twistDensity_comp`: the twist density is integrable on
  such a piece.
-/

open scoped Manifold ContDiff Topology InnerProductSpace

open Diagram MeasureTheory

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### The twist density of a band of a family -/

/-- The direction of a band across its core, in the frame of the normal plane of the core given
by the normal part of the vertical unit vector, is not zero where the velocity of the core is
not vertical and the band is immersed. -/
theorem twistCos_sq_add_twistSin_sq_pos {β : ℝ × ℝ → E3} {s : ℝ}
    (hT : fderiv ℝ β (s, 0) (1, 0) ≠ 0)
    (hν : ∀ c : ℝ, fderiv ℝ β (s, 0) (0, 1) ≠ c • fderiv ℝ β (s, 0) (1, 0))
    (hv : ∀ c : ℝ, vertical ≠ c • fderiv ℝ β (s, 0) (1, 0)) :
    0 < twistCos β s ^ 2 + twistSin β s ^ 2 := by
  have hn := Knot.inner_normalPart hT vertical
  have hn0 : Knot.normalPart (fderiv ℝ β (s, 0) (1, 0)) vertical ≠ 0 := Knot.normalPart_ne_zero hv
  have hνn := Knot.inner_normalPart hT (fderiv ℝ β (s, 0) (0, 1))
  have hν0 : Knot.normalPart (fderiv ℝ β (s, 0) (1, 0)) (fderiv ℝ β (s, 0) (0, 1)) ≠ 0 :=
    Knot.normalPart_ne_zero hν
  have hnT : ⟪fderiv ℝ β (s, 0) (1, 0),
      Knot.normalPart (fderiv ℝ β (s, 0) (1, 0)) vertical⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hn
  have hqT : ⟪fderiv ℝ β (s, 0) (1, 0), Knot.normalQuarter (fderiv ℝ β (s, 0) (1, 0))
      (Knot.normalPart (fderiv ℝ β (s, 0) (1, 0)) vertical)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Knot.inner_normalQuarter_left _ _
  rw [twistCos, twistSin, ← Knot.inner_normalPart_of_inner_eq_zero hnT (fderiv ℝ β (s, 0) (0, 1)),
    ← Knot.inner_normalPart_of_inner_eq_zero hqT (fderiv ℝ β (s, 0) (0, 1)),
    Knot.inner_sq_add_inner_normalQuarter_sq hT hνn hn]
  exact mul_pos (real_inner_self_pos.2 hν0) (real_inner_self_pos.2 hn0)

section Family

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3}

/-- The velocity of the core of a band of a family does not vanish. -/
theorem fderiv_core_ne_zero (hb : IsBandFamily 𝓘(ℝ, E3) b) (i : Fin n) (s : ℝ) :
    fderiv ℝ (b i) (s, 0) (1, 0) ≠ 0 := by
  intro h0
  have h2 := (isBandFamily_iff_fderiv.1 hb).2.2.1 i s 0 (by simp) (a₂ := 0)
    (by rw [h0, map_zero])
  rw [Prod.mk_eq_zero] at h2
  exact one_ne_zero h2.1

/-- The direction of a band of a family across its core is not tangent to the core. -/
theorem fderiv_across_ne_smul (hb : IsBandFamily 𝓘(ℝ, E3) b) (i : Fin n) (s c : ℝ) :
    fderiv ℝ (b i) (s, 0) (0, 1) ≠ c • fderiv ℝ (b i) (s, 0) (1, 0) := by
  intro h
  have h1 : fderiv ℝ (b i) (s, 0) ((-c, (1 : ℝ)) : ℝ × ℝ) = 0 := by
    have e : ((-c, (1 : ℝ)) : ℝ × ℝ) = (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e, map_add, map_smul, h]
    module
  have h2 := (isBandFamily_iff_fderiv.1 hb).2.2.1 i s 0 (by simp) (a₂ := 0)
    (by rw [h1, map_zero])
  rw [Prod.mk_eq_zero] at h2
  exact one_ne_zero h2.2

/-- The velocity of the core of a band of a family whose cores project regularly is not
vertical. -/
theorem vertical_ne_smul_fderiv_core (hb : IsBandFamily 𝓘(ℝ, E3) b) {D : PlaneDiagram n}
    (hD : D.IsProjectionOf (coreLink b hb)) (i : Fin n) (s c : ℝ) :
    vertical ≠ c • fderiv ℝ (b i) (s, 0) (1, 0) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have h := hD.vertical_ne_smul_deriv i (2 * Real.pi * s) (c * (2 * Real.pi))
  have hd : deriv (coreLink b hb i) (2 * Real.pi * s) =
      (2 * Real.pi)⁻¹ • fderiv ℝ (b i) (2 * Real.pi * s / (2 * Real.pi), 0) (1, 0) :=
    (Knot.FramedLink.hasDerivAt_core ((isBandFamily_iff_fderiv.1 hb).1 i) _).deriv
  rw [hd, mul_div_cancel_left₀ _ hpi, smul_smul, mul_assoc, mul_inv_cancel₀ hpi, mul_one] at h
  exact h

/-- The two partial derivatives of a band of a family along its core are smooth. -/
theorem contDiff_fderiv_core (hb : IsBandFamily 𝓘(ℝ, E3) b) (i : Fin n) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ (b i) (s, 0) v := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (b i)) :=
    ((isBandFamily_iff_fderiv.1 hb).1 i).fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ fun s : ℝ => fderiv ℝ (b i) (s, 0) :=
    h1.comp (contDiff_id.prodMk contDiff_const)
  exact h2.clm_apply contDiff_const

/-- The twist density of a band of a family whose cores project regularly is smooth. -/
theorem contDiff_twistDensity (hb : IsBandFamily 𝓘(ℝ, E3) b) {D : PlaneDiagram n}
    (hD : D.IsProjectionOf (coreLink b hb)) (i : Fin n) : ContDiff ℝ ∞ (twistDensity (b i)) := by
  have hT := contDiff_fderiv_core hb i (1, 0)
  have hν := contDiff_fderiv_core hb i (0, 1)
  have hTne := fderiv_core_ne_zero hb i
  have hn : ContDiff ℝ ∞ fun s : ℝ => Knot.normalPart (fderiv ℝ (b i) (s, 0) (1, 0)) vertical :=
    Knot.contDiff_normalPart hT contDiff_const hTne
  have hx : ContDiff ℝ ∞ (twistCos (b i)) := hν.inner ℝ hn
  have hy : ContDiff ℝ ∞ (twistSin (b i)) := hν.inner ℝ (Knot.contDiff_normalQuarter hT hn hTne)
  exact Knot.Link.AngularForm.contDiff_angVel hx hy fun s =>
    twistCos_sq_add_twistSin_sq_pos (hTne s) (fderiv_across_ne_smul hb i s)
      (vertical_ne_smul_fderiv_core hb hD i s)

/-- The twist density of a band of a family has period `1`. -/
theorem twistDensity_add_one (hb : IsBandFamily 𝓘(ℝ, E3) b) (i : Fin n) (s : ℝ) :
    twistDensity (b i) (s + 1) = twistDensity (b i) s := by
  have hper := (isBandFamily_iff_fderiv.1 hb).2.1 i
  have hx : Function.Periodic (twistCos (b i)) 1 := fun s => by
    rw [twistCos, twistCos, Knot.FramedLink.fderiv_add_one_of_periodic hper]
  have hy : Function.Periodic (twistSin (b i)) 1 := fun s => by
    rw [twistSin, twistSin, Knot.FramedLink.fderiv_add_one_of_periodic hper]
  rw [twistDensity, twistDensity, Knot.Link.AngularForm.angVel, Knot.Link.AngularForm.angVel,
    hx s, hy s, Knot.Link.AngularForm.periodic_deriv hx s,
    Knot.Link.AngularForm.periodic_deriv hy s]

end Family

/-! ### Integrals over reparametrised pieces -/

section Pieces

variable {β β' : ℝ × ℝ → E3} {g : ℝ → ℝ} {e a c : ℝ}

/-- On a piece of a band which is a piece of another band reparametrised lengthwise by an
increasing map, possibly turned over across the core, the twist density is that of the other
band times the derivative of the map. -/
theorem twistDensity_comp_of_pos (hβ : ContDiff ℝ ∞ β) (he : |e| = 1) (hg : ContDiff ℝ ∞ g)
    {s : ℝ} (hpos : 0 < deriv g s)
    (h : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2)) :
    twistDensity β' s = twistDensity β (g s) * deriv g s := by
  rw [twistDensity_comp hβ he hg.contDiffAt hpos.ne' h, abs_of_pos hpos, mul_comm]

/-- On a piece of a band which is a piece of another band reparametrised lengthwise by a
decreasing map, possibly turned over across the core, the twist density is that of the other
band times minus the derivative of the map. -/
theorem twistDensity_comp_of_neg (hβ : ContDiff ℝ ∞ β) (he : |e| = 1) (hg : ContDiff ℝ ∞ g)
    {s : ℝ} (hneg : deriv g s < 0)
    (h : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2)) :
    twistDensity β' s = -(twistDensity β (g s) * deriv g s) := by
  rw [twistDensity_comp hβ he hg.contDiffAt hneg.ne h, abs_of_neg hneg]
  ring

/-- **The integral of the twist density over a reparametrised piece, same direction.**  If over
the segment from `a` to `c` the band `β'` is the band `β` reparametrised lengthwise by an
increasing map `g`, possibly turned over across the core, then the integral of the twist density
of `β'` from `a` to `c` is the integral of the twist density of `β` from `g a` to `g c`. -/
theorem integral_twistDensity_comp_of_pos (hβ : ContDiff ℝ ∞ β) (he : |e| = 1)
    (hg : ContDiff ℝ ∞ g) (hpos : ∀ s ∈ Set.uIcc a c, 0 < deriv g s)
    (h : ∀ s ∈ Set.uIcc a c, ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2))
    (hcont : ContinuousOn (twistDensity β) (g '' Set.uIcc a c)) :
    ∫ s in a..c, twistDensity β' s = ∫ u in g a..g c, twistDensity β u := by
  have hgd : ∀ s ∈ Set.uIcc a c, HasDerivAt g (deriv g s) s := fun s _ =>
    (hg.differentiable (by simp) s).hasDerivAt
  have hg' : ContinuousOn (deriv g) (Set.uIcc a c) :=
    (hg.continuous_deriv (by simp)).continuousOn
  rw [← intervalIntegral.integral_comp_mul_deriv' hgd hg' hcont]
  exact intervalIntegral.integral_congr fun s hs =>
    twistDensity_comp_of_pos hβ he hg (hpos s hs) (h s hs)

/-- **The integral of the twist density over a reparametrised piece, reversed.**  If over the
segment from `a` to `c` the band `β'` is the band `β` reparametrised lengthwise by a decreasing
map `g`, possibly turned over across the core, then the integral of the twist density of `β'`
from `a` to `c` is the integral of the twist density of `β` from `g c` to `g a`. -/
theorem integral_twistDensity_comp_of_neg (hβ : ContDiff ℝ ∞ β) (he : |e| = 1)
    (hg : ContDiff ℝ ∞ g) (hneg : ∀ s ∈ Set.uIcc a c, deriv g s < 0)
    (h : ∀ s ∈ Set.uIcc a c, ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2))
    (hcont : ContinuousOn (twistDensity β) (g '' Set.uIcc a c)) :
    ∫ s in a..c, twistDensity β' s = ∫ u in g c..g a, twistDensity β u := by
  have hgd : ∀ s ∈ Set.uIcc a c, HasDerivAt g (deriv g s) s := fun s _ =>
    (hg.differentiable (by simp) s).hasDerivAt
  have hg' : ContinuousOn (deriv g) (Set.uIcc a c) :=
    (hg.continuous_deriv (by simp)).continuousOn
  rw [intervalIntegral.integral_symm (g a) (g c),
    ← intervalIntegral.integral_comp_mul_deriv' hgd hg' hcont, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s hs =>
    twistDensity_comp_of_neg hβ he hg (hneg s hs) (h s hs)

/-- The twist density is integrable over a piece of a band which is a piece of another band
reparametrised lengthwise by a map with nowhere vanishing derivative, possibly turned over across
the core. -/
theorem intervalIntegrable_twistDensity_comp (hβ : ContDiff ℝ ∞ β) (he : |e| = 1)
    (hg : ContDiff ℝ ∞ g) (hne : ∀ s ∈ Set.uIcc a c, deriv g s ≠ 0)
    (h : ∀ s ∈ Set.uIcc a c, ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), β' p = β (g p.1, e * p.2))
    (hcont : ContinuousOn (twistDensity β) (g '' Set.uIcc a c)) :
    IntervalIntegrable (twistDensity β') volume a c := by
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hc : ContinuousOn (fun s => |deriv g s| * twistDensity β (g s)) (Set.uIcc a c) :=
    hg'.abs.continuousOn.mul (hcont.comp hg.continuous.continuousOn (Set.mapsTo_image g _))
  refine hc.intervalIntegrable.congr fun s hs => ?_
  exact (twistDensity_comp hβ he hg.contDiffAt (hne s (Set.uIoc_subset_uIcc hs))
    (h s (Set.uIoc_subset_uIcc hs))).symm

end Pieces

end KauffmanSphere

end Skein
