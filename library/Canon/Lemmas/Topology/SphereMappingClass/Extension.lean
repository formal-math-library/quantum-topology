/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Isotopies of the plane and of its one-point compactification

The homeomorphisms of the one-point compactification `OnePoint ℂ` of the plane which fix the
point at infinity are the extensions `g.onePointCongr` of the homeomorphisms `g` of the plane.
A family of homeomorphisms of the plane, continuous in the time and the point, extends to an
isotopy of the compactification as soon as it is proper uniformly in the time.

## Main statements

* `Homeomorph.isotopicB_onePointCongr_of_proper`: the extension of a family of homeomorphisms
  of the plane which is proper uniformly in the time.
* `Homeomorph.exists_eq_onePointCongr`: a homeomorphism of `OnePoint ℂ` fixing `∞` is the
  extension of a homeomorphism of the plane.
-/

open Set Filter Topology OnePoint

open scoped unitInterval

namespace Homeomorph

/-- A family of maps of the plane, continuous in the time and the point and proper uniformly in
the time, extends continuously to the one-point compactification, with `∞` fixed at all
times. -/
theorem continuous_onePoint_map_of_proper (H : C(I × ℂ, ℂ))
    (hprop : ∀ R : ℝ, ∃ R' : ℝ, ∀ t z, R' < ‖z‖ → R < ‖H (t, z)‖) :
    Continuous fun p : I × OnePoint ℂ => OnePoint.map (fun z => H (p.1, z)) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | infty =>
    change Tendsto (fun p : I × OnePoint ℂ => OnePoint.map (fun z => H (p.1, z)) p.2)
      (𝓝 (t₀, ∞)) (𝓝 ∞)
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨R', hR'⟩ := hprop R
    have hV : ((↑) '' (Metric.closedBall (0 : ℂ) R')ᶜ ∪ {∞} : Set (OnePoint ℂ)) ∈
        𝓝 (∞ : OnePoint ℂ) :=
      hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R'⟩
    have hU : (univ : Set I) ×ˢ ((↑) '' (Metric.closedBall (0 : ℂ) R')ᶜ ∪ {∞} :
        Set (OnePoint ℂ)) ∈ 𝓝 (t₀, (∞ : OnePoint ℂ)) := prod_mem_nhds univ_mem hV
    filter_upwards [hU] with p hp
    obtain ⟨-, hp2⟩ := hp
    rcases hp2 with ⟨z, hz, hzp⟩ | hp2
    · left
      refine ⟨H (p.1, z), fun hmem => ?_, by rw [← hzp]; rfl⟩
      have h1 : R' < ‖z‖ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact hz
      have h2 : ‖H (p.1, z)‖ ≤ R := by
        have := hR hmem
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      exact absurd (hR' p.1 z h1) (not_lt.2 h2)
    · right
      rw [mem_singleton_iff] at hp2
      rw [mem_singleton_iff, hp2]
      rfl
  | coe z₀ =>
    have hemb : IsOpenEmbedding (Prod.map id (↑) : I × ℂ → I × OnePoint ℂ) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    refine (hemb.continuousAt_iff (x := (t₀, z₀))).1 ?_
    have h2 : ((fun p : I × OnePoint ℂ => OnePoint.map (fun z => H (p.1, z)) p.2) ∘
        (Prod.map id (↑) : I × ℂ → I × OnePoint ℂ)) =
        fun q : I × ℂ => ((H q : ℂ) : OnePoint ℂ) :=
      rfl
    rw [h2]
    exact (continuous_coe.comp H.continuous).continuousAt

/-- **Extension of isotopies of the plane.**  A family of homeomorphisms of the plane,
continuous in the time and the point and proper uniformly in the time, extends to an isotopy of
the one-point compactification. -/
theorem isotopicB_onePointCongr_of_proper (g₀ g₁ : ℂ ≃ₜ ℂ) (H : C(I × ℂ, ℂ))
    (h0 : ∀ z, H (0, z) = g₀ z) (h1 : ∀ z, H (1, z) = g₁ z)
    (hH : ∀ t, IsHomeomorph fun z => H (t, z))
    (hprop : ∀ R : ℝ, ∃ R' : ℝ, ∀ t z, R' < ‖z‖ → R < ‖H (t, z)‖) :
    g₀.onePointCongr.IsotopicB g₁.onePointCongr := by
  refine isotopic_iff.2 ⟨⟨fun p => OnePoint.map (fun z => H (p.1, z)) p.2,
    continuous_onePoint_map_of_proper H hprop⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg ((↑) : ℂ → OnePoint ℂ) (h0 z)
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg ((↑) : ℂ → OnePoint ℂ) (h1 z)
  · exact (IsHomeomorph.homeomorph _ (hH t)).onePointCongr.isHomeomorph

/-- **Homeomorphisms of the compactified plane fixing the point at infinity.**  A homeomorphism
of the one-point compactification of the plane which fixes `∞` is the extension of a
homeomorphism of the plane. -/
theorem exists_eq_onePointCongr (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ) (h : ψ ∞ = ∞) :
    ∃ g : ℂ ≃ₜ ℂ, ψ = g.onePointCongr := by
  have h' : ψ.symm ∞ = ∞ := by rw [ψ.symm_apply_eq, h]
  -- a homeomorphism fixing `∞` maps the plane to the plane
  have key : ∀ χ : OnePoint ℂ ≃ₜ OnePoint ℂ, χ ∞ = ∞ → ∀ z : ℂ,
      ((χ z).elim 0 id : ℂ) = χ z := by
    intro χ hχ z
    have hne : χ z ≠ ∞ := fun hz => coe_ne_infty z (χ.injective (hz.trans hχ.symm))
    obtain ⟨w, hw⟩ := ne_infty_iff_exists.1 hne
    rw [← hw]
    rfl
  have hcont : ∀ χ : OnePoint ℂ ≃ₜ OnePoint ℂ, χ ∞ = ∞ →
      Continuous fun z : ℂ => ((χ z).elim 0 id : ℂ) := by
    intro χ hχ
    rw [isOpenEmbedding_coe.isInducing.continuous_iff]
    have h1 : ((↑) : ℂ → OnePoint ℂ) ∘ (fun z : ℂ => ((χ z).elim 0 id : ℂ)) =
        fun z : ℂ => χ z := funext fun z => key χ hχ z
    rw [h1]
    exact χ.continuous.comp continuous_coe
  refine ⟨⟨⟨fun z => (ψ z).elim 0 id, fun z => (ψ.symm z).elim 0 id, fun z => ?_,
    fun z => ?_⟩, hcont ψ h, hcont ψ.symm h'⟩, ?_⟩
  · apply coe_injective
    rw [key ψ.symm h', key ψ h, ψ.symm_apply_apply]
  · apply coe_injective
    rw [key ψ h, key ψ.symm h', ψ.apply_symm_apply]
  · ext x
    induction x using OnePoint.rec with
    | infty => exact h
    | coe z => exact (key ψ h z).symm

end Homeomorph
