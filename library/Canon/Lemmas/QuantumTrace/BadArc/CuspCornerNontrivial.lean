/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerNontrivial
import Canon.Lemmas.QuantumTrace.BadArc.CuspCornerFan

/-!
# The corner curve of a cusp corner cuts off no half-disc

Let `ψ` be a map from the half-plane to a glued space of ideal triangles which reads, in the
chart around the cusps, as the squeeze of the half-plane around the centre of a cusp on the
boundary (`Surface.IdealRealization.IsCuspCorner`).  It has the local properties of a chart at a
boundary puncture; the last clause of `Skein.IsOrientedCorner` asks moreover that the image of
the standard curve cut off no half-disc.  When the two boundary edges at the cusp are different
this is clear; when they are one and the same edge it is not a local matter.

This file reduces this clause to a computation in the stated skein algebra.  If the image of
the standard curve cut off a half-disc, the class of the fan arc of the cusp with the states
`-`, `+`, the vertical band over a small half-circle around the cusp, would be an invertible
multiple of the unit (`Skein.exists_unit_mk_arcTangle_arch_eq_smul_one`).  So the clause holds
as soon as some linear map on the stated skein module, over some ground ring, vanishes on these
fan arcs and not on the unit; the quantum trace over the integers is such a map.

## Main statements

* `Surface.IdealRealization.IsCuspCorner.not_exists_isOrientedHalfDisc_of_linearMap`: the
  corner curve of a cusp corner cuts off no half-disc, given such a linear map.
* `Surface.IdealRealization.IsCuspCorner.isOrientedCorner_of_linearMap`: the cusp corner is
  then a chart at a boundary puncture.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealRealization

open Skein

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {f : F} {k : Fin 3} {c : ℝ}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- **The corner curve of a cusp corner cuts off no half-disc.**  Let `ψ` read, in the chart
around the cusps, as the squeeze of the half-plane of scale `c ≤ 1 / 16` around the centre `C`
of the cusp at the first vertex of the boundary side `(f, k)`, and let `Λ` be a linear map on
the stated skein module of the glued space, over some ground ring, which does not vanish on the
unit and which vanishes on the fan arcs of the cusp with the states `-`, `+`: the vertical
bands of half-width `w` over the half-circle `t ↦ C + ρ exp (i (π t - π / 2))`, with the height
`t`, for one radius `ρ < 1 / 4` and one half-width `w < 1 / 2`.  Then the image under `ψ` of the
standard curve is not the image of the standard curve under a chart of the glued space at a
boundary point. -/
theorem IsCuspCorner.not_exists_isOrientedHalfDisc_of_linearMap (h : IsCuspCorner f k c ψ)
    (hb : IsBoundarySide side f k) (hc : 0 < c) (hc' : c ≤ 1 / 16) {R : Type*} [CommRing R]
    {r : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
    (Λ : StatedSkein (orientation (side := side)) R r →ₗ[R] M) (hΛ : Λ 1 ≠ 0) {ρ w : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w) (hw' : w < 1 / 2)
    (hfan : ∀ γ : ℝ → IdealRealization side,
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧
        bCuspMapC hs.out (γ t) = bCuspCentre hs.out (Sum.inl f, k) +
          ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I)) →
      ∀ hγ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ (fun t => t) w),
        Λ (StatedSkein.mk orientation R r (arcTangle hγ (-1) 1)) = 0) :
    ¬∃ ψ' : EuclideanHalfSpace 2 → IdealRealization side,
      IsOrientedHalfDisc (orientation (side := side)) ψ' ∧
        ψ' '' cornerCurve = ψ '' cornerCurve := by
  rintro ⟨ψ', hψ', hC⟩
  have : T2Space (IdealRealization side) := t2Space hs.out
  have h₁ := h.contMDiffOn hb hc.le
  have h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt (orientation (side := side)) ψ x :=
    fun x hx => h.preservesAt hb hc hx
  have h₃ : InjOn ψ cornerSquare := (h.injOn hc).mono fun x hx => hx.1
  have h₄ : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ x.1 0 = 0) :=
    fun x hx => h.mem_boundary_iff hb hc hx
  have ha := isTangleParam_verticalBand_arch_of_injOn h₁ h₂ h₃ h₄ (η := fun t => t)
    (ρ := 1 / 4) contDiffOn_id (by norm_num) (by norm_num)
  obtain ⟨u, hu⟩ := exists_unit_mk_arcTangle_arch_eq_smul_one h₁ h₂ h₃ h₄ ha hψ' hC R r
  obtain ⟨γ, hγ, hγ', hmk⟩ :=
    h.exists_mk_arcTangle_arch_eq_mk_halfCircle hb hc hc' ha (-1) 1 R r hρ hρ' hw hw'
  have hzero := hfan γ hγ hγ'
  rw [← hmk, hu, map_smul] at hzero
  refine hΛ ?_
  have h2 := congrArg (fun x => ((u⁻¹ : Rˣ) : R) • x) hzero
  simp only [smul_smul, smul_zero, Units.inv_mul, one_smul] at h2
  exact h2

/-- **A cusp corner is a chart at a boundary puncture.**  Let `ψ` read, in the chart around the
cusps, as the squeeze of the half-plane of scale `c ≤ 1 / 16` around the centre of the cusp at
the first vertex of the boundary side `(f, k)`, and let a linear map on the stated skein module
of the glued space vanish on the fan arcs of the cusp with the states `-`, `+` and not on the
unit.  Then `ψ` is an orientation-preserving chart of the glued space at a boundary puncture:
the image of the standard curve cuts off no half-disc, also when the boundary edges which leave
the cusp and arrive at it are one and the same edge. -/
theorem IsCuspCorner.isOrientedCorner_of_linearMap (h : IsCuspCorner f k c ψ)
    (hb : IsBoundarySide side f k) (hc : 0 < c) (hc' : c ≤ 1 / 16) {R : Type*} [CommRing R]
    {r : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
    (Λ : StatedSkein (orientation (side := side)) R r →ₗ[R] M) (hΛ : Λ 1 ≠ 0) {ρ w : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w) (hw' : w < 1 / 2)
    (hfan : ∀ γ : ℝ → IdealRealization side,
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧
        bCuspMapC hs.out (γ t) = bCuspCentre hs.out (Sum.inl f, k) +
          ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I)) →
      ∀ hγ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ (fun t => t) w),
        Λ (StatedSkein.mk orientation R r (arcTangle hγ (-1) 1)) = 0) :
    IsOrientedCorner (orientation (side := side)) ψ :=
  ⟨h.contMDiffOn hb hc.le, fun _ hx => h.preservesAt hb hc hx, h.isClosedEmbedding hb hc hc',
    fun _ hx => h.mem_boundary_iff hb hc hx,
    h.not_exists_isOrientedHalfDisc_of_linearMap hb hc hc' Λ hΛ hρ hρ' hw hw' hfan⟩

end Surface.IdealRealization
