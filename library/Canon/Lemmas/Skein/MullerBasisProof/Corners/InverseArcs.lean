/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CuspCornerOne
import Canon.Lemmas.QuantumTrace.BadArc.Flat
import Canon.Lemmas.QuantumTrace.Reduced.Absorber
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer

/-!
# An inverse of a corner arc with the states `+`, `+`

At the cusp which a boundary side of a glued space of ideal triangles leaves there are a cusp
corner chart, a band over its standard curve and a band over a curve of the chart around the
cusp such that, with the states `+`, `+` on the first and `-`, `-` on the second, the product of
their classes in the reduced stated skein algebra is a unit multiple of `1`.  Between two
boundary sides both are bands over the standard curve; on one boundary side the first has its
higher end on the ray which leaves the cusp and the second lies nearer to the cusp or farther
from it.

## Main statements

* `Skein.exists_cornerArc_mul_mem_orbit_one`.
-/

open scoped Manifold ContDiff
open Set MulAction Surface Surface.IdealRealization Surface.ClosurePattern Skein.CornerStrip
open Skein.PuncturedHalfPlane

universe u v

noncomputable section

namespace Skein

/-- The straight path of the bigon at a level, carried around the origin, runs from one point of
the boundary line to a point on the other side of the origin. -/
theorem bigonCorner_path_one (y : ℝ) :
    bigonCorner (Bigon.path y 1) = halfPlanePt 0 (2 * radius y) := by
  have h1 : ((Bigon.path y 1).1 : ℝ) = 1 := Bigon.path_fst_coe y (right_mem_Icc.2 zero_le_one)
  refine ext_val ?_ ?_
  · rw [bigonCorner_val_zero, h1, halfPlanePt_val_zero]
    simp
  · rw [bigonCorner_val_one, h1, halfPlanePt_val_one]
    change (2 * (1 : ℝ) - 1) * (2 * radius y) = 2 * radius y
    ring

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

/-- **An inverse of a corner arc with the states `+`, `+`.**  At the cusp which the boundary side
`b` leaves there are a cusp corner chart `ψ`, heights `η` on its standard curve and a band over
`ψ ∘ z`, for a simple curve `z` of the half-plane around the origin from the ray which leaves it
to the other whose image under `ψ` is simple, such that the product of the two arcs with the states
`+`, `+` and `-`, `-` is a
unit multiple of `1` in the reduced stated skein algebra. -/
theorem exists_cornerArc_mul_mem_orbit_one (hsurj : ∀ e, ∃ f k, side f k = e)
    (b : BoundarySide side) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (ψ : EuclideanHalfSpace 2 → IdealRealization side) (c : ℝ) (η : ℝ → ℝ)
      (z : ℝ → EuclideanHalfSpace 2) (s s' : ℝ) (η' : ℝ → ℝ)
      (hU : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0) fun _ : Fin 1 =>
          verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) η (1 / 4))
      (hN : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0) fun _ : Fin 1 =>
          verticalBand (fun t => ψ (z t)) η' (1 / 4)),
      (0 < c ∧ c ≤ 1 / 16 ∧ IsCuspCorner b.1.1 b.1.2 c ψ ∧
        IsOrientedCorner (orientation (side := side)) ψ) ∧
      (ContDiffOn ℝ ∞ η (Icc 0 1) ∧ ContDiffOn ℝ ∞ η' (Icc 0 1)) ∧
      (0 < s ∧ 0 < s' ∧ z 0 = halfPlanePt 0 (-s) ∧ z 1 = halfPlanePt 0 s') ∧
      (Continuous z ∧ InjOn z (Icc 0 1) ∧ (∀ t, z t ≠ 0) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((z t).1 0 = 0 ↔ t = 0 ∨ t = 1)) ∧
      InjOn (fun t => ψ (z t)) (Icc 0 1) ∧
      ReducedStatedSkein.ofStatedSkein (orientation (side := side)) R r
          (StatedSkein.mk (orientation (side := side)) R r (arcTangle hU 1 1)) *
        ReducedStatedSkein.ofStatedSkein (orientation (side := side)) R r
          (StatedSkein.mk (orientation (side := side)) R r (arcTangle hN (-1) (-1))) ∈
        orbit Rˣ 1 := by
  have := (IdealTriangulation.ofSide side hsurj hs.out).t2Space
  obtain ⟨ψ, c, hc, hc', -, hcusp, hP⟩ :=
    exists_isCuspCorner_of_isBoundaryEdge hsurj (isBoundaryEdge_ofSide_side hsurj b) one_pos
  have hψ := hcusp.isOrientedCorner hsurj b.2 hc hc'
  -- the chart is injective on the half-disc without the origin
  have hinjψ : InjOn ψ (standardHalfDisc \ {0}) := injOn_iff_injective.2 hψ.2.2.1.injective
  have hleave : ψ (halfPlanePt 0 (-1)) ∈ sideSet b :=
    edgeSet_ofSide_side hsurj b ▸ hP.mem_edgeSet
  by_cases harrive : ψ (halfPlanePt 0 1) ∈ sideSet b
  · -- one boundary side: the twisted arc and a parallel arc
    have hQ := edgeSet_ofSide_side hsurj b ▸ harrive
    obtain ⟨χ₀, hχ₀, h₀, h₀'⟩ := hcusp.exists_isOrientedHalfDisc b.2 hc hc' hsurj hQ one_pos
    have hs0 : 0 < 2 * radius (-1) := by linarith [quarter_lt_radius (-1)]
    obtain ⟨χ₁, hχ₁, h₁, h₁'⟩ := hcusp.exists_isOrientedHalfDisc b.2 hc hc' hsurj hQ hs0
    obtain ⟨hN, hmem⟩ :=
      hψ.exists_mk_arcTangle_arch_return_mul_smul_sub_one_mem R r hχ₀ h₀ h₀' hχ₁ h₁ h₁'
    refine ⟨ψ, c, _, fun t => bigonCorner (Bigon.path (-1) t), _, _, _,
      hψ.isTangleParam_arch_return, hN, ⟨hc, hc', hcusp, hψ⟩, ⟨by fun_prop, by fun_prop⟩,
      ⟨hs0, hs0, bigonCorner_path_zero _, bigonCorner_path_one _⟩,
      ⟨?_, fun t ht t' ht' e => ?_, fun t => bigonCorner_ne_zero _, fun t ht => ?_⟩,
      fun t ht t' ht' e => ?_, ?_⟩
    · exact contMDiff_bigonCorner.continuous.comp (continuous_projIcc.prodMk continuous_const)
    · have := congrArg (fun x => ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) (bigonCorner_injective e)
      simpa only [Bigon.path_fst_coe _ ht, Bigon.path_fst_coe _ ht'] using this
    · rw [bigonCorner_val_zero_eq_zero_iff, Bigon.path_fst_coe _ ht]
    · have := congrArg (fun x => ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) (bigonCorner_injective
        (hinjψ ⟨bigonCorner_mem_standardHalfDisc _, bigonCorner_ne_zero _⟩
          ⟨bigonCorner_mem_standardHalfDisc _, bigonCorner_ne_zero _⟩ e))
      simpa only [Bigon.path_fst_coe _ ht, Bigon.path_fst_coe _ ht'] using this
    · rw [← ReducedStatedSkein.ofStatedSkein_eq_zero_iff, map_sub, map_one, map_mul, map_smul,
        mul_smul_comm, sub_eq_zero] at hmem
      refine mem_orbit_symm.1 ⟨(r ^ 2 : Rˣ), ?_⟩
      simpa only [Units.smul_def] using hmem
  · -- two boundary sides: the arc with both signs
    have h1 : halfPlanePt 0 1 ≠ 0 := fun e => by
      have e1 : (halfPlanePt 0 1).val 1 = 0 := by
        rw [e]
        rfl
      rw [halfPlanePt_val_one] at e1
      exact one_ne_zero e1
    have hne : connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side))
          (ψ (halfPlanePt 0 (-1))) ≠
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side))
          (ψ (halfPlanePt 0 1)) := by
      rw [connectedComponentIn_boundary_eq_sideSet hsurj hleave]
      intro h
      refine harrive (h ▸ mem_connectedComponentIn ?_)
      exact (hψ.2.2.2.1 _ h1).2 (by rw [halfPlanePt_val_zero, max_self])
    have hmem := (StatedSkein.mk_arcTangle_arch_mul_sub_one_mem_badArcIdeal R r hψ hne
      hψ.isTangleParam_arch).1
    refine ⟨ψ, c, _, arch (fun t => 2 * t - 1), 1, 1, _, hψ.isTangleParam_arch,
      hψ.isTangleParam_arch, ⟨hc, hc', hcusp, hψ⟩, ⟨contDiffOn_id, contDiffOn_id⟩,
      ⟨one_pos, one_pos, arch_zero_eq_halfPlanePt, arch_one_eq_halfPlanePt⟩,
      ⟨?_, fun t _ t' _ e => ?_, arch_ne_zero, fun t ht => ?_⟩, fun t ht t' ht' e => ?_, ?_⟩
    · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
      fin_cases k <;> fun_prop
    · have := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) e
      simp only [arch_val_one] at this
      linarith
    · show (arch (fun t => 2 * t - 1) t).val 0 = 0 ↔ _
      rw [arch_val_zero, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2])), mul_eq_zero,
        sub_eq_zero]
      exact or_congr_right ⟨Eq.symm, Eq.symm⟩
    · have := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1)
        (hinjψ ⟨arch_mem_standardHalfDisc ht, arch_ne_zero t⟩
          ⟨arch_mem_standardHalfDisc ht', arch_ne_zero t'⟩ e)
      simp only [arch_val_one] at this
      linarith
    · rw [← ReducedStatedSkein.ofStatedSkein_eq_zero_iff, map_sub, map_one, map_mul,
        sub_eq_zero] at hmem
      rw [hmem]
      exact mem_orbit_self 1

end Skein
