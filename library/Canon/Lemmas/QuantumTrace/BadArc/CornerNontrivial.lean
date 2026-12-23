/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerArcLocal
import Canon.Lemmas.QuantumTrace.BadArc.CornerBand
import Canon.Lemmas.QuantumTrace.Lead.HalfDiscExchange
import Canon.Lemmas.QuantumTrace.Lead.TransverseChart
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Lemmas.Skein.StatedInsertion

/-!
# A curve around a boundary puncture which cuts off a half-disc

Let `ψ` be a chart of an oriented surface at a boundary puncture, of which only the local
properties are used: away from the origin it is smooth, preserves the orientation and sends
exactly the boundary points to boundary points, and it is injective near the origin.  The image
of the standard curve `4 x₀ = 1 - x₁²` under `ψ` goes around the puncture from the boundary
edge which leaves the puncture to the one which arrives at it.

This file shows that if this curve cuts off a half-disc, that is if it is also the image of the
standard curve under a chart `ψ'` of the surface at a boundary point, then the vertical ribbon
over the curve with the states `-` on its lower end, on the leaving edge, and `+` on its higher
end has an invertible multiple of the unit as its class in the stated skein algebra.  So the
curve cuts off no half-disc as soon as some linear map on the stated skein algebra vanishes on
this class and not on the unit: this is how the last clause of `Skein.IsOrientedCorner` is
obtained when both boundary edges at the puncture are one and the same edge.

The two boundary points of the curve are `ψ' (0, -1)` and `ψ' (0, 1)`.  If `ψ' (0, -1)` is the
end on the arriving edge, the ribbon is isotopic, in the punctured half-disc of `ψ`, to the
trivial arc of `ψ'` with the state `+` on its higher end, of value `r⁻¹`.  If it is the end on
the leaving edge, the ribbon is isotopic to the ribbon over `ψ'` of the standard curve with
heights going up, and the exchange of the heights of its two ends in the chart `ψ'` expresses
it through the trivial arcs of `ψ'`: its value is `-r⁵`.

## Main statements

* `Skein.isTangleParam_verticalBand_arch_of`, `Skein.isTangleParam_verticalBand_arch_of_injOn`,
  `Skein.IsOrientedHalfDisc.isTangleParam_verticalBand_arch`: the vertical ribbons over the
  image of the standard curve are boundary tangles.
* `Skein.IsOrientedHalfDisc.isTransverseEnd_arch`: the image of the standard curve under a chart
  at a boundary point meets the boundary transversally.
* `Skein.exists_unit_mk_arcTangle_arch_eq_smul_one`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open PuncturedHalfPlane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ ψ' : EuclideanHalfSpace 2 → S}

/-! ### Vertical ribbons over the image of the standard curve -/

/-- **The vertical ribbons over the image of the standard curve.**  Let `ψ` be a map from the
half-plane to the oriented surface `S` which, at the points of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, is smooth, preserves the orientation and sends exactly
the boundary points to boundary points, and which is injective on this arc.  The vertical ribbon
of half-width `ρ` over the image of the arc, with a smooth height function `η` whose values at
the two ends are further apart than `2 ρ`, is a boundary tangle of `S`. -/
theorem isTangleParam_verticalBand_arch_of
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ (arch (fun t => 2 * t - 1) t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      halfPlaneOrientation.PreservesAt o ψ (arch (fun t => 2 * t - 1) t))
    (h₃ : InjOn (fun t => ψ (arch (fun t => 2 * t - 1) t)) (Icc 0 1))
    (h₄ : ∀ t ∈ Icc (0 : ℝ) 1, (ψ (arch (fun t => 2 * t - 1) t) ∈ (𝓡∂ 2).boundary S ↔
      (arch (fun t => 2 * t - 1) t).1 0 = 0))
    {η : ℝ → ℝ} {ρ : ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hρ : 0 < ρ)
    (hht : 2 * ρ < |η 0 - η 1|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) η ρ) := by
  have ha := VerticalArcTangle.contMDiffOn_curve isTangleParam_returnArc
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (ψ (arch (fun t => 2 * t - 1) t) ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1) := by
    intro t ht
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    rw [h₄ t ht, arch_val_zero, max_eq_left h0]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h] <;> ring
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine isTangleParam_verticalArc _
    (fun t ht => (h₁ t ht).comp_contMDiffWithinAt t (ha t ht)) (fun t ht hz => ?_)
    hη hρ h₃ hbd ((hbd 0 h0).2 (Or.inl rfl)) ((hbd 1 h1).2 (Or.inr rfl)) (fun _ => hht)
  have hdψ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (arch (fun t => 2 * t - 1) t) :=
    (h₁ t ht).mdifferentiableAt (by simp)
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch (fun t => 2 * t - 1)) (Icc 0 1) t :=
    (ha t ht).mdifferentiableWithinAt (by simp)
  have hcomp := mfderiv_comp_mfderivWithin t hdψ hda
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  obtain ⟨A, hA, -⟩ := h₂ t ht
  refine VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_returnArc ht ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 : mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (arch (fun t => 2 * t - 1) t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch (fun t => 2 * t - 1)) (Icc 0 1) t v) = 0 := by
    have h3 := congrArg (fun L => L v) (hcomp.symm.trans hz)
    exact h3
  rw [← hA] at h2
  exact A.injective (h2.trans (map_zero A).symm)

/-- The points of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, lie in the open
half-square without the origin. -/
theorem arch_mem_cornerSquare {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arch (fun t => 2 * t - 1) t ∈ cornerSquare := by
  refine ⟨arch_ne_zero t, fun k => ?_⟩
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  fin_cases k
  · change |(arch (fun t => 2 * t - 1) t).val 0| < 3
    rw [arch_val_zero, max_eq_left h0, abs_of_nonneg h0]
    nlinarith [ht.1, ht.2]
  · change |(arch (fun t => 2 * t - 1) t).val 1| < 3
    rw [arch_val_one, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A map which is injective on the open half-square without the origin is injective along the
arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`. -/
theorem injOn_arch_of_injOn_cornerSquare (h₃ : InjOn ψ cornerSquare) :
    InjOn (fun t => ψ (arch (fun t => 2 * t - 1) t)) (Icc 0 1) := by
  intro t ht t' ht' e
  have h2 := h₃ (arch_mem_cornerSquare ht) (arch_mem_cornerSquare ht') e
  have h3 : (arch (fun t => 2 * t - 1) t).val 1 = (arch (fun t => 2 * t - 1) t').val 1 := by
    rw [h2]
  rw [arch_val_one, arch_val_one] at h3
  linarith

/-- **The vertical ribbons over the standard curve of a chart at a puncture.**  Let `ψ` be a map
from the half-plane to the oriented surface `S` which, away from the origin, is smooth,
preserves the orientation and sends exactly the boundary points to boundary points, and which is
injective on the open half-square without the origin.  The vertical ribbon of half-width `ρ`
over the image under `ψ` of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, with a smooth height
function `η` whose values at the two ends are further apart than `2 ρ`, is a boundary tangle. -/
theorem isTangleParam_verticalBand_arch_of_injOn
    (h₁ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
    (h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x) (h₃ : InjOn ψ cornerSquare)
    (h₄ : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0))
    {η : ℝ → ℝ} {ρ : ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hρ : 0 < ρ)
    (hht : 2 * ρ < |η 0 - η 1|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) η ρ) :=
  isTangleParam_verticalBand_arch_of
    (fun t _ => (h₁ _ (arch_ne_zero t)).contMDiffAt (isOpen_compl_zero.mem_nhds (arch_ne_zero t)))
    (fun t _ => h₂ _ (arch_ne_zero t)) (injOn_arch_of_injOn_cornerSquare h₃)
    (fun t _ => h₄ _ (arch_ne_zero t)) hη hρ hht

/-- The image under a chart at a boundary point of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, has no double point. -/
theorem IsOrientedHalfDisc.injOn_arch (hψ : IsOrientedHalfDisc o ψ) :
    InjOn (fun t => ψ (arch (fun t => 2 * t - 1) t)) (Icc 0 1) := by
  intro t ht t' ht' e
  have h2 := hψ.2.2.1 (arch_mem_standardHalfDisc ht) (arch_mem_standardHalfDisc ht') e
  have h3 : (arch (fun t => 2 * t - 1) t).val 1 = (arch (fun t => 2 * t - 1) t').val 1 := by
    rw [h2]
  rw [arch_val_one, arch_val_one] at h3
  linarith

/-- The vertical ribbon of half-width `ρ` over the image under a chart at a boundary point of
the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, with a smooth height function `η` whose values at
the two ends are further apart than `2 ρ`, is a boundary tangle. -/
theorem IsOrientedHalfDisc.isTangleParam_verticalBand_arch (hψ : IsOrientedHalfDisc o ψ)
    {η : ℝ → ℝ} {ρ : ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hρ : 0 < ρ)
    (hht : 2 * ρ < |η 0 - η 1|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) η ρ) :=
  isTangleParam_verticalBand_arch_of (fun _ _ => hψ.1 _) (fun _ _ => hψ.2.1 _) hψ.injOn_arch
    (fun _ _ => hψ.2.2.2 _) hη hρ hht

/-- The image under a chart at a boundary point of the arc of parabola
`t ↦ (t (1 - t), 2 t - 1)`, `t ∈ [0, 1]`, meets the boundary transversally at both ends. -/
theorem IsOrientedHalfDisc.isTransverseEnd_arch (hψ : IsOrientedHalfDisc o ψ) (e : Bool) :
    IsTransverseEnd (fun t => ψ (arch (fun t => 2 * t - 1) t)) (endParam e) := by
  have hγ : ∀ t : ℝ, ∀ᶠ τ in 𝓝[Icc 0 1] t, 0 ≤ τ * (1 - τ) ∧
      ψ (arch (fun t => 2 * t - 1) τ) = ψ (halfPlanePt (τ * (1 - τ)) (2 * τ - 1)) := by
    intro t
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact ⟨mul_nonneg hτ.1 (by linarith [hτ.2]), rfl⟩
  have hX : ∀ t : ℝ, HasDerivWithinAt (fun τ : ℝ => τ * (1 - τ)) (1 - 2 * t) (Icc 0 1) t := by
    intro t
    have a1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have a2 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * -1) t :=
      a1.mul (a1.const_sub 1)
    have e : (1 : ℝ) * (1 - t) + t * -1 = 1 - 2 * t := by ring
    rw [e] at a2
    exact a2.hasDerivWithinAt
  have hY : ∀ t : ℝ, ContinuousWithinAt (fun τ : ℝ => 2 * τ - 1) (Icc 0 1) t := fun t =>
    (by fun_prop : Continuous fun τ : ℝ => 2 * τ - 1).continuousWithinAt
  cases e
  · rw [endParam_false]
    exact hψ.isTransverseEnd_of_coords (X := fun τ => τ * (1 - τ)) (Y := fun τ => 2 * τ - 1)
      ⟨le_rfl, zero_le_one⟩ (hX 0) (hY 0) (by norm_num) (by norm_num) (hγ 0)
  · rw [endParam_true]
    exact hψ.isTransverseEnd_of_coords (X := fun τ => τ * (1 - τ)) (Y := fun τ => 2 * τ - 1)
      ⟨zero_le_one, le_rfl⟩ (hX 1) (hY 1) (by norm_num) (by norm_num) (hγ 1)

/-! ### A half-disc bounded by the curve of a chart at a puncture -/

/-- The boundary points `(0, -1)` and `(0, 1)` lie on the standard curve. -/
theorem halfPlanePt_mem_cornerCurve {b : ℝ} (hb : b = -1 ∨ b = 1) :
    halfPlanePt 0 b ∈ cornerCurve := by
  change 4 * (halfPlanePt 0 b).val 0 = 1 - (halfPlanePt 0 b).val 1 ^ 2
  rw [halfPlanePt_val_zero, halfPlanePt_val_one, max_self]
  rcases hb with rfl | rfl <;> norm_num

/-- The standard curve lies in the open half-square without the origin. -/
theorem cornerCurve_subset_cornerSquare :
    cornerCurve ⊆ (cornerSquare : Set (EuclideanHalfSpace 2)) := by
  intro x hx
  have hx' : 4 * x.val 0 = 1 - x.val 1 ^ 2 := hx
  have h0 : 0 ≤ x.val 0 := x.2
  have h1 : x.val 1 ^ 2 ≤ 1 := by linarith
  have h2 : |x.val 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  refine ⟨ne_zero_of_val ?_, fun k => ?_⟩
  · by_contra hc
    rw [not_or, not_not, not_not] at hc
    rw [hc.1, hc.2] at hx'
    norm_num at hx'
  · fin_cases k
    · change |x.val 0| < 3
      rw [abs_of_nonneg h0]
      nlinarith [sq_nonneg (x.val 1)]
    · change |x.val 1| < 3
      linarith

/-- A point of the standard curve on the boundary line is `(0, -1)` or `(0, 1)`. -/
theorem eq_halfPlanePt_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve)
    (h0 : x.val 0 = 0) : x = halfPlanePt 0 (-1) ∨ x = halfPlanePt 0 1 := by
  have hx' : 4 * x.val 0 = 1 - x.val 1 ^ 2 := hx
  rw [h0] at hx'
  have h1 : (x.val 1 + 1) * (x.val 1 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h1 with h | h
  · left
    refine ext_val ?_ ?_
    · rw [h0, halfPlanePt_val_zero, max_self]
    · rw [halfPlanePt_val_one]
      linarith
  · right
    refine ext_val ?_ ?_
    · rw [h0, halfPlanePt_val_zero, max_self]
    · rw [halfPlanePt_val_one]
      linarith

/-- **A curve around a puncture which cuts off a half-disc carries a scalar.**  Let `ψ` be a
map from the half-plane to the oriented surface `S` which, away from the origin, is smooth,
preserves the orientation and sends exactly the boundary points to boundary points, and which is
injective on the open half-square without the origin.  If the image under `ψ` of the standard
curve is also the image of the standard curve under a chart `ψ'` of `S` at a boundary point,
then the class of the vertical ribbon over the curve whose end over `ψ (0, -1)` is the lower one
and has the state `-`, the other end having the state `+`, is an invertible multiple of the
unit of the stated skein algebra, for every ground ring.

Indeed the two boundary points of the curve are the images under `ψ'` of `(0, -1)` and `(0, 1)`
in one of the two orders.  In the one order the ribbon is a trivial arc of `ψ'` with the state
`+` on its higher end, of value `r⁻¹`; in the other order an exchange of the heights of its two
ends in the chart `ψ'` turns it into trivial arcs, and its value is `-r⁵`. -/
theorem exists_unit_mk_arcTangle_arch_eq_smul_one [T2Space S]
    (h₁ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
    (h₂ : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x) (h₃ : InjOn ψ cornerSquare)
    (h₄ : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)))
    (hψ' : IsOrientedHalfDisc o ψ') (hC : ψ' '' cornerCurve = ψ '' cornerCurve)
    (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ u : Rˣ, StatedSkein.mk o R r (arcTangle h (-1) 1) = (u : R) • 1 := by
  have hup := hψ'.isTangleParam_verticalBand_arch (η := fun t => t) (ρ := 1 / 4) contDiffOn_id
    (by norm_num) (by norm_num)
  have hdn := hψ'.isTangleParam_verticalBand_arch (η := fun t => 1 + (0 - 1) * t) (ρ := 1 / 4)
    (by fun_prop) (by norm_num) (by norm_num)
  -- the trivial arcs of `ψ'`
  have htriv : ∀ b b' : ℤˣ, StatedTangle.IsTrivialArcUnion o b b'
      (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) (arcTangle hdn b b') := by
    intro b b'
    refine ⟨ψ', id, hψ', ⟨contDiff_id, fun x => by simp⟩, disjoint_empty _,
      fun p hp => absurd hp (notMem_empty p), ?_, ?_⟩
    · rw [arcTangle_arch_return_bands]
      exact (empty_union _).symm
    · rw [arcTangle_arch_return_ends]
      rfl
  have hval₁ : StatedSkein.mk o R r (arcTangle hdn 1 (-1)) = ((r⁻¹ : Rˣ) : R) • 1 :=
    StatedSkein.mk_trivialArc (htriv 1 (-1))
  have hval₂ : StatedSkein.mk o R r (arcTangle hdn (-1) 1) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • 1) :=
    StatedSkein.mk_trivialArc_neg_pos R r (htriv (-1) 1)
  -- the boundary points of the curve
  have hkey : ∀ b : ℝ, b = -1 ∨ b = 1 →
      ψ' (halfPlanePt 0 b) = ψ (halfPlanePt 0 (-1)) ∨
        ψ' (halfPlanePt 0 b) = ψ (halfPlanePt 0 1) := by
    intro b hb
    have hmem : ψ' (halfPlanePt 0 b) ∈ ψ '' cornerCurve :=
      hC ▸ mem_image_of_mem _ (halfPlanePt_mem_cornerCurve hb)
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hy0 : y ≠ 0 := (cornerCurve_subset_cornerSquare hy).1
    have hbd : ψ y ∈ (𝓡∂ 2).boundary S := by
      rw [hyeq]
      exact (hψ'.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
    rcases eq_halfPlanePt_of_mem_cornerCurve hy ((h₄ y hy0).1 hbd) with rfl | rfl
    · exact Or.inl hyeq.symm
    · exact Or.inr hyeq.symm
  have hstd : ∀ b : ℝ, |b| ≤ 3 → halfPlanePt 0 b ∈ standardHalfDisc := by
    intro b hb k
    fin_cases k
    · change |(halfPlanePt 0 b).val 0| ≤ 3
      rw [halfPlanePt_val_zero, max_self]
      norm_num
    · exact hb
  have hneq : ψ' (halfPlanePt 0 (-1)) ≠ ψ' (halfPlanePt 0 1) := by
    intro e
    have e' := hψ'.2.2.1 (hstd (-1) (by norm_num)) (hstd 1 (by norm_num)) e
    have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e'
    simp only [halfPlanePt_val_one] at e1
    norm_num at e1
  -- the ribbons lie over the half-square
  have hsub : ψ' '' cornerCurve ⊆ ψ '' cornerSquare := by
    rw [hC]
    exact image_mono cornerCurve_subset_cornerSquare
  have hTV : ∀ p ∈ (arcTangle h (-1 : ℤˣ) 1).1.1, p.1 ∈ ψ '' cornerSquare := by
    intro p hp
    rw [arcTangle_arch_bands] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q.1, cornerCurve_subset_cornerSquare hq.1, rfl⟩
  have hinj := injOn_arch_of_injOn_cornerSquare h₃
  have hV := isVerticalArc_arcTangle_verticalBand (by norm_num : (0 : ℝ) < 1 / 4) h hinj
    (-1 : ℤˣ) 1
  have e0 : ψ (arch (fun t => 2 * t - 1) 0) = ψ (halfPlanePt 0 (-1)) := by
    rw [arch_zero_eq_halfPlanePt]
  have e1 : ψ (arch (fun t => 2 * t - 1) 1) = ψ (halfPlanePt 0 1) := by
    rw [arch_one_eq_halfPlanePt]
  have e0' : ψ' (arch (fun t => 2 * t - 1) 0) = ψ' (halfPlanePt 0 (-1)) := by
    rw [arch_zero_eq_halfPlanePt]
  have e1' : ψ' (arch (fun t => 2 * t - 1) 1) = ψ' (halfPlanePt 0 1) := by
    rw [arch_one_eq_halfPlanePt]
  rcases hkey (-1) (Or.inl rfl) with hm | hm <;> rcases hkey 1 (Or.inr rfl) with hp | hp
  · exact absurd (hm.trans hp.symm) hneq
  · -- the two charts run along the curve in the same direction
    have hV' := isVerticalArc_arcTangle_verticalBand (by norm_num : (0 : ℝ) < 1 / 4) hup
      hψ'.injOn_arch (-1 : ℤˣ) 1
    have hTV' : ∀ p ∈ (arcTangle hup (-1 : ℤˣ) 1).1.1, p.1 ∈ ψ '' cornerSquare := by
      intro p hp
      rw [arcTangle_arch_bands] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hsub ⟨q.1, hq.1, rfl⟩
    have hcls := StatedTangle.class_eq_of_isVerticalArc_cornerSquare h₁ h₂ h₃ h₄ hV hV' hTV hTV'
      (a := -1) (b := 1) (a' := -1) (b' := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) e0 e1 (e0'.trans hm)
      (e1'.trans hp) (fun _ => by norm_num)
    have hcons : ∀ c : Fin 1 × Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S)
            (ψ' (arch (fun t => 2 * t - 1) (endParam c.2))) =
          connectedComponentIn ((𝓡∂ 2).boundary S)
            (ψ' (arch (fun t => 2 * t - 1) (endParam false))) →
        ¬(endParam false < endParam c.2 ∧ endParam c.2 < endParam true) := by
      rintro ⟨j, e⟩ - ⟨c1, c2⟩
      cases e
      · exact lt_irrefl _ c1
      · exact lt_irrefl _ c2
    have hord : ∀ p q : Fin 1 × Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S)
            (ψ' (arch (fun t => 2 * t - 1) (endParam p.2))) =
          connectedComponentIn ((𝓡∂ 2).boundary S)
            (ψ' (arch (fun t => 2 * t - 1) (endParam q.2))) →
        (endParam p.2 < endParam q.2 ↔
          1 + (0 - 1) * endParam (Equiv.swap ((0 : Fin 1), false) (0, true) p).2 <
            1 + (0 - 1) * endParam (Equiv.swap ((0 : Fin 1), false) (0, true) q).2) := by
      rintro ⟨j, e⟩ ⟨j', e'⟩ -
      obtain rfl := Subsingleton.elim j 0
      obtain rfl := Subsingleton.elim j' 0
      cases e <;> cases e' <;>
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hx := (StatedSkein.mk_verticalBand_heightExchange o R r (m := 1)
      (γ := fun _ t => ψ' (arch (fun t => 2 * t - 1) t)) (η := fun _ t => t)
      (η' := fun _ t => 1 + (0 - 1) * t) (ρ := 1 / 4) (ρ' := 1 / 4) (by norm_num) (by norm_num)
      (fun _ => VerticalArcTangle.contMDiffOn_curve hup)
      (fun _ t ht => VerticalArcTangle.mfderivWithin_curve_ne_zero hup ht)
      (fun _ => contDiffOn_id) (fun _ => by fun_prop)
      (fun j j' t ht t' ht' e => ⟨Subsingleton.elim _ _, hψ'.injOn_arch ht ht' e⟩) hup hdn
      (fun _ b => bif b then 1 else -1) (a := (0, false)) (b := (0, true)) (by decide) hψ'
      (by rw [endParam_false]; exact e0') (by rw [endParam_true]; exact e1')
      (hψ'.isTransverseEnd_arch false) (hψ'.isTransverseEnd_arch true)
      (by rw [endParam_false, endParam_true]; exact zero_lt_one) hcons hord).2.2 rfl rfl
    have hsw : (fun (j : Fin 1) (e : Bool) =>
        (fun (_ : Fin 1) (b : Bool) => bif b then (1 : ℤˣ) else -1)
          (Equiv.swap ((0 : Fin 1), false) (0, true) (j, e)).1
          (Equiv.swap ((0 : Fin 1), false) (0, true) (j, e)).2) =
        fun _ b => bif b then -1 else 1 := by
      funext j e
      obtain rfl := Subsingleton.elim j 0
      cases e <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hsw] at hx
    have hx' : StatedSkein.mk o R r (arcTangle hup (-1) 1) =
        ((((r ^ 2)⁻¹ : Rˣ) : R) - ((r ^ 6 : Rˣ) : R)) •
            StatedSkein.mk o R r (arcTangle hdn 1 (-1)) +
          ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (arcTangle hdn (-1) 1) := hx
    refine ⟨-r ^ 5, ?_⟩
    have e : StatedSkein.mk o R r (arcTangle h (-1) 1) =
        StatedSkein.mk o R r (arcTangle hup (-1) 1) := by
      unfold StatedSkein.mk
      rw [hcls]
    rw [e, hx', hval₁, hval₂, smul_smul, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    simp only [← inv_pow, Units.val_pow_eq_pow_val, Units.val_neg]
    have hxy : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
    linear_combination (-(r : R) ^ 5 - ((r⁻¹ : Rˣ) : R) ^ 3 *
      ((r : R) * ((r⁻¹ : Rˣ) : R) + 1)) * hxy
  · -- the two charts run along the curve in opposite directions
    have hV' := (isVerticalArc_arcTangle_verticalBand (by norm_num : (0 : ℝ) < 1 / 4) hdn
      hψ'.injOn_arch (1 : ℤˣ) (-1)).symm
    have hTV' : ∀ p ∈ (arcTangle hdn (1 : ℤˣ) (-1)).1.1, p.1 ∈ ψ '' cornerSquare := by
      intro p hp
      rw [arcTangle_arch_return_bands] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hsub ⟨q.1, hq.1, rfl⟩
    have hcls := StatedTangle.class_eq_of_isVerticalArc_cornerSquare h₁ h₂ h₃ h₄ hV hV' hTV hTV'
      (a := -1) (b := 1) (a' := -1) (b' := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) e0 e1 (e1'.trans hp)
      (e0'.trans hm) (fun _ => by norm_num)
    refine ⟨r⁻¹, ?_⟩
    have e : StatedSkein.mk o R r (arcTangle h (-1) 1) =
        StatedSkein.mk o R r (arcTangle hdn 1 (-1)) := by
      unfold StatedSkein.mk
      rw [hcls]
    rw [e, hval₁]
  · exact absurd (hm.trans hp.symm) hneq

end Skein
