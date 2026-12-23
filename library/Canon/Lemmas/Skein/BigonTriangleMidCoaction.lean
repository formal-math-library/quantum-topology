/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.QuantumTrace.GluingCut
import Canon.Lemmas.Skein.BigonCoproductExists
import Canon.Lemmas.Skein.BigonTriangleHalves
import Canon.Lemmas.Skein.Cut.HalfLineProdReal
import Canon.Lemmas.Skein.CutModelChange
import Canon.Lemmas.Skein.StatedDisjointSum

/-!
# The coaction of the middle line of the model triangle

The model triangle `Skein.BigonTriangle.surface`, the strip `[0, 1] × ℝ` without the point
`(1, 1/2)`, is cut by its middle line into a copy of the strip, its left half, and a copy of
itself, its right half (`Canon/Lemmas/Skein/BigonTriangleHalvesCut.lean`).  The state sum of this
cut is a linear map from the stated skein module of the triangle to the tensor product of the
stated skein modules of the bigon and of the triangle: the *coaction of the middle line*.  This
file derives it from a linear state sum for the cut of the triangle charted over the half-plane,
the form in which the theorem on cutting a surface along a wall is stated.

## Main definitions

* `Skein.BigonTriangle.IsMidCoaction R r Δ`: the linear map `Δ` sends the class of every stated
  tangle vertically transverse to the middle line to the sum of the tensor products of the
  classes of the pairs of stated tangles into which it is cut.

## Main statements

* `Skein.BigonTriangle.isWallTransverse_midLine_iff`: transversality to the wall over the middle
  line is vertical transversality to the middle line.
* `Skein.BigonTriangle.isWallCut_halves`: the two halves, taken together and charted over the
  half-plane, cut the triangle along its middle line.
* `Skein.BigonTriangle.exists_isMidCoaction_of_cut`: the coaction of the middle line exists as
  soon as the cut of the triangle charted over the half-plane has a linear state sum.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Manifold

noncomputable section

namespace Skein

namespace BigonTriangle

/-! ### Transversality to the middle line -/

/-- The middle line of the model triangle is connected: it is the image of the line. -/
theorem isPreconnected_midLine : IsPreconnected midLine := by
  have hmem : ∀ y : ℝ,
      ((⟨1 / 2, by norm_num, by norm_num⟩, y) : Icc (0 : ℝ) 1 × ℝ) ∈ surface := fun y => by
    rw [mem_surface_iff]
    intro h
    norm_num at h
  have h : midLine = range fun y : ℝ =>
      (⟨(⟨1 / 2, by norm_num, by norm_num⟩, y), hmem y⟩ : surface) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z : Icc (0 : ℝ) 1 × ℝ).2, Subtype.ext (Prod.ext (Subtype.ext (Eq.symm hz)) rfl)⟩
    · rintro ⟨y, rfl⟩
      exact (mem_midLine_iff _).2 rfl
  rw [h]
  exact isPreconnected_range (by fun_prop)

/-- For the model triangle, transversality to the wall over the middle line is vertical
transversality to the middle line. -/
theorem isWallTransverse_midLine_iff
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface) :
    T.IsWallTransverse midLine ↔ T.IsVerticallyTransverse midLine :=
  StatedTangle.isWallTransverse_iff isPreconnected_midLine T

/-! ### The cut of the triangle charted over the half-plane -/

/-- The map `Sum.elim halfLeft halfRight` from the disjoint union of the strip and of the model
triangle onto the model triangle, all charted over the half-plane, cuts the triangle along its
middle line. -/
theorem isWallCut_halves :
    IsWallCut
      (HalfLineProdRealOverHalfSpace.orientation (Bigon.orientation.sum orientation))
      (HalfLineProdRealOverHalfSpace.orientation orientation)
      (fun x => HalfLineProdRealOverHalfSpace.equiv surface
        (Sum.elim halfLeft halfRight
          ((HalfLineProdRealOverHalfSpace.equiv ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface)).symm x)))
      (HalfLineProdRealOverHalfSpace.equiv surface '' midLine) :=
  isWallCut_halfLineProdRealOverHalfSpace contMDiff_sumElim_half injective_mfderiv_sumElim_half
    surjective_sumElim_half isClosedMap_sumElim_half sumElim_half_mem_midLine_iff
    mem_boundary_of_sumElim_half_mem_boundary eq_or_mem_midLine_of_sumElim_half_eq
    sumElim_half_fibre_le_two eq_of_sumElim_half_eq_of_mem_component isWallCurve_midLine
    preserves_sumElim_half

/-! ### The coaction -/

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The linear map `Δ` is the *coaction of the middle line* of the model triangle: it sends the
class of a stated tangle vertically transverse to the middle line to the sum of the
`[T₀] ⊗ [T₁]` over the pairs of a stated tangle `T₀` of the strip and a stated tangle `T₁` of
the triangle into which the two halves cut it. -/
def IsMidCoaction (Δ : StatedSkein orientation R r →ₗ[R]
    StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r) : Prop :=
  ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface, T.IsVerticallyTransverse midLine →
    Δ (StatedSkein.mk orientation R r T) =
      ∑ᶠ (q : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) ×
          StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface)
        (_ : StatedTangle.IsGluing halfLeft halfRight T q.1 q.2),
        StatedSkein.mk Bigon.orientation R r q.1 ⊗ₜ[R] StatedSkein.mk orientation R r q.2

/-- **The coaction of the middle line from the cut of the triangle.**  Suppose that, for the
triangle and the disjoint union of the strip and the triangle charted over the half-plane, a
linear map of the stated skein modules sends the class of every stated tangle transverse to the
wall over the middle line to the sum of the classes of its lifts along the map
`Sum.elim halfLeft halfRight` of the two halves.  Then the coaction of the middle line exists:
the linear map is carried back to the product model
(`Skein.StatedSkein.exists_linearMap_finsum_lifts_of_modelChange`), the stated skein module of the
disjoint union is the tensor product (`Skein.StatedSkein.existsUnique_linearEquiv_sum`), and the
lifts to the disjoint union are the pairs of pieces (`Skein.StatedTangle.finsum_lifts_sumElim`). -/
theorem exists_isMidCoaction_of_cut
    (hcut : ∃ θ' : StatedSkein (HalfLineProdRealOverHalfSpace.orientation orientation) R r →ₗ[R]
        StatedSkein (HalfLineProdRealOverHalfSpace.orientation
          (Bigon.orientation.sum orientation)) R r,
      ∀ T' : StatedSurfaceTangle (𝓡∂ 2) (HalfLineProdRealOverHalfSpace surface),
        T'.IsWallTransverse (HalfLineProdRealOverHalfSpace.equiv surface '' midLine) →
        θ' (StatedSkein.mk _ R r T') =
          ∑ᶠ T₁' ∈ IsSplittingHom.lifts
              (fun x => HalfLineProdRealOverHalfSpace.equiv surface
                (Sum.elim halfLeft halfRight
                  ((HalfLineProdRealOverHalfSpace.equiv
                    ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface)).symm x))) T',
            StatedSkein.mk _ R r T₁') :
    ∃ Δ : StatedSkein orientation R r →ₗ[R]
      StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r, IsMidCoaction R r Δ := by
  obtain ⟨θ', hθ'⟩ := hcut
  -- back to the triangle charted over the product
  obtain ⟨θ₁, hθ₁⟩ := StatedSkein.exists_linearMap_finsum_lifts_of_modelChange
    (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _)
    (Bigon.orientation.sum orientation) orientation (Sum.elim halfLeft halfRight) midLine θ' hθ'
  -- the stated skein module of the disjoint union is the tensor product
  have : Nonempty surface := ⟨halfLeft (⟨0, left_mem_Icc.2 zero_le_one⟩, 0)⟩
  obtain ⟨ed, hed, -⟩ := StatedSkein.existsUnique_linearEquiv_sum Bigon.orientation orientation
    R r
  refine ⟨ed.symm.toLinearMap ∘ₗ θ₁, fun T hT => ?_⟩
  rw [LinearMap.comp_apply, hθ₁ T ((isWallTransverse_midLine_iff T).2 hT)]
  refine (ed.symm.toLinearMap.toAddMonoidHom.map_finsum_mem _
    (IsSplittingHom.finite_lifts _ T)).trans ?_
  exact StatedTangle.finsum_lifts_sumElim Bigon.orientation orientation isBoundaryGluing_half
    (fun T₁ T₂ => StatedSkein.mk Bigon.orientation R r T₁ ⊗ₜ[R] StatedSkein.mk orientation R r T₂)
    _ (fun T₁ T₂ T' hB hE => (LinearEquiv.symm_apply_eq ed).2 (hed T₁ T₂ T' hB hE).symm) T

end BigonTriangle

end Skein
