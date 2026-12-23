/-
The coaction of the middle line of the strip without points of its right edge.
-/
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.QuantumTrace.GluingCut
import Canon.Lemmas.Skein.BigonCoproductExists
import Canon.Lemmas.Skein.Cut.HalfLineProdReal
import Canon.Lemmas.Skein.CutModelChange
import Canon.Lemmas.Skein.NotchedStrip.Halves
import Canon.Lemmas.Skein.StatedDisjointSum

/-!
# The coaction of the middle line of the strip without points of its right edge

The surface `Skein.NotchedStrip.surface N`, the strip `[0, 1] × ℝ` without the points `(1, y)`,
`y ∈ N`, is cut by its middle line into a copy of the strip, its left half, and a copy of
itself, its right half (`Canon/Lemmas/Skein/NotchedStrip/HalvesCut.lean`).  The state sum of this
cut is a linear map from the stated skein module of the surface to the tensor product of the
stated skein modules of the bigon and of the surface: the *coaction of the middle line*.  This
file derives it from a linear state sum for the cut of the surface charted over the half-plane,
the form in which the theorem on cutting a surface along a wall is stated.

## Main definitions

* `Skein.NotchedStrip.IsMidCoaction N R r Δ`: the linear map `Δ` sends the class of every stated
  tangle vertically transverse to the middle line to the sum of the tensor products of the
  classes of the pairs of stated tangles into which it is cut.

## Main statements

* `Skein.NotchedStrip.isWallTransverse_midLine_iff`: transversality to the wall over the middle
  line is vertical transversality to the middle line.
* `Skein.NotchedStrip.isWallCut_halves`: the two halves, taken together and charted over the
  half-plane, cut the surface along its middle line.
* `Skein.NotchedStrip.exists_isMidCoaction_of_cut`: the coaction of the middle line exists as
  soon as the cut of the surface charted over the half-plane has a linear state sum.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Manifold

noncomputable section

namespace Skein

namespace NotchedStrip

variable {N : TopologicalSpace.Closeds ℝ}

/-! ### Transversality to the middle line -/

/-- The middle line of the surface is connected: it is the image of the line. -/
theorem isPreconnected_midLine : IsPreconnected (midLine N) := by
  have hmem : ∀ y : ℝ,
      ((⟨1 / 2, by norm_num, by norm_num⟩, y) : Icc (0 : ℝ) 1 × ℝ) ∈ surface N := fun y => by
    rw [mem_surface_iff]
    intro h
    norm_num at h
  have h : midLine N = range fun y : ℝ =>
      (⟨(⟨1 / 2, by norm_num, by norm_num⟩, y), hmem y⟩ : surface N) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z : Icc (0 : ℝ) 1 × ℝ).2, Subtype.ext (Prod.ext (Subtype.ext (Eq.symm hz)) rfl)⟩
    · rintro ⟨y, rfl⟩
      exact (mem_midLine_iff _).2 rfl
  rw [h]
  exact isPreconnected_range (by fun_prop)

/-- For the surface, transversality to the wall over the middle line is vertical
transversality to the middle line. -/
theorem isWallTransverse_midLine_iff
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)) :
    T.IsWallTransverse (midLine N) ↔ T.IsVerticallyTransverse (midLine N) :=
  StatedTangle.isWallTransverse_iff isPreconnected_midLine T

/-! ### The cut of the surface charted over the half-plane -/

/-- The map `Sum.elim (halfLeft N) (halfRight N)` from the disjoint union of the strip and of
the surface onto the surface, all charted over the half-plane, cuts the surface along its middle
line. -/
theorem isWallCut_halves :
    IsWallCut
      (HalfLineProdRealOverHalfSpace.orientation (Bigon.orientation.sum (orientation N)))
      (HalfLineProdRealOverHalfSpace.orientation (orientation N))
      (fun x => HalfLineProdRealOverHalfSpace.equiv (surface N)
        (Sum.elim (halfLeft N) (halfRight N)
          ((HalfLineProdRealOverHalfSpace.equiv ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N)).symm x)))
      (HalfLineProdRealOverHalfSpace.equiv (surface N) '' midLine N) :=
  isWallCut_halfLineProdRealOverHalfSpace contMDiff_sumElim_half injective_mfderiv_sumElim_half
    surjective_sumElim_half isClosedMap_sumElim_half sumElim_half_mem_midLine_iff
    mem_boundary_of_sumElim_half_mem_boundary eq_or_mem_midLine_of_sumElim_half_eq
    sumElim_half_fibre_le_two eq_of_sumElim_half_eq_of_mem_component isWallCurve_midLine
    preserves_sumElim_half

/-! ### The coaction -/

variable (R : Type*) [CommRing R] (r : Rˣ)

variable (N) in
/-- The linear map `Δ` is the *coaction of the middle line* of the surface: it sends the
class of a stated tangle vertically transverse to the middle line to the sum of the
`[T₀] ⊗ [T₁]` over the pairs of a stated tangle `T₀` of the strip and a stated tangle `T₁` of
the surface into which the two halves cut it. -/
def IsMidCoaction (Δ : StatedSkein (orientation N) R r →ₗ[R]
    StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r) : Prop :=
  ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N),
    T.IsVerticallyTransverse (midLine N) →
      Δ (StatedSkein.mk (orientation N) R r T) =
        ∑ᶠ (q : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) ×
            StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N))
          (_ : StatedTangle.IsGluing (halfLeft N) (halfRight N) T q.1 q.2),
          StatedSkein.mk Bigon.orientation R r q.1 ⊗ₜ[R] StatedSkein.mk (orientation N) R r q.2

/-- **The coaction of the middle line from the cut of the surface.**  Suppose that, for the
surface and the disjoint union of the strip and the surface charted over the half-plane, a
linear map of the stated skein modules sends the class of every stated tangle transverse to the
wall over the middle line to the sum of the classes of its lifts along the map
`Sum.elim (halfLeft N) (halfRight N)` of the two halves.  Then the coaction of the middle line
exists: the linear map is carried back to the product model
(`Skein.StatedSkein.exists_linearMap_finsum_lifts_of_modelChange`), the stated skein module of the
disjoint union is the tensor product (`Skein.StatedSkein.existsUnique_linearEquiv_sum`), and the
lifts to the disjoint union are the pairs of pieces (`Skein.StatedTangle.finsum_lifts_sumElim`). -/
theorem exists_isMidCoaction_of_cut
    (hcut : ∃ θ' :
        StatedSkein (HalfLineProdRealOverHalfSpace.orientation (orientation N)) R r →ₗ[R]
          StatedSkein (HalfLineProdRealOverHalfSpace.orientation
            (Bigon.orientation.sum (orientation N))) R r,
      ∀ T' : StatedSurfaceTangle (𝓡∂ 2) (HalfLineProdRealOverHalfSpace (surface N)),
        T'.IsWallTransverse (HalfLineProdRealOverHalfSpace.equiv (surface N) '' midLine N) →
        θ' (StatedSkein.mk _ R r T') =
          ∑ᶠ T₁' ∈ IsSplittingHom.lifts
              (fun x => HalfLineProdRealOverHalfSpace.equiv (surface N)
                (Sum.elim (halfLeft N) (halfRight N)
                  ((HalfLineProdRealOverHalfSpace.equiv
                    ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N)).symm x))) T',
            StatedSkein.mk _ R r T₁') :
    ∃ Δ : StatedSkein (orientation N) R r →ₗ[R]
      StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r,
      IsMidCoaction N R r Δ := by
  obtain ⟨θ', hθ'⟩ := hcut
  -- back to the surface charted over the product
  obtain ⟨θ₁, hθ₁⟩ := StatedSkein.exists_linearMap_finsum_lifts_of_modelChange
    (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _)
    (Bigon.orientation.sum (orientation N)) (orientation N)
    (Sum.elim (halfLeft N) (halfRight N)) (midLine N) θ' hθ'
  -- the stated skein module of the disjoint union is the tensor product
  have : Nonempty (surface N) := ⟨halfLeft N (⟨0, left_mem_Icc.2 zero_le_one⟩, 0)⟩
  obtain ⟨ed, hed, -⟩ := StatedSkein.existsUnique_linearEquiv_sum Bigon.orientation
    (orientation N) R r
  refine ⟨ed.symm.toLinearMap ∘ₗ θ₁, fun T hT => ?_⟩
  rw [LinearMap.comp_apply, hθ₁ T ((isWallTransverse_midLine_iff T).2 hT)]
  refine (ed.symm.toLinearMap.toAddMonoidHom.map_finsum_mem _
    (IsSplittingHom.finite_lifts _ T)).trans ?_
  exact StatedTangle.finsum_lifts_sumElim Bigon.orientation (orientation N) isBoundaryGluing_half
    (fun T₁ T₂ =>
      StatedSkein.mk Bigon.orientation R r T₁ ⊗ₜ[R] StatedSkein.mk (orientation N) R r T₂)
    _ (fun T₁ T₂ T' hB hE => (LinearEquiv.symm_apply_eq ed).2 (hed T₁ T₂ T' hB hE).symm) T

end NotchedStrip

end Skein
