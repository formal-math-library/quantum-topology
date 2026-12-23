/-
Charts of a marked surface at a marked point as charts at a boundary puncture.
-/
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArc
import Canon.Skein.MullerBasis

/-!
# Charts at marked points and charts at boundary punctures

## Main results

* `Links5.exists_isCornerChart`: off the origin, a chart of a marked surface at a marked point is a
  chart of the punctured surface at a boundary puncture.
-/

noncomputable section

open Set Skein Skein.PuncturedHalfPlane
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface} {p : S.carrier} {χ : EuclideanHalfSpace 2 → S.carrier}

/-- **Off the origin, a chart of a marked surface at a marked point is a chart of the punctured
surface at a boundary puncture.** -/
theorem exists_isCornerChart (hχ : Canon.Skein.IsCornerChart S p χ) :
    ∃ ψ : EuclideanHalfSpace 2 → S.punctured, IsCornerChart (𝓡∂ 2) ψ ∧
      ∀ x ≠ 0, (ψ x : S.carrier) = χ x := by
  have hz : Canon.Skein.halfPlanePoint 0 = 0 := ext_val (by simp [Canon.Skein.halfPlanePoint]; rfl)
    (by simp [Canon.Skein.halfPlanePoint]; rfl)
  have h0 : χ 0 = p := by rw [← hz, hχ.origin]
  have hmem : ∀ x : puncturedHalfPlane, χ x ∈ S.punctured := fun x hx =>
    x.2 (hχ.chart.1.injective ((hχ.isolated _ hx).trans h0.symm))
  set ψ : EuclideanHalfSpace 2 → S.punctured := fun x => ⟨χ (incl x), hmem _⟩
  have hψ : ∀ x ≠ 0, (ψ x : S.carrier) = χ x := fun x hx => congrArg χ (coe_incl hx)
  refine ⟨ψ, ⟨?_, ⟨?_, ?_⟩, fun x hx => ?_⟩, hψ⟩
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (hχ.chart.1.continuous.continuousOn.congr hψ)
  · rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff,
      show Subtype.val ∘ (standardHalfDisc \ {0}).domRestrict ψ = χ ∘ Subtype.val from
        funext fun x => hψ x x.2.2]
    exact hχ.chart.1.isEmbedding.comp .subtypeVal
  · have e : range ((standardHalfDisc \ {0}).domRestrict ψ) =
        Subtype.val ⁻¹' (χ '' standardHalfDisc) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2.1, (hψ x x.2.2).symm⟩
      · rintro ⟨x, hx, e⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact z.2 (e ▸ h0 ▸ hχ.mem)
        exact ⟨⟨x, hx, hx0⟩, Subtype.ext ((hψ x hx0).trans e)⟩
    rw [e]
    exact ((TwoPunctures.isCompact_standardHalfDisc.image hχ.chart.1.continuous).isClosed).preimage
      continuous_subtype_val
  · have h1 : (𝓡∂ 2).IsBoundaryPoint (ψ x) ↔ (𝓡∂ 2).IsBoundaryPoint (χ x) := by
      rw [ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val, hψ x hx]
    exact h1.trans (hχ.chart.isBoundaryPoint_iff.trans (Canon.Skein.isBoundaryPoint_halfPlane x))

end Links5
