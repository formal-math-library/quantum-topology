/-
Isotopies with compact support from ambient isotopies of a marked space.
-/
import Canon.Surface.Intersection
import Canon.Lemmas.MarkedSurface.ArcSystem

/-!
# Compact support from marked points

An ambient isotopy of a marked space fixes every marked point.  If all the points off a compact
set `C` are marked, the isotopy moves no point off `C`: it is an isotopy with compact support.
So the moves of `Canon.Lemmas.MarkedSurface.GeneralPosition`, which are stated for any set of
marked points, are moves with compact support when they are called with the complement of a
compact set.

## Main statements

* `Surface.IsotopicWithCompactSupport.of_ambientIsotopic_compl`: the remark.
* `Surface.isCompact_image_symm_diamond`: the part of a space over the closed unit square of a
  planar chart is compact.
-/

open Set Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- An ambient isotopy of the space marked at all the points off a compact set `C` is an isotopy
with compact support: it moves no point off `C`. -/
theorem IsotopicWithCompactSupport.of_ambientIsotopic_compl {C K K' : Set X} (hC : IsCompact C)
    (h : MarkedSurface.AmbientIsotopic Cᶜ K K') : IsotopicWithCompactSupport K K' := by
  obtain ⟨h, hc, h0, hfix, h1⟩ := h
  exact ⟨h, hc, h0, ⟨C, hC, fun t x hx => hfix t x hx⟩, h1⟩

/-- The part of a space over the closed unit square of a planar chart whose image contains that
square is compact. -/
theorem isCompact_image_symm_diamond (e : OpenPartialHomeomorph X ℂ)
    (he : MarkedSurface.diamond 1 ⊆ e.target) : IsCompact (e.symm '' MarkedSurface.diamond 1) := by
  have hcl : IsClosed (MarkedSurface.diamond 1) :=
    isClosed_le ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  have hc : IsCompact (MarkedSurface.diamond 1) :=
    Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        exact (Complex.norm_le_abs_re_add_abs_im z).trans hz)
  exact hc.image_of_continuousOn (e.continuousOn_symm.mono he)

end Surface
