import Canon.Bridge.Proofs.Skein.GenusTwo.CrossTransverse
import Canon.Bridge.Proofs.Skein.GenusTwo.NonSeparating
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Flow
import Canon.Surface.HumphriesSystem

/-!
# Non-separating curves of an open set of a surface

`Canon.NonseparatingCurve U` is the type of smooth parametrised simple closed curves in a subset `U`
of a surface whose complement in `U` is connected.  For an open set `U` the point sets of these
curves are exactly the smooth loops in `U` that are non-separating curves of the surface `U` in the
sense of `Surface.IsNonseparatingCurve`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published3.Links

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The complement of a smooth simple closed curve in an open set is not empty. -/
theorem nonempty_diff_range {U : Set F} (hU : IsOpen U) (γ : Canon.SimpleClosedCurve (𝓡 2) F)
    (hγ : γ.range ⊆ U) : (U \ γ.range).Nonempty := by
  by_contra h
  have h0 : interior γ.range = ∅ := Canon.interior_eq_empty_of_subset_curves (I := 𝓡 2)
    (K := γ.range) (γ := fun _ : Fin 1 => γ.toFun) (s := fun _ => univ) (by simp)
    (fun i t _ => (γ.contMDiff_toFun t).of_le (by simp))
    (by simp [Canon.SimpleClosedCurve.range, iUnion_const])
  have hUγ : U ⊆ γ.range := sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h)
  have := interior_mono hUγ (hU.interior_eq.symm ▸ hγ ⟨0, rfl⟩ : γ 0 ∈ interior U)
  rwa [h0] at this

/-- The point sets of the non-separating curves of an open set `U` of a surface are the smooth loops
in `U` that are non-separating curves of the surface `U`. -/
theorem exists_nonseparatingCurve_range_eq_iff [T2Space F] {U : Set F} (hU : IsOpen U)
    (C : Set F) :
    (∃ γ : Canon.NonseparatingCurve U, γ.1.range = C) ↔
      Surface.IsSmoothLoop (𝓡 2) C ∧ C ⊆ U ∧
        Surface.IsNonseparatingCurve (Subtype.val ⁻¹' C : Set U) := by
  have hconn : IsPreconnected (Subtype.val ⁻¹' C : Set U)ᶜ ↔ IsPreconnected (U \ C) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, ← preimage_compl,
      Subtype.image_preimage_coe, sdiff_eq]
  constructor
  · rintro ⟨⟨γ, hγU, hγ⟩, rfl⟩
    refine ⟨Skein.isSmoothLoop_range_curve γ, hγU, ?_, ?_, hconn.2 hγ⟩
    · obtain ⟨g, hg, hr⟩ := γ.isSimpleClosedCurve_range
      have hgU (z : Circle) : g z ∈ U := hγU (hr ▸ mem_range_self z)
      refine ⟨codRestrict g U hgU, hg.codRestrict U hgU, ?_⟩
      rw [range_codRestrict, hr]
    · obtain ⟨x, hx, hxγ⟩ := nonempty_diff_range hU γ hγU
      exact ⟨⟨x, hx⟩, hxγ⟩
  · rintro ⟨hC, hCU, -, hn⟩
    obtain ⟨γ, rfl⟩ := hC.exists_simpleClosedCurve
    exact ⟨⟨γ, hCU, hconn.1 hn.isPreconnected⟩, rfl⟩

end Published3.Links
