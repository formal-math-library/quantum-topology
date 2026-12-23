/-
Mapping classes of a subsurface with one circle on homology.
-/
import Canon.Lemmas.StableMappingClass.Holed.Proofs.FillingHomology
import Canon.Lemmas.StableMappingClass.Holed.Proofs.OneCircleIso
import Canon.Lemmas.StableMappingClass.Holed.Proofs.Subsurface

/-!
# Subsurfaces with one circle on homology

An embedding of a surface of genus `g` with one circle into the interior of a surface with any
positive number of circles induces a bijection on integral homology in degrees `i` with
`3 i + 3 ≤ g`.

Route: by induction on the number of circles, filling one.

## Main results

* `StableMappingClass.bijective_trivialMap_interior`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open CategoryTheory GroupStability

/-- **A subsurface with one circle in the interior carries the homology in the stable range.** -/
theorem bijective_trivialMap_interior
    (r : ℕ) : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {A : S₀ → S} {g h : ℕ},
    Surface.IsOfType S₀ g 1 0 → Surface.IsOfType S h (r + 1) 0 → IsClosedEmbedding A →
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ A → o₀.Preserves o A → Disjoint (range A) ((𝓡∂ 2).boundary S) →
    ∀ φ, IsExtensionHom o₀ o A φ → g ≤ h ∧ ∀ i, 3 * i + 3 ≤ g → Bijective (trivialMap φ i) := by
  induction r with
  | zero => exact bijective_trivialMap_of_one_circle
  | succ q ih =>
    intro S _ _ _ o S₀ _ _ _ o₀ A g h hS₀ hS hcl hes heo hd φ hφ
    have := hS.compactSpace
    have := hS.t2Space
    have := hS₀.compactSpace
    have := hS₀.t2Space
    have := hS₀.pathConnectedSpace
    have : Nonempty S₀ := PathConnectedSpace.nonempty
    obtain ⟨γ, hγi, hγd, hγc⟩ := HoledMarking.exists_circles o hS
    obtain ⟨M, -⟩ := HoledMarking.exists_marking hS γ hγi hγd hγc
    obtain ⟨S', iT, iC, iM, o', Φ, hS', hlast, hbd⟩ := DiscFilling.exists_filling o
      (n := q + 1) hS (M.circle (Fin.last (q + 1))) (M.injective_circle _)
      (range_subset_iff.2 fun z => M.circle_mem _ z)
    have := hS'.compactSpace
    have := hS'.t2Space
    have hd' : Disjoint (range (Φ.map ∘ A)) ((𝓡∂ 2).boundary S') := by
      rw [disjoint_left]
      rintro _ ⟨x, rfl⟩ hb
      obtain ⟨y, hy, hyx⟩ := Φ.boundary_subset hb
      exact disjoint_left.1 hd (mem_range_self x) (Φ.injective_map hyx ▸ hy)
    obtain ⟨hgh, hbij⟩ := ih hS₀ hS' (Φ.isClosedEmbedding_map.comp hcl)
      (Φ.contMDiff_map.comp hes) (fun x => (Φ.preserves (A x)).comp (heo x)
        ((Φ.contMDiff_map _).mdifferentiableAt (by simp)) ((hes _).mdifferentiableAt (by simp)))
      hd' _ (DiscFilling.isExtensionHom_fill_comp hcl hes heo hd hφ)
    refine ⟨hgh, fun i hi => ?_⟩
    have hb := hbij i hi
    rw [Boundaries.trivialMap_comp] at hb
    exact (Function.Bijective.of_comp_iff'
      (M.bijective_trivialMap_fill hlast hS hS' hbd (hi.trans hgh)) _).1 hb

end StableMappingClass
