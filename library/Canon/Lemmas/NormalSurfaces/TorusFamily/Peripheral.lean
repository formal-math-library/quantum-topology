/-
Injective tori of atoroidal spaces are peripheral.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Manifold3.Atoroidal
import Canon.Manifold3.Incompressible

/-!
# Injective tori of atoroidal spaces

In an atoroidal space a torus that is injective on fundamental groups moves into one component of
the boundary, so a path carries its group into the group of that component.

## Main results

* `NormalSurfaces.TorusFamily.exists_homotopic_mem_boundaryComponent`: for a singular torus.
* `NormalSurfaces.TorusFamily.exists_map_range_le_boundaryComponent`: for a torus as a subset.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.TorusFamily

open Manifold3 TopManifold FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- In an atoroidal space an injective singular torus is homotopic to one with values in a single
component of the boundary, named by the image of any point of the torus. -/
theorem exists_homotopic_mem_boundaryComponent (hX : IsAtoroidal X) (f : C(Circle × Circle, X))
    (hf : ∀ p, Function.Injective (map f p)) (p₀ : Circle × Circle) :
    ∃ g : C(Circle × Circle, X), f.Homotopic g ∧ g p₀ ∈ boundary 3 X ∧
      ∀ p, g p ∈ connectedComponentIn (boundary 3 X) (g p₀) := by
  obtain ⟨g, hfg, hg⟩ := hX f hf
  exact ⟨g, hfg, hg p₀, fun p => (isPreconnected_univ.image g g.continuous.continuousOn)
    |>.subset_connectedComponentIn ⟨p₀, trivial, rfl⟩ (by rintro _ ⟨q, -, rfl⟩; exact hg q)
      ⟨p, trivial, rfl⟩⟩

/-- In an atoroidal space a path carries the group of a torus that is injective on fundamental
groups into the group of a component of the boundary. -/
theorem exists_map_range_le_boundaryComponent (hX : IsAtoroidal X) {T : Set X}
    (e : Circle × Circle ≃ₜ T) (hT : IsPi1Injective T) (x : T) :
    ∃ y ∈ boundary 3 X, ∃ (z : connectedComponentIn (boundary 3 X) y) (w : Path (x : X) z),
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)) x).range.map
          (fundamentalGroupMulEquivOfPath w).toMonoidHom ≤
        (map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(connectedComponentIn (boundary 3 X) y, X)) z).range := by
  obtain ⟨p, rfl⟩ := e.surjective x
  let ι : C(T, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(Circle × Circle, X) := ι.comp (e : C(Circle × Circle, T))
  obtain ⟨g, ⟨H⟩, hp, hg⟩ := exists_homotopic_mem_boundaryComponent hX f
    (fun q a b hab => (map_homeomorph_bijective e q).1 (hT (e q) (by
      rwa [map_comp_apply, map_comp_apply] at hab))) p
  refine ⟨g p, hp, ⟨g p, hg p⟩, H.evalAt p, ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨b, rfl⟩ := (map_homeomorph_bijective e p).2 a
  let g' : C(Circle × Circle, connectedComponentIn (boundary 3 X) (g p)) :=
    ⟨fun q => ⟨g q, hg q⟩, g.continuous.subtype_mk _⟩
  refine ⟨map g' p b, ?_⟩
  let ιS : C(connectedComponentIn (boundary 3 X) (g p), X) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  show map ιS (g' p) (map g' p b) =
    fundamentalGroupMulEquivOfPath (H.evalAt p) (map ι (e p) (map (e : C(Circle × Circle, T)) p b))
  rw [← map_comp_apply ιS g' p b]
  exact (map_eq_mulEquivOfPath_evalAt H p b).trans
    (congrArg _ (map_comp_apply ι (e : C(Circle × Circle, T)) p b))

end NormalSurfaces.TorusFamily
