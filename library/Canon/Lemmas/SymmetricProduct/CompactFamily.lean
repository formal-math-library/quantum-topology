/-
The points of a compact family of unordered tuples.
-/
import Canon.Lemmas.SymmetricProduct.Orderings
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact families of unordered tuples

The quotient map to the symmetric product is proper. So the points of a continuous family of tuples
over a compact set form a compact set.

## Main result

* `SymmetricProductSpace.isCompact_setOf_mem_points`: the points of a compact family.
-/

open Set Topology

namespace SymmetricProductSpace

/-- The points of the tuples of a continuous family over a compact set form a compact set. -/
theorem isCompact_setOf_mem_points {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {d : ℕ}
    {q : X → SymmetricProductSpace S d} {R : Set X} (hR : IsCompact R) (hq : ContinuousOn q R) :
    IsCompact {x : X × S | x.1 ∈ R ∧ x.2 ∈ points (q x.1)} := by
  have h1 : IsProperMap (mk : (Fin d → S) → SymmetricProductSpace S d) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨isQuotientMap_mk.continuous, isClosedMap_mk, fun y => ?_⟩
    obtain ⟨p, rfl⟩ := mk_surjective y
    refine Finite.isCompact ((finite_range fun σ : Equiv.Perm (Fin d) => p ∘ σ).subset
      fun p' hp' => ?_)
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff p p').1 hp'.symm
    exact ⟨σ, hσ.symm⟩
  have h2 := ((isProperMap_id (X := X)).prodMap h1).isCompact_preimage
    (hR.image_of_continuousOn (continuousOn_id.prodMk hq))
  have h3 : {x : X × S | x.1 ∈ R ∧ x.2 ∈ points (q x.1)} =
      ⋃ k, (fun y => (y.1, y.2 k)) '' (Prod.map id mk ⁻¹' ((fun x => (x, q x)) '' R)) := by
    ext ⟨x, s⟩
    simp only [mem_iUnion, mem_image, mem_preimage, Prod.exists, Prod.map_apply, id_eq,
      Prod.mk.injEq, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨p, hp⟩ := mk_surjective (q x)
      rw [← hp, mem_points_mk] at hs
      obtain ⟨k, rfl⟩ := hs
      exact ⟨k, x, p, ⟨x, hx, rfl, hp.symm⟩, rfl, rfl⟩
    · rintro ⟨k, _, p, ⟨y, hy, rfl, hp⟩, rfl, rfl⟩
      exact ⟨hy, hp ▸ mem_points_mk.2 ⟨k, rfl⟩⟩
  rw [h3]
  exact isCompact_iUnion fun k => h2.image (by fun_prop)

end SymmetricProductSpace
