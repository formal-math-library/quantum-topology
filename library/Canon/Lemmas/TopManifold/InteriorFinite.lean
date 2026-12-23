/-
The interior of a compact manifold has homology of finite type.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.FinProd
import Canon.TopManifold.Orientation

/-!
# The homology of the interior of a compact manifold

A compact manifold can be pushed off its boundary along a collar, so its interior is homotopy
equivalent to it and has homology of finite type.

## Main results

* `TopManifold.exists_homotopyEquiv_manifoldInterior`.
* `TopManifold.IsTopologicalManifold.exists_isHomologyFinite_manifoldInterior`.
-/

open AlgebraicTopology
open scoped unitInterval

namespace TopManifold

variable {n : ℕ} [NeZero n]

/-- The interior of a compact manifold is homotopy equivalent to the manifold. -/
theorem exists_homotopyEquiv_manifoldInterior {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold n X) :
    ∃ e : ContinuousMap.HomotopyEquiv (manifoldInterior n X) X, ∀ x, e x = x := by
  obtain ⟨G, h0, h1, hG⟩ := exists_push_off_boundary hX
  have hmem {x : X} : x ∈ manifoldInterior n X ↔ x ∉ boundary n X :=
    ⟨fun h => h, fun h _ => h⟩
  refine ⟨⟨⟨Subtype.val, continuous_subtype_val⟩,
    ⟨fun x => ⟨G (x, 1), hmem.2 (h1 x)⟩, by fun_prop⟩, ⟨?_⟩, ⟨?_⟩⟩, fun _ => rfl⟩
  · exact ContinuousMap.Homotopy.symm
      ⟨⟨fun p => ⟨G (p.2, p.1), hmem.2 (hG p.2 (hmem.1 p.2.2) p.1)⟩, by fun_prop⟩,
        fun x => Subtype.ext (h0 x), fun _ => rfl⟩
  · exact ContinuousMap.Homotopy.symm
      ⟨⟨fun p => G (p.2, p.1), by fun_prop⟩, fun x => h0 x, fun _ => rfl⟩

/-- The interior of a compact manifold has homology of finite type. -/
theorem IsTopologicalManifold.exists_isHomologyFinite_manifoldInterior {W : Type}
    [TopologicalSpace W] [CompactSpace W] (hW : IsTopologicalManifold n W) :
    ∃ N, IsHomologyFinite (manifoldInterior n W) N := by
  obtain ⟨N, hN⟩ := hW.exists_isHomologyFinite
  obtain ⟨e, -⟩ := exists_homotopyEquiv_manifoldInterior hW
  exact ⟨N, hN.of_homotopyEquiv e⟩

end TopManifold
