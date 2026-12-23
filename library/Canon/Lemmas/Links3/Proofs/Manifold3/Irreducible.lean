import Canon.Bridge.Proofs.Manifold3.Irreducible

/-!
# Irreducible 3-manifolds in the two parts of the library

`Canon.IsIrreducible` asks that the space be a 3-manifold and that its two-sided spheres bound
balls; `Manifold3.IsIrreducible` is the second condition, for any space, with balls of open
interior.  So the first notion is the second one together with the setting.
-/

namespace Published3.Links

/-- **Irreducible 3-manifolds.** The irreducible spaces of the other part of the library are the 3-manifolds,
possibly with boundary, that are irreducible in the sense of `Manifold3.IsIrreducible`. -/
theorem isIrreducible_iff {M : Type*} [TopologicalSpace M] :
    Canon.IsIrreducible M ↔
      TopManifold.IsTopologicalManifold 3 M ∧ Manifold3.IsIrreducible M :=
  ⟨fun h => ⟨.ofOther h.1, h.toManifold3⟩, fun h => h.2.toOther h.1⟩

end Published3.Links
