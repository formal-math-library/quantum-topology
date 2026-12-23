import Canon.Lemmas.Skein.ChekhovFock

/-!
# The embedding of Chekhov–Fock algebras by squares

The embedding of the Chekhov–Fock algebra with parameter `q ^ 4` into the one with parameter `q` is
determined by its values on the generators of the edges.

## Main results

* `Skein.ChekhovFock.eq_squareHom_iff`: it is the homomorphism of algebras that sends the generator
  of every edge to the square of the generator of that edge.
-/

namespace Skein.ChekhovFock

/-- **The embedding by squares.**  A homomorphism from the Chekhov–Fock algebra with parameter
`q ^ 4` to the one with parameter `q` is the embedding `squareHom` exactly when it sends the
generator of every edge to the square of the generator of that edge. -/
theorem eq_squareHom_iff {F E R : Type*} [Fintype F] [CommRing R] [DecidableEq E] [Finite E]
    {q : Rˣ} {side : F → Fin 3 → E}
    {f : ChekhovFock R (q ^ 4) side →ₐ[R] ChekhovFock R q side} :
    f = squareHom q side ↔
      ∀ i, f (gen (q ^ 4) side i) = (gen q side i : ChekhovFock R q side) ^ 2 := by
  refine ⟨fun h i => h ▸ squareHom_gen q side i, fun h =>
    AlgHom.ext_of_adjoin_eq_top (adjoin_gen (q ^ 4) side) ?_⟩
  have key i : Units.map (MonoidHomClass.toMonoidHom f) (gen (q ^ 4) side i) =
      Units.map (MonoidHomClass.toMonoidHom (squareHom q side)) (gen (q ^ 4) side i) :=
    Units.ext ((h i).trans (squareHom_gen q side i).symm)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact congrArg Units.val (key i)
  · exact congrArg (fun u => (u⁻¹).val) (key i)

end Skein.ChekhovFock
