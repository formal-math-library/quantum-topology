/-
Tilting modules among the finite-dimensional representations of a restricted quantum group:
invariance under isomorphisms, and the trivial representation in rank one.
-/
import Canon.Tilting.Category
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.Tilting.Filtration

/-!
# Tilting modules and isomorphisms of representations

* `Tilting.isTilting_of_iso`: a finite-dimensional representation of the restricted quantum
  group that is isomorphic to a tilting module is a tilting module.
* `Tilting.isTilting_unit_of_unique`: in rank one the trivial representation, the unit object
  of the category of finite-dimensional representations, is a tilting module.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A finite-dimensional representation of the restricted quantum group that is isomorphic to a
tilting module is a tilting module: it is of type 1, and its Weyl filtration and its dual Weyl
filtration are the images of those of the tilting module. -/
theorem isTilting_of_iso {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (e : M ≅ N) (h : isTilting C ζ M) : isTilting C ζ N := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
    Module.compHom N.V N.ρ.toRingHom
  have he := Hopf.FDRep.isRepHom_linearEquivOfIso e
  exact ⟨RestrictedUq.IsTypeOne.of_surjective he (Hopf.FDRep.linearEquivOfIso e).surjective h.1,
    HasFiltration.of_linearEquiv (he.toLinearEquiv (Hopf.FDRep.linearEquivOfIso e)) h.2.1,
    HasFiltration.of_linearEquiv (he.toLinearEquiv (Hopf.FDRep.linearEquivOfIso e)) h.2.2⟩

/-- In rank one the trivial representation, the unit object of the category of
finite-dimensional representations of the restricted quantum group, is a tilting module. -/
theorem isTilting_unit_of_unique [Unique I] :
    isTilting C ζ (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) :=
  ⟨isTypeOne_trivialRep C k ζ, isTilting_trivialRep C k ζ⟩

end Tilting
