/-
The tilting comodules of `O_q(SL_n)` are the tilting modules of the restricted quantum group.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.VerlindeSL.TiltingModules.Filtration
import Canon.Lemmas.VerlindeSL.TiltingModules.WeylUniversal

/-!
# Tilting comodules

Let `q` be a complex unit, a root of unity of any order included.

* `VerlindeSL.hasWeylFiltration_iff`: a comodule of `O_q(SL_(n+1))` has a Weyl filtration exactly
  when its representation of the restricted quantum group of type `A_n` has one.
* `VerlindeSL.isTiltingComodule_iff`: it is a tilting comodule exactly when this representation is a
  tilting module.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ} (X : FDComod ℂ (OqSL ℂ q (n + 1)).1)

/-- A comodule has a Weyl filtration exactly when its representation of the quantum group has
one. -/
theorem hasWeylFiltration_iff :
    HasWeylFiltration X ↔
      letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
        ((toRep q n).obj X).V := Module.compHom _ ((toRep q n).obj X).ρ.toRingHom
      Tilting.HasWeylFiltration (CartanDatum.typeA n) ℂ q ((toRep q n).obj X).V :=
  exists_chain_iff_hasWeylFiltration isWeylComodule_iff X

/-- **Tilting comodules.**  A comodule is a tilting comodule exactly when its representation of the
quantum group is a tilting module. -/
theorem isTiltingComodule_iff :
    IsTiltingComodule X ↔ Tilting.isTilting (CartanDatum.typeA n) q ((toRep q n).obj X) := by
  refine ⟨fun ⟨h, D, ⟨_⟩, hD⟩ => (isTilting_toRep_iff X D).2
    ⟨(hasWeylFiltration_iff X).1 h, (hasWeylFiltration_iff D).1 hD⟩, fun h => ?_⟩
  obtain ⟨_⟩ := FDComod.nonempty_hasRightDual X
  have h' := (isTilting_toRep_iff X Xᘁ).1 h
  exact ⟨(hasWeylFiltration_iff X).2 h'.1, Xᘁ, ⟨inferInstance⟩, (hasWeylFiltration_iff _).2 h'.2⟩

end VerlindeSL
