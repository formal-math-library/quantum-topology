/-
The two classes of fusion categories agree.
-/
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

/-!
# The two definitions of a fusion category agree

Both classes take the abelian, linear, rigid and monoidal structures as given.  One asks that every
object is a finite direct sum of simple objects with a chosen bicone, the other that it is
isomorphic to a biproduct of simple objects; one counts the classes of simple objects, the other
lists representatives of them.  The categories are the same, and so are the multifusion categories.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace SharedLemmasB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- For given structures the two definitions of a multifusion category have the same members. -/
theorem isMultifusionCategory_iff :
    Canon.IsMultifusionCategory k C ↔ CategoryTheory.IsMultifusionCategory k C := by
  constructor
  · intro h
    have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    refine ⟨fun X Y => h.finiteDimensional_hom X Y, fun X => ?_, ?_⟩
    · obtain ⟨n, S, hS, b, ⟨hb⟩, ⟨e⟩⟩ := h.isSemisimpleObject X
      exact ⟨n, S, hS, ⟨e ≪≫ biproduct.uniqueUpToIso S hb⟩⟩
    · have := h.finite_simpleClass
      exact ⟨Nat.card (Canon.SimpleClass C),
        fun i => ((Finite.equivFin (Canon.SimpleClass C)).symm i).rep, fun X hX =>
          ⟨Finite.equivFin _ (Canon.SimpleClass.mk X), by
            obtain ⟨e⟩ := Canon.SimpleClass.rep_mk X
            exact ⟨e.symm ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩⟩⟩
  · intro h
    have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    obtain ⟨n, S, hS⟩ := h.exists_simple_representatives
    exact
      { isSemisimpleObject := fun X => by
          obtain ⟨m, T, hT, ⟨e⟩⟩ := h.exists_iso_biproduct_simple X
          exact ⟨m, T, hT, biproduct.bicone T, ⟨biproduct.isBilimit T⟩, ⟨e⟩⟩
        finiteDimensional_hom := h.finiteDimensional_hom
        finite_simpleClass := by
          choose f hf using fun s : Canon.SimpleClass C => hS s.rep inferInstance
          refine Finite.of_injective f fun s t hst => ?_
          obtain ⟨a⟩ := hf s
          obtain ⟨b⟩ := hf t
          rw [← Canon.SimpleClass.mk_rep s, ← Canon.SimpleClass.mk_rep t]
          exact Canon.SimpleClass.mk_eq_mk_iff.2 ⟨a ≪≫ eqToIso (by rw [hst]) ≪≫ b.symm⟩ }

/-- For given structures the two definitions of a fusion category have the same members. -/
theorem isFusionCategory_iff :
    Canon.IsFusionCategory k C ↔ CategoryTheory.IsFusionCategory k C :=
  ⟨fun h => { isMultifusionCategory_iff.1 h.toIsMultifusionCategory with
      finrank_end_tensorUnit := h.finrank_end_unit },
    fun h => { isMultifusionCategory_iff.2 h.toIsMultifusionCategory with
      finrank_end_unit := h.finrank_end_tensorUnit }⟩

end SharedLemmasB
