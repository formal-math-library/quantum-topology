/-
The Frobenius–Perron dimension of a fusion category is invariant under tensor equivalence.
-/
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.Equivalence.Simples

/-!
# Tensor equivalent fusion categories have the same Frobenius–Perron dimension

A tensor equivalence between two fusion categories, whose objects and morphisms may lie in
different universes, induces a bijection between their isomorphism classes of simple objects
and, being an exact monoidal functor, preserves the Frobenius–Perron dimensions of objects.
Hence the two categories have the same Frobenius–Perron dimension
(`TensorCat.FPdimCat_eq_of_isTensorEquivalent`).
-/

universe w v u u₂ v₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

/-- Tensor equivalent fusion categories have the same Frobenius–Perron dimension. -/
theorem FPdimCat_eq_of_isTensorEquivalent {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsFusion k D] (e : IsTensorEquivalent k C D) :
    FPdimCat k C = FPdimCat k D := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := e
  unfold FPdimCat
  rw [← finsum_comp_equiv (SimpleClass.equivOfEquivalence F.asEquivalence)]
  refine finsum_congr fun a => ?_
  obtain ⟨i⟩ := SimpleClass.nonempty_out_map_iso F a
  have h : FPdim (SimpleClass.equivOfEquivalence F.asEquivalence a).out = FPdim a.out :=
    (FrobeniusPerron.FPdim_eq_of_iso i).trans (FrobeniusPerron.FPdim_map_obj k k F a.out)
  rw [h]

end TensorCat
