import Canon.Other.Proofs.Category.Fusion.GrothendieckRing.Multiplicity
import Canon.Other.Proofs.Lemmas.Category.Modular.Datum.Tables
import Canon.Other.Proofs.Lemmas.Category.Splitting.Inverse
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The fusion table read off a splitting family

A category split by a family indexed by `Fin n` has the fusion table given by the dimensions of
the spaces of morphisms from a member into the tensor product of two others.

## Main statements

* `Canon.IsSplittingFamily.hasFusionTable`
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [IsSemisimpleCategory C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)]

/-- A splitting family gives the fusion table of its hom dimensions. -/
theorem IsSplittingFamily.hasFusionTable {n : ℕ} {s : Fin n → C} (h : IsSplittingFamily k s)
    {T : Fin n → Fin n → Fin n → ℕ}
    (hT : ∀ i j l, Module.finrank k (s l ⟶ s i ⊗ s j) = T i j l) :
    HasFusionTable (fun a b c : SimpleClass C => multiplicity k (a.rep ⊗ b.rep) c) T := by
  have : ∀ i, Simple (s i) := h.simple
  refine ⟨Equiv.ofBijective (fun i => SimpleClass.mk (s i)) ⟨fun i j hij => ?_, fun c => ?_⟩,
    fun i j l => ?_⟩
  · by_contra hne
    exact (h.isEmpty_iso hne).false (SimpleClass.mk_eq_mk_iff.1 hij).some
  · obtain ⟨i, ⟨e⟩⟩ := h.exists_iso_of_simple c.rep
    exact ⟨i, ((SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩).trans c.mk_rep : _)⟩
  · rw [← hT]
    simp only [Equiv.ofBijective_apply]
    rw [multiplicity_eq_finrank_hom]
    exact HomFinrank.finrank_hom_congr (SimpleClass.rep_mk (s l)).some
      (tensorIso (SimpleClass.rep_mk (s i)).some (SimpleClass.rep_mk (s j)).some)

end Canon
