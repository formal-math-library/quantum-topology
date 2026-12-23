import Canon.Lemmas.RingTheory.ExtAlgebra.FiniteGeneration
import Canon.Lemmas.RingTheory.RegularQuotientExt.Generators

/-!
# Generators under classes of degree two as generators over a subalgebra

## Main results

* `CategoryTheory.Abelian.ExtFiniteUnder.hasGenerators`: finite generation under classes `c i` of
  the trivial module gives generators over the subalgebra they generate.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

/-- Finite generation under the classes `c i` gives generators over the subalgebra they
generate. -/
theorem CategoryTheory.Abelian.ExtFiniteUnder.hasGenerators {k H : Type u} [Field k] [Ring H]
    [Bialgebra k H] {ι : Type*}
    {c : ι → Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) 2}
    {V : ModuleCat.{u} H} (h : ExtFiniteUnder k c V) :
    Bialgebra.HasGenerators (Algebra.adjoin k (Set.range fun i => ExtAlgebra.of 2 (c i))) V := by
  obtain ⟨m, d, g, hg⟩ := h
  refine ⟨m, d, g, fun n x => ?_⟩
  refine hg (fun n x => x ∈ Submodule.span k
      {y | ∃ (j : Fin m) (i : ℕ) (a : Ext (Bialgebra.trivialModule k H)
          (Bialgebra.trivialModule k H) i) (h : i + d j = n),
        ExtAlgebra.of i a ∈ Algebra.adjoin k (Set.range fun i => ExtAlgebra.of 2 (c i)) ∧
          y = a.comp (g j) h})
    (fun j => Submodule.subset_span ⟨j, 0, Ext.mk₀ (𝟙 _), zero_add _, ?_, ?_⟩)
    (fun _ => zero_mem _) (fun _ _ _ hx hy => add_mem hx hy)
    (fun _ r _ hx => Submodule.smul_mem _ r hx) (fun i n x hx => ?_) n x
  · rw [← ExtAlgebra.one_def]
    exact one_mem _
  · exact (Ext.mk₀_id_comp (g j)).symm
  · induction hx using Submodule.span_induction with
    | zero => rw [Ext.comp_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [Ext.comp_add]; exact add_mem hy hz
    | smul r y _ hy => rw [Ext.comp_smul]; exact Submodule.smul_mem _ r hy
    | mem y hy =>
      obtain ⟨j, l, a, hl, ha, rfl⟩ := hy
      refine Submodule.subset_span ⟨j, l + 2, (c i).comp a (add_comm 2 l), by omega, ?_, ?_⟩
      · rw [← ExtAlgebra.of_mul_of a (c i)]
        exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)
      · exact (Ext.comp_assoc (c i) a (g j) (add_comm 2 l) hl (by omega)).symm
