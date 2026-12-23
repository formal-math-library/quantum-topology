import Canon.GradedObject.ModuleCat
import Canon.LanglandsStatement.GradedVec
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Graded vector spaces of finite dimension

A graded vector space is of finite dimension when its total space is, and that is when its
homogeneous parts are and almost all of them vanish.
-/

open CategoryTheory DirectSum

namespace SharedLemmasB

/-- The total space of a graded vector space is finite-dimensional exactly when all its parts are
and almost all of them are zero: the two properties of graded vector spaces are one. -/
theorem isFiniteDimensional_eq_isFiniteFamily {Λ k : Type} [AddMonoid Λ] [DecidableEq Λ]
    [Field k] :
    GradedObject.isFiniteDimensional Λ k = LanglandsStatement.IsFiniteFamily := by
  ext X
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Module.Finite k (⨁ i, X i) := h
    have : Finite (Σ i, Module.Free.ChooseBasisIndex k (X i)) :=
      Module.Finite.finite_basis (M := ⨁ i, X i)
        (DFinsupp.basis fun i => Module.Free.chooseBasis k (X i))
    refine ⟨fun i => .of_surjective (component k Λ (fun i => X i) i)
      fun x => ⟨lof k Λ (fun i => X i) i x, component.lof_self k (M := fun i => X i) i x⟩,
      (Set.finite_range Sigma.fst).subset fun i (hi : Nontrivial (X i)) =>
        ⟨⟨i, Classical.arbitrary (Module.Free.ChooseBasisIndex k (X i))⟩, rfl⟩⟩
  · have := h.1
    refine .of_surjective (lmk k Λ (fun i => X i) h.2.toFinset) fun x => ⟨fun i => x i, ?_⟩
    ext i
    by_cases hi : i ∈ h.2.toFinset
    · exact mk_apply_of_mem hi
    · have : Subsingleton (X i) := not_nontrivial_iff_subsingleton.1 (by simpa using hi)
      exact Subsingleton.elim _ _

end SharedLemmasB
