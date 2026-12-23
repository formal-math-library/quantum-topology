import Canon.Lemmas.Topology.WeakHomotopyEquivHomeomorph
import Canon.Lemmas.HomotopyGroup.Contractible
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Weak homotopy equivalences between contractible spaces

* `ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace`: every map between contractible
  spaces is a weak homotopy equivalence.
* `ContinuousMap.contractibleSpace_subtype_apply_eq_zero`: the space of the maps from a space to
  a real topological vector space that vanish at a given point is contractible.
-/

open scoped Topology Topology.Homotopy ContinuousMap unitInterval

universe u v

section WeakEquivalence

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every map between contractible spaces is a weak homotopy equivalence: both spaces are path
connected and all their homotopy groups are trivial. -/
theorem ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace [ContractibleSpace X]
    [ContractibleSpace Y] (f : C(X, Y)) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun c => ?_⟩, fun n x => ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨ZerothHomotopy.mk x, Subsingleton.elim _ _⟩
  · have hX : Subsingleton (π_ n X x) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).subsingleton
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        exact HomotopyGroup.subsingleton_of_contractibleSpace x
    have hY : Subsingleton (π_ n Y (f x)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := f x)).subsingleton
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        exact HomotopyGroup.subsingleton_of_contractibleSpace (f x)
    exact ⟨fun a b _ => hX.elim a b, fun c => ⟨Quotient.mk _ GenLoop.const, hY.elim _ _⟩⟩

end WeakEquivalence

section MappingSpace

variable (S : Type u) (E : Type v) [TopologicalSpace S] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The space of the maps from a space to a real topological vector space that vanish at a
given point is contractible: the maps `(1 - t) • f` contract it to the zero map. -/
theorem ContinuousMap.contractibleSpace_subtype_apply_eq_zero (s : S) :
    ContractibleSpace {f : C(S, E) // f s = 0} := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨0, rfl⟩, ⟨?_⟩⟩
  exact
    { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1, by
        rw [ContinuousMap.smul_apply, p.2.2, smul_zero]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun f => by
        refine Subtype.ext ?_
        simp
      map_one_left := fun f => by
        refine Subtype.ext ?_
        simp }

end MappingSpace
