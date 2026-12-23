import Canon.Lemmas.MainEquivalence.Groups.TypeALattice

/-!
# The dual group of a group of type `A`

The dual group of a pinned group of type `A` is of type `A`, and its simple roots are the simple
coroots of the group. If these are the coordinates of a basis of the characters, the dual group is
adjoint.

## Main results

* `MainEquivalence.IsTypeA.dual`: the simple roots of the dual group.
-/

noncomputable section

open HopfAlgebra Module

universe u

namespace MainEquivalence

/-- The coordinates of a basis generate the dual lattice. -/
theorem closure_range_coord {ι X : Type*} [Finite ι] [AddCommGroup X] (ω : Basis ι ℤ X) :
    AddSubgroup.closure (Set.range fun i => ω.coord i) = ⊤ := by
  classical
  have := ω.dualBasis.span_eq
  rw [ω.coe_dualBasis] at this
  rw [← Submodule.span_int_eq_addSubgroupClosure, this, Submodule.top_toAddSubgroup]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X} {m : ℕ} {α : Fin m → X} {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] {Pd : Pinning k Hd (Module.Dual ℤ X)}

/-- **The dual group of a group of type `A`** is of type `A`, and its simple roots are the simple
coroots. -/
theorem IsTypeA.dual (hα : IsTypeA P α) (hdual : P.IsDual Pd) {β : Fin m → Module.Dual ℤ X}
    (hβ : ∀ i, P.IsCoroot (α i) (β i).toAddMonoidHom) : IsTypeA Pd β := by
  obtain ⟨ι, _, R, b, hev, hb, hbd⟩ := hdual
  obtain ⟨σ, hσ⟩ := hα.exists_equiv hb
  obtain rfl : β = fun i => R.coroot (σ i) := funext fun i => LinearMap.ext fun x =>
    (DFunLike.congr_fun ((hβ i).unique _ (hσ i ▸ hb.isCoroot (σ i))) x).trans (hev x _)
  refine ⟨R.coroot.injective.comp (Subtype.val_injective.comp σ.injective), ?_, fun i j c hc => ?_⟩
  · rw [← hbd.image_support]
    refine (σ.surjective.range_comp fun j : b.support => R.coroot j).trans ?_
    exact (Set.image_eq_range ..).symm
  · rw [BorelTorus.IsCoroot.unique _ hc (hbd.isCoroot (σ j))]
    refine (hev (R.root (σ j)) (R.coroot (σ i))).trans ?_
    rw [hσ]
    refine (hα.coroot_apply j i _ (hβ i)).trans ?_
    simp [CartanMatrix.A, eq_comm, or_comm]

end MainEquivalence
