import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Groups.Killing
import Canon.MainEquivalence.LeviBundle

/-!
# The dual of a simply connected group is adjoint

The simple roots of the dual group are a basis of the characters of its torus. So each of them has a
fundamental cocharacter, and the Killing form of the dual group is nondegenerate.

## Main results

* `MainEquivalence.exists_basis_of_closure_positiveCoroots`
* `MainEquivalence.exists_isFundamental`
* `MainEquivalence.isKilling_of_closure_positiveCoroots`
-/

noncomputable section

open RootPairing Set HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Pd : Pinning k Hd (Module.Dual ℤ X)}

/-- The simple roots of the dual of a simply connected group are a basis of the characters. -/
theorem exists_basis_of_closure_positiveCoroots (hd : P.IsDual Pd)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) :
    ∃ (ι : Type u) (v : Module.Basis ι ℤ (Module.Dual ℤ X)), range v = Pd.simpleRoots := by
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hd
  have hspan (c : X →+ ℤ) : c.toIntLinearMap ∈ Submodule.span ℤ (R.coroot '' b.support) := by
    refine AddSubgroup.closure_induction (p := fun c _ ↦ c.toIntLinearMap ∈
      Submodule.span ℤ (R.coroot '' b.support)) ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      (fun _ _ ↦ neg_mem) (hP ▸ AddSubgroup.mem_top c)
    rintro c ⟨α, -, hc⟩
    obtain ⟨i, rfl⟩ := hR.range_root.symm ▸ hc.1
    have h : c.toIntLinearMap = R.coroot i := LinearMap.ext fun x ↦
      (DFunLike.congr_fun (BorelTorus.IsCoroot.unique _ hc (hR.isCoroot i)) x).trans (hev x _)
    exact h ▸ b.coroot_mem_span_int i
  have h₂ : LinearIndependent ℤ fun i : b.support ↦ R.coroot i := b.linearIndepOn_coroot
  have h₃ : ⊤ ≤ Submodule.span ℤ (range fun i : b.support ↦ R.coroot i) := fun c _ ↦
    image_eq_range R.coroot b.support ▸ hspan c.toAddMonoidHom
  refine ⟨b.support, .mk h₂ h₃, ?_⟩
  rw [Module.Basis.coe_mk, ← hRd.image_support]
  exact (image_eq_range ..).symm

variable [ConnectedSpace (PrimeSpectrum Hd)]

/-- **The Killing form of the dual of a simply connected group is nondegenerate.** -/
theorem isKilling_of_closure_positiveCoroots (hHd : IsReductive k Hd) (hd : P.IsDual Pd)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) :
    LieAlgebra.IsKilling k (PointDerivation k Hd) := by
  obtain ⟨ι, v, hv⟩ := exists_basis_of_closure_positiveCoroots hd hP
  refine isKilling_of_forall_simpleRoots hHd Pd fun l hl ↦ ?_
  have h : l.toIntLinearMap = 0 := v.ext fun i ↦ hl _ (hv ▸ mem_range_self i)
  exact AddMonoidHom.ext fun x ↦ DFunLike.congr_fun h x

/-- **The dual of a simply connected group has fundamental cocharacters.** -/
theorem exists_isFundamental (hHd : IsReductive k Hd) (hd : P.IsDual Pd)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) {α : Module.Dual ℤ X}
    (hα : α ∈ Pd.simpleRoots) : ∃ l, Pd.toBorelTorus.IsFundamental α l := by
  obtain ⟨ι, v, hv⟩ := exists_basis_of_closure_positiveCoroots hd hP
  obtain ⟨i, rfl⟩ := hv.symm ▸ hα
  classical
  have key (j : ι) : v.coord i (v j) = if j = i then 1 else 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨(v.coord i).toAddMonoidHom, ?_, (key i).trans (if_pos rfl), ?_⟩
  · refine positiveRoots_subset_of_add hHd Pd (S := {β | 0 ≤ v.coord i β}) ?_ ?_
    · rw [← hv]
      rintro _ ⟨j, rfl⟩
      rw [mem_ofPred_eq, key]
      split_ifs <;> decide
    · rintro β hβ γ hγ -
      obtain ⟨j, rfl⟩ := hv.symm ▸ hγ
      rw [mem_ofPred_eq, map_add, key]
      exact add_nonneg hβ (by split_ifs <;> decide)
  · intro β hβ hne
    obtain ⟨j, rfl⟩ := hv.symm ▸ hβ
    exact (key j).trans (if_neg fun h ↦ hne (congrArg v h))

end MainEquivalence

end
