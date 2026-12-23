import Canon.Lemmas.AffineGroup.Torsor.HomInjective

/-!
# Maps of torsors descend along an injection

Let `j : T → T'` be a map of torsors over an injective map of the bases and `g : U → T'` a map of
torsors whose map of the bases lands in the base of `T`.  If the images of `j` and `g` lie in a
subring that contains no more functions of the base of `T'` than those of the base of `T`, then `g`
comes through `j`: the products of functions of the two torsors are spanned by invariant ones.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.exists_factor_of_subring`: the statement.
* `HopfAlgebra.AffineTorsor.Hom.mem_range_of_eq_algebraMap`: the functions of the base of `T'` in
  the image of `T` come from the base of `T`.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B B' C : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing C] [Algebra k C] {ψ : B →ₐ[k] B'}
  {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} {U : AffineTorsor k H C}

/-- A function of the base of the target of an injective map of torsors that comes from the source
comes from its base. -/
theorem mem_range_of_eq_algebraMap (j : Hom ψ T T') (hψ : Function.Injective ψ) {p : T.A} {b : B'}
    (h : j.toAlgHom p = algebraMap B' T'.A b) : b ∈ Set.range ψ := by
  have hp : p ∈ T.coaction.invariants := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) j.toAlgHom.toLinearMap
      (j.injective hψ) ((j.isEquivariant.apply p).trans ?_)
    rw [AlgHom.toLinearMap_apply, h]
    refine (T'.isTorsor.isInvariantOver b).trans ?_
    rw [← h]
    rfl
  obtain ⟨b₀, rfl⟩ := T.isTorsor.mem_range_algebraMap hp
  have := T'.isTorsor.faithfullyFlat
  exact ⟨b₀, FaithfulSMul.algebraMap_injective B' T'.A ((j.map_algebraMap b₀).symm.trans h)⟩

/-- **Descent of a map of torsors along an injection.** -/
theorem exists_factor_of_subring (j : Hom ψ T T') (hψ : Function.Injective ψ) {χ : C →ₐ[k] B}
    {χ' : C →ₐ[k] B'} (hχ : ∀ c, χ' c = ψ (χ c)) (g : Hom χ' U T') (S : Subring T'.A)
    (hj : ∀ a, j.toAlgHom a ∈ S) (hg : ∀ a, g.toAlgHom a ∈ S)
    (hS : ∀ b, algebraMap B' T'.A b ∈ S → b ∈ Set.range ψ) :
    ∃ f : Hom χ U T, ∀ a, j.toAlgHom (f.toAlgHom a) = g.toAlgHom a := by
  have hT : T.coaction.IsInvariantOver k := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply k B T.A]
    exact T.isTorsor.isInvariantOver _
  have hU : U.coaction.IsInvariantOver k := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply k C U.A]
    exact U.isTorsor.isInvariantOver _
  let Q := T.isAlgebraCoaction.relTensor hT U.isAlgebraCoaction hU
  have hQ : Q.IsAlgebraCoaction :=
    T.isAlgebraCoaction.isAlgebraCoaction_relTensor hT U.isAlgebraCoaction hU
  have hι : T.coaction.IsEquivariant Q _ :=
    T.isAlgebraCoaction.isEquivariant_relIncludeLeft hT U.isAlgebraCoaction hU
  have hQB : Q.IsInvariantOver B := fun b ↦
    hι.map_mem_invariants (T.isTorsor.isInvariantOver b)
  let m : T.A ⊗[k] U.A →ₐ[k] T'.A :=
    Algebra.TensorProduct.lift j.toAlgHom g.toAlgHom fun _ _ ↦ Commute.all _ _
  have hm : Q.IsEquivariant T'.coaction m.toLinearMap := by
    refine T.isAlgebraCoaction.isEquivariant_of_relTensor hT U.isAlgebraCoaction hU
      T'.isAlgebraCoaction m ?_ ?_
    · rw [show m.comp _ = j.toAlgHom from AlgHom.ext fun a ↦ by simp [m]]
      exact j.isEquivariant
    · rw [show m.comp _ = g.toAlgHom from AlgHom.ext fun a ↦ by simp [m]]
      exact g.isEquivariant
  have hmS : ∀ z, m z ∈ S := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero m).symm ▸ S.zero_mem
    | add y z hy hz => exact (map_add m y z).symm ▸ S.add_mem hy hz
    | tmul a b => exact S.mul_mem (hj a) (hg b)
  have hlift := (T.isTorsor.bijective_liftInvariants hQ hQB
    (Algebra.TensorProduct.includeLeft : T.A →ₐ[B] T.A ⊗[k] U.A) hι).2
  have hrange : ∀ z, m (hQ.liftInvariants hQB Algebra.TensorProduct.includeLeft z) ∈
      j.toAlgHom.range := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mem]
    | add y z hy hz => simpa only [map_add] using add_mem hy hz
    | tmul a q =>
      obtain ⟨b', hb'⟩ := T'.isTorsor.mem_range_algebraMap (hm.map_mem_invariants q.2)
      obtain ⟨b, rfl⟩ := hS b' (hb' ▸ hmS q)
      rw [liftInvariants, Algebra.TensorProduct.lift_tmul, map_mul]
      refine mul_mem ⟨a, by simp [m]⟩ ⟨algebraMap B T.A b, ?_⟩
      exact (j.map_algebraMap b).trans hb'
  have hrange' : ∀ a, g.toAlgHom a ∈ j.toAlgHom.range := fun a ↦ by
    obtain ⟨z, hz⟩ := hlift (1 ⊗ₜ a)
    have h := hz ▸ hrange z
    simpa [m] using h
  let e := AlgEquiv.ofInjective j.toAlgHom (j.injective hψ)
  have he : ∀ a, j.toAlgHom (e.symm (g.toAlgHom.codRestrict _ hrange' a)) = g.toAlgHom a :=
    fun a ↦ congrArg Subtype.val (e.apply_symm_apply _)
  exact ⟨j.ofComp (j.injective hψ) hχ g (e.symm.toAlgHom.comp (g.toAlgHom.codRestrict _ hrange'))
    he, he⟩

end HopfAlgebra.AffineTorsor.Hom

end
