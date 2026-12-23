/-
The lattice `V_A'(n)` is free over `ℚ[q, q⁻¹]`.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalFamily
import Canon.Lemmas.Tilting.Ribbon.Specialization

/-!
# The lattice `V_A'(n)` is free

Let `V(n)` be the integrable highest weight module of the generic quantum group of a Cartan datum
and `V_A'(n) = U_A' v_n` its lattice over Lusztig's form `U_A'`, `A' = ℚ[q, q⁻¹]`.

* `Tilting.IsGlobalFamily.rationalWeylBasis`: the members of a global family of `V(n)` are a
  basis of `V_A'(n)` over `A'`.
* `Tilting.rationalWeyl_free`: for a Cartan datum of finite type, `V_A'(n)` is free over `A'`.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {n : I → ℕ} {β : Type}
  {g : β → IntegrableModule.RootForm C n}

/-- The span over `A' = ℚ[q, q⁻¹]` of a global family of `V(n)` is the lattice `V_A'(n)`, as
modules over `A'`. -/
noncomputable def IsGlobalFamily.spanEquiv (hg : IsGlobalFamily C n g) :
    letI := lusztigFormLaurentModule C (RationalWeyl C n)
    ↥(Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range g)) ≃ₗ[laurentSubalgebra ℚ ℚ]
      RationalWeyl C n :=
  letI := lusztigFormLaurentModule C (RationalWeyl C n)
  { toFun := fun x => ⟨x.1, (hg.mem_rationalForm_iff x.1).1 (hg.span_eq_rationalForm ▸ x.2)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun a x => Subtype.ext (by
      change (a : RatFunc ℚ) • x.1 =
        algebraMap (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (a : RatFunc ℚ) • x.1
      rw [algebraMap_smul])
    invFun := fun x => ⟨x.1, hg.span_eq_rationalForm ▸ (hg.mem_rationalForm_iff x.1).2 x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The members of a global family of `V(n)` are a basis of the lattice `V_A'(n)` over
`A' = ℚ[q, q⁻¹]`. -/
noncomputable def IsGlobalFamily.rationalWeylBasis (hg : IsGlobalFamily C n g) :
    letI := lusztigFormLaurentModule C (RationalWeyl C n)
    Module.Basis β (laurentSubalgebra ℚ ℚ) (RationalWeyl C n) :=
  letI := lusztigFormLaurentModule C (RationalWeyl C n)
  (Module.Basis.span (hg.linearIndependent.restrict_scalars' (laurentSubalgebra ℚ ℚ))).map
    hg.spanEquiv

theorem IsGlobalFamily.rationalWeylBasis_apply (hg : IsGlobalFamily C n g) (b : β) :
    (hg.rationalWeylBasis b).1 = g b := by
  let _ := lusztigFormLaurentModule C (RationalWeyl C n)
  change (hg.spanEquiv (Module.Basis.span
    (hg.linearIndependent.restrict_scalars' (laurentSubalgebra ℚ ℚ)) b)).1 = g b
  rw [Module.Basis.span_apply]
  rfl

variable (C) in
/-- For a Cartan datum of finite type the lattice `V_A'(n) = U_A' v_n` is free over
`A' = ℚ[q, q⁻¹]`: Kashiwara's global basis is a basis of it. -/
theorem rationalWeyl_free [Fintype I] (hC : C.IsFiniteType) (n : I → ℕ) :
    letI := lusztigFormLaurentModule C (RationalWeyl C n)
    Module.Free (laurentSubalgebra ℚ ℚ) (RationalWeyl C n) := by
  let _ := lusztigFormLaurentModule C (RationalWeyl C n)
  obtain ⟨β, _, g, hg⟩ := exists_isGlobalFamily hC n
  exact Module.Free.of_basis hg.rationalWeylBasis

end Tilting
