/-
The trace of an element of the Weyl group on the germs of functions on the torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate
import Canon.Lemmas.StatementNotions.GenusOne.ReflectionInvariants
import Canon.Lemmas.StatementNotions.GenusOne.TorusInvariants
import Canon.Lemmas.StatementNotions.GenusOne.TorusReflections

/-!
# The trace on the germs at the unit of a torus

Let `W'` be the group of the reflections in the roots of `G` with the value `1` at a point of the
torus, and let an element `v` of the Weyl group permute these roots and fix a weight that is
orthogonal to none of them.  Then the germs `torusGerm ℂ Λ` have a basis over the invariants of `W'`
on which `v` acts by a matrix of scalars with nonzero trace.

## Main results

* `StatementNotions.GenusOne.torusGerm.exists_ringHom`: one-parameter subgroups as points of the torus
  over a field of fractions.
* `StatementNotions.GenusOne.exists_basis_torusGerm_trace_ne_zero`: the basis.
-/

open AddMonoidAlgebra ChainFactorization Module QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

/-- A one-parameter subgroup gives a point of the torus near the unit over a field, which identifies
only characters with the same degree. -/
theorem torusGerm.exists_ringHom {k Λ : Type*} [Field k] [AddCommGroup Λ] (f : Λ →+ ℤ) :
    ∃ φ : torusGerm k Λ →+* FractionRing (AddMonoidAlgebra k ℤ), ∀ x y,
      φ (torusGerm.char k Λ (.ofAdd x)) = φ (torusGerm.char k Λ (.ofAdd y)) ↔ f x = f y := by
  have hdom : IsDomain (AddMonoidAlgebra k ℤ) := NoZeroDivisors.to_isDomain _
  let F := algebraMap (AddMonoidAlgebra k ℤ) (FractionRing (AddMonoidAlgebra k ℤ))
  have hF : Function.Injective F := IsFractionRing.injective _ _
  let g := AddMonoidAlgebra.mapDomainAlgHom k k f
  have hc (a : AddMonoidAlgebra k Λ) :
      Bialgebra.counitAlgHom k _ (g a) = Bialgebra.counitAlgHom k _ a := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | single x r => simp [g]
  refine ⟨IsLocalization.lift (M := (unitIdeal k Λ).primeCompl) (g := F.comp g.toRingHom)
    fun a => isUnit_iff_ne_zero.2 fun h => a.2 ?_, fun x y => ?_⟩
  · have h1 := (injective_iff_map_eq_zero F).1 hF _ h
    exact (hc a).symm.trans ((congrArg _ h1).trans (map_zero _))
  · have h (x : Λ) : g (single x 1) = single (f x) 1 := by simp [g]
    rw [torusGerm.char_apply, torusGerm.char_apply, IsLocalization.lift_eq, IsLocalization.lift_eq]
    change F (g _) = F (g _) ↔ _
    rw [hF.eq_iff, h, h, AddMonoidAlgebra.single_left_inj one_ne_zero]

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {c : Multiplicative Λ →* ℂˣ}
  {v : Λ ≃ₗ[ℤ] Λ}

/-- **The trace of an element of the Weyl group** on the germs over the invariants of a reflection
subgroup that it normalises. -/
theorem exists_basis_torusGerm_trace_ne_zero
    (hv : v ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
    (hvc : ∀ β, c (.ofAdd ((rootDatum G).root β)) = 1 → c (.ofAdd (v ((rootDatum G).root β))) = 1)
    {l : Λ} (hl : v l = l)
    (hl' : ∀ β, c (.ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β l ≠ 0) :
    ∃ (n : ℕ) (e : Basis (Fin n)
      (FixedPoints.subalgebra ℂ (torusGerm ℂ Λ) (pointWeylGroup G c)) (torusGerm ℂ Λ))
      (M : Matrix (Fin n) (Fin n) ℂ), (∀ j, v • e j = ∑ i, M i j • e i) ∧ M.trace ≠ 0 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := Fintype.ofFinite G.cartan.roots
  have hW : pointWeylGroup G c ≤ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    Subgroup.closure_mono (Set.image_subset_range _ _)
  have := finite_closure_reflection (P := rootDatum G)
  have := Finite.of_injective _ (Subgroup.inclusion_injective hW)
  have hconj (u : Λ ≃ₗ[ℤ] Λ) (hu : u ∈ pointWeylGroup G c) : v * u * v⁻¹ ∈ pointWeylGroup G c := by
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨β, hβ, rfl⟩ := hu
      obtain ⟨γ, hγ, h⟩ := exists_root_eq_and_coroot'_eq hv β
      refine Subgroup.subset_closure ⟨γ, ?_, eq_mul_inv_of_mul_eq (LinearEquiv.ext fun x => ?_)⟩
      · rw [Set.mem_ofPred_eq, hγ, hvc β hβ]
      · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, RootPairing.reflection_apply,
          RootPairing.reflection_apply, h, hγ, map_sub, map_smul]
    | one => simp [one_mem]
    | mul u w _ _ hu hw => simpa [mul_assoc] using mul_mem hu hw
    | inv u _ hu => simpa [mul_assoc] using inv_mem hu
  let S : Set (pointWeylGroup G c) :=
    (↑) ⁻¹' ((rootDatum G).reflection '' {β | c (.ofAdd ((rootDatum G).root β)) = 1})
  have hS : Subgroup.closure S = ⊤ := Subgroup.closure_closure_coe_preimage
  have hrefl : ∀ s ∈ S, ∃ l ∈ IsLocalRing.maximalIdeal (torusGerm ℂ Λ), ∀ x : torusGerm ℂ Λ,
      ∃ y, s • x - x = l * y := by
    rintro ⟨u, hu⟩ ⟨β, hβ, rfl⟩
    refine ⟨torusGerm.char ℂ Λ (.ofAdd ((rootDatum G).root β)) - 1, ?_, fun x =>
      torusGerm.exists_smul_sub_eq (f := (rootDatum G).coroot' β) (fun x =>
        RootPairing.reflection_apply _ _ _) x⟩
    have h := (IsLocalization.AtPrime.to_map_mem_maximal_iff (torusGerm ℂ Λ) (unitIdeal ℂ Λ)
      (single ((rootDatum G).root β) 1 - 1)).2 (by rw [RingHom.mem_ker]; simp)
    rwa [map_sub, map_one] at h
  let σ : torusGerm ℂ Λ ≃ₐ[ℂ] torusGerm ℂ Λ := MulSemiringAction.toAlgAut _ ℂ (torusGerm ℂ Λ) v
  have hσ : IsOfFinOrder σ := MonoidHom.isOfFinOrder _ (isOfFinOrder_of_mem_closure hv)
  obtain ⟨φ, hφ⟩ := torusGerm.exists_ringHom (k := ℂ) ((rootDatum G).RootForm l).toAddMonoidHom
  have h1 (x : torusGerm ℂ Λ) : φ (σ x) = φ x := by
    refine RingHom.congr_fun (torusGerm.hom_ext fun a => ?_ : φ.comp (σ : _ →+* _) = φ) x
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single x r =>
      have hx : algebraMap (AddMonoidAlgebra ℂ Λ) (torusGerm ℂ Λ) (single x r) =
          algebraMap ℂ _ r * torusGerm.char ℂ Λ (.ofAdd x) := by
        rw [IsScalarTower.algebraMap_apply ℂ (AddMonoidAlgebra ℂ Λ), torusGerm.char_apply,
          ← map_mul]
        simp
      rw [hx, RingHom.comp_apply, map_mul, map_mul, map_mul]
      congr 1
      · exact congrArg φ (torusGerm.smul_algebraMap_self v r)
      · refine (congrArg φ (torusGerm.smul_char v x)).trans ((hφ _ _).2 ?_)
        have h := rootForm_apply_apply hv l x
        rwa [hl] at h
  have h2 (u : pointWeylGroup G c) (h : ∀ x : torusGerm ℂ Λ, φ (u • x) = φ x) : u = 1 := by
    refine Subtype.ext (eq_one_of_mem_pointWeylGroup u.2 ?_ hl')
    have h3 (x : Λ) : (rootDatum G).RootForm l (u.1 x) = (rootDatum G).RootForm l x := by
      refine (hφ _ _).1 ((h _).symm.trans ?_).symm
      rw [Subgroup.smul_def, torusGerm.smul_char]
    have h4 := apply_sub_mem_rootSpan (hW u.2) l
    by_contra h5
    refine ((rootDatum G).rootForm_pos_of_ne_zero h4 (sub_ne_zero.2 h5)).ne' ?_
    have h6 : (rootDatum G).RootForm (u.1 l) l = (rootDatum G).RootForm l (u.1 l) :=
      (rootDatum G).rootForm_symmetric.eq _ _
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, rootForm_apply_apply (hW u.2),
      h6, h3, sub_self]
  let κ (u : pointWeylGroup G c) : pointWeylGroup G c := ⟨v * u * v⁻¹, hconj u u.2⟩
  have h3 (u : pointWeylGroup G c) (x : torusGerm ℂ Λ) : σ (u • x) = κ u • σ x := by
    change v • (u : Λ ≃ₗ[ℤ] Λ) • x = (v * u * v⁻¹) • v • x
    rw [smul_smul, smul_smul, inv_mul_cancel_right]
  have h4 := torusGerm.exists_sub_algebraMap_mem_invariants (k := ℂ) (pointWeylGroup G c)
  obtain ⟨n, e, M, he, hM⟩ := StatementNotions.GenusOne.exists_basis_trace_ne_zero
    (A := FixedPoints.subalgebra ℂ (torusGerm ℂ Λ) (pointWeylGroup G c)) hS hrefl h4 hσ h3 h1 h2
  exact ⟨n, e, M, he, hM⟩

end StatementNotions.GenusOne
