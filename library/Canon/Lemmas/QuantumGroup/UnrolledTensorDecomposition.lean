/-
The decomposition of the tensor product of two modules `V_α`, `V_β` of the unrolled quantum
group of `sl(2)` at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple

/-!
# The decomposition `V_α ⊗ V_β ≃ ⨁ V_(α + β + k)`

At `q = exp (π i / r)`, for `β` not an integer or a multiple of `r` and `α + β` not an integer,
the tensor product `V_α ⊗ V_β` is the direct sum of the `r` modules `V_(α + β + k)`,
`k = r - 1, r - 3, …, -(r - 1)`.

No weight of `V_α ⊗ V_β` is an integer, so it is a direct sum of modules `V_γ`
(`WeightModuleB.exists_typicalModule_decomposition`). A count of traces shows that there are `r`
summands. The highest and the lowest weight of a summand are weights of `V_α ⊗ V_β`, so that
`γ = α + β + r - 1 - 2 m` with `0 ≤ m < r`; and no `V_γ` occurs twice, because the endomorphisms
of `V_α ⊗ V_β` commute.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.exists_typicalModule_tensor_decomposition`: the
  inclusions and projections of the summands.
* `QuantumGroup.UnrolledSl2.WeightModuleB.exists_bicone_typicalModule_tensor`: the same as a
  bilimit bicone.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ}

/-- A weight module that is the direct sum of `n` modules `V_γ` has dimension `n r`. -/
theorem finrank_eq_mul_of_typicalModule_decomposition {M : WeightModuleB r} {n : ℕ} {γ : Fin n → ℂ}
    (ι : ∀ i, typicalModule r (γ i) ⟶ M) (π : ∀ i, M ⟶ typicalModule r (γ i))
    (h1 : ∀ i, ι i ≫ π i = 𝟙 (typicalModule r (γ i))) (h3 : ∑ i, π i ≫ ι i = 𝟙 M) :
    Module.finrank ℂ M.obj.V = n * r := by
  have hid : (LinearMap.id : M.obj.V →ₗ[ℂ] M.obj.V) = ∑ i, (ι i).hom.1 ∘ₗ (π i).hom.1 := by
    refine LinearMap.ext fun y => ?_
    have h4 := congrArg (fun f : M ⟶ M => f.hom.1 y) h3
    simp only [sum_hom_apply] at h4
    rw [LinearMap.sum_apply]
    exact h4.symm
  have htr : ∀ i, LinearMap.trace ℂ M.obj.V ((ι i).hom.1 ∘ₗ (π i).hom.1) = (r : ℂ) := by
    intro i
    rw [LinearMap.trace_comp_comm']
    have h5 : (π i).hom.1 ∘ₗ (ι i).hom.1 = LinearMap.id :=
      congrArg (fun f : typicalModule r (γ i) ⟶ typicalModule r (γ i) => f.hom.1) (h1 i)
    rw [h5, LinearMap.trace_id]
    change ((Module.finrank ℂ (Fin r → ℂ) : ℕ) : ℂ) = r
    rw [Module.finrank_fin_fun]
  have h7 := congrArg (LinearMap.trace ℂ M.obj.V) hid
  rw [LinearMap.trace_id, map_sum, Finset.sum_congr rfl fun i _ => htr i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact_mod_cast h7

/-- The image of the lowest weight vector `v_(r-1)` of `V_γ` under a split monomorphism into a
weight module is a non-zero vector of weight `γ - r + 1`. -/
theorem hom_apply_single_last {M : WeightModuleB r} {γ : ℂ} (hr : 0 < r)
    (ι : typicalModule r γ ⟶ M) (π : M ⟶ typicalModule r γ) (h : ι ≫ π = 𝟙 (typicalModule r γ)) :
    ι.hom.1 (Pi.single ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ 1) ≠ 0 ∧
      M.obj.ρ H (ι.hom.1 (Pi.single ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ 1)) =
        (γ - r + 1) • ι.hom.1 (Pi.single ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ 1) := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := congrArg (fun f : typicalModule r γ ⟶ typicalModule r γ =>
      f.hom.1 (Pi.single ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ 1) ⟨r - 1, Nat.sub_one_lt hr.ne'⟩) h
    change π.hom.1 (ι.hom.1 (Pi.single ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ 1))
      ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ = (Pi.single ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ (1 : ℂ) :
        Fin r → ℂ) ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ at h1
    rw [h0, map_zero, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  · have h1 := congrArg (fun ψ => ψ (Pi.single ⟨r - 1, Nat.sub_one_lt hr.ne'⟩ 1 : Fin r → ℂ))
      (ι.hom.2 H)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, highestWeightRep_H_single, map_smul]
    congr 1
    have h2 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
      rw [Nat.cast_sub hr]
      simp
    simp only [h2]
    ring

variable [NeZero r]

/-- The vectors `v_a ⊗ v_b` of `V_α ⊗ V_β` are weight vectors, of weight
`α + β + 2 (r - 1 - a - b)`. -/
theorem typicalModule_tensor_H_basis (α β : ℂ) (p : Fin r × Fin r) :
    (typicalModule r α ⊗ typicalModule r β).obj.ρ H
        ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)) p) =
      (α + β + 2 * ((r : ℂ) - 1 - (p.1 : ℕ) - (p.2 : ℕ))) •
        (Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)) p := by
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    H_apply_tmul (typicalModule r α) (typicalModule r β) (highestWeightRep_H_single _ p.1)
      (highestWeightRep_H_single _ p.2)]
  congr 1
  ring

/-- Every weight of `V_α ⊗ V_β` is of the form `α + β + 2 (r - 1 - a - b)` with `a, b < r`. -/
theorem typicalModule_tensor_weight (α β : ℂ) {μ : ℂ}
    {x : (typicalModule r α ⊗ typicalModule r β).obj.V} (hx0 : x ≠ 0)
    (hx : (typicalModule r α ⊗ typicalModule r β).obj.ρ H x = μ • x) :
    ∃ a b : Fin r, μ = α + β + 2 * ((r : ℂ) - 1 - (a : ℕ) - (b : ℕ)) := by
  obtain ⟨p, hp⟩ := Module.End.exists_eq_of_hasEigenvalue_of_basis _ _ _
    (typicalModule_tensor_H_basis α β)
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩)
  exact ⟨p.1, p.2, hp.symm⟩

/-- No module `V_γ` occurs twice in a decomposition of `V_α ⊗ V_β`, for `β` not an integer or a
multiple of `r`: two summands that do not meet have different parameters. -/
theorem ne_of_typicalModule_tensor_summands (α : ℂ) {β : ℂ}
    (hβ : (∀ a : ℤ, β ≠ a) ∨ ∃ a : ℤ, β = a * r) {γ₁ γ₂ : ℂ}
    (ι₁ : typicalModule r γ₁ ⟶ typicalModule r α ⊗ typicalModule r β)
    (π₁ : typicalModule r α ⊗ typicalModule r β ⟶ typicalModule r γ₁)
    (ι₂ : typicalModule r γ₂ ⟶ typicalModule r α ⊗ typicalModule r β)
    (π₂ : typicalModule r α ⊗ typicalModule r β ⟶ typicalModule r γ₂)
    (h1 : ι₁ ≫ π₁ = 𝟙 (typicalModule r γ₁)) (h2 : ι₂ ≫ π₂ = 𝟙 (typicalModule r γ₂))
    (h12 : ι₁ ≫ π₂ = 0) : γ₁ ≠ γ₂ := by
  rintro rfl
  have hc := typicalModule_tensor_hom_comm α hβ (π₁ ≫ ι₂) (π₂ ≫ ι₁)
  have h3 : ι₁ ≫ ((π₁ ≫ ι₂) ≫ (π₂ ≫ ι₁)) ≫ π₁ = 𝟙 (typicalModule r γ₁) := by
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc ι₂, h2,
      Category.id_comp, h1, ← Category.assoc, h1, Category.id_comp]
  have h4 : ι₁ ≫ ((π₂ ≫ ι₁) ≫ (π₁ ≫ ι₂)) ≫ π₁ = 0 := by
    rw [Category.assoc, Category.assoc, ← Category.assoc ι₁ π₂, h12, zero_comp]
  rw [hc, h4] at h3
  have h5 := congrArg (fun f : typicalModule r γ₁ ⟶ typicalModule r γ₁ =>
    f.hom.1 (Pi.single ⟨0, Nat.pos_of_neZero r⟩ 1) ⟨0, Nat.pos_of_neZero r⟩) h3
  change (0 : ℂ) = (Pi.single ⟨0, Nat.pos_of_neZero r⟩ (1 : ℂ) : Fin r → ℂ)
    ⟨0, Nat.pos_of_neZero r⟩ at h5
  rw [Pi.single_eq_same] at h5
  exact zero_ne_one h5

/-- **The decomposition of `V_α ⊗ V_β`.**  For `β` not an integer or a multiple of `r` and
`α + β` not an integer, `V_α ⊗ V_β` is the direct sum of the modules `V_(α + β + k)`,
`k = r - 1, r - 3, …, -(r - 1)`: there are morphisms `ι j : V_(α + β + r - 1 - 2 j) ⟶ V_α ⊗ V_β`
and `π j` back, `j < r`, with `π j ∘ ι j = 1`, `π j ∘ ι i = 0` for `i ≠ j` and
`∑ ι j ∘ π j = 1`. -/
theorem exists_typicalModule_tensor_decomposition (α : ℂ) {β : ℂ}
    (hβ : (∀ a : ℤ, β ≠ a) ∨ ∃ a : ℤ, β = a * r) (hαβ : ∀ a : ℤ, α + β ≠ a) :
    ∃ (ι : ∀ j : Fin r, typicalModule r (α + β + r - 1 - 2 * (j : ℕ)) ⟶
          typicalModule r α ⊗ typicalModule r β)
      (π : ∀ j : Fin r, typicalModule r α ⊗ typicalModule r β ⟶
          typicalModule r (α + β + r - 1 - 2 * (j : ℕ))),
      (∀ j, ι j ≫ π j = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ j, π j ≫ ι j = 𝟙 (typicalModule r α ⊗ typicalModule r β) := by
  have hr : 0 < r := Nat.pos_of_neZero r
  -- no weight of `V_α ⊗ V_β` is an integer
  have hM : ∀ (μ : ℂ) (x : (typicalModule r α ⊗ typicalModule r β).obj.V), x ≠ 0 →
      (typicalModule r α ⊗ typicalModule r β).obj.ρ H x = μ • x → ∀ a : ℤ, μ ≠ a := by
    intro μ x hx0 hx a ha
    obtain ⟨p, q, hpq⟩ := typicalModule_tensor_weight α β hx0 hx
    refine hαβ (a - 2 * ((r : ℤ) - 1 - (p : ℕ) - (q : ℕ))) ?_
    push_cast
    linear_combination ha - hpq
  obtain ⟨n, γ, ι, π, h1, h2, h3, h4⟩ := exists_typicalModule_decomposition _ hM
  -- there are `r` summands
  have hn : n = r := by
    have h5 := finrank_eq_mul_of_typicalModule_decomposition ι π h1 h3
    have h6 : Module.finrank ℂ (typicalModule r α ⊗ typicalModule r β).obj.V = r * r := by
      change Module.finrank ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) = r * r
      rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]
    rw [h6] at h5
    exact (Nat.eq_of_mul_eq_mul_right hr h5).symm
  -- the parameters of the summands
  have hm : ∀ i, ∃ m : Fin r, γ i = α + β + r - 1 - 2 * (m : ℕ) := by
    intro i
    obtain ⟨-, x, hx0, hx⟩ := h4 i
    obtain ⟨a, b, hab⟩ := typicalModule_tensor_weight α β hx0 hx
    obtain ⟨hy0, hy⟩ := hom_apply_single_last hr (ι i) (π i) (h1 i)
    obtain ⟨a', b', hab'⟩ := typicalModule_tensor_weight α β hy0 hy
    have h5 : (((a : ℕ) + (b : ℕ) + r : ℕ) : ℂ) = (((a' : ℕ) + (b' : ℕ) + 1 : ℕ) : ℂ) := by
      push_cast
      linear_combination (hab - hab') / 2
    have h6 : (a : ℕ) + (b : ℕ) + r = (a' : ℕ) + (b' : ℕ) + 1 := by exact_mod_cast h5
    have ha' := a'.2
    have hb' := b'.2
    refine ⟨⟨(a : ℕ) + (b : ℕ), by omega⟩, ?_⟩
    push_cast
    linear_combination hab
  choose m hm using hm
  have hinj : Function.Injective m := by
    intro i j hij
    by_contra hne
    exact ne_of_typicalModule_tensor_summands α hβ (ι i) (π i) (ι j) (π j) (h1 i) (h1 j)
      (h2 i j hne) (by rw [hm i, hm j, hij])
  subst hn
  have hbij : Function.Bijective m :=
    (Fintype.bijective_iff_injective_and_card m).mpr ⟨hinj, rfl⟩
  have hγ : ∀ j, γ ((Equiv.ofBijective m hbij).symm j) = α + β + n - 1 - 2 * (j : ℕ) := by
    intro j
    rw [hm, Equiv.ofBijective_apply_symm_apply m hbij j]
  -- the summands, in the order of their parameters
  have key : ∀ g : Fin n → ℂ, g = γ ∘ (Equiv.ofBijective m hbij).symm →
      ∃ (ι' : ∀ j, typicalModule n (g j) ⟶ typicalModule n α ⊗ typicalModule n β)
        (π' : ∀ j, typicalModule n α ⊗ typicalModule n β ⟶ typicalModule n (g j)),
        (∀ j, ι' j ≫ π' j = 𝟙 _) ∧ (∀ i j, i ≠ j → ι' i ≫ π' j = 0) ∧
          ∑ j, π' j ≫ ι' j = 𝟙 (typicalModule n α ⊗ typicalModule n β) := by
    rintro g rfl
    refine ⟨fun j => ι ((Equiv.ofBijective m hbij).symm j),
      fun j => π ((Equiv.ofBijective m hbij).symm j), fun j => h1 _,
      fun i j hij => h2 _ _ ((Equiv.ofBijective m hbij).symm.injective.ne hij), ?_⟩
    rw [← h3]
    exact Equiv.sum_comp (Equiv.ofBijective m hbij).symm fun i => π i ≫ ι i
  exact key (fun j => α + β + n - 1 - 2 * (j : ℕ)) (funext fun j => (hγ j).symm)

/-- For `β` not an integer or a multiple of `r` and `α + β` not an integer, `V_α ⊗ V_β` is the
point of a bilimit bicone over the `r` modules `V_(α + β + r - 1 - 2 j)`, `j < r`: it is their
direct sum. -/
theorem exists_bicone_typicalModule_tensor (α : ℂ) {β : ℂ}
    (hβ : (∀ a : ℤ, β ≠ a) ∨ ∃ a : ℤ, β = a * r) (hαβ : ∀ a : ℤ, α + β ≠ a) :
    ∃ b : Bicone fun j : Fin r => typicalModule r (α + β + r - 1 - 2 * (j : ℕ)),
      b.pt = typicalModule r α ⊗ typicalModule r β ∧ Nonempty b.IsBilimit := by
  obtain ⟨ι, π, h1, h2, h3⟩ := exists_typicalModule_tensor_decomposition α hβ hαβ
  refine ⟨{ pt := _, π := π, ι := ι, ι_π := fun j j' => ?_ }, rfl, ⟨isBilimitOfTotal _ h3⟩⟩
  by_cases hjj : j = j'
  · subst hjj
    rw [dif_pos rfl, eqToHom_refl]
    exact h1 j
  · rw [dif_neg hjj]
    exact h2 j j' hjj

end WeightModuleB

end UnrolledSl2

end QuantumGroup
