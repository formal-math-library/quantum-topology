import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.LocalizedAction

/-!
# Dévissage of modules over differential operators

A property of modules over a ring with a differential frame that passes to kernels of surjections
and to extensions holds for all modules as soon as it holds where one of finitely many functions is
invertible and where a power of each of them kills each element.

## Main results

* `DifferentialFrame.forall_of_devissage`
-/

universe u

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- **Dévissage along finitely many functions**: it is enough to know the modules on which one of
the functions is invertible and those supported on their common zeros. -/
theorem forall_of_devissage {ι : Type*} [Finite ι] (h : ι → R)
    (P : ∀ (M : Type u) [AddCommGroup M] [Module D M], Prop)
    (hker : ∀ {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module D M₁] [AddCommGroup M₂] [Module D M₂]
      [AddCommGroup M₃] [Module D M₃] (f : M₁ →ₗ[D] M₂) (g : M₂ →ₗ[D] M₃), Function.Injective f →
      Function.Exact f g → Function.Surjective g → P M₂ → P M₃ → P M₁)
    (hext : ∀ {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module D M₁] [AddCommGroup M₂] [Module D M₂]
      [AddCommGroup M₃] [Module D M₃] (f : M₁ →ₗ[D] M₂) (g : M₂ →ₗ[D] M₃), Function.Injective f →
      Function.Exact f g → Function.Surjective g → P M₁ → P M₃ → P M₂)
    (hunit : ∀ (i : ι) (M : Type u) [AddCommGroup M] [Module D M],
      (Function.Bijective fun m : M => Φ.coeff (h i) • m) → P M)
    (htorsion : ∀ (M : Type u) [AddCommGroup M] [Module D M],
      (∀ (i : ι) (m : M), ∃ j : ℕ, Φ.coeff (h i ^ j) • m = 0) → P M)
    (M : Type u) [AddCommGroup M] [Module D M] : P M := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ (J : Finset ι) (M : Type u) [AddCommGroup M] [Module D M],
      (∀ i ∉ J, ∀ m : M, ∃ j : ℕ, Φ.coeff (h i ^ j) • m = 0) → P M from
    H Finset.univ M fun i hi => absurd (Finset.mem_univ i) hi
  intro J
  induction J using Finset.induction_on with
  | empty => exact fun M _ _ hM => htorsion M fun i => hM i (Finset.notMem_empty i)
  | insert i J hi ih =>
    intro M _ _ hM
    obtain ⟨M', _, _, f, hbij, hsurj, hker'⟩ := Φ.exists_localization (Submonoid.powers (h i)) M
    have hK : P (LinearMap.ker f) := ih _ fun i' hi' m => by
      by_cases hii : i' = i
      · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hker' _ m.2
        exact ⟨j, Subtype.ext (hii ▸ hj)⟩
      · obtain ⟨j, hj⟩ := hM i' (by simp [hii, hi']) m
        exact ⟨j, Subtype.ext hj⟩
    have hQ : P (M' ⧸ LinearMap.range f) := ih _ fun i' hi' q => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨a, ⟨l, rfl⟩, m, hm⟩ := hsurj y
      by_cases hii : i' = i
      · refine ⟨l, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨m, (hii ▸ hm).symm⟩
      · obtain ⟨j, hj⟩ := hM i' (by simp [hii, hi']) m
        refine ⟨j, ?_⟩
        rw [← Submodule.Quotient.mk_smul]
        suffices Φ.coeff (h i' ^ j) • y = 0 by rw [this, Submodule.Quotient.mk_zero]
        refine (hbij _ ⟨l, rfl⟩).1 ?_
        change Φ.coeff (h i ^ l) • Φ.coeff (h i' ^ j) • y = Φ.coeff (h i ^ l) • 0
        rw [smul_zero, smul_smul, ← map_mul, mul_comm, map_mul, mul_smul, hm, ← map_smul, hj,
          map_zero]
    have hI : P (LinearMap.range f) :=
      hker (LinearMap.range f).subtype (LinearMap.range f).mkQ (Submodule.subtype_injective _)
        (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)
        (hunit i M' (hbij _ ⟨1, pow_one _⟩)) hQ
    exact hext (LinearMap.ker f).subtype f.rangeRestrict (Submodule.subtype_injective _)
      (fun m => by simp [← Subtype.coe_inj]) f.surjective_rangeRestrict hK hI

end DifferentialFrame
