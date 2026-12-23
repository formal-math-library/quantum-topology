/-
Algebras whose fibre at a maximal ideal is a matrix algebra.
-/
import Canon.Lemmas.RingTheory.Azumaya
import Canon.Lemmas.ShortProofs.QuiverSheaf.AzumayaLocal

/-!
# Algebras whose fibre is a matrix algebra

Let `R` be an algebra over a commutative ring `S ⊆ R` which is finitely generated as a module.  If
its fibre at a maximal ideal is a matrix algebra, then `R` is an Azumaya algebra near this ideal.

## Main results

* `StatementNotions.isAzumaya_of_algEquiv_matrix`: the case of a local ring.
* `StatementNotions.nonempty_algEquiv_matrix_of_fibre`: the fibre.
* `StatementNotions.isAzumaya_localization_of_fibre`: localisations.
-/

open IsLocalRing TensorProduct

namespace StatementNotions

/-- **A faithful finite algebra over a local ring** is Azumaya if its fibre is a matrix algebra. -/
theorem isAzumaya_of_algEquiv_matrix {A M : Type*} [CommRing A] [IsLocalRing A] [Ring M]
    [Algebra A M] [Module.Finite A M] (hinj : Function.Injective (algebraMap A M)) {n : ℕ}
    [NeZero n] (e : ResidueField A ⊗[A] M ≃ₐ[ResidueField A]
      Matrix (Fin n) (Fin n) (ResidueField A)) : IsAzumaya A M := by
  classical
  choose f hf using fun p : Fin n × Fin n => TensorProduct.mk_surjective A M (ResidueField A)
    Ideal.Quotient.mk_surjective (e.symm (Matrix.single p.1 p.2 1))
  have hspan : Submodule.span A (Set.range f) = ⊤ := span_eq_top_of_tmul_eq_basis f
    ((Matrix.stdBasis (ResidueField A) (Fin n) (Fin n)).map e.symm.toLinearEquiv) fun ⟨i, j⟩ =>
      (hf (i, j)).trans (congrArg e.symm (Matrix.stdBasis_eq_single _ i j).symm)
  -- operators which are the coordinates modulo the maximal ideal
  let D (p : Fin n × Fin n) : M →ₗ[A] M :=
    ∑ t, LinearMap.mulLeftRight A (f (t, p.1), f (p.2, t))
  have hD (p q) : (if p = q then 1 else 0) - D p (f q) ∈
      maximalIdeal A • (⊤ : Submodule A M) := by
    have h1 (x y : M) : (1 : ResidueField A) ⊗ₜ[A] (x * y) = 1 ⊗ₜ x * 1 ⊗ₜ y := by simp
    have h2 (p) : (1 : ResidueField A) ⊗ₜ[A] f p = e.symm (Matrix.single p.1 p.2 1) := hf p
    have h3 : (1 : ResidueField A) ⊗ₜ[A] D p (f q) = if p = q then 1 else 0 := by
      simp only [D, LinearMap.sum_apply, LinearMap.mulLeftRight_apply, tmul_sum, h1, h2, ← map_mul,
        Matrix.single_mul_mul_single, one_mul, mul_one]
      rw [← map_sum]
      simp only [Matrix.single_apply, ← Prod.ext_iff, @eq_comm _ q]
      split_ifs <;> simp [Matrix.sum_single_one]
    rw [← LinearMap.ker_tensorProductMk]
    refine (tmul_sub _ _ _).trans (sub_eq_zero.2 (Eq.trans ?_ h3.symm))
    split_ifs
    · rfl
    · exact tmul_zero _ _
  have hli : LinearIndependent A f := by
    refine Fintype.linearIndependent_iff.2 fun g hg p => ?_
    let N := Ideal.span (Set.range g) • (⊤ : Submodule A M)
    have h1 (p) (x : M) : g p • x ∈ maximalIdeal A • N := by
      have h2 : ∑ q, g q • D p (f q) = 0 := by simpa using congrArg (D p) hg
      have h3 : g p • x = ∑ q, g q • (((if p = q then 1 else 0) - D p (f q)) * x) := by
        simp_rw [← smul_mul_assoc, smul_sub]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, h2, sub_zero]
        simp
      rw [h3, ← Submodule.mul_smul, mul_comm, Submodule.mul_smul]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨q, rfl⟩)
        (Submodule.smul_top_le_comap_smul_top _ (LinearMap.mulRight A x) (hD p q))
    have h2 : N = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _ ?_
        (Submodule.smul_le.2 fun a ha x _ => ?_) (maximalIdeal_le_jacobson _)
      · refine (congrArg Submodule.FG Submodule.smul_eq_map₂).mpr ?_
        exact .map₂ _ (Submodule.fg_span (Set.finite_range g)) Module.Finite.fg_top
      · exact Ideal.span_le (I := (maximalIdeal A • N).comap (LinearMap.toSpanSingleton A M x)).2
          (Set.range_subset_iff.2 fun p => h1 p x) ha
    refine hinj ?_
    rw [map_zero, Algebra.algebraMap_eq_smul_one, ← Submodule.mem_bot A, ← h2]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨p, rfl⟩) Submodule.mem_top
  have := Module.Free.of_basis (Module.Basis.mk hli hspan.ge)
  have : IsAzumaya (ResidueField A) (Matrix (Fin n) (Fin n) (ResidueField A)) := .matrix _ _
  exact .of_residueField_tensorProduct _ _ (.of_AlgEquiv _ _ _ e.symm)

/-- **Azumaya algebras over smaller open sets.** -/
private theorem isAzumaya_of_le {S R A B : Type*} [CommRing S] [Ring R] [Algebra S R] [CommRing A]
    [Algebra S A] [CommRing B] [Algebra S B] [Algebra A B] [IsScalarTower S A B] (M N : Submonoid S)
    [IsLocalization M A] [IsLocalization N B] (hMN : M ≤ N) (h : IsAzumaya A (A ⊗[S] R)) :
    IsAzumaya B (B ⊗[S] R) := by
  have := IsLocalization.isLocalization_of_submonoid_le A B _ _ hMN
  let f : A ⊗[S] R →ₐ[A] B ⊗[S] R := Algebra.TensorProduct.map (Algebra.ofId _ _) (AlgHom.id S R)
  have hf : IsLocalizedModule (N.map (algebraMap S A)) f.toLinearMap := by
    rw [isLocalizedModule_iff_isBaseChange _ B]
    have h1 : f.toLinearMap.restrictScalars S ∘ₗ mk S A R 1 = mk S B R 1 :=
      LinearMap.ext fun r => congrArg (· ⊗ₜ[S] r) (map_one (algebraMap A B))
    exact .of_comp (isBaseChange S R A) (h1 ▸ isBaseChange S R B)
  exact ShortProofs.QuiverSheaf.isAzumaya_of_isLocalizedModule (N.map (algebraMap S A)) B f

/-- **The fibre at a point** of an algebra with a surjective representation there is a matrix
algebra if the kernel comes from the point. -/
theorem nonempty_algEquiv_matrix_of_fibre {k S R : Type*} [Field k] [CommRing S] [Algebra k S]
    [Ring R] [Algebra k R] [Algebra S R] [IsScalarTower k S R] {n : ℕ}
    (θ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (hθ : Function.Surjective θ) (χ : S →ₐ[k] k)
    (hχ : ∀ s, θ (algebraMap S R s) = algebraMap k _ (χ s))
    (hker : ∀ r, θ r = 0 → r ∈ Ideal.map (algebraMap S R) (RingHom.ker χ)) :
    Nonempty ((S ⧸ RingHom.ker (χ : S →+* k)) ⊗[S] R ≃ₐ[S ⧸ RingHom.ker (χ : S →+* k)]
      Matrix (Fin n) (Fin n) (S ⧸ RingHom.ker (χ : S →+* k))) := by
  let m := RingHom.ker (χ : S →+* k)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k S a, by simp⟩
  obtain ⟨φ, hφ⟩ := Algebra.TensorProduct.exists_algHom_quotient_tensor k m θ χ hχ le_rfl
  have hφb : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨a, rfl⟩ := Algebra.TensorProduct.includeRight_surjective (R := S) (S := S ⧸ m) R
        Ideal.Quotient.mk_surjective x
      refine Ideal.map_le_iff_le_comap (K := RingHom.ker (Algebra.TensorProduct.includeRight :
        R →ₐ[S] (S ⧸ m) ⊗[S] R)).2 (fun s hs => ?_) (hker a ((hφ a).symm.trans hx))
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes,
        Algebra.TensorProduct.algebraMap_apply, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem (I := m) |>.2 hs, zero_tmul]
    · obtain ⟨a, rfl⟩ := hθ y
      exact ⟨_, hφ a⟩
  let σ : k ≃ₐ[k] S ⧸ m :=
    .ofBijective (Algebra.ofId k _) (AlgHom.bijective_algebraMap_quotient_ker k χ)
  exact ⟨AlgEquiv.extendScalarsOfSurjective (AlgHom.bijective_algebraMap_quotient_ker k χ).2
      ((AlgEquiv.ofBijective φ hφb).trans σ.mapMatrix)⟩

/-- **An algebra whose fibre at a maximal ideal is a matrix algebra** is Azumaya near it. -/
theorem isAzumaya_localization_of_fibre {k S R : Type*} [Field k] [CommRing S] [Algebra k S]
    [Ring R] [Algebra k R] [Algebra S R] [IsScalarTower k S R] [Module.Finite S R]
    (hinj : Function.Injective (algebraMap S R)) {n : ℕ} (hn : n ≠ 0)
    (θ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (hθ : Function.Surjective θ) (χ : S →ₐ[k] k)
    (hχ : ∀ s, θ (algebraMap S R s) = algebraMap k _ (χ s))
    (hker : ∀ r, θ r = 0 → r ∈ Ideal.map (algebraMap S R) (RingHom.ker χ))
    (p : Ideal S) [p.IsPrime] (hp : p ≤ RingHom.ker χ) :
    IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[S] R) := by
  have : NeZero n := ⟨hn⟩
  let m := RingHom.ker (χ : S →+* k)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k S a, by simp⟩
  -- the fibre
  obtain ⟨e⟩ := (m.nonempty_algEquiv_matrix_quotient_iff_residueField R n).1
    (nonempty_algEquiv_matrix_of_fibre θ hθ χ hχ hker)
  have h1 : IsAzumaya (Localization.AtPrime m) (Localization.AtPrime m ⊗[S] R) :=
    isAzumaya_of_algEquiv_matrix (Algebra.TensorProduct.includeLeft_injective (S := S) hinj)
      ((IsAzumaya.residueFieldTensorAtPrimeEquiv m R).trans e)
  -- localisation
  have hmp : m.primeCompl ≤ p.primeCompl := fun s hs h => hs (hp h)
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime m)
    (Localization.AtPrime p) _ _ hmp
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime m)
    (Localization.AtPrime p) _ _ hmp
  exact isAzumaya_of_le _ _ hmp h1

end StatementNotions
