/-
Lemmas only: finite algebras over a domain that have matrix algebras as fibres.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Localization

/-!
# The size of matrix fibres

A finite algebra over a domain is free near each point whose fibre is a matrix algebra.  So all
these fibres have the dimension of the algebra at the generic point.

## Main result

* `StatementNotions.GenusOne.eq_of_matrix_fibres`: matrix fibres have the same size.
-/

open Module TensorProduct

namespace StatementNotions.GenusOne

variable {k S R : Type*} [Field k] [CommRing S] [Ring R] [Algebra k R] [Algebra S R]

/-- The dimension of a fibre that is a matrix algebra. -/
private theorem finrank_fibre [Algebra S k] {n : ℕ} {θ : R →ₐ[k] Matrix (Fin n) (Fin n) k}
    (hθ : Function.Surjective θ)
    (hχ : ∀ s, θ (algebraMap S R s) = algebraMap k _ (algebraMap S k s))
    (hker : ∀ r, θ r = 0 → r ∈ Ideal.map (algebraMap S R) (RingHom.ker (algebraMap S k)))
    (hk : Function.Surjective (algebraMap S k)) : finrank k (k ⊗[S] R) = n * n := by
  let θ' : R →ₗ[S] Matrix (Fin n) (Fin n) k :=
    { toFun := θ
      map_add' := map_add θ
      map_smul' := fun s r => by
        rw [Algebra.smul_def, map_mul, hχ, ← Algebra.smul_def, algebraMap_smul]
        rfl }
  let e : k ⊗[S] R ≃ₗ[k] Matrix (Fin n) (Fin n) k := .ofBijective (θ'.liftBaseChange k) (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨r, rfl⟩ : ∃ r, 1 ⊗ₜ r = x := TensorProduct.mk_surjective S R k hk x
      have h₁ : Ideal.map (algebraMap S R) (RingHom.ker (algebraMap S k)) ≤
          RingHom.ker (Algebra.TensorProduct.includeRight : R →ₐ[S] k ⊗[S] R) := by
        refine Ideal.map_le_iff_le_comap.2 fun s hs => ?_
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes,
          Algebra.TensorProduct.algebraMap_apply, RingHom.mem_ker.1 hs, zero_tmul]
      exact h₁ (hker r (by simpa [θ'] using hx))
    · obtain ⟨r, rfl⟩ := hθ y
      exact ⟨1 ⊗ₜ r, by simp [θ']⟩)
  rw [e.finrank_eq]
  simp [finrank_matrix]

/-- The rank of a free localisation is the dimension over each field. -/
private theorem finrank_tensor_eq {A F : Type*} [CommRing A] [Nontrivial A] [Algebra S A] [Field F]
    [Algebra S F] [Algebra A F] [IsScalarTower S A F] [Module.Free A (A ⊗[S] R)] :
    finrank F (F ⊗[S] R) = finrank A (A ⊗[S] R) := by
  rw [← (AlgebraTensorModule.cancelBaseChange S A F F R).finrank_eq, finrank_baseChange]

variable [Algebra k S] [IsDomain S] [IsScalarTower k S R] [Module.Finite S R]

/-- The dimension of the generic fibre. -/
private theorem finrank_fractionRing (hinj : Function.Injective (algebraMap S R)) {n : ℕ}
    (hn : n ≠ 0) {θ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (hθ : Function.Surjective θ)
    {χ : S →ₐ[k] k} (hχ : ∀ s, θ (algebraMap S R s) = algebraMap k _ (χ s))
    (hker : ∀ r, θ r = 0 → r ∈ Ideal.map (algebraMap S R) (RingHom.ker χ)) :
    finrank (FractionRing S) (FractionRing S ⊗[S] R) = n * n := by
  let m := RingHom.ker (χ : S →+* k)
  have : m.IsPrime := RingHom.ker_isPrime _
  have := isAzumaya_localization_of_fibre hinj hn θ hθ χ hχ hker m le_rfl
  have : Module.Free (Localization.AtPrime m) (Localization.AtPrime m ⊗[S] R) :=
    Module.free_of_flat_of_isLocalRing
  let _ := (χ : S →+* k).toAlgebra
  let _ := (IsLocalization.lift (M := m.primeCompl) (S := Localization.AtPrime m)
    (g := (χ : S →+* k)) fun s => .mk0 _ s.2).toAlgebra
  have : IsScalarTower S (Localization.AtPrime m) k := .of_algebraMap_eq fun s =>
    (IsLocalization.lift_eq _ s).symm
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime m)
    (FractionRing S) _ _ m.primeCompl_le_nonZeroDivisors
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime m)
    (FractionRing S) _ _ m.primeCompl_le_nonZeroDivisors
  rw [finrank_tensor_eq (A := Localization.AtPrime m), ← finrank_tensor_eq (F := k)]
  exact finrank_fibre hθ hχ hker fun a => ⟨algebraMap k S a, χ.commutes a⟩

/-- **Matrix fibres have the same size.**  A finite algebra over a domain has two fibres that are
matrix algebras; then these matrices are of the same size. -/
theorem eq_of_matrix_fibres (hinj : Function.Injective (algebraMap S R)) {n n' : ℕ} (hn : n ≠ 0)
    (hn' : n' ≠ 0) {θ : R →ₐ[k] Matrix (Fin n) (Fin n) k} (hθ : Function.Surjective θ)
    {θ' : R →ₐ[k] Matrix (Fin n') (Fin n') k} (hθ' : Function.Surjective θ') {χ χ' : S →ₐ[k] k}
    (hχ : ∀ s, θ (algebraMap S R s) = algebraMap k _ (χ s))
    (hχ' : ∀ s, θ' (algebraMap S R s) = algebraMap k _ (χ' s))
    (hker : ∀ r, θ r = 0 → r ∈ Ideal.map (algebraMap S R) (RingHom.ker χ))
    (hker' : ∀ r, θ' r = 0 → r ∈ Ideal.map (algebraMap S R) (RingHom.ker χ')) : n = n' :=
  Nat.mul_self_inj.1 ((finrank_fractionRing hinj hn hθ hχ hker).symm.trans
    (finrank_fractionRing hinj hn' hθ' hχ' hker'))

end StatementNotions.GenusOne
