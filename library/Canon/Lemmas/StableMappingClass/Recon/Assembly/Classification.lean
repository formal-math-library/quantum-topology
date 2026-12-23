/-
Uniqueness of the R-matrix from freeness in large genus.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Restriction
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Targets
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Smooth

/-!
# Uniqueness from freeness in large genus

Freeness in large genus separates `ψ₁^k` from `ψ₂^k` and `κ_k` on the smooth curves with two
points, so the `R`-matrix is unique.

## Main results

* `StableMappingClass.Recon.HasFreeClasses.exists_independent`: independence.
* `StableMappingClass.Recon.rMatrix_unique_of_hasFreeClasses`: uniqueness.
-/

open ModuliIntersectionData StableMappingClass.Moduli MvPolynomial

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **Freeness gives independence in large genus**: for `k ≥ 1` the classes `ψ₁^k`, `ψ₂^k` and `κ_k`
are independent on the smooth curves with two points of some genus. -/
theorem HasFreeClasses.exists_independent (hM : M.IsDeligneMumford) (hfree : HasFreeClasses M)
    {k : ℕ} (hk : 1 ≤ k) : ∃ (G : ℕ) (h : 2 < 2 * G + 2), k ≤ G ∧ ∃ κ,
      IsPushforward (M.forget h) (M.integral G 3) (M.integral G 2)
          (M.psiClass (Fin.last 2) ^ (k + 1)) κ ∧
        ∀ a b c : ℂ, ComplexCohomology.pullback (smoothInclusion M G 2)
            (a • M.psiClass (0 : Fin 2) ^ k + b • M.psiClass (1 : Fin 2) ^ k + c • κ) = 0 →
          a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨G₀, hG₀⟩ := hfree.exists_free (k + 1)
  have h : 2 < 2 * (max G₀ (k + 1)) + 2 := by omega
  refine ⟨_, h, le_max_right _ _, kappaClass M (k + 1) _ 2,
    isPushforward_kappaClass M h (exists_isPushforward_space hM h _ _ _), fun a b c h0 => ?_⟩
  set G := max G₀ (k + 1)
  let P : MvPolynomial (ℕ ⊕ Fin 2) ℂ :=
    a • X (Sum.inr 0) ^ (k + 1) + b • X (Sum.inr 1) ^ (k + 1) + c • X (Sum.inl k)
  have hpow : ∀ i : Fin 2,
      IsWeightedHomogeneous (tautWeight 2) (X (Sum.inr i) ^ (k + 1) : MvPolynomial _ ℂ) (k + 1) :=
    fun i => by simpa [tautWeight] using
      (isWeightedHomogeneous_X ℂ (tautWeight 2) (Sum.inr i)).pow (k + 1)
  have hP : IsWeightedHomogeneous (tautWeight 2) P (k + 1) :=
    (weightedHomogeneousSubmodule ℂ _ (k + 1)).add_mem
      ((weightedHomogeneousSubmodule ℂ _ (k + 1)).add_mem
        ((weightedHomogeneousSubmodule ℂ _ (k + 1)).smul_mem _ (hpow 0))
        ((weightedHomogeneousSubmodule ℂ _ (k + 1)).smul_mem _ (hpow 1)))
      ((weightedHomogeneousSubmodule ℂ _ (k + 1)).smul_mem _
        (isWeightedHomogeneous_X ℂ (tautWeight 2) (Sum.inl k)))
  have hP0 : P = 0 := by
    refine (hG₀ G (le_max_left _ _) 2 one_le_two (by norm_num)).1 (k + 1) le_rfl P hP ?_
    rw [← h0]
    simp only [P, map_add, map_smul, map_pow, smoothEval_var,
      tautClass_inl (intersectionFacts_of_isDeligneMumford hM)]
    rfl
  have h1 (t : ℕ ⊕ Fin 2) := congrArg (eval fun s => if s = t then (1 : ℂ) else 0) hP0
  exact ⟨by simpa [P] using h1 (Sum.inr 0), by simpa [P] using h1 (Sum.inr 1),
    by simpa [P] using h1 (Sum.inl k)⟩

/-- Freeness gives the independence that uniqueness needs. -/
theorem HasFreeClasses.hasIndependentClasses (hM : M.IsDeligneMumford)
    (hfree : HasFreeClasses M) : HasIndependentClasses M := fun _ hk =>
  (hfree.exists_independent hM hk).imp fun _ ⟨h, hG, κ, hκ, hind⟩ =>
    ⟨h, hG, κ, hκ, fun a b c h0 => (hind a b c h0).1⟩

/-- **Uniqueness of the `R`-matrix**, from freeness in large genus. -/
theorem rMatrix_unique_of_hasFreeClasses
    (hfree : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → HasFreeClasses M) :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → F.IsEven → ∀ (R R' : RMatrix F.pairing)
          (Θ Θ' : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ →
          M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) →
          M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ' →
          M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n)) → R = R' :=
  rMatrix_unique_of_hasIndependentClasses fun M hM => (hfree M hM).hasIndependentClasses hM

end StableMappingClass.Recon
