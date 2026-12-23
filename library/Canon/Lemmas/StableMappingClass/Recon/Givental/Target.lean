/-
Givental's conjecture on the Deligne–Mumford spaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Givental.CoefficientExistence
import Canon.Lemmas.StableMappingClass.Recon.Givental.Main
import Canon.Lemmas.StableMappingClass.Recon.Givental.StrataDischarge

/-!
# Givental's conjecture on the Deligne–Mumford spaces

The Deligne–Mumford data exist and have the facts about integrals and strata.  With the facts
about cotangent classes, freeness in large genus and reconstruction they give the conjecture.

## Main results

* `StableMappingClass.Recon.exists_isStableCoefficient_of_free`: coefficients in large genus.
* `StableMappingClass.Recon.omega_eq_of_exists_rMatrix`: the conjecture from those three.
-/

open ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Recon

/-- Freeness in large genus gives coefficient functionals of every order. -/
theorem exists_isStableCoefficient_of_free {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford)
    (hfree : ∀ j, ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → m ≤ 3 →
      IsInjectiveUpTo (tautWeight m) (smoothEval M G m) j ∧
        ∀ i ≤ j, IsGeneratedAt (tautWeight m) (smoothEval M G m) i) (N : ℕ) :
    ∃ (G : ℕ) (z : ℂ) (φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ),
      IsStableCoefficient M G z N φ := by
  obtain ⟨G₀, hG₀⟩ := hfree N
  obtain ⟨hinj, hgen⟩ := hG₀ (max G₀ (N + 1)) (le_max_left _ _) 2 (by omega) (by omega)
  have H := intersectionFacts_of_isDeligneMumford hM
  have hκ := fun j => isPureDegree_kappaClass H.toIntegralFacts H.eq_zero_of_integral_mul j
    (max G₀ (N + 1)) 2
  obtain ⟨z, hz⟩ := exists_kappa_zero_eq (hκ 0) (hgen 0 (Nat.zero_le _))
  exact ⟨_, z, exists_isStableCoefficient (by omega) hκ hinj hgen hz⟩

/-- **Givental's conjecture**, given the facts about cotangent classes, freeness in large genus
and reconstruction. -/
theorem omega_eq_of_exists_rMatrix
    (hF : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → PsiGluingFacts M)
    (hG : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → ForgetFacts M)
    (hfree : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford → ∀ j, ∃ G₀, ∀ G, G₀ ≤ G →
      ∀ m, 1 ≤ m → m ≤ 3 → IsInjectiveUpTo (tautWeight m) (smoothEval M G m) j ∧
        ∀ i ≤ j, IsGeneratedAt (tautWeight m) (smoothEval M G m) i)
    (hrec : ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
        F.IsSemisimple → ∃ (R : RMatrix F.pairing)
            (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
          M.IsTranslation (R.translationCoeff F.unit)
              (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
            M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n))) :
    (∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford) ∧
    ∀ M : ModuliIntersectionData.{1}, M.IsDeligneMumford →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (F F' : UnitalCohFT M V) (grading : ℂ → Submodule ℂ V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
        F'.pairing = F.pairing → F'.unit = F.unit → DirectSum.IsInternal grading →
        (∀ q, ∀ v ∈ grading q, μ v = q • v) →
        F.IsEven → F'.IsEven → F.IsHomogeneous μ δ r → F'.IsHomogeneous μ δ r →
        F.IsSemisimple → (∀ n, 3 ≤ n → F.omega 0 n = F'.omega 0 n) →
        ∀ g n, 2 < 2 * g + n → F.omega g n = F'.omega g n :=
  ⟨Moduli.exists_moduliIntersectionData_isDeligneMumford,
    fun M hM V _ _ _ _ _ _ _ _ _ hp hu _ _ _ _ hd hd' hs h0 g n h =>
      omega_eq_of_facts (intersectionFacts_of_isDeligneMumford hM) hM (hF M hM) (hG M hM)
        (strataFacts_of_isDeligneMumford hM) (exists_isStableCoefficient_of_free hM (hfree M hM))
        (hrec M hM V) hp hu hd hd' hs h0 g n h⟩

end StableMappingClass.Recon
