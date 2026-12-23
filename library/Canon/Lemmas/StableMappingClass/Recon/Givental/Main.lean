/-
Givental's conjecture from the facts.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Uniqueness
import Canon.Lemmas.StableMappingClass.Recon.Givental.Basic
import Canon.Lemmas.StableMappingClass.Recon.Givental.GenusZero
import Canon.Lemmas.StableMappingClass.Recon.Givental.Homogeneity
import Canon.Lemmas.StableMappingClass.Recon.Givental.PsiIntegral

/-!
# Givental's conjecture from the facts

Two homogeneous theories which agree in genus zero, one of them semisimple, are actions on one
topological theory.  Genus zero makes the first difference of the two `R`-matrices diagonal and
homogeneity makes it zero, so the matrices and with them the classes are equal.

## Main results

* `StableMappingClass.Recon.omega_eq_of_facts`: the classes agree in every genus.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (H : IntersectionFacts M) {η : LinearMap.BilinForm ℂ V}
  {hη : η.Nondegenerate} {R : RMatrix η}

include H

omit [FiniteDimensional ℂ V] in
/-- A translate is unique on stable spaces. -/
theorem IntersectionFacts.translation_unique {T : ℕ → V} {ω Θ Θ' : M.ClassFamily V}
    (hΘ : M.IsTranslation T ω Θ) (hΘ' : M.IsTranslation T ω Θ') {g n : ℕ} (h : 2 < 2 * g + n) :
    Θ g n = Θ' g n :=
  FurtherNotions.GiventalAction.translation_unique h (fun _ _ _ _ => H.pushforward_unique) hΘ hΘ'

/-- An action is unique and sees the family on stable spaces alone. -/
theorem IntersectionFacts.action_unique {Θ Θ' Ω Ω' : M.ClassFamily V}
    (hΩ : M.IsRMatrixAction hη R Θ Ω) (hΩ' : M.IsRMatrixAction hη R Θ' Ω')
    (hΘ : ∀ g n, 2 < 2 * g + n → Θ g n = Θ' g n) {g n : ℕ} (h : 2 < 2 * g + n) :
    Ω g n = Ω' g n := funext fun v => by
  obtain ⟨β, hβ, e⟩ := hΩ g n h v _ (Module.finBasis ℂ V)
  obtain ⟨β', hβ', e'⟩ := hΩ' g n h v _ (Module.finBasis ℂ V)
  rw [e, e']
  refine Finset.sum_congr rfl fun Γ _ => ?_
  have ht : M.graphTerm hη R (Module.finBasis ℂ V) Θ Γ v =
      M.graphTerm hη R (Module.finBasis ℂ V) Θ' Γ v := by
    simp only [graphTerm, fun w => hΘ (Γ.genus w) (Γ.valence w) (Γ.two_lt_valence w)]
  rw [IsPushforward.unique (H.eq_zero_of_integral_mul g n h) (hβ Γ) (ht ▸ hβ' Γ)]

/-- **Givental's conjecture from the facts.** -/
theorem omega_eq_of_facts (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
    (hS : StrataFacts M)
    (hcoef : ∀ N, ∃ (G : ℕ) (z : ℂ) (φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ),
      IsStableCoefficient M G z N φ)
    (hrec : ∀ X : UnitalCohFT M V, X.IsSemisimple → ∃ (R : RMatrix X.pairing)
      (Θ : M.ClassFamily V),
      M.IsTranslation (R.translationCoeff X.unit) (fun g n => ⇑(X.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction X.pairing_nondegenerate R Θ (fun g n => ⇑(X.omega g n)))
    {F F' : UnitalCohFT M V} {μ : Module.End ℂ V} {d : ℂ} {r : V}
    (hp : F'.pairing = F.pairing) (hu : F'.unit = F.unit)
    (hd : F.IsHomogeneous μ d r) (hd' : F'.IsHomogeneous μ d r) (hs : F.IsSemisimple)
    (h0 : ∀ n, 3 ≤ n → F.omega 0 n = F'.omega 0 n) (g n : ℕ) (h : 2 < 2 * g + n) :
    F.omega g n = F'.omega g n := by
  have h3 := h0 3 le_rfl
  obtain ⟨R, R', Θ, Θ', hΘ, hΩ, hΘ', hΩ'⟩ := exists_action_of_agree H hs hp hu h3 hrec
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hs
  obtain ⟨pt⟩ := H.nonempty_zero_three
  have := H.subsingleton_zero_three
  have hR : R = R' := by
    refine rMatrix_ext_invCoeff fun k => ?_
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [invCoeff_zero, invCoeff_zero]
    obtain ⟨G, z, φ, hφ⟩ := hcoef (k + 1)
    have := hφ.lt
    have hG2 : 2 < 2 * G + 2 := by omega
    exact hφ.coord_invCoeff_eq H hM hF hG hS pt f hΘ hΩ (pullback_sectionMap_omega_zero f hG2 pt)
      (pullback_sectionMap_omega_one f hG2 pt) hΘ' hΩ'
      (pullback_sectionMap_omega_zero (Frame.transfer f hp hu h3) hG2 pt)
      (pullback_sectionMap_omega_one (Frame.transfer f hp hu h3) hG2 pt) hd hd' hk le_rfl ih
      fun i l hil => coord_invCoeff_sub_eq_zero H.toIntegralFacts f (H.hasTQFTValues f) R R'
        hΘ hΩ hΘ' hΩ' hk ih (integral_psiClass_zero_pow_ne_zero hM hG k) 
        (fun v => by rw [h0 (k + 3) (by omega)]) hil
  subst hR
  exact DFunLike.coe_injective
    (H.action_unique hΩ hΩ' (fun _ _ => H.translation_unique hΘ hΘ') h)

end StableMappingClass.Recon
