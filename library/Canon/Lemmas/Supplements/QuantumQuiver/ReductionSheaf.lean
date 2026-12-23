/-
The sheaf of reduced algebras on a multiplicative quiver variety and its fractions.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralLocalization
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralSheaf

/-!
# The sheaf of reduced algebras through its fractions

The sections over a basic open set are an algebra over `ℂ`, but a sheaf is the sheaf of reduced
algebras as soon as its fractions are as they should be: a constant is a fraction with denominator
one.

* `Supplements.isFraction_algebraMap_iff`: the section which is the fraction `c / 1`.
* `Supplements.isReductionSheaf_iff_isCentralReductionSheaf`: the sheaf through its fractions.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry QuantumGroup ShortProofs.QuiverReduction

namespace Supplements

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
  {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

/-- A section is the fraction `c / 1` exactly if it is the constant `c`. -/
theorem isFraction_algebraMap_iff {m : ℕ} {f : (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m}
    {s : QuantumGlModuleAlgebra.Sections hℓ hℓ1 hq ξ θ f} {c : ℂ} :
    s.IsFraction (locusFrobenius Q d hℓ hℓ1 hq (algebraMap ℂ _ c)) 0 ↔ s = algebraMap ℂ _ c := by
  have h : (algebraMap ℂ (QuantumGlModuleAlgebra.Sections hℓ hℓ1 hq ξ θ f) c).IsFraction
      (locusFrobenius Q d hℓ hℓ1 hq (algebraMap ℂ _ c)) 0 := by
    refine Eq.symm ?_
    rw [fractionClass_eq, AlgHom.commutes, frac_zero, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
    rfl
  exact ⟨fun hs => Subtype.ext (MulOpposite.unop_injective (end_ext (hs.trans h.symm))),
    fun e => e ▸ h⟩

/-- **The sheaf of reduced algebras is the one whose fractions are those of quantum Frobenius.** -/
theorem isReductionSheaf_iff_isCentralReductionSheaf
    {A : TopCat.Sheaf RingCat (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ)}
    {ι : (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A}
    {Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hFr : ∀ z a, Fr z * a = a * Fr z} {hi : Function.Injective Fr}
    {hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi}
    {hS : ∀ m, ∀ z ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m,
      Fr z ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m} :
    IsReductionSheaf hμ hS A ι ↔ Fr = locusFrobenius Q d hℓ hℓ1 hq ∧
      IsCentralReductionSheaf hℓ hℓ1 hq ξ (FramedLocusRing.action Q d)
        (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ hFr A ι := by
  refine and_congr_right fun e => ?_
  subst e
  exact and_congr_right fun _ => exists_congr fun _ => ⟨And.right, fun h =>
    ⟨fun m hm f _ => isFraction_algebraMap_iff.1 (h.1 m hm f 0 _), h⟩⟩

end Supplements

end
