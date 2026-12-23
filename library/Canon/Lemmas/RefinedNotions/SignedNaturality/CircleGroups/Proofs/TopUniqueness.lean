/-
Lemmas only: changes of the first path of the morphisms of hat tops.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PathChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity

/-!
# Two first paths of the morphisms of hat tops

The morphisms of a hat top in the second corner are composed with an epimorphism of this kind.  The
composites are morphisms of a hat top again, and these are determined by their paths.  So the
morphisms of two first paths differ by the change of the path.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsUpperHom.change_comp`: two first paths.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ : MultiAnalyticData D} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
  {S₃ : Set (D.Generator i o)} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o}
  (H : IsRectangleSetting D S₁ (torsionGenerators D m j l) (torsionGenerators D m l o) S₂
    (torsionGenerators D m j o) S₃) (H₃ : IsUpperCorner D m S₁ S₃) {P R R' V Q : D.PathOn}
  (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
  (hV : Δ.IsRegularPath 3 i o H₃.product.ne.2.2 V) (hQ : Δ.IsRegularPath 3 j o hjo Q)
include H H₃ hP hR hV hQ

/-- **Morphisms of two first paths** differ by the change of the path. -/
theorem IsUpperHom.change_comp {χ : ClassCharacter D.Surface D.d} {f₁ f₂ f₃ : Flavour}
    (H₂ : IsProductSetting D m f₁ f₂ f₃ S₁ (torsionGenerators D m j l) S₂)
    (hR' : Δ.IsRegularPath 3 i l hil R')
    (hT : ((absoluteRule _ _).twist χ).HasTopProducts Δ m j l o)
    (htop : ((absoluteRule _ _).twist χ).HasHatTop m j o Q)
    {ω : (((absoluteRule _ _).twist χ).pathComplex m P S₁).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R S₂).group} [Epi ω]
    (hω : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R ω)
    {ψ : (((absoluteRule _ _).twist χ).pathComplex m R S₂).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R' S₂).group} (hψ : IsPathChange χ Δ m hil R R' ψ)
    {φ : (((absoluteRule _ _).twist χ).pathComplex m R S₂).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m V S₃).group}
    {φ' : (((absoluteRule _ _).twist χ).pathComplex m R' S₂).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m V S₃).group}
    (hφ : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hlo R V φ)
    (hφ' : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hlo R' V φ') : ψ ≫ φ' = φ := by
  have hσ := isLawful_twist_absoluteRule χ m
  obtain ⟨ξ, hξ⟩ := exists_isUpperHom hσ H₃ hP hV hQ htop
  refine (cancel_epi ω).1 ((Category.assoc _ _ _).symm.trans ?_)
  exact ((hω.comp_change H₂ hP hψ).comp_eq hσ H H₃ hT hP hR' hV hφ' hξ).trans
    (hω.comp_eq hσ H H₃ hT hP hR hV hφ hξ).symm

end RefinedNotions.SignedNaturality.SignRule
