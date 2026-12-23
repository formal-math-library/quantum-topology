/-
Changes of circles have inverses when a small translate is present.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PartnerTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses

/-!
# There and back beside a small translate

Let one of two related families of circles be a small translate of a third one.  The morphisms of
hat tops from this family to the other and back are inverse to each other, since both composites
with the isomorphism of the translate are morphisms of hat tops.

## Main results

* `RefinedNotions.SignedNaturality.comp_eq_id_upper_of_isTranslatePair`: changes of the upper circles.
* `RefinedNotions.SignedNaturality.comp_eq_id_lower_of_isTranslatePair`: changes of the lower circles.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (topPoint)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N} {T : Set (Fin N)}
  [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The top point of a small translate is a torsion generator. -/
theorem exists_torsion_of_isTranslatePair (Δ : MultiAnalyticData D) (m : Fin D.k) (hk : D.k = 1)
    (hjl : j ≠ l) {S : Set (D.Generator i j)} {S' : Set (D.Generator i l)}
    (h : IsTranslatePair S S') : ∃ G v v', IsWaveTranslate D G v v' i j l ∧
      ∃ θ : torsionGenerators D m j l, θ.1.1 = SymmetricProductSpace.mk (topPoint G v v') ∧
        MatchesAlong θ.1 S S' := by
  obtain ⟨G, v, v', W, θ, hθ, hSS⟩ := h
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  exact ⟨G, v, v', W, ⟨θ, mem_torsionGenerators_of_isTopGenerator
    (isTopGenerator_single_of_isWaveTranslate Δ hjl W hk hQ hθ m) (θ, ⟨0, mem_Iic.2 le_rfl⟩)
      (by simp)⟩, hθ, hSS⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The domains of discs of the further family and a related one make antichains. -/
theorem isDiscSetting_of_isHalfSetting {f : Flavour} {S : ∀ b : Fin N, Set (D.Generator i b)}
    (H : IsHalfSetting D m f i T S) {a : Fin N} (ha : a ∈ T) :
    IsDiscSetting (D.pair i a (H.ne a ha)) f (S a) :=
  isDiscSetting_of_hasDomainGuard _ (H.closed a ha _) (H.guard a ha) (H.strong · a ha)

variable {Δ : MultiAnalyticData D} {χ : ClassCharacter D.Surface D.d}
  {S : ∀ b : Fin N, Set (D.Generator i b)} (H : IsHalfSetting D m .hat i T S)
  (hT : HasTops ((absoluteRule _ _).twist χ) Δ m T) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T)
  {hij : i ≠ j} {hil : i ≠ l} {hjl : j ≠ l} (hol : o ≠ l)
  (h₁ : ∀ y ∈ torsionGenerators D m j l, MatchesAlong y (S j) (S l))
  (h₂ : ∀ y ∈ torsionGenerators D m l j, MatchesAlong y (S l) (S j)) {P R : D.PathOn}
include H hT hj hl ho hol h₁ h₂

/-- **Changes of the upper circles** there and back. -/
theorem comp_eq_id_upper_of_isTranslatePair (hoj : o ≠ j) (W : IsTranslatePair (S o) (S j))
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (((absoluteRule _ _).twist χ).pathComplex m P (S j)).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R (S l)).group}
    {ψ : (((absoluteRule _ _).twist χ).pathComplex m R (S l)).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m P (S j)).group}
    (hφ : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl P R φ)
    (hψ : ((absoluteRule _ _).twist χ).IsUpperHom Δ m hjl.symm R P ψ) : φ ≫ ψ = 𝟙 _ := by
  have hσ := isLawful_twist_absoluteRule χ m
  have hS := isDiscSetting_of_isHalfSetting H hj
  have Hj := isUpperCorner H Δ ho hj hoj
  have Hl := isUpperCorner H Δ ho hl hol
  obtain ⟨G, v, v', W, θ, hθ, hSS⟩ := exists_torsion_of_isTranslatePair Δ m H.one hoj W
  obtain ⟨V, P₀, e, hV, hP₀, he, _⟩ :=
    exists_isIso_isUpperHom Δ χ W hθ hSS Hj fun Q hQ => hT.hasHatTop ho hj hQ
  obtain ⟨κ, hκ⟩ := exists_isPathChange H.one hS χ m hP₀ hP
  have := hκ.isIso H.one hS
  replace he := he.comp_change Hj.product hV hκ
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hol
  obtain ⟨ξ, hξ⟩ := SignRule.exists_isUpperHom hσ Hl hV hR hQ (hT.hasHatTop ho hl hQ)
  rw [← cancel_epi (e ≫ κ), ← Category.assoc, Category.comp_id,
    he.comp_eq hσ (isRectangleSetting_upper H ho hj hl hoj hjl hol (.inr h₁)) Hl
      (hT.hasTopProducts ho hj hl hoj hjl hol) hV hP hR hφ hξ]
  exact hξ.comp_eq hσ (isRectangleSetting_upper H ho hl hj hol hjl.symm hoj (.inr h₂)) Hj
    (hT.hasTopProducts ho hl hj hol hjl.symm hoj) hV hR hP hψ he

/-- **Changes of the lower circles** there and back. -/
theorem comp_eq_id_lower_of_isTranslatePair (hjo : j ≠ o) (W : IsTranslatePair (S j) (S o))
    (hP : Δ.IsRegularPath 3 j i hij.symm P) (hR : Δ.IsRegularPath 3 l i hil.symm R)
    {φ : (((absoluteRule _ _).twist χ).pathComplex m P (swapSet (S j))).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m R (swapSet (S l))).group}
    {ψ : (((absoluteRule _ _).twist χ).pathComplex m R (swapSet (S l))).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m P (swapSet (S j))).group}
    (hφ : ((absoluteRule _ _).twist χ).IsLowerHom Δ m hjl.symm P R φ)
    (hψ : ((absoluteRule _ _).twist χ).IsLowerHom Δ m hjl R P ψ) : φ ≫ ψ = 𝟙 _ := by
  have hσ := isLawful_twist_absoluteRule χ m
  have hS := (isDiscSetting_of_isHalfSetting H hj).swap
  have Hj := isLowerCorner H Δ hj ho hjo
  have Hl := isLowerCorner H Δ hl ho hol.symm
  obtain ⟨G, v, v', W, θ, hθ, hSS⟩ := exists_torsion_of_isTranslatePair Δ m H.one hjo W
  obtain ⟨V, P₀, e, hV, hP₀, he, _⟩ := exists_isIso_isLowerHom (S₂ := swapSet (S o))
    (S₃ := swapSet (S j)) Δ χ W hθ hSS Hj fun Q hQ => hT.hasHatTop hj ho hQ
  obtain ⟨κ, hκ⟩ := exists_isPathChange H.one hS χ m hP₀ hP
  have := hκ.isIso H.one hS
  replace he := he.comp_change Hj.product hV hκ
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hol.symm
  obtain ⟨ξ, hξ⟩ := SignRule.exists_isLowerHom hσ Hl hV hR hQ (hT.hasHatTop hl ho hQ)
  rw [← cancel_epi (e ≫ κ), ← Category.assoc, Category.comp_id,
    he.comp_eq hσ (isRectangleSetting_lower H hl hj ho hjl.symm hjo hol.symm (.inl h₂))
      (isProductSetting_torsionGenerators H.one Δ H.side hl hj ho hjl.symm hjo hol.symm) Hl
      (hT.hasTopProducts hl hj ho hjl.symm hjo hol.symm) hV hP hR hφ hξ]
  exact hξ.comp_eq hσ (isRectangleSetting_lower H hj hl ho hjl hol.symm hjo (.inl h₁))
    (isProductSetting_torsionGenerators H.one Δ H.side hj hl ho hjl hol.symm hjo) Hj
    (hT.hasTopProducts hj hl ho hjl hol.symm hjo) hV hR hP hψ he

end RefinedNotions.SignedNaturality
