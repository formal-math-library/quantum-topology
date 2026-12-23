/-
Changes of paths for smaller data and for some of the families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PathChanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.SmallerData

/-!
# Changes of paths for smaller data and for some families

The changes of paths are such changes for data with a smaller open set about the diagonal, and for
the multi-diagram of some of the families of circles.

## Main results

* `RefinedNotions.SignedNaturality.IsPathChange.of_subset`: smaller data.
* `RefinedNotions.SignedNaturality.IsPathChange.face`: some of the families.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.IsPathChange

variable {N n : ℕ} {D : MultiDiagram N} {χ : ClassCharacter D.Surface D.d}
  {Δ Δ' : MultiAnalyticData D} {m : Fin D.k} {P Q : D.PathOn} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Changes of paths, for smaller data. -/
theorem of_subset (hg : Δ'.metric = Δ.metric) (hV : Δ'.nearDiagonal ⊆ Δ.nearDiagonal)
    {i j : Fin N} {hij : i ≠ j} {S : Set (D.Generator i j)}
    {φ : (((absoluteRule _ _).twist χ).pathComplex m P S).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m Q S).group}
    (hφ : IsPathChange χ Δ m hij P Q φ) : IsPathChange χ Δ' m hij P Q φ := by
  obtain ⟨K, hK, h, rfl⟩ := hφ
  have hpath : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ'.nearDiagonal Δ'.metric
      (K t) := fun t => hg ▸ FarFloer.Sutured.isNearlySymmetricPathFor_mono
    Δ'.data_conditions.2.1 hV (hK.isPath t)
  exact ⟨K, ⟨isRegularPath_of_subset hg hV hK.bot, isRegularPath_of_subset hg hV hK.top, hK.joins,
    hpath, hK.regular⟩, h, rfl⟩

/-- Changes of paths, for some families. -/
theorem face {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n) {a b : Fin n}
    {hab : a ≠ b} {S : Set (D.Generator (e a) (e b))}
    {φ : (((absoluteRule _ _).twist χ).pathComplex m P S).group ⟶
      (((absoluteRule _ _).twist χ).pathComplex m Q S).group}
    (hφ : IsPathChange χ Δ m (he.ne hab) P Q φ) :
    IsPathChange (D := D.face e he hn) (i := a) (j := b) χ (Δ.face e he hn) m hab P Q φ := by
  obtain ⟨K, hK, h, rfl⟩ := hφ
  exact ⟨K, ⟨(isRegularPath_face he hn hab).2 hK.bot, (isRegularPath_face he hn hab).2 hK.top,
    hK.joins, hK.isPath, hK.regular⟩, h, rfl⟩

end RefinedNotions.SignedNaturality.IsPathChange
