/-
Lemmas only: the morphisms of hat tops of an exchange, for all data and over all marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.SignedExchanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SurfaceTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CornerHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.MovedLabels

/-!
# Morphisms of exchanges for all data

Three families of circles are given, and for all data a small translate of the second one makes a
signed exchange.  If the second and the third family have an integral top, then hat tops make unique
morphisms of the regular paths of the two other pairs over every marked surface, and these commute
with the changes of paths.

## Main results

* `RefinedNotions.SignedNaturality.image_markedPoint_labelGenerators`: the generators with one label.
* `RefinedNotions.SignedNaturality.HasIntegralTop.hasHatTop_sideRule`: hat tops over marked surfaces.
* `RefinedNotions.SignedNaturality.hasChangedHoms_of_hasTranslate`: the morphisms.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality Bruschlinsky
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **The generators with one label** over a marked surface. -/
theorem image_markedPoint_labelGenerators {N : ℕ} {M : MultiDiagram N} (m : Fin M.k) {i j : Fin N}
    (hij : i ≠ j) (X : MarkedSurface M.Surface) (κ : H1 M.Surface) :
    markedPoint M X i j '' labelGenerators M m κ i j =
      labelGenerators (markedMulti M X) m ((pullbackEquiv X.map.toHomeomorph).symm κ) i j :=
  ext fun y => by
    obtain ⟨x, rfl⟩ := (markedPoint M X i j).surjective y
    rw [(markedPoint M X i j).injective.mem_set_image, markedPoint_mem_labelGenerators_iff hij]
    exact iff_of_eq (congrArg (x ∈ labelGenerators M m · i j)
      ((pullbackEquiv X.map.toHomeomorph).apply_symm_apply κ).symm)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Integral tops** are hat tops of all regular paths over all marked surfaces, when both families
count or none of them does. -/
theorem HasIntegralTop.hasHatTop_sideRule {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {i j : Fin N}
    {hij : i ≠ j} {f : Flavour} (hk : M.k = 1)
    (hS : IsDiscSetting (M.pair i j hij) f (torsionGenerators M m i j))
    (ht : HasIntegralTop (M.pair i j hij) m) (W : C(M.Surface, Circle)) {T : Set (Fin N)}
    (hT : i ∈ T ↔ j ∈ T) {X : MarkedSurface M.Surface} {Δ : MultiAnalyticData (markedMulti M X)}
    {P : (markedMulti M X).PathOn} (hP : Δ.IsRegularPath 3 i j hij P) :
    SignRule.HasHatTop (D := markedMulti M X) (sideRule W T X) m i j P := by
  obtain ⟨Δ₀, rfl⟩ := exists_markedMultiData_eq X Δ
  obtain ⟨θ, h₁, h₂⟩ := ht.hasHatTop (E := M.pair i j hij) hk hS
    ⟨Δ₀.pairData i j hij, lowPathOf _ hP⟩
  exact ⟨θ, (isHatTop_twist_iff ((injective_curve _).mem_set_image.trans
    (hT.trans (injective_curve _).mem_set_image.symm))).2 ⟨h₁, h₂⟩⟩

/-- **The morphisms of hat tops** of three families with translates. -/
theorem hasChangedHoms_of_hasTranslate {M : MultiDiagram 3} {m : Fin M.k}
    {S₁ : Set (M.Generator 0 1)} {S₂ : Set (M.Generator 0 2)} {W : C(M.Surface, Circle)}
    {A : Set (Fin M.d → Circle → M.Surface)} (hA : ∀ a, a ≠ M.curve 0 → a ∉ A)
    (hc : IsUpperCorner M m S₁ S₂) (H : ∀ Δ, HasTranslate m Δ S₁ S₂) {h01 : (0 : Fin 3) ≠ 1}
    {h12 : (1 : Fin 3) ≠ 2} {h02 : (0 : Fin 3) ≠ 2}
    (ht : ∀ (Δ : MultiAnalyticData M) {Q : M.PathOn}, Δ.IsRegularPath 3 1 2 h12 Q →
      ((absoluteRule _ _).twist (classTwist W A)).HasHatTop m 1 2 Q) :
    HasChangedHoms (classTwist W A) m h01 h12 h02 S₁ S₂ where
  corner := hc
  hasHatTop := ht
  eq Δ _ _ hP hR φ φ' hφ hφ' := by
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ h12
    exact (H Δ).eq hA hP hR hQ (ht Δ hQ) hc hφ hφ'
  change_comp {Δ} _ _ _ hP hP' hR _ _ _ hψ hφ hφ' := by
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ h12
    exact (H Δ).change_comp hA hP hP' hR hQ (ht Δ hQ) hψ hφ hφ'

end RefinedNotions.SignedNaturality
