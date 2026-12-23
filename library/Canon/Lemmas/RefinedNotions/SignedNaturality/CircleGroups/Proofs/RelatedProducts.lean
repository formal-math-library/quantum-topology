/-
Products of hat tops when two of the three families of circles are related.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CircleChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps

/-!
# Products with hat tops of related families

Let two of three families of circles be related by isotopies and handleslides.  Their hat tops make
isomorphisms between the signed groups of the two other pairs, so their products with hat tops are
hat tops, for the absolute signs.

## Main results

* `RefinedNotions.SignedNaturality.hasTopProducts_twist_iff`: twisted signs.
* `RefinedNotions.SignedNaturality.hasTopProducts_of_upper`,
  `RefinedNotions.SignedNaturality.hasTopProducts_of_lower`: two related upper or lower families.
-/

open HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {m : Fin D.k}
  {Δ : MultiAnalyticData D}

/-- Products of hat tops for twisted signs. -/
theorem hasTopProducts_twist_iff {σ : SignRule D.Surface D.d} {W : C(D.Surface, Circle)}
    {A : Set (Fin D.d → Circle → D.Surface)} {a b c : Fin N} (h : D.curve a ∈ A ↔ D.curve b ∈ A)
    (h' : D.curve a ∈ A ↔ D.curve c ∈ A) :
    (σ.twist (classTwist W A)).HasTopProducts Δ m a b c ↔ σ.HasTopProducts Δ m a b c := by
  constructor <;> intro H J K hab hbc hac h₁ h₂ h₃ hK t u ht hu
  · have := H h₁ h₂ h₃ hK ((isHatTop_twist_iff h).2 ht)
      ((isHatTop_twist_iff (h.symm.trans h')).2 hu)
    rw [product_twist_eq h h'] at this
    exact (isHatTop_twist_iff h').1 this
  · rw [product_twist_eq h h']
    exact (isHatTop_twist_iff h').2 (H h₁ h₂ h₃ hK ((isHatTop_twist_iff h).1 ht)
      ((isHatTop_twist_iff (h.symm.trans h')).1 hu))

variable {T T' : Set (Fin N)} {i j l : Fin N}
  (H : IsSideSetting D m .minus T T' (torsionGenerators D m)) (hone : HasOneTorsionClass D m i l)
include H hone

/-- **Products with hat tops of two related upper families.** -/
theorem hasTopProducts_of_upper (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (hjl : j ≠ l) :
    (absoluteRule _ _).HasTopProducts Δ m i j l := by
  have H' := (H.of_minus .hat).halfUpper hi
  rw [← hasTopProducts_twist_iff (W := 1) (A := ∅) (a := i) (b := j) (c := l) .rfl .rfl]
  exact SignRule.hasTopProducts_upper (isLawful_twist_absoluteRule _ m) H.upper
    (hij := H.ne i hi j hj) (hjl := hjl) (hil := H.ne i hi l hl) hj hl
    (isUpperCorner H' Δ hj hl hjl) hone fun hP hR _ hφ =>
      isIso_upper (fun _ _ _ _ => .rfl) H' hj hl (H.matches_upper hi hj hl hjl)
        (H.matches_upper hi hl hj hjl.symm) hP hR hφ

/-- **Products with hat tops of two related lower families.** -/
theorem hasTopProducts_of_lower (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (hij : i ≠ j) :
    (absoluteRule _ _).HasTopProducts Δ m i j l := by
  have H' := (H.of_minus .hat).halfLower hl
  rw [← hasTopProducts_twist_iff (W := 1) (A := ∅) (a := i) (b := j) (c := l) .rfl .rfl]
  exact SignRule.hasTopProducts_lower (isLawful_twist_absoluteRule _ m) H.lower (hij := hij)
    (hjl := H.ne j hj l hl) (hil := H.ne i hi l hl) hi hj (isLowerCorner H' Δ hi hj hij) hone
    fun hQ hR _ hφ => isIso_lower (fun _ _ _ _ => .rfl) H' hj hi
      (H.matches_lower hj hi hl hij.symm) (H.matches_lower hi hj hl hij) hQ hR hφ

end RefinedNotions.SignedNaturality
