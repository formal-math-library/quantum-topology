/-
Hat tops of related families of circles, and their products.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist

/-!
# Hat tops of related families

Let each two of some families of circles have a hat top for all regular paths, and let products of
these hat tops be hat tops.  Then the same is true for the signs twisted by a map of the surface to
the circle, if all these families count or none of them.

## Main definitions

* `RefinedNotions.SignedNaturality.HasTops`: hat tops and their products.

## Main results

* `RefinedNotions.SignedNaturality.HasTops.twist`: twisted signs.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k} {a b c : Fin N}
  {W : C(D.Surface, Circle)} {A : Set (Fin D.d → Circle → D.Surface)}

/-- The signs of discs between families that both count or both do not. -/
theorem differential_twist_eq (h : D.curve a ∈ A ↔ D.curve b ∈ A) (P : D.PathOn)
    (S : Set (D.Generator a b)) :
    (σ.twist (classTwist W A)).differential m P S = σ.differential m P S :=
  congrArg matrixMap (funext₂ fun _ _ => finsum_congr fun t =>
    (congrArg (fun s : ℤˣ => (s : ℤ) * σ.disc t.1)
      (disc_classTwist_eq_one h t.1.1.1)).trans (one_mul _))

/-- The signs of triangles between families that all count or all do not. -/
theorem product_twist_eq (h : D.curve a ∈ A ↔ D.curve b ∈ A) (h' : D.curve a ∈ A ↔ D.curve c ∈ A)
    (K : D.FamilyOn) (S₁ : Set (D.Generator a b)) (S₂ : Set (D.Generator b c))
    (S : Set (D.Generator a c)) :
    (σ.twist (classTwist W A)).product m K S₁ S₂ S = σ.product m K S₁ S₂ S :=
  congrArg productMap (funext fun _ => funext₂ fun _ _ => finsum_congr fun t =>
    (congrArg (fun s : ℤˣ => (s : ℤ) * σ.triangle t.1)
      (triangle_classTwist_eq_one h h' t.1.1.1)).trans (one_mul _))

/-- Hat tops for twisted signs. -/
theorem isHatTop_twist_iff (h : D.curve a ∈ A ↔ D.curve b ∈ A) {P : D.PathOn}
    {θ : torsionGenerators D m a b →₀ ℤ} :
    (σ.twist (classTwist W A)).IsHatTop m P θ ↔ σ.IsHatTop m P θ := by
  have e := differential_twist_eq (σ := σ) (m := m) (W := W) h P (torsionGenerators D m a b)
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, e ▸ h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, e.symm ▸ h₂⟩⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- All regular paths of two of the families in `T` have a hat top, and products of hat tops of
these families are hat tops. -/
structure HasTops (σ : SignRule D.Surface D.d) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (T : Set (Fin N)) : Prop where
  /-- The hat tops. -/
  hasHatTop {a b : Fin N} (ha : a ∈ T) (hb : b ∈ T) {hab : a ≠ b} {P : D.PathOn} :
    Δ.IsRegularPath 3 a b hab P → σ.HasHatTop m a b P
  /-- Their products. -/
  hasTopProducts {a b c : Fin N} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : σ.HasTopProducts Δ m a b c

/-- **Hat tops for twisted signs**, when all the families count or none of them. -/
theorem HasTops.twist {Δ : MultiAnalyticData D} {T : Set (Fin N)} (h : HasTops σ Δ m T)
    (W : C(D.Surface, Circle)) (hA : ∀ a ∈ T, ∀ b ∈ T, D.curve a ∈ A ↔ D.curve b ∈ A) :
    HasTops (σ.twist (classTwist W A)) Δ m T where
  hasHatTop ha hb _ _ hP :=
    (h.hasHatTop ha hb hP).imp fun _ => (isHatTop_twist_iff (hA _ ha _ hb)).2
  hasTopProducts ha hb hc hab hbc hac _ _ _ _ _ h₁ h₂ h₃ hK t u ht hu := by
    rw [product_twist_eq (hA _ ha _ hb) (hA _ ha _ hc)]
    exact (isHatTop_twist_iff (hA _ ha _ hc)).2 (h.hasTopProducts ha hb hc hab hbc hac h₁ h₂ h₃ hK
      ((isHatTop_twist_iff (hA _ ha _ hb)).1 ht) ((isHatTop_twist_iff (hA _ hb _ hc)).1 hu))

end RefinedNotions.SignedNaturality
