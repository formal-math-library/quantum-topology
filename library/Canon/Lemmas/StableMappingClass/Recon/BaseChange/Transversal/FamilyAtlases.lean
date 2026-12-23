/-
Atlases of all the spaces of Deligne–Mumford data, and of their pairs.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationPairs

/-!
# Atlases in all types

Homeomorphisms which turn the maps of the data into gluings of curves come with atlases of all
the spaces, which admit the charts with families and have the integrals of the data.  The pair of
two spaces then has an atlas in any dimension equal to the sum, with the integral over the pair.

## Main definitions

* `StableMappingClass.Recon.FamilyAtlases M e`: the atlases.
* `StableMappingClass.Recon.FamilyAtlases.pairChart`: the charts of a pair.

## Main results

* `exists_familyAtlases`.
* `FamilyAtlases.isAtlas_pairChart`, `integral_pairChart`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) [∀ g n, T2Space (M.space g n)]
  [∀ g n, CompactSpace (M.space g n)] (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)

/-- **Atlases of all the spaces**, with all charts with families and the integrals of the data. -/
structure FamilyAtlases where
  /-- The weights. -/
  weight : ∀ g n, M.space g n → ℕ
  /-- The charts. -/
  chart : ∀ g n, M.space g n → OrbifoldChart (3 * g + n - 3) (M.space g n)
  /-- They are atlases. -/
  isAtlas : ∀ g n, IsOrbifoldAtlas (weight g n) (chart g n)
  /-- Their integrals are those of the data. -/
  integral_eq : ∀ g n, 2 < 2 * g + n → (isAtlas g n).integral = M.integral g n
  /-- Charts with families are charts of them. -/
  isChartOf : ∀ g n, 2 < 2 * g + n →
    ∀ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n), IsFamilyChart c →
      (c.mapHomeomorph (e g n).symm).IsChartOf (weight g n) (chart g n)

/-- Homeomorphisms compatible with the gluings have such atlases. -/
theorem exists_familyAtlases (hM : M.IsDeligneMumford) :
    ∃ e, IsGluingHomeomorph M e ∧ Nonempty (FamilyAtlases M e) := by
  obtain ⟨e, he, hA⟩ := exists_isGluingHomeomorph_atlases hM
  have key : ∀ g n, ∃ (w : M.space g n → ℕ)
      (c : M.space g n → OrbifoldChart (3 * g + n - 3) (M.space g n)) (h : IsOrbifoldAtlas w c),
      2 < 2 * g + n → h.integral = M.integral g n ∧
        ∀ c', IsFamilyChart c' → (c'.mapHomeomorph (e g n).symm).IsChartOf w c := fun g n => by
    by_cases hs : 2 < 2 * g + n
    · obtain ⟨_, _, _, w, c, h, hi, hc⟩ := hA g n _ hs rfl
      exact ⟨w, c, h, fun _ => ⟨hi, hc⟩⟩
    · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hs)
      have := (e g n).toEquiv.isEmpty
      exact ⟨isEmptyElim, isEmptyElim, ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩,
        fun h => absurd h hs⟩
  choose w c h hh using key
  exact ⟨e, he, ⟨⟨w, c, h, fun g n hs => (hh g n hs).1, fun g n hs => (hh g n hs).2⟩⟩⟩

variable {M e} (A : FamilyAtlases M e) {g₁ n₁ g₂ n₂ m : ℕ}
  (hd : 3 * g₁ + n₁ - 3 + (3 * g₂ + n₂ - 3) = m)

namespace FamilyAtlases

/-- The weight of a pair. -/
def pairWeight (g₁ n₁ g₂ n₂ : ℕ) (z : M.space g₁ n₁ × M.space g₂ n₂) : ℕ :=
  A.weight g₁ n₁ z.1 * A.weight g₂ n₂ z.2

/-- The charts of a pair, in a dimension equal to the sum. -/
def pairChart (z : M.space g₁ n₁ × M.space g₂ n₂) :
    OrbifoldChart m (M.space g₁ n₁ × M.space g₂ n₂) :=
  hd ▸ (A.chart g₁ n₁ z.1).prod (A.chart g₂ n₂ z.2)

/-- They are an atlas. -/
theorem isAtlas_pairChart : IsOrbifoldAtlas (A.pairWeight g₁ n₁ g₂ n₂) (A.pairChart hd) := by
  subst hd
  exact (A.isAtlas g₁ n₁).prod (A.isAtlas g₂ n₂)

/-- Its integral is the integral over the pair. -/
theorem integral_pairChart (hM : M.IsDeligneMumford) (h₁ : 2 < 2 * g₁ + n₁)
    (h₂ : 2 < 2 * g₂ + n₂) :
    (A.isAtlas_pairChart hd).integral = pairIntegral M g₁ n₁ g₂ n₂ := by
  subst hd
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  exact integral_prod_eq_pairIntegral hM h₁ (A.integral_eq g₁ n₁ h₁) (A.integral_eq g₂ n₂ h₂)

end FamilyAtlases

end StableMappingClass.Recon
