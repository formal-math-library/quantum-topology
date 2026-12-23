/-
Sums over the characters of three closed manifolds whose splittings differ in one slope.
-/
import Canon.Lemmas.Walker.CorrectionSum.Order
import Canon.Lemmas.Walker.CorrectionSum.Sum

/-!
# Sums over the characters of three slopes

Let `σ` and `τ` be slopes on the handle `j` of a Heegaard splitting, and keep the first handlebody
and the slopes on the other handles.  The characters of the closed manifold with the slope `σ + τ`
slide to those with the slopes `σ` and `τ`.  This file compares sums over the three sets of
characters.

## Main result

* `ComparisonTheorems.Walker.finsum_slopeCharacters_add`
-/

open Casson.IsCassonOrientation Function Set

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ} {j : Fin g}

/-- The characters with the slope `c` on the handle `j` among those that are `1` on the curves of
the other handles. -/
theorem slopeCharacters_update (c : ℤ × ℤ) : slopeCharacters u (update s j c) =
    Subtype.val '' {χ : handleCharacters u s j |
      (slopeValue j c).comp (Subgroup.subtype _) χ = 1} := by
  ext χ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨χ, mem_handleCharacters.2 ⟨h1, fun i hi => ?_⟩⟩, ?_, rfl⟩
    · simpa [hi] using h2 i
    · simpa using h2 j
  · rintro ⟨⟨χ, hχ⟩, h2, rfl⟩
    obtain ⟨h1, h3⟩ := mem_handleCharacters.1 hχ
    refine ⟨h1, fun i => ?_⟩
    rcases eq_or_ne i j with rfl | hi
    · simpa using h2
    · simpa [hi] using h3 i hi

/-- A sum over the characters with the slope `c` on the handle `j`. -/
theorem finsum_slopeCharacters_update {M : Type*} [AddCommMonoid M] (c : ℤ × ℤ)
    (f : (FreeGroup (Fin (2 * g)) →* Circle) → M) :
    ∑ᶠ χ ∈ slopeCharacters u (update s j c), f χ =
      ∑ᶠ χ ∈ {χ : handleCharacters u s j |
        (slopeValue j c).comp (Subgroup.subtype _) χ = 1}, f χ := by
  rw [slopeCharacters_update, finsum_mem_image Subtype.val_injective.injOn]

/-- The number of characters with the slope `c` on the handle `j`, as that of a kernel. -/
theorem natCard_ker_slopeValue (hu : Surjective (FreeGroup.lift u)) {c : ℤ × ℤ}
    (hc : 0 < slopeDet u (update s j c)) :
    (Nat.card ((slopeValue j c).comp (handleCharacters u s j).subtype).ker : ℤ) =
      slopeDet u (update s j c) := by
  rw [← Int.natAbs_of_nonneg hc.le, ← natCard_slopeCharacters hu hc.ne', slopeCharacters_update,
    Nat.card_image_of_injective Subtype.val_injective]
  rfl

/-- **Sums over the characters of three closed manifolds** whose splittings have the slopes `σ`, `τ`
and `σ + τ` on the handle `j` and agree on the other handles.  Functions of the characters that
differ by the area swept by the slide have sums that differ by a multiple of the difference of the
orders of the homology groups. -/
theorem finsum_slopeCharacters_add (hu : Surjective (FreeGroup.lift u)) {σ τ : ℤ × ℤ} {p q : ℝ}
    (hσ : 0 < slopeDet u (update s j σ)) (hτ : 0 < slopeDet u (update s j τ))
    (hp : slopeDet u (update s j σ) = p) (hq : slopeDet u (update s j τ) = q)
    {ε : FreeGroup (Fin (2 * g)) →* Circle} (hε : ε ∈ handleCharacters u s j) (hε2 : ε * ε = 1)
    (hεσ : slopeValue j σ ε = -1) {κ : ℝ} {f k l : (FreeGroup (Fin (2 * g)) →* Circle) → ℝ}
    (hf : ∀ χ ∈ slopeCharacters u (update s j (σ + τ)), f χ⁻¹ = f χ)
    (hk : ∀ χ ∈ slopeCharacters u (update s j τ), k χ⁻¹ = k χ)
    (hl : ∀ χ ∈ slopeCharacters u (update s j σ), l χ⁻¹ = l χ)
    (hfk : ∀ χ ∈ slopeCharacters u (update s j (σ + τ)), ∀ y, turn (slopeValue j σ χ) = y →
      0 ≤ y → y < q / (2 * (p + q)) →
      k (χ * character ((y / q) • handleLine u s j)) = f χ + κ * y ^ 2 * ((p + q) / q))
    (hfl : ∀ χ ∈ slopeCharacters u (update s j (σ + τ)), ∀ y, turn (slopeValue j σ χ) = y →
      q / (2 * (p + q)) < y →
      l (χ * character (((1 / 2 - y) / p) • handleLine u s j) * ε) =
        f χ - κ * (1 / 2 - y) ^ 2 * ((p + q) / p))
    (hv : ∀ χ ∈ slopeCharacters u (update s j (σ + τ)),
      turn (slopeValue j σ χ) = q / (2 * (p + q)) →
      k (χ * character ((1 / (2 * (p + q))) • handleLine u s j)) +
          l (χ * character ((1 / (2 * (p + q))) • handleLine u s j) * ε) =
        2 * f χ + κ * (q - p) / (4 * (p + q))) :
    ∑ᶠ χ ∈ slopeCharacters u (update s j τ), k χ + ∑ᶠ χ ∈ slopeCharacters u (update s j σ), l χ =
      ∑ᶠ χ ∈ slopeCharacters u (update s j (σ + τ)), f χ + κ * (q - p) / 12 := by
  have hS := slideData_handle hσ hτ (ε := ⟨ε, hε⟩) (Subtype.ext hε2) hεσ
  rw [hp, hq] at hS
  have nσ := natCard_ker_slopeValue hu hσ
  have nτ := natCard_ker_slopeValue hu hτ
  have : Finite ((slopeValue j σ).comp (handleCharacters u s j).subtype).ker :=
    Nat.finite_of_card_ne_zero (by omega)
  have : Finite ((slopeValue j τ).comp (handleCharacters u s j).subtype).ker :=
    Nat.finite_of_card_ne_zero (by omega)
  have hmem : ∀ c, ∀ χ : handleCharacters u s j, slopeValue j c χ = 1 →
      χ.1 ∈ slopeCharacters u (update s j c) := fun c χ hχ => by
    rw [slopeCharacters_update]
    exact ⟨χ, hχ, rfl⟩
  have hadd : ∀ χ, slopeValue j (σ + τ) χ = slopeValue j σ χ * slopeValue j τ χ := fun χ => by
    rw [slopeValue_add, MonoidHom.mul_apply]
  have key := hS.finsum_add_finsum_eq (f := fun χ => f χ) (g := fun χ => k χ) (k := fun χ => l χ) κ
    (fun χ hχ => hf χ (hmem _ χ ((hadd χ).trans hχ))) (fun χ hχ => hk χ (hmem _ χ hχ))
    (fun χ hχ => hl χ (hmem _ χ hχ))
    (fun χ hχ => hfk χ (hmem _ χ ((hadd χ).trans hχ)) _ rfl)
    (fun χ hχ => hfl χ (hmem _ χ ((hadd χ).trans hχ)) _ rfl)
    fun χ hχ => hv χ (hmem _ χ ((hadd χ).trans hχ))
  rw [finsum_slopeCharacters_update, finsum_slopeCharacters_update, finsum_slopeCharacters_update,
    slopeValue_add, ← hp, ← hq, ← nσ, ← nτ]
  exact_mod_cast key

end ComparisonTheorems.Walker

end
