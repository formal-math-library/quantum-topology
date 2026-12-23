import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Square roots of characters over henselian rings

A character of a group with values in a henselian local ring in which 2 is invertible has exactly
one square root over a given square root of its residue.

## Main result

* `StatementNotions.GenusOne.existsUnique_monoidHom_sq`
-/

open IsLocalRing Polynomial

namespace StatementNotions.GenusOne

/-- **Square roots of characters** with values in a henselian ring, over square roots of their
residues. -/
theorem existsUnique_monoidHom_sq {S Γ : Type*} [CommRing S] [HenselianLocalRing S] [CommGroup Γ]
    (h2 : IsUnit (2 : S)) (c : Γ →* Sˣ) (χ₀ : Γ →* (ResidueField S)ˣ)
    (h : ∀ x, residue S (c x) = (χ₀ x : ResidueField S) ^ 2) :
    ∃! χ : Γ →* Sˣ, (∀ x, χ x ^ 2 = c x) ∧ ∀ x, residue S (χ x) = χ₀ x := by
  have h2' : (2 : ResidueField S) ≠ 0 := by
    have := (h2.map (residue S)).ne_zero
    rwa [map_ofNat] at this
  -- there is one unit over each residue
  have huniq {a b : Sˣ} (hab : a ^ 2 = b ^ 2) (h3 : residue S a = residue S b) : a = b := by
    have h4 : IsUnit (a + b : S) := by
      rw [← residue_ne_zero_iff_isUnit, map_add, h3, ← two_mul]
      exact mul_ne_zero h2' ((b.isUnit.map (residue S)).ne_zero)
    refine Units.ext (sub_eq_zero.1 (h4.mul_right_eq_zero.1 ?_))
    rw [← sq_sub_sq, sub_eq_zero]
    exact congr(($hab : S))
  have hex (x : Γ) : ∃ u : Sˣ, u ^ 2 = c x ∧ residue S u = χ₀ x := by
    obtain ⟨a₀, ha₀⟩ := residue_surjective (χ₀ x : ResidueField S)
    have h3 : IsUnit a₀ := residue_ne_zero_iff_isUnit a₀ |>.1 (ha₀ ▸ (χ₀ x).ne_zero)
    obtain ⟨a, ha, haa₀⟩ := HenselianLocalRing.is_henselian (X ^ 2 - C (c x : S))
      (monic_X_pow_sub_C _ two_ne_zero) a₀
      (by rw [← residue_eq_zero_iff]; simp [ha₀, h])
      (by simpa [one_add_one_eq_two] using h2.mul h3)
    have h4 : a ^ 2 = c x := by simpa [sub_eq_zero] using ha
    obtain ⟨u, rfl⟩ : IsUnit a := isUnit_pow_iff two_ne_zero |>.1 (h4 ▸ (c x).isUnit)
    refine ⟨u, Units.ext h4, ?_⟩
    rwa [← ha₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  choose f hf hf' using hex
  refine ⟨⟨⟨f, ?_⟩, fun x y ↦ ?_⟩, ⟨hf, hf'⟩, fun χ hχ ↦ MonoidHom.ext fun x ↦ ?_⟩
  · exact huniq (by rw [hf, map_one, one_pow]) (by rw [hf', map_one]; simp)
  · exact huniq (by rw [hf, map_mul, mul_pow, hf, hf]) (by simp [hf'])
  · exact huniq ((hχ.1 x).trans (hf x).symm) ((hχ.2 x).trans (hf' x).symm)

end StatementNotions.GenusOne
