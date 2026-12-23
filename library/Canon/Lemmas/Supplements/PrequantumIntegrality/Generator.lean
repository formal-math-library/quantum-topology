/-
The ample generator among the line bundles over the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Existence
import Canon.Lemmas.Supplements.PrequantumIntegrality.ChernForm

/-!
# The ample generator

Over the moduli space of flat `SU(n)`-connections there is a line bundle with the Chern form
`(2n / gcd(n, d)) ω`, and the Chern forms of the line bundles with a connection that are multiples
of `ω` are the integral multiples of this one.

## Main results

* `Supplements.hasChernForm_of_isAmpleGenerator`: the Chern form of an ample generator.
* `Supplements.isAmpleGenerator_of_hasChernForm`: the line bundles with this Chern form are ample
  generators.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold

noncomputable section

namespace Supplements

variable {g n : ℕ} {d : ZMod n} {L : ModuliLineBundle g n d}

/-- In rank one the symplectic form is zero, so that all its multiples are equal. -/
theorem ModuliLineBundle.HasChernForm.of_eq_one {s : ℝ} (h : L.HasChernForm s) (hn : n = 1)
    (s' : ℝ) : L.HasChernForm s' := by
  subst hn
  have : IsEmpty (Fin (moduliDim g 1)) := by
    rw [moduliDim, one_pow, Nat.sub_self, zero_mul, mul_zero]
    infer_instance
  have h0 : ∀ (B : EuclideanSpace ℝ (Fin (moduliDim g 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g 1)) →L[ℝ] ℝ) v w, B v w = 0 := fun B v w => by
    rw [Subsingleton.elim v 0, map_zero, zero_apply]
  exact fun X Y hX hY p => (h X Y hX hY p).trans (congrArg (-(2 * Real.pi) * ·)
    ((mul_eq_zero_of_right s (h0 _ _ _)).trans (mul_eq_zero_of_right s' (h0 _ _ _)).symm))

/-- The number `2n / gcd(n, d)` is positive. -/
theorem two_mul_ampleMultiple_pos [NeZero n] (d : ZMod n) : (0 : ℝ) < 2 * ampleMultiple n d := by
  have h : 0 < ampleMultiple n d := Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos n))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
  positivity

/-- **An ample generator has the Chern form** `(2n / gcd(n, d)) ω`. -/
theorem hasChernForm_of_isAmpleGenerator
    (h : ∃ r : ℝ, 0 < r ∧ L.HasChernForm r ∧
      ∀ L : ModuliLineBundle g n d, (∃ s : ℝ, L.HasChernForm s) →
        ∃ k : ℤ, L.HasChernForm (k * r)) :
    L.HasChernForm (2 * ampleMultiple n d) := by
  have := L.toNeZero
  obtain ⟨r, hr, hL, hk⟩ := h
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)).eq_or_lt with hn | hn
  · exact hL.of_eq_one hn.symm _
  obtain ⟨L', hL'⟩ := exists_hasChernForm L.two_le_genus (NeZero.ne n) d
  obtain ⟨k, hk⟩ := hk L' ⟨_, hL'⟩
  obtain ⟨m, hm⟩ := hL.exists_int hn
  have h0 := two_mul_ampleMultiple_pos d
  have h1 : (k * m : ℤ) = 1 := by
    have h2 : (k * m : ℝ) * (2 * ampleMultiple n d) = 1 * (2 * ampleMultiple n d) := by
      rw [mul_assoc, ← hm, hk.unique hL' hn, one_mul]
    exact_mod_cast mul_right_cancel₀ h0.ne' h2
  have h2 : 0 < m := by
    have h3 : (0 : ℝ) < m := pos_of_mul_pos_left (hm ▸ hr) h0.le
    exact_mod_cast h3
  obtain rfl : m = 1 := Int.eq_one_of_mul_eq_one_left h2.le h1
  rwa [hm, Int.cast_one, one_mul] at hL

/-- **The line bundles with the Chern form** `(2n / gcd(n, d)) ω` are ample generators. -/
theorem isAmpleGenerator_of_hasChernForm (h : L.HasChernForm (2 * ampleMultiple n d)) :
    ∃ r : ℝ, 0 < r ∧ L.HasChernForm r ∧
      ∀ L : ModuliLineBundle g n d, (∃ s : ℝ, L.HasChernForm s) →
        ∃ k : ℤ, L.HasChernForm (k * r) := by
  have := L.toNeZero
  refine ⟨_, two_mul_ampleMultiple_pos d, h, fun L' ⟨s, hs⟩ => ?_⟩
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)).eq_or_lt with hn | hn
  · exact ⟨0, hs.of_eq_one hn.symm _⟩
  · obtain ⟨k, rfl⟩ := hs.exists_int hn
    exact ⟨k, hs⟩

end Supplements
