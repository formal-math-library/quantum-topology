import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Bracket
import Canon.Other.Proofs.Lemmas.Algebra.Derivation.Deformation
import Mathlib.Algebra.DualNumber

/-!
# The bracket of threaded curves in a first order deformation

Let a skew-commuting triple be deformed to first order in its parameter `ζ`, an `N`-th root of
unity, with `T_N` of its first element central at `ζ`. The commutator with that element, divided by
the infinitesimal, sends `T_N` of the second element to `2N²/ζ` times the difference of `T_N` of
the two elements that complete the first two to a triple.
-/

noncomputable section

namespace Canon.IsSkewCommTriple

open Polynomial

variable {Ah A : Type*} [Ring Ah] [Algebra (DualNumber ℂ) Ah] [Ring A] [Algebra ℂ A]
  {π : Ah →+* A} {u : (DualNumber ℂ)ˣ} {ζ : ℂˣ} {a b c : Ah}

/-- The twisted sequences reduce to those downstairs. -/
lemma map_pairs (hπ : ∀ (r : DualNumber ℂ) x, π (r • x) = r.fst • π x)
    (hu : (u : DualNumber ℂ).fst = ζ) (a b c : Ah) (k : ℕ) :
    upPair ζ (π a) (π b) (π c) k = Prod.map π π (upPair u a b c k) ∧
      downPair ζ (π a) (π b) (π c) k = Prod.map π π (downPair u a b c k) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor <;>
      simp [upPair, downPair, ih.1, ih.2, Prod.map, hπ, hu, TrivSqZeroExt.fst_pow]

/-- The reduction of a deformed triple is a triple. -/
lemma map_of_fst (h : IsSkewCommTriple u a b c)
    (hπ : ∀ (r : DualNumber ℂ) x, π (r • x) = r.fst • π x) (hu : (u : DualNumber ℂ).fst = ζ) :
    IsSkewCommTriple ζ (π a) (π b) (π c) := by
  have hinv : ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ).fst = ((ζ⁻¹ : ℂˣ) : ℂ) := by
    have h0 := congrArg TrivSqZeroExt.fst u.mul_inv
    rw [TrivSqZeroExt.fst_mul, hu, TrivSqZeroExt.fst_one] at h0
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h0
  refine ⟨?_, ?_, ?_⟩
  · simpa [hπ, hu, hinv, TrivSqZeroExt.fst_pow] using congrArg π h.ab_rel
  · simpa [hπ, hu, hinv, TrivSqZeroExt.fst_pow] using congrArg π h.bc_rel
  · simpa [hπ, hu, hinv, TrivSqZeroExt.fst_pow] using congrArg π h.ca_rel

/-- The commutator with the threaded first element sends the threaded second element to the
difference of the two threaded third elements. -/
theorem derivation_aeval_chebyshev (h : IsSkewCommTriple u a b c)
    (hext : IsFirstOrderExtension π (algebraMap (DualNumber ℂ) Ah DualNumber.eps))
    (hπ : ∀ (r : DualNumber ℂ) x, π (r • x) = r.fst • π x) (hu : (u : DualNumber ℂ).fst = ζ)
    (hu1 : (u : DualNumber ℂ).snd = 1) {N : ℕ} (hN : 0 < N)
    (hζ : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N) (hζN : (ζ : ℂ) ^ N = 1)
    (hz : ∀ x, Commute (π (aeval a (Chebyshev.C (DualNumber ℂ) (N : ℤ)))) x) :
    hext.derivation hz (aeval (π b) (Chebyshev.C ℂ (N : ℤ))) =
      (2 * (N : ℂ) ^ 2 / ζ) • (aeval (π c) (Chebyshev.C ℂ (N : ℤ)) -
        aeval ((ζ : ℂ) • (π a * π b) - (ζ : ℂ) ^ 2 • π c) (Chebyshev.C ℂ (N : ℤ))) := by
  set d : ℂ := 2 * N / ζ with hd
  have hscal : ∀ r : ℂ, hext.derivation hz (algebraMap ℂ A r) = 0 := fun r => by
    have e : π (algebraMap (DualNumber ℂ) Ah (TrivSqZeroExt.inl r)) = algebraMap ℂ A r := by
      rw [Algebra.algebraMap_eq_smul_one, hπ, map_one, TrivSqZeroExt.fst_inl,
        ← Algebra.algebraMap_eq_smul_one]
    rw [← e]
    exact hext.derivation_map_eq_zero hz (Algebra.commutes _ _).symm
  -- the derivative of the second element
  have hinv : ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ).fst = (ζ : ℂ)⁻¹ ∧
      ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ).snd = -((ζ : ℂ)⁻¹ * (ζ : ℂ)⁻¹) := by
    have h0 := congrArg TrivSqZeroExt.fst u.mul_inv
    have h1 := congrArg TrivSqZeroExt.snd u.mul_inv
    simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one,
      TrivSqZeroExt.snd_one, hu, hu1, one_mul] at h0 h1
    have hζ0 : (ζ : ℂ) ≠ 0 := ζ.ne_zero
    have hf := eq_inv_of_mul_eq_one_right h0
    refine ⟨hf, ?_⟩
    rw [hf] at h1
    field_simp at h1 ⊢
    linear_combination h1
  have hdiff : (u : DualNumber ℂ) ^ N - ((u⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) ^ N =
      DualNumber.eps * TrivSqZeroExt.inl d := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : (ζ : ℂ) ^ m = (ζ : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζN])
    ext
    · simp [TrivSqZeroExt.fst_pow, hu, hinv.1, inv_pow, hζN]
    · simp [TrivSqZeroExt.snd_pow, hu, hu1, hinv.1, hinv.2, inv_pow, hm, d]
      field_simp
      ring
  set δ := twistDifference ζ N (π a) (π b) (π c) with hδ
  have hb : hext.derivation hz (π b) = d • δ := by
    obtain ⟨h1, h2⟩ := h.aeval_chebyshev_mul_eq N
    rw [hext.derivation_map hz (w := (TrivSqZeroExt.inl d : DualNumber ℂ) •
      ((upPair u a b c N).1 - (downPair u a b c N).1)), hπ, map_sub, TrivSqZeroExt.fst_inl, hδ,
      twistDifference, (map_pairs hπ hu a b c N).1, (map_pairs hπ hu a b c N).2]
    · rfl
    · rw [h1, h2, ← Algebra.smul_def]
      match_scalars
      · linear_combination hdiff
      · linear_combination -hdiff
  have key := snd_aeval_twistDifference (B := A) (a := π a) (b := π b) (c := π c)
    (h.map_of_fst hπ hu) hN hζ hζN
  have hd0 : d ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hN.ne')) ζ.ne_zero
  set D : A →+ A := AddMonoidHom.mk' (fun x => d⁻¹ • hext.derivation hz x)
    (fun x y => by rw [map_add, smul_add]) with hD
  have hDapply : ∀ x, D x = d⁻¹ • hext.derivation hz x := fun _ => rfl
  have := map_aeval_eq_snd_of_leibniz D
    (fun x y => by
      simp only [hDapply, hext.derivation_mul hz, smul_add, smul_mul_assoc, mul_smul_comm])
    (fun r => by rw [hDapply, hscal, smul_zero]) (π b) (Chebyshev.C ℂ (N : ℤ))
  rw [hDapply, hDapply, hb, inv_smul_smul₀ hd0, key, inv_smul_eq_iff₀ hd0, smul_smul] at this
  rw [this, hd]
  congr 1
  ring

end Canon.IsSkewCommTriple

end
