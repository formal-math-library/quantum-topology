/-
The iterated expectation of a tower reached by its generators is symmetric.
-/
import Canon.Lemmas.BMW.MinusTraceComm
import Canon.Lemmas.KazhdanWenzl.BCD.TowerKernel

/-!
# Symmetry of the iterated expectation

* `StatementNotions.trace_mul_comm_of_surjective`: if the bottom level of a tower is the field and
  the generators reach every level, then `a * b` and `b * a` have the same iterated expectation
  onto the bottom level.
-/

namespace StatementNotions

open TubaWenzl
open BWMAlgebra (gLast eLast)

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

/-- The iterated expectation of one is a power of the loop value. -/
theorem trace_one : ∀ n, T.trace n 1 = P.d ^ n • 1
  | 0 => by
    rw [pow_zero, one_smul]
    rfl
  | n + 1 => by
    change T.trace n (T.cond n 1) = _
    rw [← map_one (T.incl n), T.cond_incl, map_smul, trace_one n, smul_smul, pow_succ']

/-- The iterated expectations of the crossings and of the cups over caps. -/
theorem trace_gAt_eAt : ∀ n i, i + 2 ≤ n →
    T.trace n (T.gAt n i) = ((P.r : k) * P.d ^ (n - 1)) • 1 ∧
      T.trace n (T.eAt n i) = P.d ^ (n - 1) • 1
  | 0, _, h => by omega
  | 1, _, h => by omega
  | n + 2, i, h => by
    change T.trace (n + 1) (T.cond (n + 1) _) = _ ∧ T.trace (n + 1) (T.cond (n + 1) _) = _
    by_cases hi : i = n
    · subst hi
      rw [T.gAt_last, T.eAt_last, T.cond_g, T.cond_e, map_smul, trace_one, smul_smul]
      exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := trace_gAt_eAt (n + 1) i (by omega)
      rw [T.coe_gAt_succ (by omega), T.eAt_succ (by omega), T.cond_incl, T.cond_incl, map_smul,
        map_smul, h1, h2, smul_smul, smul_smul]
      simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, pow_succ', mul_left_comm,
        and_self]

/-- **Symmetry of the iterated expectation.** If the bottom level of a tower is the field and the
generators reach every level, the two products of two elements have the same iterated
expectation. -/
theorem trace_mul_comm_of_surjective (h0 : Function.Bijective (algebraMap k (A 0)))
    (hgen : ∀ n, Function.Surjective (T.genHom n)) (n : ℕ) (a b : A n) :
    T.trace n (a * b) = T.trace n (b * a) := by
  let φ : A 0 →ₗ[k] k := (LinearEquiv.ofBijective (Algebra.linearMap k (A 0)) h0).symm.toLinearMap
  have hφ : ∀ c : k, φ (c • 1) = c := fun c => by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective (Algebra.linearMap k (A 0)) h0) c
  have hφi : Function.Injective φ :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (A 0)) h0).symm.injective
  let tr : ∀ n, BWMAlgebra k P.r P.d (-P.eta) n →ₗ[k] k := fun n =>
    (P.d ^ n)⁻¹ • (φ ∘ₗ T.trace n ∘ₗ (T.genHom n).toLinearMap)
  have htr : ∀ n x, tr n x = (P.d ^ n)⁻¹ * φ (T.trace n (T.genHom n x)) := fun n x => rfl
  have hd := fun n => pow_ne_zero n P.d_ne
  have hsucc : ∀ n, 0 < n → P.d * P.d ^ (n - 1) = P.d ^ n := fun n hn => by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have key : BWMAlgebra.MarkovRules ((P.r : k) * P.d⁻¹) P.d⁻¹ tr := by
    refine ⟨fun n => ?_, fun n i => ?_, fun n i => ?_, fun n x y χ hχ => ?_, rfl, ?_⟩
    · rw [htr, map_one, trace_one, hφ, inv_mul_cancel₀ (hd n)]
    · have hi : (i : ℕ) + 2 ≤ n := by omega
      rw [htr, T.genHom_g, (trace_gAt_eAt T _ i hi).1, hφ, ← hsucc n (by omega)]
      field_simp [hd (n - 1), P.d_ne]
    · have hi : (i : ℕ) + 2 ≤ n := by omega
      rw [htr, T.genHom_e, (trace_gAt_eAt T _ i hi).2, hφ, ← hsucc n (by omega)]
      field_simp [hd (n - 1), P.d_ne]
    · obtain ⟨c, hc⟩ : ∃ c : k, T.cond (n + 1) (T.genHom (n + 2) χ) = c • 1 := by
        rcases hχ with rfl | rfl | rfl
        · exact ⟨P.r, by rw [T.genHom_gLast, T.cond_g]⟩
        · exact ⟨1, by rw [T.genHom_eLast, T.cond_e, one_smul]⟩
        · exact ⟨P.d, by rw [map_one, ← map_one (T.incl (n + 1)), T.cond_incl]⟩
      have h1 : T.trace (n + 2) (T.genHom (n + 2) χ) = (c * P.d ^ (n + 1)) • 1 := by
        change T.trace (n + 1) (T.cond (n + 1) _) = _
        rw [hc, map_smul, trace_one, smul_smul]
      have h2 : T.trace (n + 2) (T.genHom (n + 2) (BWMAlgebra.ι x * χ * BWMAlgebra.ι y)) =
          c • T.trace (n + 1) (T.genHom (n + 1) (x * y)) := by
        change T.trace (n + 1) (T.cond (n + 1) _) = _
        rw [map_mul (T.genHom _), map_mul (T.genHom _), T.genHom_incl, T.genHom_incl,
          T.cond_mul_right, T.cond_mul_left, hc, mul_smul_comm, mul_one, smul_mul_assoc, map_smul,
          ← map_mul (T.genHom _)]
      rw [htr, htr, htr, h1, h2, hφ, map_smul, smul_eq_mul]
      field_simp [hd (n + 1), hd (n + 2)]
    · rw [mul_inv_cancel₀ P.d_ne, sub_self, mul_zero]
  obtain ⟨x, rfl⟩ := hgen n a
  obtain ⟨y, rfl⟩ := hgen n b
  have h := key.tr_mul_comm n x y
  rw [htr, htr, map_mul (T.genHom n), map_mul (T.genHom n)] at h
  exact hφi (mul_left_cancel₀ (inv_ne_zero (hd n)) h)

end StatementNotions
