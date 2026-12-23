import Canon.Lemmas.RingTheory.Filtered.Inequality
import Canon.Lemmas.RingTheory.Filtered.RegularDual

/-!
# The dual of a module over a filtered ring with regular symbols

Let the ring of symbols be regular and let the weak inequality with bound `n` hold on the
opposite side. The dual of a filtered free resolution then has no homology beyond place `n`. If
all primes in the support of the symbols of the module have height at least `n`, it has none below
`n` either, and the support of the symbols of the remaining homology lies in that of the module.
-/

namespace FilteredAlgebra.SymbolRing

open Matrix

variable {D S : Type*} [Ring D] [CommRing S] [IsNoetherianRing S] (F : SymbolRing D S) {n : ℕ}

/-- The dual complex is exact beyond place `n`. -/
theorem ker_dualDifferential_le_of_le (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (t : Stage D) {i : ℕ} (hi : n ≤ i) :
    LinearMap.ker (F.dualDifferential t (i + 1)).vecMulLinear ≤
      LinearMap.range (F.dualDifferential t i).vecMulLinear := by
  refine ker_le_range_of_forall_isExactAtPrime weak (F.isFilteredMatrix_dualDifferential t i)
    (F.isFilteredMatrix_dualDifferential t (i + 1)) (F.dualDifferential_mul t i) fun q hq hqn => ?_
  have := hreg q
  rw [F.symbolMatrix_dualDifferential, F.symbolMatrix_dualDifferential]
  exact isExactAtPrime_of_height_lt (rk := fun k => (F.stage t k).rank)
    (F.range_symbolDifferential_succ t) (hqn.trans_lt (Nat.cast_lt.2 (by omega)))

/-- A module all of whose support has height at least `n` has no dual homology below place `n`:
the first dual map is injective and the following ones are exact. -/
theorem ker_dualDifferential_le_of_lt (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (t : Stage D) (hsupp : ∀ P : Ideal S, P.IsPrime →
      Module.annihilator S ((Fin t.rank → S) ⧸ F.symbolSpan t.shift t.sub) ≤ P → n ≤ P.height) :
    (0 < n → LinearMap.ker (F.dualDifferential t 0).vecMulLinear = ⊥) ∧
      ∀ i, i + 1 < n → LinearMap.ker (F.dualDifferential t (i + 1)).vecMulLinear ≤
        LinearMap.range (F.dualDifferential t i).vecMulLinear := by
  have hann := F.annihilator_symbolDifferential_zero t
  have key : ∀ q : Ideal S, q.IsPrime → q.height ≤ n →
      (0 < n → IsExactAtPrime q (0 : Matrix (Fin 0) (Fin (F.stage t 0).rank) S)
        (F.symbolDifferential t 0)ᵀ) ∧
      ∀ i, i + 1 < n →
        IsExactAtPrime q (F.symbolDifferential t i)ᵀ (F.symbolDifferential t (i + 1))ᵀ := by
    intro q hq hqn
    have := hreg q
    by_cases hle : Module.annihilator S ((Fin (F.stage t 0).rank → S) ⧸
        LinearMap.range (F.symbolDifferential t 0).vecMulLinear) ≤ q
    · have hqh : q.height = n := le_antisymm hqn (hsupp q hq (hann ▸ hle))
      obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hle
      have hpp : p.IsPrime := hp.1.1
      have hpeq : p = q := by
        rcases eq_or_lt_of_le hpq with h | h
        · exact h
        · exact absurd ((Ideal.height_strict_mono_of_isPrime h).trans_le hqn)
            (not_lt.2 (hsupp p hpp (hann ▸ hp.1.2)))
      subst hpeq
      obtain ⟨h0, hbelow, -⟩ := isExactAtPrime_of_mem_minimalPrimes
        (rk := fun k => (F.stage t k).rank) (F.range_symbolDifferential_succ t) hp
      exact ⟨fun hn => h0 (hqh ▸ Nat.cast_pos.2 hn),
        fun i hi => hbelow i (hqh ▸ Nat.cast_lt.2 hi)⟩
    · obtain ⟨s, hs, hsq⟩ := SetLike.not_le_iff_exists.1 hle
      obtain ⟨h0, h1⟩ := isExactAtPrime_of_smul_eq_zero (rk := fun k => (F.stage t k).rank)
        (F.range_symbolDifferential_succ t) hsq hs
      exact ⟨fun _ => h0, fun i _ => h1 i⟩
  refine ⟨fun hn => le_bot_iff.1 ?_, fun i hi => ?_⟩
  · refine (ker_le_range_of_forall_isExactAtPrime weak
      (F.op.isFilteredMatrix_zero_fin (fun _ => 0) _) (F.isFilteredMatrix_dualDifferential t 0)
      (Matrix.zero_mul _) fun q hq hqn => ?_).trans ?_
    · rw [F.op.symbolMatrix_zero_fin, F.symbolMatrix_dualDifferential]
      exact (key q hq hqn).1 hn
    · rintro _ ⟨x, rfl⟩
      simp
  · refine ker_le_range_of_forall_isExactAtPrime weak (F.isFilteredMatrix_dualDifferential t i)
      (F.isFilteredMatrix_dualDifferential t (i + 1)) (F.dualDifferential_mul t i)
      fun q hq hqn => ?_
    rw [F.symbolMatrix_dualDifferential, F.symbolMatrix_dualDifferential]
    exact (key q hq hqn).2 i hi

/-- The support of the symbols of the dual homology lies in that of the module. -/
theorem annihilator_le_of_dual_homology (t : Stage D) (i : ℕ) {m : ℕ} {z : Fin m → ℤ}
    {Z : Matrix (Fin m) (Fin (F.stage t (i + 1)).rank) Dᵐᵒᵖ}
    (hZ : F.op.IsSymbolBasis (F.dualShift t (i + 1))
      (LinearMap.ker (F.dualDifferential t (i + 1)).vecMulLinear) z Z)
    {q : Ideal S} [q.IsPrime] (hle : Module.annihilator S ((Fin m → S) ⧸ F.op.symbolSpan z
      ((LinearMap.range (F.dualDifferential t i).vecMulLinear).comap Z.vecMulLinear)) ≤ q) :
    Module.annihilator S ((Fin t.rank → S) ⧸ F.symbolSpan t.shift t.sub) ≤ q := by
  intro s hs
  by_contra hsq
  rw [← F.annihilator_symbolDifferential_zero t] at hs
  refine not_isExactAtPrime_of_annihilator_le (F.isFilteredMatrix_dualDifferential t i)
    (F.isFilteredMatrix_dualDifferential t (i + 1)) (F.dualDifferential_mul t i) hZ hle ?_
  rw [F.symbolMatrix_dualDifferential, F.symbolMatrix_dualDifferential]
  exact (isExactAtPrime_of_smul_eq_zero (rk := fun k => (F.stage t k).rank)
    (F.range_symbolDifferential_succ t) hsq hs).2 i

end FilteredAlgebra.SymbolRing
