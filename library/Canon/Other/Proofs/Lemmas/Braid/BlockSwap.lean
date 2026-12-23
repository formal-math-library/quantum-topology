import Canon.Other.Proofs.Lemmas.Braid.Garside.HalfTwistPerm
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.Word.ShiftPerm
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Compose
import Mathlib.Tactic.Group

/-!
# Exchanging two blocks of strands

The half twist of all the strands after the half twists of two blocks carries the blocks past one
another without turning them over. So two braids side by side are conjugate to the same braids in
the other order, the numbers at the positions going along.

## Main results

* `Canon.BraidGroup.exists_blockSwap`
-/

noncomputable section

namespace Canon.BraidGroup

variable {N m k : ℕ}

/-- Conjugation by the half twist mirrors a generator. -/
theorem inv_halfTwist_mul_σ_mul (i : Fin (N - 1)) :
    (halfTwist N)⁻¹ * σ i * halfTwist N = σ i.rev := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, halfTwist_mul_σ, Fin.rev_rev]

/-- The braid `x` on the first `m` and `y` on the last `k` of `m + k` positions is conjugate to
`y` on the first `k` and `x` on the last `m`, by a braid that carries each position to the one it
replaces. -/
theorem exists_blockSwap (hN : m + k = N) :
    ∃ g : BraidGroup N,
      (∀ (p : Fin k), (toPerm g ⟨p, by omega⟩ : ℕ) = m + p) ∧
      (∀ (q : Fin m), (toPerm g ⟨k + q, by omega⟩ : ℕ) = q) ∧
      ∀ (x : BraidGroup m) (y : BraidGroup k),
        g⁻¹ * (inclusion (by omega) x * shift m (by omega) y) * g =
          inclusion (by omega) y * shift k (by omega) x := by
  subst hN
  set D : BraidGroup (m + k) :=
    inclusion (by omega) (halfTwist k) * shift k (by omega) (halfTwist m) with hD
  set g := halfTwist (m + k) * D with hg
  have hcomm : ∀ (a : BraidGroup k) (b : BraidGroup m),
      Commute (inclusion (show k ≤ m + k by omega) a) (shift k (by omega) b) := fun a b =>
    commute_inclusion_shift le_rfl _ _ a b
  have hfix : ∀ p : Fin (m + k), (p : ℕ) < k → toPerm (shift k (show k + m ≤ m + k by omega)
      (halfTwist m)) p = p := fun p hp => by
    rw [toPerm_shift]
    exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ p fun ⟨q, hq⟩ => by
      rw [Fin.ext_iff, val_shiftPlace] at hq
      omega
  refine ⟨g, fun p => ?_, fun q => ?_, fun x y => ?_⟩
  · have hp : toPerm (inclusion (show k ≤ m + k by omega) (halfTwist k)) ⟨p, by omega⟩ =
        ⟨k - 1 - p, by omega⟩ := by
      refine ((toPerm_inclusion_apply _ (halfTwist k)).1 p).trans (Fin.ext ?_)
      rw [Fin.val_castLE, toPerm_halfTwist, Fin.val_rev]
      dsimp only
      omega
    simp only [hg, hD, map_mul, Equiv.Perm.mul_apply]
    rw [hfix ⟨p, by omega⟩ p.isLt, hp, toPerm_halfTwist, Fin.val_rev]
    dsimp only
    omega
  · have hq : toPerm (shift k (show k + m ≤ m + k by omega) (halfTwist m)) ⟨k + q, by omega⟩ =
        ⟨k + (m - 1 - q), by omega⟩ := by
      rw [toPerm_shift, show (⟨k + (q : ℕ), _⟩ : Fin (m + k)) =
        shiftPlace k (show k + m ≤ m + k by omega) q from Fin.ext (val_shiftPlace _ _).symm,
        Equiv.Perm.viaEmbedding_apply, Fin.ext_iff, val_shiftPlace, toPerm_halfTwist,
        Fin.val_rev]
      dsimp only
      omega
    simp only [hg, hD, map_mul, Equiv.Perm.mul_apply]
    rw [hq, (toPerm_inclusion_apply _ (halfTwist k)).2 _ (by dsimp only; omega), toPerm_halfTwist,
      Fin.val_rev]
    dsimp only
    omega
  · have hinc : ∀ x : BraidGroup m, g⁻¹ * inclusion (show m ≤ m + k by omega) x * g =
        shift k (show k + m ≤ m + k by omega) x := by
      suffices (MulAut.conj g⁻¹).toMonoidHom.comp (inclusion (show m ≤ m + k by omega)) =
          shift k (show k + m ≤ m + k by omega) from fun x => by
        simpa using DFunLike.congr_fun this x
      refine hom_ext fun i => ?_
      simp only [MonoidHom.comp_apply, inclusion_σ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv, hg, mul_inv_rev, mul_assoc]
      rw [← mul_assoc (halfTwist (m + k))⁻¹, ← mul_assoc _ (halfTwist (m + k)),
        inv_halfTwist_mul_σ_mul]
      have hσ : σ (Fin.rev (⟨i, by omega⟩ : Fin (m + k - 1))) =
          shift k (show k + m ≤ m + k by omega) (σ i.rev) := by
        rw [shift_σ]
        congr 1
        ext
        simp only [Fin.val_rev]
        omega
      rw [hσ, hD, mul_inv_rev, mul_assoc, ← mul_assoc (shift k _ (σ i.rev)),
        ← (hcomm _ _).eq, mul_assoc, inv_mul_cancel_left, ← map_mul, ← map_inv, ← map_mul,
        ← mul_assoc, inv_halfTwist_mul_σ_mul, Fin.rev_rev]
    have hsh : ∀ y : BraidGroup k, g⁻¹ * shift m (show m + k ≤ m + k by omega) y * g =
        inclusion (show k ≤ m + k by omega) y := by
      suffices (MulAut.conj g⁻¹).toMonoidHom.comp (shift m (show m + k ≤ m + k by omega)) =
          inclusion (show k ≤ m + k by omega) from fun y => by
        simpa using DFunLike.congr_fun this y
      refine hom_ext fun i => ?_
      simp only [MonoidHom.comp_apply, shift_σ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv, hg, mul_inv_rev, mul_assoc]
      rw [← mul_assoc (halfTwist (m + k))⁻¹, ← mul_assoc _ (halfTwist (m + k)),
        inv_halfTwist_mul_σ_mul]
      have hσ : σ (Fin.rev (⟨m + i, by omega⟩ : Fin (m + k - 1))) =
          inclusion (show k ≤ m + k by omega) (σ i.rev) := by
        rw [inclusion_σ]
        congr 1
        ext
        simp only [Fin.val_rev]
        omega
      rw [hσ, hD, (hcomm _ _).eq, mul_inv_rev, mul_assoc, ← mul_assoc (inclusion _ (σ i.rev)),
        (hcomm _ _).eq, mul_assoc, inv_mul_cancel_left, ← map_mul, ← map_inv, ← map_mul,
        ← mul_assoc, inv_halfTwist_mul_σ_mul, Fin.rev_rev]
    calc g⁻¹ * (inclusion (by omega) x * shift m (by omega) y) * g
        = (g⁻¹ * inclusion (show m ≤ m + k by omega) x * g) *
            (g⁻¹ * shift m (show m + k ≤ m + k by omega) y * g) := by group
      _ = _ := by rw [hinc, hsh, ← (hcomm y x).eq]

end Canon.BraidGroup
