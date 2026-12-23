/-
The exchange of two bundles of strands in the seminormal representation.
-/
import Canon.Combinatorics.Young.Kappa
import Canon.Lemmas.LMOV.Cable.Moves
import Canon.Lemmas.LMOV.Cable.TorusInsertion
import Canon.Lemmas.LMOV.Congruence.BlockExpectation
import Canon.Lemmas.LMOV.Congruence.CentralValue
import Canon.Lemmas.SymmetricFunction.LittlewoodRichardsonNumber
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.Lemmas.TopologicalVertex.ClosedForm

/-!
# The exchange of two bundles

The full twist of two bundles of strands is the exchange of the bundles, which crosses each of them
over the other once, times the full twists of the bundles.  A full twist acts on the block of a
diagram by a power of `s` with the sum of the contents as exponent, so on the block of `ν` the
idempotents of `λ` and `μ` on two exchanged bundles have the trace `s ^ (κ_ν - κ_λ - κ_μ)` times
the Littlewood–Richardson number.

## Main results

* `TopologicalVertex.bundleTwist_mul_lrIdem`: the full twist of two bundles.
* `TopologicalVertex.blockTrace_lrIdem_mul_exchange`: the traces of the exchange on the blocks.
-/

noncomputable section

namespace TopologicalVertex

open Braid HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open LMOV.Congruence (Hk crossHom bundleTwist)

variable {K : Type*} [Field K] {s : Kˣ} (ht : ContentRep.Admissible (s ^ 2)) {b c : ℕ}

/-- The full twist of the first `b + 1` strands on a primitive idempotent. -/
theorem crossHom_ascProd_pow_mul_slot {N : ℕ} (hN : b + 1 ≤ N) (S : Std (b + 1)) :
    (crossHom s N (Garside.ascProd (BraidGroup.σNat N) b ^ (b + 1)) : Hk s N) *
        slot _ _ N 0 (matUnit ht S S) =
      zp s (2 * contentSum S.shape) • slot _ _ N 0 (matUnit ht S S) := by
  have h0 : 0 + (b + 1) ≤ N := by omega
  rw [LMOV.Cable.crossHom_eq_smul, map_pow, toAdd_pow,
    LMOV.Cable.toAdd_exponentSum_ascProd b (by omega),
    (artinFamily_σNat N).ascProd_pow_succ_eq (by omega), map_pow,
    braidHom_halfTwist_eq_slot (Nat.lt_succ_self b) hN, slot_of_le _ _ h0, slot_of_le _ _ h0,
    ← map_pow, ← map_pow, ← map_pow, smul_mul_assoc, ← map_mul, ← map_mul,
    braidHom_halfTwist_sq_mul_matUnit ht S, map_smul, map_smul, smul_smul]
  congr 1
  rw [show zp (s ^ 2) (((b + 1).choose 2 : ℤ) + contentSum S.shape) =
    zp s (2 * (((b + 1).choose 2 : ℤ) + contentSum S.shape)) by
      rw [zp, zp, zpow_mul s, zpow_ofNat], ← zp_add]
  congr 1
  have h2 := LMOV.Cable.two_mul_choose_two (b + 1)
  push_cast at h2 ⊢
  rw [nsmul_eq_mul]
  push_cast
  linear_combination h2

/-- The idempotent of two tableaux as a product over the two bundles. -/
theorem lrIdem_eq_slot_mul_slot {k l : ℕ} (S : Std k) (S' : Std l) :
    lrIdem ht S S' =
      slot _ _ (k + l) 0 (matUnit ht S S) * slot _ _ (k + l) k (matUnit ht S' S') := by
  rw [lrIdem, LMOV.Congruence.slot_zero_eq_tower (Nat.le_add_right k l),
    slot_of_le _ _ (le_refl (k + l)), incl_refl_apply]

/-- **The full twist of two bundles** is the exchange of the bundles times the full twists of
both. -/
theorem bundleTwist_mul_lrIdem (S : Std (b + 1)) (S' : Std (c + 1)) :
    (bundleTwist s (b + 1 + (c + 1)) : Hk s (b + 1 + (c + 1))) * lrIdem ht S S' =
      zp s (2 * contentSum S.shape + 2 * contentSum S'.shape) •
        (lrIdem ht S S' * (crossHom s (b + 1 + (c + 1))
          (ArtinFamily.blockProd (BraidGroup.σNat (b + 1 + (c + 1))) (c + 1) (b + 1) *
            ArtinFamily.blockProd (BraidGroup.σNat (b + 1 + (c + 1))) (b + 1) (c + 1)) :
              Hk s (b + 1 + (c + 1)))) := by
  rw [lrIdem_eq_slot_mul_slot]
  generalize hN : b + 1 + (c + 1) = N
  set σ := BraidGroup.σNat N
  have art := artinFamily_σNat N
  have hrel := BraidGroup.σNat_rel N
  have hpow : ∀ i j : ℕ, i + 1 + (j + 1) = N → Garside.ascProd σ (N - 1) ^ (i + 1) =
      Garside.ascProd σ i ^ (i + 1) * ArtinFamily.blockProd σ (j + 1) (i + 1) := fun i j h => by
    rw [art.ascProd_pow_succ_eq (by omega), art.halfTwist_sq_mul_blockProd i (by omega),
      show j + 1 + i = N - 1 by omega]
  have hFT : (bundleTwist s N : Hk s N) =
      crossHom s N (Garside.ascProd σ b ^ (b + 1)) *
        (crossHom s N (ArtinFamily.blockProd σ (c + 1) (b + 1)) *
          (crossHom s N (Garside.ascProd σ c ^ (c + 1)) *
            crossHom s N (ArtinFamily.blockProd σ (b + 1) (c + 1)))) := by
    have hp : ∀ x : (Hk s N)ˣ, x ^ N = x ^ (b + 1) * x ^ (c + 1) := fun x => by rw [← pow_add, hN]
    rw [bundleTwist, hp, ← map_pow, ← map_pow, hpow b c hN, hpow c b (by omega), map_mul, map_mul]
    simp only [Units.val_mul, mul_assoc]
  -- the elements on the bundles pass through the crossings
  have hX : ∀ {i j : ℕ} (x : Hk s (i + 1)), i + 1 + (j + 1) = N →
      (crossHom s N (ArtinFamily.blockProd σ (i + 1) (j + 1)) : Hk s N) * slot _ _ N 0 x =
        slot _ _ N (j + 1) x * crossHom s N (ArtinFamily.blockProd σ (i + 1) (j + 1)) :=
    fun {i j} x h => LMOV.Cable.crossHom_mul_slot s _ (by omega) (by omega) (fun a ha => by
      rw [Nat.zero_add]
      exact hrel.mul_blockProd (m := i + 1) (n := j + 1) ha (by omega)) x
  have hY : ∀ {i j : ℕ} (y : Hk s (j + 1)), i + 1 + (j + 1) = N →
      (crossHom s N (ArtinFamily.blockProd σ (i + 1) (j + 1)) : Hk s N) * slot _ _ N (i + 1) y =
        slot _ _ N 0 y * crossHom s N (ArtinFamily.blockProd σ (i + 1) (j + 1)) :=
    fun {i j} y h => LMOV.Cable.crossHom_mul_slot s _ (by omega) (by omega) (fun a ha => by
      rw [Nat.zero_add]
      exact hrel.mul_blockProd' (m := i + 1) (n := j + 1) ha (by omega)) y
  set e := matUnit ht S S
  set e' := matUnit ht S' S'
  have hc1 := commute_slot (N := N) ((s ^ 2 : Kˣ) - 1 : K) ((s ^ 2 : Kˣ) : K)
    (show 0 + (b + 1) ≤ b + 1 by omega) e e'
  have hc2 := commute_slot (N := N) ((s ^ 2 : Kˣ) - 1 : K) ((s ^ 2 : Kˣ) : K)
    (show 0 + (c + 1) ≤ c + 1 by omega) e' e
  calc (bundleTwist s N : Hk s N) * (slot _ _ N 0 e * slot _ _ N (b + 1) e')
      = crossHom s N (Garside.ascProd σ b ^ (b + 1)) *
          (crossHom s N (ArtinFamily.blockProd σ (c + 1) (b + 1)) *
            ((crossHom s N (Garside.ascProd σ c ^ (c + 1)) * slot _ _ N 0 e') *
              (slot _ _ N (c + 1) e *
                crossHom s N (ArtinFamily.blockProd σ (b + 1) (c + 1))))) := by
        rw [hFT]
        simp only [mul_assoc]
        rw [← mul_assoc (_ : Hk s N) (slot _ _ N 0 e), hX e hN, mul_assoc, hY e' hN,
          ← mul_assoc (slot _ _ N (c + 1) e), hc2.symm.eq, mul_assoc]
    _ = _ := by
        have hN' : c + 1 + (b + 1) = N := by omega
        rw [crossHom_ascProd_pow_mul_slot ht (by omega) S', smul_mul_assoc, mul_smul_comm,
          mul_smul_comm, ← mul_assoc (_ : Hk s N) (slot _ _ N 0 e'), hX e' hN', mul_assoc,
          ← mul_assoc (_ : Hk s N) (slot _ _ N (c + 1) e), hY e hN', mul_assoc,
          ← mul_assoc (slot _ _ N (b + 1) e'), ← hc1.eq, mul_assoc (slot _ _ N 0 e),
          ← mul_assoc (_ : Hk s N) (slot _ _ N 0 e), crossHom_ascProd_pow_mul_slot ht (by omega) S,
          smul_mul_assoc, smul_smul, ← zp_add, add_comm (2 * _), map_mul, Units.val_mul]
        simp only [mul_assoc]
        rfl

/-- The Littlewood–Richardson numbers of an empty diagram. -/
theorem eq_of_lrNumber_bot_ne_zero {μ ν : YoungDiagram} (hν : ν.card = μ.card)
    (h : lrNumber ⊥ μ ν ≠ 0 ∨ lrNumber μ ⊥ ν ≠ 0) : ν = μ := by
  have hbot : (⊥ : YoungDiagram).card = 0 := rfl
  have h1 : ∀ c : ℤ, c = (SymmetricFunction.schurBasis ℤ).repr (SymmetricFunction.schur ℤ μ) ν →
      c ≠ 0 → ν = μ := fun c hc hne => by
    by_contra hνμ
    rw [← SymmetricFunction.schurBasis_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hνμ] at hc
    exact hne hc
  rcases h with h | h
  · refine h1 (lrNumber ⊥ μ ν) ?_ (Int.natCast_ne_zero.2 h)
    rw [← SymmetricFunction.lrCoeff_eq_lrNumber (by omega), SymmetricFunction.lrCoeff,
      SymmetricFunction.SmallDiagrams.schur_bot, one_mul]
  · refine h1 (lrNumber μ ⊥ ν) ?_ (Int.natCast_ne_zero.2 h)
    rw [← SymmetricFunction.lrCoeff_eq_lrNumber (by omega), SymmetricFunction.lrCoeff,
      SymmetricFunction.SmallDiagrams.schur_bot, mul_one]

/-- **The exchange of two bundles.** On the block of `ν` the idempotents of `λ` and `μ` on two
bundles that are exchanged twice have the trace `s ^ (κ_ν - κ_λ - κ_μ)` times the
Littlewood–Richardson number. -/
theorem blockTrace_lrIdem_mul_exchange [DecidableEq YoungDiagram] {k l : ℕ} (S : Std k)
    (S' : Std l) {ν : YoungDiagram} (hν : ν.card = k + l) :
    Matrix.blockTrace (seminormalRep ht (k + l) (lrIdem ht S S' * (crossHom s (k + l)
        (ArtinFamily.blockProd (BraidGroup.σNat (k + l)) l k *
          ArtinFamily.blockProd (BraidGroup.σNat (k + l)) k l) : Hk s (k + l)))) Std.shape ν =
      zp s (ν.kappa - S.shape.kappa - S'.shape.kappa) * (lrNumber S.shape S'.shape ν : K) := by
  have hbot : ∀ U : Std 0, U.shape = ⊥ := fun U => LMOV.card_eq_zero_iff.1 U.card_shape
  have hκ : ∀ μ : YoungDiagram, μ.kappa = 2 * contentSum μ := kappa_eq_two_mul_sum
  have h0 : (⊥ : YoungDiagram).kappa = 0 := hκ ⊥
  rcases k with - | b
  · rw [ArtinFamily.blockProd_zero_right, ArtinFamily.blockProd_zero_left, mul_one, map_one,
      Units.val_one, mul_one, blockTrace_lrIdem, hbot S, h0]
    by_cases h : lrNumber ⊥ S'.shape ν = 0
    · rw [h, Nat.cast_zero, mul_zero]
    · rw [eq_of_lrNumber_bot_ne_zero (hν.trans ((Nat.zero_add l).trans S'.card_shape.symm))
        (Or.inl h), sub_zero, sub_self, zp_zero, one_mul]
  rcases l with - | c
  · rw [ArtinFamily.blockProd_zero_right, ArtinFamily.blockProd_zero_left, mul_one, map_one,
      Units.val_one, mul_one, blockTrace_lrIdem, hbot S', h0]
    by_cases h : lrNumber S.shape ⊥ ν = 0
    · rw [h, Nat.cast_zero, mul_zero]
    · rw [eq_of_lrNumber_bot_ne_zero (hν.trans S.card_shape.symm) (Or.inr h), sub_zero, sub_self,
        zp_zero, one_mul]
  have h1 := LMOV.Congruence.blockTrace_bundleTwist_mul s (RingHom.id K) ht (m := b + 1 + c)
    (lrIdem ht S S' : Hk s (b + 1 + (c + 1))) ν
  rw [LMOV.Cable.mapUnit_id_apply, LMOV.Cable.mapUnit_id_apply] at h1
  have h2 : Matrix.blockTrace (seminormalRep ht (b + 1 + (c + 1))
      ((bundleTwist s (b + 1 + (c + 1)) : Hk s (b + 1 + (c + 1))) * lrIdem ht S S')) Std.shape ν =
        zp s ν.kappa * (lrNumber S.shape S'.shape ν : K) := by
    rw [← blockTrace_lrIdem ht S S' ν, hκ]
    exact h1
  rw [bundleTwist_mul_lrIdem] at h2
  have h3 := (LMOV.Congruence.blockTraceMap ht (b + 1 + (c + 1)) ν).map_smul
    (zp s (2 * contentSum S.shape + 2 * contentSum S'.shape))
    (lrIdem ht S S' * (crossHom s (b + 1 + (c + 1))
      (ArtinFamily.blockProd (BraidGroup.σNat (b + 1 + (c + 1))) (c + 1) (b + 1) *
        ArtinFamily.blockProd (BraidGroup.σNat (b + 1 + (c + 1))) (b + 1) (c + 1)) :
          Hk s (b + 1 + (c + 1))))
  rw [LMOV.Congruence.blockTraceMap_apply, LMOV.Congruence.blockTraceMap_apply, h2,
    smul_eq_mul] at h3
  have e : ν.kappa - S.shape.kappa - S'.shape.kappa =
      -(2 * contentSum S.shape + 2 * contentSum S'.shape) + ν.kappa := by
    rw [hκ S.shape, hκ S'.shape]
    ring
  rw [e, zp_add, mul_assoc, h3, ← mul_assoc, ← zp_add, neg_add_cancel, zp_zero, one_mul]

end TopologicalVertex
