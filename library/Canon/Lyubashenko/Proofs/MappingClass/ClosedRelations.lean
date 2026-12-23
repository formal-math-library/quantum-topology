/-
The relations of genus one and two and the two sides of every handle.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Relations
import Canon.Surface.Wajnryb.Proofs.Push.Complete

/-!
# The two sides of every handle and the small genera

The word of the hyperelliptic involution is the half twist of all the handles, so it carries each
prefix to the meridian of its last handle. In genus two the twists along the handles of a closed
surface satisfy the relations of the chain of five, in genus one those of the torus.

## Main results

* `Lyubashenko.MappingClass.HandleData.IsHandleTwists.hyperWord_conj_holesWord`
* `Lyubashenko.MappingClass.HandleData.IsClosedHandleTwists.hasRelations`
* `Lyubashenko.MappingClass.HandleData.IsClosedHandleTwists.pow_six_one`
-/

open Braid Surface.Wajnryb

namespace Lyubashenko.MappingClass

section ChainFive

variable {G : Type*} [Group G] {c : Fin 5 → G}

/-- The generators of the braid group on six strands. -/
private abbrev S (i : Fin 5) : BraidGroup 6 := BraidGroup.σ i

private theorem braid_six :
    let B := S 3 * (S 2 * (S 1 * (S 0 * S 0) * S 1) * S 2) * S 3
    let A := S 4 * B * S 4
    let U := S 0 * S 1 * S 2 * S 3 * S 4
    let W := S 0 * S 1 * S 2 * S 3
    let V := S 0 * S 1 * S 2
    W * W * W * W * W = V * V * V * V * B ∧ U * U * U * (U * U * U) = W * W * W * W * W * A ∧
      A * S 0 = S 0 * A ∧ A * S 1 = S 1 * A ∧ A * S 2 = S 2 * A ∧ A * S 3 = S 3 * A := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

/-- The product there and back of a chain of five commutes with the first four members and closes
the sixth power of the chain. -/
theorem chain_five (h : IsBraidFive c) :
    let A := c 4 * (c 3 * (c 2 * (c 1 * (c 0 * c 0) * c 1) * c 2) * c 3) * c 4
    (c 0 * c 1 * c 2 * c 3 * c 4) ^ 6 =
        (c 0 * c 1 * c 2) ^ 4 * (c 3 * (c 2 * (c 1 * (c 0 * c 0) * c 1) * c 2) * c 3) * A ∧
      Commute A (c 0) ∧ Commute A (c 1) ∧ Commute A (c 2) ∧ Commute A (c 3) := by
  let f : BraidGroup 6 →* G := BraidGroup.lift (n := 6) c h.1 h.2
  have hS : ∀ j, f (S j) = c j := fun j => BraidGroup.lift_σ (n := 6) c h.1 h.2 j
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := braid_six
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := h1.trans (congrArg (· * _) h0)
    replace e := congrArg f e
    simp only [map_mul, hS] at e
    simp only [pow_succ, pow_zero, one_mul, mul_assoc] at e ⊢
    exact e
  · simpa only [Commute, SemiconjBy, map_mul, hS] using congrArg f h2
  · simpa only [Commute, SemiconjBy, map_mul, hS] using congrArg f h3
  · simpa only [Commute, SemiconjBy, map_mul, hS] using congrArg f h4
  · simpa only [Commute, SemiconjBy, map_mul, hS] using congrArg f h5

end ChainFive

namespace HandleData

variable {G : Type*} [Group G] {T : HandleData G} {g : ℕ}

namespace IsHandleTwists

variable (h : T.IsHandleTwists g)
include h

/-- A half twist exchanges the two sides of each handle in its block. -/
theorem blockHalf_exchange {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hg : m ≤ g) :
    T.blockHalf m * T.e k = T.d k * T.blockHalf m ∧
      T.blockHalf m * T.d k = T.e k * T.blockHalf m := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨hd, he, -, -⟩ := h.swap hk hg
    have hde := h.d_e hk hg hk hg
    constructor
    · rw [blockHalf, mul_assoc, mul_assoc (T.e k), hde.eq, ← mul_assoc (T.thereBack k), he,
        mul_assoc]
    · rw [blockHalf, mul_assoc, ← (hde.mul_right (Commute.refl _)).eq,
        ← mul_assoc (T.thereBack k), hd, mul_assoc]
  | succ m hm ih =>
    obtain ⟨ihe, ihd⟩ := ih (by omega)
    obtain ⟨⟨hd, he, hsq, -⟩, ha⟩ := h.swap_and_side (m := m) (by omega) (by omega)
    have hK : ∀ {x}, Commute (T.b (m + 1)) x → Commute (T.d (m + 1)) x →
        Commute (T.e (m + 1)) x → Commute (T.b (m + 1) * (T.d (m + 1) * T.e (m + 1)) *
          T.b (m + 1) * (T.e (m + 1) * T.d (m + 1))) x := fun hb hd' he' =>
      ((hb.mul_left (hd'.mul_left he')).mul_left hb).mul_left (he'.mul_left hd')
    have hKe := hK (h.b_e (i := m + 1) (by omega) hg hk (by omega) (by omega))
      (h.d_e (i := m + 1) (by omega) hg hk (by omega))
      (h.e_e (i := m + 1) (by omega) hg hk (by omega))
    have hKd := hK (h.b_d (i := m + 1) (by omega) hg hk (by omega) (by omega))
      (h.d_d (i := m + 1) (by omega) hg hk (by omega))
      (h.d_e (j := m + 1) hk (by omega) (by omega) hg).symm
    have e : T.blockHalf (m + 1) = (T.blockHalf m)⁻¹ * (T.b (m + 1) * (T.d (m + 1) *
        T.e (m + 1)) * T.b (m + 1) * (T.e (m + 1) * T.d (m + 1))) := by
      rw [blockHalf, h.thereBack_succ (by omega) hg hd he hsq (ha (by omega))]; group
    have hinv : ∀ {x y : G}, T.blockHalf m * x = y * T.blockHalf m →
        (T.blockHalf m)⁻¹ * y = x * (T.blockHalf m)⁻¹ := fun {x y} hxy =>
      inv_mul_eq_iff_eq_mul.2 (by rw [← mul_assoc, hxy, mul_inv_cancel_right])
    constructor
    · rw [e, mul_assoc, hKe.eq, ← mul_assoc, hinv ihd, mul_assoc]
    · rw [e, mul_assoc, hKd.eq, ← mul_assoc, hinv ihe, mul_assoc]

/-- The word of the involution is the half twist of all the handles. -/
theorem hyperWord_eq (hg : 1 ≤ g) : hyperWord g T.chainTwist = T.blockHalf g := by
  obtain ⟨hd, -, -, -⟩ := h.swap hg le_rfl
  rw [hyperWord, h.holesWord_eq hg le_rfl, mul_assoc (T.e g) (downWord g T.chainTwist),
    downWord_mul_upWord T hg, blockHalf, ← (h.d_e hg le_rfl hg le_rfl).eq, ← mul_assoc, hd]

/-- **The two sides.** The word of the involution carries the word of the curve round the first
holes to the meridian of the last of them. -/
theorem hyperWord_conj_holesWord {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ g) :
    hyperWord g T.chainTwist * holesWord T.chainTwist k * (hyperWord g T.chainTwist)⁻¹ = T.d k :=
  by
  rw [h.hyperWord_eq (hk.trans hk'), h.holesWord_eq hk hk']
  exact conj_eq_of_mul_eq (h.blockHalf_exchange hk hk' le_rfl).1

end IsHandleTwists

namespace IsClosedHandleTwists

variable (h : T.IsClosedHandleTwists g)
include h

/-- The relations of genus two. -/
theorem genusTwoRelations (hg : g = 2) : GenusTwoRelations T.chainTwist := by
  subst hg
  have H := h.toIsHandleTwists
  have he2 : T.e 2 = T.d 2 := h.e_last
  obtain ⟨hG, -, hsq, -⟩ := H.swap (m := 2) (by omega) le_rfl
  rw [he2] at hG
  have hc : IsBraidFive ![T.d 1, T.b 1, T.a 1, T.b 2, T.e 2] := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.cons_val]
    exacts [(H.d_a le_rfl (by omega) le_rfl (by omega)).eq,
      (H.b_d (by omega) le_rfl le_rfl (by omega) (by omega)).symm.eq,
      (H.d_d le_rfl (by omega) (by omega) le_rfl).eq,
      (H.b_b le_rfl (by omega) (by omega) le_rfl (by omega)).eq,
      (H.b_d le_rfl (by omega) (by omega) le_rfl (by omega)).eq,
      (H.d_a (by omega) le_rfl le_rfl (by omega)).symm.eq,
      H.d_braid le_rfl (by omega), (H.a_braid le_rfl (by omega)).symm,
      H.a_braid' le_rfl (by omega), (H.d_braid (k := 2) (by omega) le_rfl).symm]
  obtain ⟨h6, hA1, hA2, hA3, hA4⟩ := chain_five hc
  obtain ⟨U, hU⟩ : ∃ U, T.d 1 * T.b 1 * T.a 1 * T.b 2 * T.e 2 = U := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, T.e 2 * T.thereBack 2 * T.e 2 = A := ⟨_, rfl⟩
  have hAd : T.e 2 * T.thereBack 2 * T.e 2 = T.e 2 *
      (T.b 2 * (T.a 1 * (T.b 1 * (T.d 1 * T.d 1) * T.b 1) * T.a 1) * T.b 2) * T.e 2 := rfl
  simp only [Matrix.cons_val] at h6 hA1 hA2 hA3 hA4
  rw [← hAd, hA] at h6 hA1 hA2 hA3 hA4
  rw [hU] at h6
  have hAsq : A = T.blockHalf 2 := by
    rw [← hA, blockHalf, he2, ← mul_assoc (T.thereBack 2), hG]
  have hA5 : Commute A (T.e 2) := by
    have hc5 : Commute (T.thereBack 2) (T.e 2) := by rw [he2]; exact hG
    rw [← hA]
    exact ((Commute.refl _).mul_left hc5).mul_left (Commute.refl _)
  have hAU : Commute A U := by
    rw [← hU]
    exact (((hA1.mul_right hA2).mul_right hA3).mul_right hA4).mul_right hA5
  have hAA : A * A = 1 := by rw [hAsq, hsq, h.z_last]
  have hh : T.d 1 * T.b 1 * T.a 1 * T.b 2 * T.e 2 * T.e 2 * T.b 2 * T.a 1 * T.b 1 * T.d 1 = A := by
    have e : T.d 1 * T.b 1 * T.a 1 * T.b 2 * T.e 2 * T.e 2 * T.b 2 * T.a 1 * T.b 1 * T.d 1 =
        U * A * U⁻¹ := by
      rw [← hA, hAd, ← hU]; group
    rw [e, hAU.symm.eq, mul_inv_cancel_right]
  refine ⟨hc, ?_, ?_, ?_⟩
  · show (T.d 1 * T.b 1 * T.a 1 * T.b 2 * T.e 2) ^ 6 = 1
    rw [hU, h6, show T.b 2 * (T.a 1 * (T.b 1 * (T.d 1 * T.d 1) * T.b 1) * T.a 1) * T.b 2 =
      T.thereBack 2 from rfl]
    have hside := H.chain_side (m := 1) le_rfl (by omega)
    rw [show T.sideMover 1 = T.thereBack 2 by rw [sideMover, H.e_one]; rfl, H.e_one, he2,
      conj_eq_of_mul_eq hG] at hside
    rw [hside, ← hAA, ← hA, he2]
    have hc5 : Commute (T.thereBack 2) (T.d 2) := hG
    simp only [mul_assoc, hc5.left_comm, hc5.eq]
  · show (T.d 1 * T.b 1 * T.a 1 * T.b 2 * T.e 2 * T.e 2 * T.b 2 * T.a 1 * T.b 1 * T.d 1) ^ 2 = 1
    rw [hh, pow_two, hAA]
  · show Commute (T.d 1 * T.b 1 * T.a 1 * T.b 2 * T.e 2 * T.e 2 * T.b 2 * T.a 1 * T.b 1 * T.d 1)
      (T.d 1)
    rw [hh]
    exact hA1

/-- **The relations in every genus above one.** -/
theorem hasRelations (hg : 2 ≤ g) : HasRelations g T.chainTwist := by
  by_cases h2 : g = 2
  · rw [HasRelations, if_pos h2]
    exact h.genusTwoRelations h2
  · exact (hasRelations_iff (by omega)).2 (h.relations (by omega))

/-- The relation of the torus. -/
theorem pow_six_one (hg : g = 1) : (T.d 1 * T.b 1) ^ 6 = 1 := by
  subst hg
  rw [h.pow_six le_rfl le_rfl, h.zL_one, h.z_last]

end IsClosedHandleTwists

end HandleData

end Lyubashenko.MappingClass
