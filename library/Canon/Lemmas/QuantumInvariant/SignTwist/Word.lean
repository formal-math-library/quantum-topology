/-
The operators of braid words at the negative of the parameter.
-/
import Canon.Lemmas.QuantumInvariant.SignTwist.Braiding
import Canon.Lemmas.QuantumInvariant.SignTwist.PairSum
import Canon.Lemmas.QuantumInvariant.DeframedBraiding

/-!
# The operators of braid words at the negative of the parameter

The braiding at the parameter `v'` arises from the one at `v` by conjugation with the signs of the
pairs of basis vectors and multiplication by powers of `ζ`
(`QuantumInvariant.SignTwist.twistBraiding`).  The signs of all pairs of slots of a state make up
the sign of the state, and the operator of a braid word at `v'` arises from the one at `v` by
conjugation with the signs of the states and multiplication by powers of `ζ` that depend on the
colours only.

## Main definitions

* `QuantumInvariant.SignTwist.stateSign`: the sign of a state.

## Main results

* `QuantumInvariant.SignTwist.exists_wordOp_twistBraiding`: the operator of a braid word.
-/

namespace QuantumInvariant

namespace SignTwist

open QuantumGroup IsLinkValue SiteMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The sign of a state: the product of the signs of its pairs of slots. -/
noncomputable def stateSign (ζ : Kˣ) (col β : ι → I → ℤ) (f : Fin n → ι) : Kˣ :=
  (ζ ^ C.index) ^ pairSum (fun x y : (I → ℤ) × (I → ℤ) => C.halfForm x.1 y.1 + C.form y.1 x.2)
    (fun k => if h : k < n then (β (f ⟨k, h⟩), col (f ⟨k, h⟩)) else 0) n

variable {C} {ζ : Kˣ} {col β : ι → I → ℤ}

omit [Fintype ι] [DecidableEq ι] in
/-- For two states that agree away from two neighbouring slots, and for which the sums over these
two slots agree, the signs differ as the signs of the two slots do. -/
theorem stateSign_inv_mul_eq (i : Fin (n - 1)) {f g : Fin n → ι}
    (h : ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j)
    (hβ : β (f (fstSlot i)) + β (f (sndSlot i)) = β (g (fstSlot i)) + β (g (sndSlot i)))
    (hcol : col (f (fstSlot i)) + col (f (sndSlot i)) =
      col (g (fstSlot i)) + col (g (sndSlot i))) :
    (stateSign C ζ col β f)⁻¹ * stateSign C ζ col β g =
      (pairSign C ζ col β (f (fstSlot i)) (f (sndSlot i)))⁻¹ *
        pairSign C ζ col β (g (fstSlot i)) (g (sndSlot i)) := by
  have hi : i.val + 2 ≤ n := by have := i.isLt; omega
  have h1 : i.val < n := by omega
  have h2 : i.val + 1 < n := by omega
  have key := pairSum_sub_eq
    (B := fun x y : (I → ℤ) × (I → ℤ) => C.halfForm x.1 y.1 + C.form y.1 x.2)
    (u := fun k => if h : k < n then (β (f ⟨k, h⟩), col (f ⟨k, h⟩)) else 0)
    (u' := fun k => if h : k < n then (β (g ⟨k, h⟩), col (g ⟨k, h⟩)) else 0)
    (fun a b c => by
      simp only [Prod.fst_add, Prod.snd_add, C.halfForm_add_left, C.form_add_right]; ring)
    (fun a b c => by
      simp only [Prod.fst_add, C.halfForm_add_right, C.form_add_left]; ring) hi
    (fun k hk hk' => by
      by_cases hkn : k < n
      · simp only [dif_pos hkn]
        rw [h ⟨k, hkn⟩ hk hk']
      · simp only [dif_neg hkn])
    (by
      simp only [dif_pos h1, dif_pos h2]
      exact Prod.ext hβ hcol)
  simp only [dif_pos h1, dif_pos h2] at key
  rw [stateSign, stateSign, pairSign, pairSign, ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add]
  congr 1
  simp only [fstSlot, sndSlot]
  omega

omit [Fintype ι] in
/-- The operator of a letter: conjugation with the signs of the pairs of basis vectors becomes
conjugation with the signs of the states. -/
theorem siteOp_eq {X X' : Matrix (ι × ι) (ι × ι) K} {e : ι × ι → Kˣ}
    (hX : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hXβ : ∀ p q, X p q ≠ 0 → β p.1 + β p.2 = β q.1 + β q.2)
    (hX' : ∀ p q, X' p q =
      (((pairSign C ζ col β p.1 p.2)⁻¹ * e q * pairSign C ζ col β q.1 q.2 : Kˣ) : K) * X p q)
    (i : Fin (n - 1)) (f g : Fin n → ι) :
    siteOp i X' f g = (((stateSign C ζ col β f)⁻¹ * e (g (fstSlot i), g (sndSlot i)) *
      stateSign C ζ col β g : Kˣ) : K) * siteOp i X f g := by
  have hval : ∀ X : Matrix (ι × ι) (ι × ι) K, siteOp i X f g =
      if ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j then
        X (f (fstSlot i), f (sndSlot i)) (g (fstSlot i), g (sndSlot i)) else 0 := fun _ => rfl
  rw [hval, hval]
  split_ifs with h
  · rw [hX']
    by_cases h0 : X (f (fstSlot i), f (sndSlot i)) (g (fstSlot i), g (sndSlot i)) = 0
    · rw [h0, mul_zero, mul_zero]
    · obtain ⟨h1, h2⟩ := hX _ _ h0
      have key := stateSign_inv_mul_eq (C := C) (ζ := ζ) i h (hXβ _ _ h0)
        (by rw [add_comm (col (g _))]; exact congrArg₂ _ h1 h2)
      congr 2
      rw [mul_right_comm, mul_right_comm _ (e _), key]
  · rw [mul_zero]

/-- The inverse of the matrix of the braiding at `v'`. -/
theorem inv_twistBraiding {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det)
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (p q : ι × ι) :
    (twistBraiding C ζ col β c)⁻¹ p q = (((pairSign C ζ col β p.1 p.2)⁻¹ *
      ζ ^ (-C.scaledWeightForm (col q.1) (col q.2)) * pairSign C ζ col β q.1 q.2 : Kˣ) : K) *
        c⁻¹ p q := by
  have h : (twistBraiding C ζ col β c)⁻¹ = Matrix.of fun p q => (((pairSign C ζ col β p.1 p.2)⁻¹ *
      ζ ^ (-C.scaledWeightForm (col q.1) (col q.2)) * pairSign C ζ col β q.1 q.2 : Kˣ) : K) *
        c⁻¹ p q := by
    refine Matrix.inv_eq_right_inv ?_
    ext p q
    rw [Matrix.mul_apply]
    have h1 : ∀ r, twistBraiding C ζ col β c p r * (Matrix.of fun p q =>
        (((pairSign C ζ col β p.1 p.2)⁻¹ * ζ ^ (-C.scaledWeightForm (col q.1) (col q.2)) *
          pairSign C ζ col β q.1 q.2 : Kˣ) : K) * c⁻¹ p q) r q =
        (((pairSign C ζ col β p.1 p.2)⁻¹ * pairSign C ζ col β q.1 q.2 : Kˣ) : K) *
          (c p r * c⁻¹ r q) := fun r => by
      rw [twistBraiding, Matrix.of_apply, Matrix.of_apply, mul_mul_mul_comm, ← Units.val_mul]
      by_cases h0 : c⁻¹ r q = 0
      · rw [h0, mul_zero, mul_zero, mul_zero]
      · obtain ⟨h2, h3⟩ := col_eq_of_inv_ne_zero col hcol r q h0
        congr 2
        rw [h2, h3, C.scaledWeightForm_comm, zpow_neg]
        group
    rw [Finset.sum_congr rfl fun r _ => h1 r, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hc, Matrix.one_apply]
    split_ifs with hpq
    · rw [hpq, inv_mul_cancel, Units.val_one, mul_one]
    · rw [mul_zero]
  rw [h, Matrix.of_apply]

/-- **The operator of a braid word at `v'`** arises from the one at `v` by conjugation with the
signs of the states and multiplication by powers of `ζ` that depend on the colours only. -/
theorem exists_wordOp_twistBraiding {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det)
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hβ : ∀ p q, c p q ≠ 0 → β p.1 + β p.2 = β q.1 + β q.2)
    (hβ' : ∀ p q, c⁻¹ p q ≠ 0 → β p.1 + β p.2 = β q.1 + β q.2)
    (w : List (Fin (n - 1) × Bool)) :
    ∃ Φ : (Fin n → I → ℤ) → ℤ, ∀ f g, wordOp (twistBraiding C ζ col β c) w f g =
      (((stateSign C ζ col β f)⁻¹ * ζ ^ Φ (col ∘ g) * stateSign C ζ col β g : Kˣ) : K) *
        wordOp c w f g := by
  induction w with
  | nil =>
    refine ⟨fun _ => 0, fun f g => ?_⟩
    rw [wordOp, wordOp, Matrix.one_apply]
    split_ifs with h
    · rw [h, zpow_zero, mul_one, mul_one, inv_mul_cancel, Units.val_one]
    · rw [mul_zero]
  | cons l w ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have hX : ∀ p q, (if l.2 then c else c⁻¹ : Matrix (ι × ι) (ι × ι) K) p q ≠ 0 →
        col p.1 = col q.2 ∧ col p.2 = col q.1 := by
      split_ifs
      · exact hcol
      · exact col_eq_of_inv_ne_zero col hcol
    have hsite := siteOp_eq (C := C) (ζ := ζ) (β := β) (n := n)
      (X' := if l.2 then twistBraiding C ζ col β c else (twistBraiding C ζ col β c)⁻¹)
      (e := fun q => ζ ^ ((if l.2 then 1 else -1) * C.scaledWeightForm (col q.1) (col q.2))) hX
      (by split_ifs; exacts [hβ, hβ']) (fun p q => by
        split_ifs
        · rw [one_mul]; rfl
        · rw [neg_one_mul]; exact inv_twistBraiding hc hcol p q) l.1
    refine ⟨fun P => Φ (P ∘ Braid.BraidGroup.adjSwap n l.1) +
      (if l.2 then 1 else -1) * C.scaledWeightForm (P (fstSlot l.1)) (P (sndSlot l.1)),
      fun f g => ?_⟩
    rw [wordOp, wordOp, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΦ, hsite]
    by_cases h0 : siteOp l.1 (if l.2 then c else c⁻¹) k g = 0
    · rw [h0, mul_zero, mul_zero, mul_zero, mul_zero]
    · have h1 : (col ∘ g) ∘ Braid.BraidGroup.adjSwap n l.1 = col ∘ k := by
        rw [col_comp_eq_of_siteOp_ne_zero col hX l.1 k g h0]
        funext j
        simp only [Function.comp_apply]
        rw [show Braid.BraidGroup.adjSwap n l.1 (Braid.BraidGroup.adjSwap n l.1 j) = j from
          Equiv.swap_apply_self _ _ j]
      beta_reduce
      rw [h1, mul_mul_mul_comm, ← Units.val_mul, zpow_add]
      congr 2
      simp only [Function.comp_apply]
      group

end SignTwist

end QuantumInvariant
