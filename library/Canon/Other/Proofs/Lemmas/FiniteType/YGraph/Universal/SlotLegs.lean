import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitRingBox

/-!
# Boxes in a closed braid as slot configurations

Every leg of a box moves to a ring with a meridian along the component it was on. So boxes at
positions of a labelled closed braid have the value of the slot configuration in which the
meridians link the components at the legs once.

## Main results

* `Canon.BraidGroup.boxValue_eq_slotValue`
-/

noncomputable section

namespace Canon.BraidGroup

open Matrix

variable {N n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The linking numbers of the meridians of the legs with the components of the labelled
positions. -/
def legMatrix (f : Fin N → κ) (T : Fin n × Fin 3 → Fin N) : Matrix κ (Fin n × Fin 3) ℤ :=
  Matrix.of fun x s => if f (T s) = x then 1 else 0

/-- The boxes at positions of a labelled closed braid have the value of the slot configuration in
which each leg is a meridian of the component at its position. -/
theorem boxValue_eq_slotValue (hF : RespectsWeight) (β : BraidGroup N)
    {f : Fin N → κ} (hf : IsComponentLabelling β f) (hsurj : Function.Surjective f)
    (T : Fin n × Fin 3 → Fin N) (hT : ∀ i, Function.Injective fun k => T (i, k))
    {A : Matrix κ κ ℤ} (hA : A.IsSymm)
    (hcount : ∀ x y, x ≠ y → crossingCount β f s(x, y) = 2 * A x y) :
    boxValue (fun a => A (f a) (f a)) β (fun i k => T (i, k)) =
      slotValue (fromBlocks A (legMatrix f T) (legMatrix f T)ᵀ 0) := by
  set Λ := fromBlocks A (legMatrix f T) (legMatrix f T)ᵀ 0 with hΛ'
  have hΛ : Λ.IsSymm := hA.fromBlocks rfl isSymm_zero
  let occ : Finset (Fin n × Fin 3) → SlotLabel n κ → Prop := fun S =>
    Sum.elim (Sum.elim (fun _ => True) (· ∈ S)) (· ∈ S)
  suffices key : ∀ S : Finset (Fin n × Fin 3), ∃ (M : ℕ) (γ : BraidGroup M)
      (g : Fin M → SlotLabel n κ) (U : Fin n × Fin 3 → Fin M),
      IsComponentLabelling γ g ∧ (∀ a, occ S (g a)) ∧ (∀ j, occ S j → ∃ a, g a = j) ∧
      (∀ i, Function.Injective fun k => U (i, k)) ∧
      (∀ s, g (U s) = if s ∈ S then Sum.inr s else Sum.inl (Sum.inl (f (T s)))) ∧
      (∀ s a, g a = Sum.inr s → a = U s) ∧
      (∀ j k, j ≠ k → occ S j → occ S k →
        crossingCount γ g s(j, k) = 2 * slotExtension Λ j k) ∧
      boxValue (fun a => A (f a) (f a)) β (fun i k => T (i, k)) =
        boxValue (fun a => slotExtension Λ (g a) (g a)) γ fun i k => U (i, k) by
    obtain ⟨M, γ, g, U, hg, -, hg', -, hU, hU', hc, e⟩ := key Finset.univ
    have hocc : ∀ j, occ Finset.univ j := by rintro ((j | j) | j) <;> simp [occ]
    have h : IsSlotRealisation Λ γ g U := ⟨hg, fun j => hg' j (hocc j),
      fun s => by simpa using hU s, hU', fun j k hjk => hc j k hjk (hocc j) (hocc k)⟩
    rw [e, h.boxValue_eq hF hΛ]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hι : Function.Injective fun x => (Sum.inl (Sum.inl x) : SlotLabel n κ) :=
      Sum.inl_injective.comp Sum.inl_injective
    refine ⟨N, β, fun a => Sum.inl (Sum.inl (f a)), T,
      ⟨fun p => congrArg (fun x => Sum.inl (Sum.inl x)) (hf.apply_toPerm p),
        fun S hS a b hab => hf.mem_iff S hS a b (hι hab)⟩,
      fun a => trivial, fun j hj => ?_, hT, fun s => by simp, fun s a ha => by simp at ha,
      fun j k hjk hj hk => ?_, ?_⟩
    · rcases j with (j | j) | j
      · exact ⟨(hsurj j).choose, by simp [(hsurj j).choose_spec]⟩
      all_goals simp [occ] at hj
    · rcases j with (j | j) | j <;> try simp [occ] at hj
      rcases k with (k | k) | k <;> try simp [occ] at hk
      refine ((crossingCount_comp β f hι s(j, k)).trans (hcount j k ?_)).trans ?_
      · simpa using hjk
      · simp [Λ, slotExtension]
    · congr 1
  | @insert s S hs ih =>
    obtain ⟨M, γ, g, U, hg, hocc, hg', hUi, hU, hU', hc, e⟩ := ih
    set p : SlotLabel n κ := Sum.inl (Sum.inr s) with hp
    set q : SlotLabel n κ := Sum.inr s with hq
    set x : SlotLabel n κ := Sum.inl (Sum.inl (f (T s))) with hx
    have hUs : g (U s) = x := by rw [hU, if_neg hs]
    have hnp : ∀ a, g a ≠ p := fun a e => hs (by simpa [e, occ, p] using hocc a)
    have hnq : ∀ a, g a ≠ q := fun a e => hs (by simpa [e, occ, q] using hocc a)
    let g₁ : Fin (M + 1) → SlotLabel n κ := Fin.snoc g p
    let g' : Fin (M + 2) → SlotLabel n κ := Fin.snoc g₁ q
    have hg₁ : IsComponentLabelling (inclusion M.le_succ γ) g₁ :=
      hg.inclusion Function.injective_id hnp
    have hg'l : IsComponentLabelling (inclusion (Nat.le_add_right M 2) γ) g' := by
      rw [← inclusion_inclusion M.le_succ (M + 1).le_succ]
      refine hg₁.inclusion Function.injective_id fun a => ?_
      induction a using Fin.lastCases <;> simp [g₁, hnq, p, q]
    set γ' := inclusion (Nat.le_add_right M 2) γ * meridianRing (U s) with hγ'
    have hcnt : ∀ z, crossingCount γ' g' z =
        crossingCount γ g z + (2 * pairIndicator z x p - 2 * pairIndicator z p q) := by
      intro z
      rw [hγ', crossingCount_mul, show g' ∘ toPerm (inclusion (Nat.le_add_right M 2) γ) = g' from
        funext hg'l.apply_toPerm, meridianRing, crossingCount_coe_mul, crossingCount_coe_inv,
        crossingCount_band_labels (isBand_chosenBand (by simp [Fin.ext_iff]; omega)),
        crossingCount_band_labels (isBand_chosenBand (Fin.castSucc_ne_last _)),
        show g' (Fin.last M).castSucc = p by simp [g', g₁], show g' (Fin.last (M + 1)) = q by
          simp [g'], show g' (Fin.castLE (Nat.le_add_right M 2) (U s)) = x by
            rw [show Fin.castLE (Nat.le_add_right M 2) (U s) = (U s).castSucc.castSucc from rfl]
            simp [g', g₁, hUs],
        ← inclusion_inclusion M.le_succ (M + 1).le_succ, crossingCount_inclusion,
        crossingCount_inclusion,
        show (g' ∘ Fin.castSucc) ∘ Fin.castSucc = g by funext a; simp [g', g₁]]
      ring
    refine ⟨M + 2, γ', g', Function.update (Fin.castLE (Nat.le_add_right M 2) ∘ U) s
        (Fin.last (M + 1)), hg'l.of_toPerm_eq (by
          rw [hγ', map_mul, show toPerm (meridianRing (U s)) = 1 from
            MonoidHom.mem_ker.1 (SetLike.coe_mem _), mul_one]),
      fun a => ?_, fun j hj => ?_, injective_update_castLE U hUi s, fun s' => ?_,
      fun s' a ha => ?_, fun j k hjk hj hk => ?_, ?_⟩
    · induction a using Fin.lastCases with
      | last => simp [g', occ, q]
      | cast a =>
        induction a using Fin.lastCases with
        | last => simp [g', g₁, occ, p]
        | cast a =>
          have := hocc a
          simp only [g', g₁, Fin.snoc_castSucc]
          revert this
          rcases g a with (j | j) | j <;> simp [occ] <;> tauto
    · by_cases hjp : j = p
      · exact ⟨(Fin.last M).castSucc, by simp [g', g₁, hjp]⟩
      by_cases hjq : j = q
      · exact ⟨Fin.last _, by simp [g', hjq]⟩
      obtain ⟨a, rfl⟩ := hg' j (by
        rcases j with (j | j) | j <;> simp [occ, p, q] at hj hjp hjq ⊢ <;> tauto)
      exact ⟨a.castSucc.castSucc, by simp [g', g₁]⟩
    · rcases eq_or_ne s' s with rfl | h
      · simp [g', q]
      · rw [Function.update_of_ne h, Function.comp_apply,
          show Fin.castLE (Nat.le_add_right M 2) (U s') = (U s').castSucc.castSucc from rfl]
        simp [g', g₁, hU, h]
    · induction a using Fin.lastCases with
      | last =>
        obtain rfl : s = s' := by simpa [g', q] using ha
        simp
      | cast a =>
        induction a using Fin.lastCases with
        | last => simp [g', g₁, p] at ha
        | cast a =>
          simp only [g', g₁, Fin.snoc_castSucc] at ha
          have h : s' ≠ s := fun e => hnq a (by rw [ha, e])
          rw [Function.update_of_ne h, Function.comp_apply, hU' s' a ha]
          rfl
    · have h₀ : ∀ j k, (∀ a, g a ≠ j) → crossingCount γ g s(j, k) = 0 := fun j k h =>
        crossingCount_eq_zero_of_forall_ne γ g (Sym2.mem_mk_left j k) h
      have hxp : x ≠ p := by simp [x, p]
      have hxq : x ≠ q := by simp [x, q]
      have hpq : p ≠ q := by simp [p, q]
      have hmain : ∀ j k, j ≠ k → (occ S j ∨ j = q) → occ (insert s S) k →
          crossingCount γ' g' s(j, k) = 2 * slotExtension Λ j k := by
        intro j k hjk hj hk
        rw [hcnt]
        have hk' : occ S k ∨ k = p ∨ k = q := by
          rcases k with (k | k) | k <;> simp [occ, p, q] at hk ⊢ <;> tauto
        rcases hj with hj | rfl
        · have hjp : j ≠ p := fun e => hs (by simpa [occ, p, e] using hj)
          have hjq : j ≠ q := fun e => hs (by simpa [occ, q, e] using hj)
          rcases hk' with hk | rfl | rfl
          · have hkp : k ≠ p := fun e => hs (by simpa [occ, p, e] using hk)
            rw [hc j k hjk hj hk, pairIndicator, pairIndicator,
                if_neg (by simp [hjp.symm, hkp.symm]),
              if_neg (by simp [hjp.symm, hkp.symm])]
            ring
          · rw [Sym2.eq_swap, h₀ p j hnp, pairIndicator, pairIndicator,
              if_neg (show s(p, q) ≠ s(p, j) by simp [hjq.symm, hjp.symm])]
            by_cases hjx : x = j
            · subst hjx
              simp [x, p, Λ, slotExtension, legMatrix]
            · rw [if_neg (show s(x, p) ≠ s(p, j) by simp [hjx, hxp])]
              obtain ((j | j) | j) := j
              · have : ¬f (T s) = j := fun e => hjx (by simp [x, e])
                simp [p, Λ, slotExtension, legMatrix, this]
              · simp [p, Λ, slotExtension]
              · have : s ≠ j := fun e => hs (by simpa [occ, e] using hj)
                simp [p, Λ, slotExtension, Matrix.one_apply_ne this]
          · rw [Sym2.eq_swap, h₀ q j hnq, pairIndicator, pairIndicator,
              if_neg (show s(x, p) ≠ s(q, j) by simp [hxq, hpq, hjp.symm]),
              if_neg (show s(p, q) ≠ s(q, j) by simp [hpq, hjp.symm])]
            obtain ((j | j) | j) := j
            · simp [q, slotExtension]
            · have : s ≠ j := fun e => hs (by simpa [occ, e] using hj)
              simp [q, slotExtension, this.symm]
            · simp [q, slotExtension]
        · rcases hk' with hk | rfl | rfl
          · have hkp : k ≠ p := fun e => hs (by simpa [occ, p, e] using hk)
            rw [h₀ q k hnq, pairIndicator, pairIndicator,
              if_neg (show s(x, p) ≠ s(q, k) by simp [hxq, hpq, hkp.symm]),
              if_neg (show s(p, q) ≠ s(q, k) by simp [hpq, hkp.symm])]
            obtain ((k | k) | k) := k
            · simp [q, slotExtension]
            · have : s ≠ k := fun e => hs (by simpa [occ, e] using hk)
              simp [q, slotExtension, Matrix.one_apply_ne this.symm]
            · simp [q, slotExtension]
          · rw [h₀ q p hnq, pairIndicator, pairIndicator,
              if_neg (show s(x, p) ≠ s(q, p) by simp [hxq, hxp]), if_pos Sym2.eq_swap]
            simp [p, q, slotExtension]
          · exact absurd rfl hjk
      have hj' : (occ S j ∨ j = q) ∨ j = p := by
        rcases j with (j | j) | j <;> simp [occ, p, q] at hj ⊢ <;> tauto
      rcases hj' with hj' | rfl
      · exact hmain j k hjk hj' hk
      · have hk' : occ S k ∨ k = q := by
          rcases k with (k | k) | k <;> simp [occ, p, q] at hk hjk ⊢ <;> tauto
        rw [Sym2.eq_swap, hmain k p hjk.symm hk' hj, (isSymm_slotExtension hΛ).apply p k]
    · rw [e, boxValue_ring hF (hasRings M) _ γ U hUi s]
      congr 1
      funext a
      induction a using Fin.lastCases with
      | last => simp [g', q, slotExtension]
      | cast a =>
        induction a using Fin.lastCases with
        | last => simp [g', g₁, p, slotExtension, Λ]
        | cast a => simp [g', g₁]

end Canon.BraidGroup

end
