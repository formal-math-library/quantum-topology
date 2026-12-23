/-
Wajnryb's relations from the relations of twists along the handles.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Lantern
import Canon.Lyubashenko.Proofs.MappingClass.SideChain
import Canon.Surface.Wajnryb.Proofs.Algebra.Basic

/-!
# Wajnryb's relations of the handle twists

The chain is `d 1, b 1, a 1, b 2, …, a (g - 1), b g` and the extra member is `e 2`. The lantern
relation holds at every handle, so the words for the curves round the first holes are the prefix
twists, and the hyperelliptic relation becomes the exchange of the two sides of the last handle.

## Main results

* `Lyubashenko.MappingClass.HandleData.IsClosedHandleTwists.relations`
-/

open Surface.Wajnryb

namespace Lyubashenko.MappingClass.HandleData

variable {G : Type*} [Group G] {T : HandleData G} {g : ℕ}

/-- The member of Humphries' configuration with a given label. -/
def chainTwist (T : HandleData G) : ℕ → G
  | 0 => T.e 2
  | 1 => T.d 1
  | n + 2 => if n % 2 = 0 then T.b (n / 2 + 1) else T.a (n / 2 + 1)

omit [Group G] in
/-- The even members are the loops. -/
theorem chainTwist_even {k : ℕ} (hk : 1 ≤ k) : T.chainTwist (2 * k) = T.b k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  show (if (2 * n) % 2 = 0 then T.b (2 * n / 2 + 1) else T.a (2 * n / 2 + 1)) = _
  rw [if_pos (by omega), show 2 * n / 2 = n by omega]

omit [Group G] in
/-- The odd members after the first are the joining curves. -/
theorem chainTwist_odd {k : ℕ} (hk : 1 ≤ k) : T.chainTwist (2 * k + 1) = T.a k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  show (if (2 * n + 1) % 2 = 0 then T.b ((2 * n + 1) / 2 + 1)
    else T.a ((2 * n + 1) / 2 + 1)) = _
  rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]

/-- The labels of the chain. -/
theorem label_cases {i : ℕ} (hi : 1 ≤ i) :
    i = 1 ∨ (∃ k, 1 ≤ k ∧ i = 2 * k) ∨ ∃ k, 1 ≤ k ∧ i = 2 * k + 1 := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact .inr (.inl ⟨k, by omega, rfl⟩)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact .inl rfl
    · exact .inr (.inr ⟨k, hk, rfl⟩)

/-- The seven members at the handle `k`. -/
def localTwist (T : HandleData G) (k : ℕ) : ℕ → G
  | 0 => T.e k
  | 1 => T.e (k - 1)
  | 2 => T.b (k - 1)
  | 3 => T.a (k - 1)
  | 4 => T.b k
  | 5 => T.a k
  | _ => T.b (k + 1)

namespace IsHandleTwists

variable (h : T.IsHandleTwists g)
include h

/-- The members at a handle are a chain with its relation of three. -/
theorem isLanternChain {k : ℕ} (hk : 2 ≤ k) (hk' : k < g) :
    IsLanternChain (T.localTwist k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hbb := fun i j (hi : m ≤ i) (hi' : i ≤ m + 2) (hj : m ≤ j) (hj' : j ≤ m + 2) (hn : i ≠ j) =>
    h.b_b (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) hn
  refine ⟨fun i hi hi' => ?_, fun i j hi hij hj => ?_, h.e_braid (by omega) (by omega),
    fun i hi hi' hi4 => ?_, ?_⟩
  · interval_cases i <;> simp only [localTwist, Nat.add_sub_cancel]
    exacts [h.e_braid (by omega) (by omega), (h.a_braid (by omega) (by omega)).symm,
      h.a_braid' (by omega) (by omega), (h.a_braid (by omega) (by omega)).symm,
      h.a_braid' (by omega) (by omega)]
  · have : i ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> simp only [localTwist, Nat.add_sub_cancel]
    exacts [h.e_a (by omega) (by omega) (by omega) (by omega),
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).symm,
      h.e_a (by omega) (by omega) (by omega) (by omega),
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).symm,
      hbb m (m + 1) le_rfl (by omega) (by omega) (by omega) (by omega),
      h.b_a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hbb m (m + 2) le_rfl (by omega) (by omega) le_rfl (by omega),
      h.a_a (by omega) (by omega) (by omega) (by omega),
      (h.b_a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).symm,
      hbb (m + 1) (m + 2) (by omega) (by omega) (by omega) le_rfl (by omega)]
  · interval_cases i <;> simp only [localTwist, Nat.add_sub_cancel]
    exacts [h.e_e (by omega) (by omega) (by omega) (by omega),
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).symm,
      h.e_a (by omega) (by omega) (by omega) (by omega), absurd rfl hi4,
      h.e_a (by omega) (by omega) (by omega) (by omega),
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).symm]
  · simp only [localTwist, otherWord, otherMover, Nat.add_sub_cancel]
    rw [h.chain_side (by omega) (by omega), sideMover]; group

/-- The two small pairs of the lantern at a handle, named by their words. -/
theorem lanternWord_pairs {k : ℕ} (hk : 2 ≤ k) (hk' : k < g) :
    lanternWord (T.localTwist k) 1 = T.outerPair k ∧
      lanternWord (T.localTwist k) 0 = T.s k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hs1, hs2, hs3, hs4⟩ := h.s_planar hk hk'
  have hsb := h.s_b hk hk'
  have hy := h.isLanternChain hk hk'
  have hS : T.lanternHoles (m + 1) =
      T.e (m + 2) * T.e m * T.a m * T.a (m + 1) := rfl
  have hea : ∀ i j, 1 ≤ i → i ≤ g → 1 ≤ j → j < g → Commute (T.e i) (T.a j) :=
    fun _ _ a b c d => h.e_a a b c d
  have hskip : lanternWord (T.localTwist (m + 1)) 1 = T.outerPair (m + 1) := by
    show skipMover (T.localTwist (m + 1)) * T.e (m + 1) * (skipMover (T.localTwist (m + 1)))⁻¹ = _
    refine conj_eq_of_mul_eq ?_
    rw [show skipMover (T.localTwist (m + 1)) = T.b (m + 1) * (T.a (m + 1) * T.a m) * T.b (m + 1) by
      simp only [skipMover, localTwist, Nat.add_sub_cancel]; group]
    refine move (h.e_braid (by omega) (by omega)) (h.outerPair_braid hk hk')
      ((hea (m + 1) (m + 1) (by omega) (by omega) (by omega) hk').symm.mul_left
        (hea (m + 1) m (by omega) (by omega) (by omega) (by omega)).symm) ?_
    have hq : Commute (T.e (m + 2) * T.e m) (T.a m * T.a (m + 1)) :=
      ((hea (m + 2) m (by omega) (by omega) (by omega) (by omega)).mul_right
        (hea (m + 2) (m + 1) (by omega) (by omega) (by omega) hk')).mul_left
      ((hea m m (by omega) (by omega) (by omega) (by omega)).mul_right
        (hea m (m + 1) (by omega) (by omega) (by omega) hk'))
    rw [outerPair, hS, (h.a_a (i := m + 1) (j := m) (by omega) hk' (by omega) (by omega)).eq,
      show T.e (m + 2) * T.e m * T.a m * T.a (m + 1) =
        (T.e (m + 2) * T.e m) * (T.a m * T.a (m + 1)) by group, hq.eq]
    rw [show ((T.e (m + 1))⁻¹ * (T.a m * T.a (m + 1) * (T.e (m + 2) * T.e m)) * (T.s (m + 1))⁻¹)⁻¹ *
        (T.e (m + 1))⁻¹ * (T.a m * T.a (m + 1)) = T.s (m + 1) * (T.e (m + 2) * T.e m)⁻¹ by group]
    exact hsb.mul_left ((h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).mul_right
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega))).symm.inv_left
  refine ⟨hskip, ?_⟩
  have hK : Braids (T.outerPair (m + 1)) (T.b m) := by
    set y := T.localTwist (m + 1) with hy'
    have h0 := Braids.conj hy.braid_zero (y 2 * y 3)
    rw [conj_eq_self ((hy.comm_zero 2 (by omega) (by omega) (by omega)).symm.mul_left
      (hy.comm_zero 3 (by omega) (by omega) (by omega)).symm)] at h0
    have h1 := h0.conj (skipMover y)
    rw [← hskip]
    have hp : skipMover y * (y 2 * y 3 * y 4 * (y 2 * y 3)⁻¹) * (skipMover y)⁻¹ = y 2 := by
      refine conj_eq_of_mul_eq ?_
      have b23 : y 3 * y 2 * y 3 = y 2 * y 3 * y 2 := (hy.braid 2 (by omega) (by omega)).symm
      have b34 : y 3 * y 4 * y 3 = y 4 * y 3 * y 4 := hy.braid 3 (by omega) (by omega)
      have c24 := hy.comm 2 4 (by omega) (by omega) (by omega)
      have c25 := hy.comm 2 5 (by omega) (by omega) (by omega)
      calc skipMover y * (y 2 * y 3 * y 4 * (y 2 * y 3)⁻¹)
          = y 4 * y 5 * y 3 * (y 4 * y 2) * y 3 * y 4 * (y 3)⁻¹ * (y 2)⁻¹ := by
            rw [skipMover]; group
        _ = y 4 * y 5 * y 3 * (y 2 * y 4) * y 3 * y 4 * (y 3)⁻¹ * (y 2)⁻¹ := by rw [c24.eq]
        _ = y 4 * y 5 * y 3 * y 2 * (y 4 * y 3 * y 4) * (y 3)⁻¹ * (y 2)⁻¹ := by group
        _ = y 4 * y 5 * (y 3 * y 2 * y 3) * y 4 * (y 2)⁻¹ := by rw [← b34]; group
        _ = y 4 * (y 5 * y 2) * y 3 * (y 2 * y 4) * (y 2)⁻¹ := by rw [b23]; group
        _ = (y 4 * y 2) * y 5 * y 3 * y 4 := by rw [← c25.eq, c24.eq]; group
        _ = y 2 * skipMover y := by rw [← c24.eq, skipMover]; group
    rw [hp] at h1
    exact h1
  have hea' : Commute (T.e m) (T.a m) := hea m m (by omega) (by omega) (by omega) (by omega)
  have hQK : Commute (T.a m * T.e m) (T.outerPair (m + 1)) := by
    refine Commute.mul_left ?_ ?_ <;> rw [outerPair, hS]
    · exact (((hea (m + 1) m (by omega) (by omega) (by omega) (by omega)).symm.inv_right).mul_right
        ((((hea (m + 2) m (by omega) (by omega) (by omega) (by omega)).symm.mul_right
          hea'.symm).mul_right (Commute.refl _)).mul_right
            (h.a_a (by omega) (by omega) (by omega) hk'))).mul_right hs3.symm.inv_right
    · exact (((h.e_e (by omega) (by omega) (by omega) (by omega)).inv_right).mul_right
        ((((h.e_e (by omega) (by omega) (by omega) (by omega)).mul_right
          (Commute.refl _)).mul_right hea').mul_right
            (hea m (m + 1) (by omega) (by omega) (by omega) hk'))).mul_right hs2.symm.inv_right
  show shiftMover (T.localTwist (m + 1)) * T.e (m + 1) *
    (shiftMover (T.localTwist (m + 1)))⁻¹ = _
  rw [shiftMover, show ∀ p q r : G, p * q * r * (p * q)⁻¹ = p * (q * r * q⁻¹) * p⁻¹ from
    fun p q r => by group, show skipMover (T.localTwist (m + 1)) * T.e (m + 1) *
    (skipMover (T.localTwist (m + 1)))⁻¹ = T.outerPair (m + 1) from hskip]
  refine conj_eq_of_mul_eq ?_
  rw [show T.localTwist (m + 1) 2 * T.localTwist (m + 1) 3 * T.localTwist (m + 1) 1 *
      T.localTwist (m + 1) 2 = T.b m * (T.a m * T.e m) * T.b m by
    simp only [localTwist, Nat.add_sub_cancel]; group]
  refine move hK (h.s_braid hk hk') hQK ?_
  have hq : Commute (T.e m * T.a m) (T.e (m + 2) * T.a (m + 1)) :=
    ((h.e_e (by omega) (by omega) (by omega) (by omega)).mul_right
      (hea m (m + 1) (by omega) (by omega) (by omega) hk')).mul_left
    ((hea (m + 2) m (by omega) (by omega) (by omega) (by omega)).symm.mul_right
      (h.a_a (by omega) (by omega) (by omega) hk'))
  have hqe : Commute (T.e (m + 1)) (T.e m * T.a m) :=
    (h.e_e (by omega) (by omega) (by omega) (by omega)).mul_right
      (hea (m + 1) m (by omega) (by omega) (by omega) (by omega))
  rw [outerPair, hS, ← hea'.eq, show T.e (m + 2) * T.e m * T.a m * T.a (m + 1) =
      T.e (m + 2) * (T.e m * T.a m * T.a (m + 1)) by group,
    show T.e m * T.a m * T.a (m + 1) = T.a (m + 1) * (T.e m * T.a m) from
      ((hea m (m + 1) (by omega) (by omega) (by omega) hk').mul_left
        (h.a_a (by omega) (by omega) (by omega) hk')).eq,
    show (T.s (m + 1))⁻¹ * ((T.e (m + 1))⁻¹ * (T.e (m + 2) * (T.a (m + 1) * (T.e m * T.a m))) *
      (T.s (m + 1))⁻¹)⁻¹ * (T.e m * T.a m) = (T.e m * T.a m)⁻¹ * ((T.a (m + 1))⁻¹ *
        (T.e (m + 2))⁻¹) * (T.e (m + 1) * (T.e m * T.a m)) by group, hqe.eq,
    show ((T.a (m + 1))⁻¹ * (T.e (m + 2))⁻¹) = (T.e (m + 2) * T.a (m + 1))⁻¹ by group,
    hq.inv_inv.eq, show ∀ p q r : G, p⁻¹ * q⁻¹ * (q * r) = p⁻¹ * r from fun p q r => by group]
  exact (((h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).mul_right
    (h.b_a (by omega) (by omega) (by omega) hk' (by omega) (by omega))).inv_right.mul_right
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega))).symm

/-- **The lantern at a handle**: the widening word makes the next prefix of the prefix. -/
theorem lanternWord_widen {k : ℕ} (hk : 2 ≤ k) (hk' : k < g) :
    lanternWord (T.localTwist k) 2 = T.e (k + 1) := by
  obtain ⟨h1, h0⟩ := h.lanternWord_pairs hk hk'
  refine (h.isLanternChain hk hk').widen_eq (fun i hi => ?_)
    (h.e_braid (by omega) (by omega)) ?_
  · interval_cases i <;> simp only [localTwist]
    exacts [h.e_e (by omega) (by omega) (by omega) (by omega),
      h.e_e (by omega) (by omega) (by omega) (by omega),
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).symm,
      h.e_a (by omega) (by omega) (by omega) (by omega),
      (h.b_e (by omega) (by omega) (by omega) (by omega) (by omega)).symm,
      h.e_a (by omega) (by omega) (by omega) (by omega)]
  · rw [h1, h0]
    show T.e k * T.outerPair k * T.s k = T.e (k - 1) * T.a (k - 1) * T.a k * T.e (k + 1)
    rw [outerPair, lanternHoles, show T.e k * ((T.e k)⁻¹ * (T.e (k + 1) * T.e (k - 1) *
      T.a (k - 1) * T.a k) * (T.s k)⁻¹) * T.s k =
        T.e (k + 1) * (T.e (k - 1) * T.a (k - 1) * T.a k) by group]
    exact (((h.e_e (by omega) (by omega) (by omega) (by omega)).mul_right
      (h.e_a (by omega) (by omega) (by omega) (by omega))).mul_right
      (h.e_a (by omega) (by omega) (by omega) hk')).eq

/-- The words for the curves round the first holes are the prefixes. -/
theorem holesWord_eq : ∀ {j : ℕ}, 1 ≤ j → j ≤ g → holesWord T.chainTwist j = T.e j
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, _ => h.e_one.symm
  | 2, _, _ => rfl
  | j + 3, _, hj => by
    have h2 := holesWord_eq (j := j + 2) (by omega) (by omega)
    have h1 := holesWord_eq (j := j + 1) (by omega) (by omega)
    have e2 : T.chainTwist (2 * j + 2) = T.b (j + 1) := chainTwist_even (k := j + 1) (by omega)
    have e3 : T.chainTwist (2 * j + 3) = T.a (j + 1) := chainTwist_odd (k := j + 1) (by omega)
    have e4 : T.chainTwist (2 * j + 4) = T.b (j + 2) := chainTwist_even (k := j + 2) (by omega)
    have e5 : T.chainTwist (2 * j + 5) = T.a (j + 2) := chainTwist_odd (k := j + 2) (by omega)
    have e6 : T.chainTwist (2 * j + 6) = T.b (j + 3) := chainTwist_even (k := j + 3) (by omega)
    rw [← h.lanternWord_widen (k := j + 2) (by omega) (by omega)]
    simp only [holesWord, lanternWord, widenMover, localTwist, h2, h1, e2, e3, e4, e5, e6,
      Nat.succ_ne_zero, Matrix.cons_val, Nat.reduceEqDiff, ↓reduceIte]
    rfl

omit h in
/-- The product down the chain times the product up it is the product there and back. -/
theorem downWord_mul_upWord (T : HandleData G) : ∀ {m : ℕ}, 1 ≤ m →
    downWord m T.chainTwist * upWord m T.chainTwist = T.thereBack m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    simp [downWord, upWord, thereBack, chainTwist, List.range', mul_assoc]
  | m + 2, _ => by
    have ih := downWord_mul_upWord T (m := m + 1) (by omega)
    have e1 : T.chainTwist (2 * m + 3) = T.a (m + 1) := chainTwist_odd (k := m + 1) (by omega)
    have e2 : T.chainTwist (2 * m + 4) = T.b (m + 2) := chainTwist_even (k := m + 2) (by omega)
    have hr : List.range' 1 (2 * (m + 2)) =
        List.range' 1 (2 * (m + 1)) ++ [2 * m + 3, 2 * m + 4] := by
      rw [show 2 * (m + 2) = 2 * (m + 1) + 1 + 1 by omega, List.range'_concat,
        List.range'_concat, List.append_assoc]
      simp; omega
    simp only [downWord, upWord, hr, List.map_append, List.reverse_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, e1, e2, mul_one] at ih ⊢
    rw [show T.thereBack (m + 2) = T.b (m + 2) * (T.a (m + 1) * T.thereBack (m + 1) *
      T.a (m + 1)) * T.b (m + 2) from rfl, ← ih]
    group

end IsHandleTwists

/-- **Wajnryb's relations.** Twists along the handles of a closed surface of genus at least three
satisfy them. -/
theorem IsClosedHandleTwists.relations (h : T.IsClosedHandleTwists g) (hg : 3 ≤ g) :
    Relations g T.chainTwist := by
  have H := h.toIsHandleTwists
  have hy := H.isLanternChain (k := 2) le_rfl (by omega)
  have hlocal : ∀ i, i ≤ 6 → T.localTwist 2 i = T.chainTwist i := fun i hi => by
    interval_cases i <;> simp [localTwist, chainTwist, H.e_one]
  refine
  { three_le := hg
    braid := fun i hi hi' => ?_
    comm := fun i j hi hij hj => ?_
    braid_zero := ?_
    comm_zero := fun i hi hi4 hi' => ?_
    chain := ?_
    lantern := ?_
    hyper := ?_ }
  · rcases label_cases hi with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact H.d_braid le_rfl (by omega)
    · rw [chainTwist_even hk, chainTwist_odd hk]
      exact (H.a_braid hk (by omega)).symm
    · rw [chainTwist_odd hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        chainTwist_even (by omega)]
      exact H.a_braid' hk (by omega)
  · rcases label_cases hi with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
      rcases label_cases (i := j) (by omega) with rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;>
      (try simp only [chainTwist_even hk, chainTwist_odd hk, chainTwist_even hl,
        chainTwist_odd hl])
    · omega
    · rw [show T.chainTwist 1 = T.d 1 from rfl, chainTwist_even hl]
      exact (H.b_d hl (by omega) le_rfl (by omega) (by omega)).symm
    · rw [show T.chainTwist 1 = T.d 1 from rfl, chainTwist_odd hl]
      exact H.d_a le_rfl (by omega) hl (by omega)
    · omega
    · exact H.b_b hk (by omega) hl (by omega) (by omega)
    · exact H.b_a hk (by omega) hl (by omega) (by omega) (by omega)
    · omega
    · exact (H.b_a hl (by omega) hk (by omega) (by omega) (by omega)).symm
    · exact H.a_a hk (by omega) hl (by omega)
  · exact H.e_braid (k := 2) (by omega) (by omega)
  · rcases label_cases hi with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (H.d_e le_rfl (by omega) (by omega) (by omega)).symm
    · rw [chainTwist_even hk]
      exact (H.b_e hk (by omega) (by omega) (by omega) (by omega)).symm
    · rw [chainTwist_odd hk]
      exact H.e_a (by omega) (by omega) hk (by omega)
  · simpa only [otherWord, otherMover, hlocal _ (le_refl 6), hlocal 0 (by omega),
      hlocal 1 (by omega), hlocal 2 (by omega), hlocal 3 (by omega), hlocal 4 (by omega)]
      using hy.chain
  · have h2 := H.lanternWord_widen (k := 2) le_rfl (by omega)
    obtain ⟨h1, h0⟩ := H.lanternWord_pairs (k := 2) le_rfl (by omega)
    have e : ∀ j, lanternWord (T.localTwist 2) j = lanternWord T.chainTwist j := fun j => by
      fin_cases j <;> simp [lanternWord, skipMover, shiftMover, widenMover, hlocal]
    rw [← e, ← e, ← e, h2, h1, h0]
    show T.e 2 * T.outerPair 2 * T.s 2 = T.d 1 * T.a 1 * T.a 2 * T.e (2 + 1)
    rw [outerPair, lanternHoles, ← H.e_one, show T.e 2 * ((T.e 2)⁻¹ * (T.e (2 + 1) * T.e (2 - 1) *
      T.a (2 - 1) * T.a 2) * (T.s 2)⁻¹) * T.s 2 =
        T.e (2 + 1) * (T.e (2 - 1) * T.a (2 - 1) * T.a 2) by group]
    exact (((H.e_e (by omega) (by omega) (by omega) (by omega)).mul_right
      (H.e_a (by omega) (by omega) (by omega) (by omega))).mul_right
      (H.e_a (by omega) (by omega) (by omega) (by omega))).eq
  · have hg1 : 1 ≤ g := by omega
    have hc : Commute (T.thereBack g) (T.e g) := by
      obtain ⟨hd, -⟩ := H.swap hg1 le_rfl
      rw [h.e_last] at hd ⊢
      exact hd
    rw [hyperWord, H.holesWord_eq hg1 le_rfl, mul_assoc (T.e g) (downWord g T.chainTwist),
      IsHandleTwists.downWord_mul_upWord T hg1]
    exact ((Commute.refl _).mul_left hc).mul_left (Commute.refl _)

end Lyubashenko.MappingClass.HandleData
