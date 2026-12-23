import Canon.Lemmas.Quantum.SymplecticCode.Cleaning
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# The tradeoff `k d² ≤ c n` for symplectic codes on a subset of the square lattice

With generators confined to boxes of side `r`, every square of side at most about `d / (8 r)` is
correctable, by expanding square after square. A periodic pattern of squares, strips and corners
then cuts the qubits into two correctable sets and the corners, and a suitable shift of the
pattern puts at most `9 r² n / T²` qubits into the corners.
-/

namespace Quantum.SymplecticCode

variable {ι : Type*} [Fintype ι] {α : Type*}

/-- A correctable square grows by `r` on each side while its frame has fewer than `d` sites, so
every square of side `T` with `4 r (T + r) < d` is correctable. -/
theorem correctable_square (pos : ι → ℤ × ℤ) (hpos : Function.Injective pos)
    (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {r d : ℕ} (hr : 1 ≤ r)
    (hloc : ∀ a i j, g a i ≠ 0 → g a j ≠ 0 →
      |(pos i).1 - (pos j).1| < r ∧ |(pos i).2 - (pos j).2| < r)
    (hd : ∀ v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)),
      v ∉ Submodule.span (ZMod 2) (Set.range g) → d ≤ {i | v i ≠ 0}.ncard) :
    ∀ T : ℕ, 4 * r * (T + r) < d → ∀ a b : ℤ,
      Correctable (Submodule.span (ZMod 2) (Set.range g))
        (pos ⁻¹' ↑(Finset.Ico a (a + T) ×ˢ Finset.Ico b (b + T))) := by
  intro T
  induction T with
  | zero =>
    intro _ a b
    simpa using correctable_empty _
  | succ R ih =>
    intro hR a b
    have hR' : 4 * r * (R + r) < d := by nlinarith
    set small := Finset.Ico a (a + (R : ℤ)) ×ˢ Finset.Ico b (b + (R : ℤ)) with hsmall
    set big := Finset.Ico (a - r) (a + (R : ℤ) + r) ×ˢ Finset.Ico (b - r) (b + (R : ℤ) + r)
      with hbig
    have hsub : small ⊆ big := Finset.product_subset_product
      (Finset.Ico_subset_Ico (by lia) (by lia)) (Finset.Ico_subset_Ico (by lia) (by lia))
    have hcard : (pos ⁻¹' ↑(big \ small)).ncard < d := by
      refine lt_of_le_of_lt (Set.ncard_le_ncard_of_injOn (t := ↑(big \ small)) pos (fun i hi => hi)
        hpos.injOn) ?_
      rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hsub, hbig, hsmall,
        Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico, Int.card_Ico,
        Int.card_Ico, show (a + (R : ℤ) + r - (a - r)).toNat = R + 2 * r by lia,
        show (a + (R : ℤ) - a).toNat = R by lia, show (b + (R : ℤ) - b).toNat = R by lia,
        show (b + (R : ℤ) + r - (b - r)).toNat = R + 2 * r by lia]
      rw [show (R + 2 * r) * (R + 2 * r) = R * R + 4 * r * (R + r) by ring]
      lia
    have hgrow := (ih hR' a b).union_of_boundary g hg (correctable_of_card_lt hd hcard) ?_
    · refine hgrow.mono fun i hi => ?_
      simp only [Set.mem_union, Set.mem_preimage, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe,
        hbig, hsmall, Finset.mem_product, Finset.mem_Ico, Nat.cast_add, Nat.cast_one] at hi ⊢
      grind
    · rintro x ⟨i, hi, hxi⟩ j hxj
      have h := hloc x i j hxi hxj
      rw [abs_lt, abs_lt] at h
      simp only [Set.mem_union, Set.mem_preimage, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe,
        hbig, hsmall, Finset.mem_product, Finset.mem_Ico] at hi ⊢
      lia

/-- Two integers less than `r` apart whose residues modulo `T` lie in a common window `[lo, hi)`,
with `hi - lo + r ≤ T + 1`, have the same quotient by `T`. -/
theorem ediv_eq_of_abs_sub_lt {T r lo hi a b : ℤ} (hT : 0 < T) (hab : |a - b| < r)
    (ha : lo ≤ a % T ∧ a % T < hi) (hb : lo ≤ b % T ∧ b % T < hi) (hw : hi - lo + r ≤ T + 1) :
    a / T = b / T := by
  have e1 := Int.mul_ediv_add_emod a T
  have e2 := Int.mul_ediv_add_emod b T
  rw [abs_lt] at hab
  rcases lt_trichotomy (a / T) (b / T) with h | h | h
  · have : T * (a / T + 1) ≤ T * (b / T) := mul_le_mul_of_nonneg_left h hT.le
    linarith
  · exact h
  · have : T * (b / T + 1) ≤ T * (a / T) := mul_le_mul_of_nonneg_left h hT.le
    linarith

/-- An integer with residue modulo `T` below `r` is at least `r` away from one with residue in
`[2 r, T - r)`. -/
theorem le_abs_sub_of_emod {T r a b : ℤ} (hT : 0 < T) (ha : a % T < r)
    (hb : 2 * r ≤ b % T ∧ b % T < T - r) : r ≤ |a - b| := by
  have e1 := Int.mul_ediv_add_emod a T
  have e2 := Int.mul_ediv_add_emod b T
  have ha0 := Int.emod_nonneg a hT.ne'
  by_contra hab
  rw [not_le, abs_lt] at hab
  rcases lt_trichotomy (a / T) (b / T) with h | h | h
  · have : T * (a / T + 1) ≤ T * (b / T) := mul_le_mul_of_nonneg_left h hT.le
    linarith
  · rw [h] at e1
    linarith
  · have : T * (b / T + 1) ≤ T * (a / T) := mul_le_mul_of_nonneg_left h hT.le
    linarith

/-- At most `3 r` shifts in `[0, T)` move a given integer into the corner residues
`[0, 2 r) ∪ [T - r, T)` modulo `T`. -/
theorem card_filter_shift_le {T r : ℕ} (hT : 1 ≤ T) (x : ℤ) :
    ((Finset.range T).filter fun s : ℕ =>
      (x + s) % (T : ℤ) < 2 * r ∨ (T : ℤ) - r ≤ (x + s) % (T : ℤ)).card ≤ 3 * r := by
  have h := Finset.card_le_card_of_injOn (fun s : ℕ => (x + s) % (T : ℤ))
    (s := (Finset.range T).filter fun s : ℕ =>
      (x + s) % (T : ℤ) < 2 * r ∨ (T : ℤ) - r ≤ (x + s) % (T : ℤ))
    (t := Finset.Ico (0 : ℤ) (2 * r) ∪ Finset.Ico ((T : ℤ) - r) T) ?_ ?_
  · refine h.trans ((Finset.card_union_le _ _).trans ?_)
    rw [Int.card_Ico, Int.card_Ico]
    lia
  · intro s hs
    have h0 := Int.emod_nonneg (x + s) (show (T : ℤ) ≠ 0 by lia)
    have h1 := Int.emod_lt_of_pos (x + s) (show (0 : ℤ) < T by lia)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range, Finset.coe_union,
      Finset.coe_Ico, Set.mem_union, Set.mem_Ico] at hs ⊢
    lia
  · intro s hs s' hs' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hs hs'
    have hdvd : (T : ℤ) ∣ ((s' : ℤ) - s) := by
      have := Int.ModEq.dvd (show Int.ModEq (T : ℤ) (x + s) (x + s') from he)
      rwa [add_sub_add_left_eq_sub] at this
    have : (s' : ℤ) - s = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; lia)
    lia

/-- The tradeoff for symplectic codes: on a finite subset of the square lattice with generators
confined to boxes of side `r`, if the code has `k` logical qubits and every nontrivial logical
vector has support at least `d`, then `k d² ≤ 2304 r⁴ n`. -/
theorem mul_sq_le_mul_card (pos : ι → ℤ × ℤ) (hpos : Function.Injective pos)
    (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {r d k : ℕ} (hr : 1 ≤ r)
    (hloc : ∀ a i j, g a i ≠ 0 → g a j ≠ 0 →
      |(pos i).1 - (pos j).1| < r ∧ |(pos i).2 - (pos j).2| < r)
    (hd : ∀ v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)),
      v ∉ Submodule.span (ZMod 2) (Set.range g) → d ≤ {i | v i ≠ 0}.ncard)
    (hk : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range g)) + k = Fintype.card ι) :
    k * d ^ 2 ≤ 2304 * r ^ 4 * Fintype.card ι := by
  classical
  set n := Fintype.card ι
  by_cases hsmall : d ≤ 16 * r ^ 2
  · calc k * d ^ 2 ≤ n * (16 * r ^ 2) ^ 2 :=
          Nat.mul_le_mul (by lia) (Nat.pow_le_pow_left hsmall 2)
      _ ≤ 2304 * r ^ 4 * n := by
          rw [show n * (16 * r ^ 2) ^ 2 = 256 * r ^ 4 * n by ring]
          exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (by lia))
  rw [not_le] at hsmall
  set T := d / (8 * r)
  have hTlo : 8 * r * T ≤ d := Nat.mul_div_le d (8 * r)
  have hThi : d < 8 * r * (T + 1) := Nat.lt_mul_div_succ d (by lia)
  have h2r : 2 * r ≤ T := by
    have : 8 * r * (2 * r) < 8 * r * (T + 1) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left this
    lia
  have hTcond : 4 * r * (T + r) < d := by nlinarith
  have hsq := correctable_square pos hpos g hg hr hloc hd T hTcond
  let near : ℤ → Prop := fun x => x % (T : ℤ) < 2 * r ∨ (T : ℤ) - r ≤ x % (T : ℤ)
  let X : ℕ × ℕ → ι → ℤ := fun st i => (pos i).1 + st.1
  let Y : ℕ × ℕ → ι → ℤ := fun st i => (pos i).2 + st.2
  let corner : ℕ × ℕ → Finset ι := fun st =>
    Finset.univ.filter fun i => near (X st i) ∧ near (Y st i)
  set box : Finset (ℕ × ℕ) := Finset.range T ×ˢ Finset.range T
  -- a shift of the pattern with few qubits in the corners
  obtain ⟨st, hst, hstC⟩ : ∃ st ∈ box, T ^ 2 * (corner st).card ≤ 9 * r ^ 2 * n := by
    refine Finset.exists_le_of_sum_le (by simp [box]; lia) ?_
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
      show box.card = T ^ 2 by simp [box, sq]]
    refine Nat.mul_le_mul_left _ ?_
    simp only [corner, Finset.card_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (9 * r ^ 2) fun i _ => ?_).trans_eq ?_
    · rw [← Finset.card_filter]
      refine (Finset.card_le_card (t :=
        ((Finset.range T).filter fun s : ℕ => near ((pos i).1 + s)) ×ˢ
          ((Finset.range T).filter fun t : ℕ => near ((pos i).2 + t))) ?_).trans ?_
      · intro p hp
        simp only [box, X, Y, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
      · rw [Finset.card_product, show 9 * r ^ 2 = 3 * r * (3 * r) by ring]
        exact Nat.mul_le_mul (card_filter_shift_le (by lia) _) (card_filter_shift_le (by lia) _)
    · rw [Finset.card_univ, smul_eq_mul, mul_comm]
  set A : Set ι := {i | (r : ℤ) ≤ X st i % (T : ℤ) ∧ (r : ℤ) ≤ Y st i % (T : ℤ)}
  set B : Set ι := {i | i ∉ A ∧ i ∉ corner st}
  have hT0 : (0 : ℤ) < T := by lia
  have hXlt : ∀ i, X st i % (T : ℤ) < T := fun i => Int.emod_lt_of_pos _ hT0
  have hYlt : ∀ i, Y st i % (T : ℤ) < T := fun i => Int.emod_lt_of_pos _ hT0
  have hpart : ∀ (P : ι → Prop) (p q : ℤ), (∀ i, P i → X st i / (T : ℤ) = p ∧
      Y st i / (T : ℤ) = q) → Correctable (Submodule.span (ZMod 2) (Set.range g)) {i | P i} := by
    intro P p q hP
    refine (hsq (p * T - st.1) (q * T - st.2)).mono fun i hi => ?_
    obtain ⟨h1, h2⟩ := hP i hi
    have e1 := Int.mul_ediv_add_emod (X st i) T
    have e2 := Int.mul_ediv_add_emod (Y st i) T
    rw [h1] at e1
    rw [h2] at e2
    have := Int.emod_nonneg (X st i) hT0.ne'
    have := Int.emod_nonneg (Y st i) hT0.ne'
    have := hXlt i
    have := hYlt i
    simp only [X, Y] at *
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hclose : ∀ a i j, g a i ≠ 0 → g a j ≠ 0 →
      |X st i - X st j| < r ∧ |Y st i - Y st j| < r := fun a i j hi hj => by
    simpa [X, Y] using hloc a i j hi hj
  have hA : Correctable (Submodule.span (ZMod 2) (Set.range g)) A := by
    refine correctable_of_separated g (fun i => (X st i / (T : ℤ), Y st i / (T : ℤ)))
      (fun a i hi j hj hai haj => ?_) fun p => hpart _ p.1 p.2 fun i hi => ?_
    · exact Prod.ext (ediv_eq_of_abs_sub_lt hT0 (hclose a i j hai haj).1 ⟨hi.1, hXlt i⟩
          ⟨hj.1, hXlt j⟩ (by lia))
        (ediv_eq_of_abs_sub_lt hT0 (hclose a i j hai haj).2 ⟨hi.2, hYlt i⟩
          ⟨hj.2, hYlt j⟩ (by lia))
    · exact ⟨congrArg Prod.fst hi.2, congrArg Prod.snd hi.2⟩
  have hBmem : ∀ i ∈ B, (X st i % (T : ℤ) < r ∧ ¬near (Y st i)) ∨
      (Y st i % (T : ℤ) < r ∧ ¬near (X st i)) := by
    intro i hi
    have hnA : ¬((r : ℤ) ≤ X st i % (T : ℤ) ∧ (r : ℤ) ≤ Y st i % (T : ℤ)) := hi.1
    have hnC : ¬(near (X st i) ∧ near (Y st i)) := fun h => hi.2 (by simpa [corner] using h)
    simp only [near] at hnC ⊢
    lia
  have hB : Correctable (Submodule.span (ZMod 2) (Set.range g)) B := by
    refine correctable_of_separated g (fun i => ((X st i / (T : ℤ), Y st i / (T : ℤ)),
      decide (X st i % (T : ℤ) < r))) (fun a i hi j hj hai haj => ?_) fun p => hpart _ p.1.1 p.1.2
        fun i hi => ?_
    · obtain ⟨hx, hy⟩ := hclose a i j hai haj
      have := Int.emod_nonneg (X st i) hT0.ne'
      have := Int.emod_nonneg (X st j) hT0.ne'
      have := Int.emod_nonneg (Y st i) hT0.ne'
      have := Int.emod_nonneg (Y st j) hT0.ne'
      rcases hBmem i hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
        rcases hBmem j hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
          simp only [near, not_or, not_lt, not_le] at hi2 hj2
      · refine Prod.ext (Prod.ext ?_ ?_) (by simp [hi1, hj1])
        · exact ediv_eq_of_abs_sub_lt hT0 hx ⟨by assumption, hi1⟩ ⟨by assumption, hj1⟩ (by lia)
        · exact ediv_eq_of_abs_sub_lt hT0 hy hi2 hj2 (by lia)
      · exact absurd hx (not_lt.mpr (le_abs_sub_of_emod hT0 hi1 hj2))
      · exact absurd hx (not_lt.mpr ((le_abs_sub_of_emod hT0 hj1 hi2).trans_eq (abs_sub_comm _ _)))
      · refine Prod.ext (Prod.ext ?_ ?_) ?_
        · exact ediv_eq_of_abs_sub_lt hT0 hx hi2 hj2 (by lia)
        · exact ediv_eq_of_abs_sub_lt hT0 hy ⟨by assumption, hi1⟩ ⟨by assumption, hj1⟩ (by lia)
        · simp only [decide_eq_decide]
          lia
    · exact ⟨congrArg (fun q => q.1.1) hi.2, congrArg (fun q => q.1.2) hi.2⟩
  have hrank := finrank_orthogonal_le_add g hg hA hB (C := ↑(corner st)) fun i => by
    by_cases h1 : i ∈ A
    · exact Or.inl h1
    · by_cases h2 : i ∈ corner st
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
  rw [Set.ncard_coe_finset] at hrank
  have hsum := finrank_add_finrank_orthogonal (Submodule.span (ZMod 2) (Set.range g))
  have hkC : k ≤ (corner st).card := by lia
  have hd16 : d ≤ 16 * r * T := by nlinarith
  calc k * d ^ 2 ≤ (corner st).card * (16 * r * T) ^ 2 :=
        Nat.mul_le_mul hkC (Nat.pow_le_pow_left hd16 2)
    _ = 256 * r ^ 2 * (T ^ 2 * (corner st).card) := by ring
    _ ≤ 256 * r ^ 2 * (9 * r ^ 2 * n) := Nat.mul_le_mul_left _ hstC
    _ = 2304 * r ^ 4 * n := by ring

end Quantum.SymplecticCode
