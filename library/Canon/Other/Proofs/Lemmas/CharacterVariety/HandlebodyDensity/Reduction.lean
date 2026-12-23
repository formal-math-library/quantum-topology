import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Solve

/-!
# Generic representations are twisted handlebody representations

A representation of the surface group that is generic for the pants decomposition of the doubled
disc with holes is got from a representation of the handlebody by twisting along the curves of
that decomposition with elements of the centralisers of their matrices.
-/

open scoped MatrixGroups

namespace Canon.CharacterVariety.HandlebodyDensity

variable {K : Type*} [Field K]

/-- A trace is free of torsion if no root of unity is an eigenvalue for it. -/
def IsTorsionFreeTrace (a : K) : Prop := ∀ t : K, t + t⁻¹ = a → ∀ n, 0 < n → t ^ n ≠ 1

/-- A trace free of torsion is neither `2` nor `-2`. -/
lemma IsTorsionFreeTrace.sq_ne_four {a : K} (h : IsTorsionFreeTrace a) (h2 : (2 : K) ≠ 0) :
    a ^ 2 ≠ 4 := fun e => by
  have hinv : ((2 : K) / a) * (a / 2) = 1 := by
    have : a ≠ 0 := fun e0 => h2 (by
      rw [e0] at e; exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -e))
    field_simp
  refine h (a / 2) ?_ 2 two_pos (by field_simp; linear_combination e)
  rw [inv_eq_of_mul_eq_one_left hinv]
  have : a ≠ 0 := fun e0 => by simp [e0] at hinv
  field_simp
  linear_combination -e

/-- Genericity of a tuple for the pants decomposition of the doubled disc with holes. -/
structure IsGeneric (g : ℕ) (T : Tuple SL(2, K)) : Prop where
  hole : ∀ i < g, IsTorsionFreeTrace (sTr (T.x i))
  upper : ∀ j, 0 < j → j ≤ g → IsTorsionFreeTrace (sTr (prefixProd T.x j))
  lower : ∀ j < g, IsTorsionFreeTrace (sTr (suffixProd g T.y j))
  upperPants : ∀ j, 0 < j → j < g → fricke (sTr (prefixProd T.x j)) (sTr (T.x j))
    (sTr (prefixProd T.x (j + 1))) ≠ 2
  lowerPants : ∀ j, j + 1 < g → fricke (sTr (T.y j)) (sTr (suffixProd g T.y (j + 1)))
    (sTr (suffixProd g T.y j)) ≠ 2
  middle : ∀ j, 0 < j → j < g → fricke (sTr (prefixProd T.x j)) (sTr (suffixProd g T.y j))
    (sTr (prefixProd T.x g)) ≠ 2

/-- Two conjugators between the same elements differ by a centralising one. -/
lemma commute_of_conj_eq {G : Type*} [Group G] {a b z w : G} (ha : a * z * a⁻¹ = w)
    (hb : b * z * b⁻¹ = w) : Commute (a⁻¹ * b) z := by
  show _ = _
  calc a⁻¹ * b * z = a⁻¹ * (b * z * b⁻¹) * b := by group
    _ = a⁻¹ * (a * z * a⁻¹) * b := by rw [hb, ha]
    _ = z * (a⁻¹ * b) := by group

/-- Conjugating back after a conjugation. -/
lemma conj_conj_inv {G : Type*} [Group G] {a b z w : G} (h : a * z * a⁻¹ = w) :
    b⁻¹ * a * z * (b⁻¹ * a)⁻¹ = b⁻¹ * w * b := by rw [← h]; group

variable [IsAlgClosed K] [CharZero K]

/-- A property of tuples that only sees the first `g` entries, holds for handlebody tuples and
passes to twists by elements commuting with a twisted curve of torsion free trace holds for every
generic tuple satisfying the relation. -/
theorem of_handlebody_of_act {g : ℕ} (hg : 0 < g) (Q : Tuple SL(2, K) → Prop)
    (hcongr : ∀ T T' : Tuple SL(2, K), (∀ i < g, T.x i = T'.x i) →
      (∀ i < g, T.s i = T'.s i) →
      Q T → Q T')
    (hbase : ∀ X, Q (Tuple.handlebody X))
    (hact : ∀ (τ : Twist), τ.Valid g → ∀ (m : SL(2, K)) (T : Tuple SL(2, K)),
      Commute m (τ.center g T) → IsTorsionFreeTrace (sTr (τ.center g T)) → Q T →
        Q (τ.act m T))
    {T : Tuple SL(2, K)} (hT : IsGeneric g T) (hrel : T.Relation g) : Q T := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨X₀, hX, hP, hS⟩ := exists_handlebody_traces T.x T.y hg
    (fun i _ => sTr_conj _ _) hrel ((hT.upper g hg le_rfl).sq_ne_four h2) hT.middle
  have hh : ∀ j, ∃ k : SL(2, K), j < g → k * X₀ j * k⁻¹ = T.x j ∧
      k * prefixProd X₀ j * k⁻¹ = prefixProd T.x j ∧
      k * prefixProd X₀ (j + 1) * k⁻¹ = prefixProd T.x (j + 1) := by
    intro j
    by_cases hj : j < g
    · suffices ∃ k : SL(2, K), k * X₀ j * k⁻¹ = T.x j ∧
          k * prefixProd X₀ j * k⁻¹ = prefixProd T.x j by
        obtain ⟨k, h1, h3⟩ := this
        refine ⟨k, fun _ => ⟨h1, h3, ?_⟩⟩
        rw [prefixProd_succ, prefixProd_succ, ← h1, ← h3]
        group
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · obtain ⟨k, hk⟩ := exists_conj_of_sTr_eq (A := X₀ 0) (B := T.x 0)
          (by rw [hX 0 hj]; exact (hT.hole 0 hj).sq_ne_four h2) (hX 0 hj)
        exact ⟨k, hk, by simp⟩
      · obtain ⟨k, hk1, hk2⟩ := exists_conj_pair
          (A := prefixProd X₀ j) (B := X₀ j) (A' := prefixProd T.x j) (B' := T.x j)
          (by rw [hP j hj.le]; exact (hT.upper j h0 hj.le).sq_ne_four h2)
          (by rw [← prefixProd_succ, hP j hj.le, hP (j + 1) hj, hX j hj]
              exact hT.upperPants j h0 hj)
          (hP j hj.le) (hX j hj) (by rw [← prefixProd_succ, ← prefixProd_succ, hP (j + 1) hj])
        exact ⟨k, hk2, hk1⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose h hh using hh
  set H := h (g - 1)
  set X : ℕ → SL(2, K) := fun i => H * X₀ i * H⁻¹ with hXdef
  have hpX : ∀ j, prefixProd X j = H * prefixProd X₀ j * H⁻¹ := prefixProd_conj H X₀
  set q : ℕ → SL(2, K) := fun j => h j * H⁻¹ with hqdef
  have hq : ∀ j < g, q j * X j * (q j)⁻¹ = T.x j ∧
      q j * prefixProd X j * (q j)⁻¹ = prefixProd T.x j ∧
      q j * prefixProd X (j + 1) * (q j)⁻¹ = prefixProd T.x (j + 1) := fun j hj => by
    obtain ⟨e1, e2, e3⟩ := hh j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [← e1, hXdef, hqdef]; group
    · rw [← e2, hpX, hqdef]; group
    · rw [← e3, hpX, hqdef]; group
  have hqlast : q (g - 1) = 1 := mul_inv_cancel H
  have hWX : prefixProd X g = prefixProd T.x g := by
    have := (hq (g - 1) (by omega)).2.2
    simpa [hqlast, Nat.sub_add_cancel hg] using this
  -- the upper sheet
  have inner : ∀ n < g, Q
      ⟨fun i => if i ≤ n then (q n)⁻¹ * q i * X i * ((q n)⁻¹ * q i)⁻¹ else X i,
      fun i => if i ≤ n then ((q n)⁻¹ * q i)⁻¹ else 1⟩ := by
    intro n hn
    induction n with
    | zero =>
      refine hcongr _ _ (fun i _ => ?_) (fun i _ => ?_) (hbase X) <;>
        by_cases hi : i ≤ 0 <;> simp [Tuple.handlebody, hi] <;>
        simp [Nat.le_zero.1 hi]
    | succ n ih =>
      have hcent : prefixProd (fun i => if i ≤ n then
          (q n)⁻¹ * q i * X i * ((q n)⁻¹ * q i)⁻¹ else X i) (n + 1) =
            prefixProd X (n + 1) := by
        have e := (hq n (by omega)).2.2
        rw [prefixProd_congr (y := fun i => (q n)⁻¹ * T.x i * ((q n)⁻¹)⁻¹) fun i hi => by
          rw [if_pos (by omega), inv_inv, conj_conj_inv (hq i (by omega)).1],
          prefixProd_conj, ← e]
        group
      have hc : Commute ((q (n + 1))⁻¹ * q n) (prefixProd X (n + 1)) :=
        commute_of_conj_eq (hq (n + 1) hn).2.1 (hq n (by omega)).2.2
      have ht : IsTorsionFreeTrace (sTr (prefixProd X (n + 1))) := by
        rw [hpX, sTr_conj, hP (n + 1) hn.le]
        exact hT.upper (n + 1) n.succ_pos hn.le
      refine hcongr _ _ (fun i _ => ?_) (fun i _ => ?_)
        (hact (.inner (n + 1)) (by simp only [Twist.Valid]; omega) ((q (n + 1))⁻¹ * q n) _
          (by rw [Twist.center, hcent]; exact hc)
          (by rw [Twist.center, hcent]; exact ht) (ih (by omega))) <;>
      · rcases lt_trichotomy i (n + 1) with hi | rfl | hi
        · simp only [Twist.act, if_pos (show i ≤ n by omega), if_pos hi,
            if_pos (show i ≤ n + 1 by omega)]
          group
        · simp [Twist.act]
        · simp [Twist.act, show ¬ i ≤ n by omega,
            show ¬ i ≤ n + 1 by omega]
  set A : Tuple SL(2, K) := ⟨T.x, fun i => (q i)⁻¹⟩
  have hA : Q A := hcongr _ _ (fun i hi => by
      simp only [A, if_pos (show i ≤ g - 1 by omega), hqlast, inv_one, one_mul]
      exact (hq i hi).1)
    (fun i hi => by simp [A, show i ≤ g - 1 by omega, hqlast]) (inner (g - 1) (by omega))
  have hyA : ∀ i < g, (q i)⁻¹ * T.x i * q i = X i := fun i hi => by
    rw [← (hq i hi).1]; group
  -- the lower sheet
  have hk : ∀ j, ∃ k : SL(2, K), j < g → k * X j * k⁻¹ = T.y j ∧
      k * suffixProd g X j * k⁻¹ = suffixProd g T.y j ∧
      k * suffixProd g X (j + 1) * k⁻¹ = suffixProd g T.y (j + 1) := by
    intro j
    by_cases hj : j < g
    · have sX : ∀ i ≤ g, sTr (suffixProd g X i) = sTr (suffixProd g T.y i) := fun i hi => by
        rw [suffixProd, hpX, hpX, ← hS i hi, ← sTr_conj H (suffixProd g X₀ i), suffixProd]
        congr 1
        group
      have xX : sTr (X j) = sTr (T.y j) := by
        rw [hXdef, sTr_conj, hX j hj, Tuple.y, sTr_conj]
      suffices ∃ k : SL(2, K), k * X j * k⁻¹ = T.y j ∧
          k * suffixProd g X (j + 1) * k⁻¹ = suffixProd g T.y (j + 1) by
        obtain ⟨k, h1, h3⟩ := this
        refine ⟨k, fun _ => ⟨h1, ?_, h3⟩⟩
        rw [suffixProd_eq_mul, suffixProd_eq_mul g T.y, ← h1, ← h3]
        group
      rcases (Nat.succ_le_of_lt hj).lt_or_eq with hj' | hj'
      · obtain ⟨k, hk1, hk2⟩ := exists_conj_pair
          (A := X j) (B := suffixProd g X (j + 1)) (A' := T.y j)
          (B' := suffixProd g T.y (j + 1))
          (by rw [hXdef, sTr_conj, hX j hj]; exact (hT.hole j hj).sq_ne_four h2)
          (by rw [← suffixProd_eq_mul, xX, sX _ hj, sX _ hj.le]; exact hT.lowerPants j hj')
          xX (sX _ hj) (by rw [← suffixProd_eq_mul, ← suffixProd_eq_mul, sX _ hj.le])
        exact ⟨k, hk1, hk2⟩
      · obtain ⟨k, hk⟩ := exists_conj_of_sTr_eq (A := X j) (B := T.y j)
          (by rw [hXdef, sTr_conj, hX j hj]; exact (hT.hole j hj).sq_ne_four h2) xX
        subst hj'
        exact ⟨k, hk, by simp [suffixProd_self]⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose k hk using hk
  have outer : ∀ n, n < g →
      Q ⟨T.x, fun i => if n ≤ i then (k n)⁻¹ * k i * (q i)⁻¹ else (q i)⁻¹⟩ := by
    intro n hn
    induction (show n ≤ g - 1 by omega) using Nat.decreasingInduction with
    | self =>
      refine hcongr _ _ (fun i _ => ?_) (fun i hi => ?_) hA
      · rfl
      by_cases hi' : g - 1 ≤ i
      · simp [A, show i = g - 1 by omega]
      · simp [A, hi']
    | of_succ n hn' ih =>
      set B : Tuple SL(2, K) :=
        ⟨T.x, fun i => if n + 1 ≤ i then (k (n + 1))⁻¹ * k i * (q i)⁻¹ else (q i)⁻¹⟩
      have hBy : ∀ i < g, n + 1 ≤ i → B.y i = (k (n + 1))⁻¹ * T.y i * k (n + 1) :=
          fun i hi hi' => by
        rw [← conj_conj_inv (hk i hi).1, ← hyA i hi]
        simp only [B, Tuple.y, if_pos hi']
        group
      have hcent : Twist.center g (.outer (n + 1)) B = suffixProd g X (n + 1) := by
        have e := (hk (n + 1) (by omega)).2.1
        have key : ∀ d ≤ g - (n + 1), suffixProd g B.y (g - d) =
            (k (n + 1))⁻¹ * suffixProd g T.y (g - d) * k (n + 1) := by
          intro d hd
          induction d with
          | zero => simp [suffixProd_self]
          | succ d ihd =>
            rw [suffixProd_eq_mul, suffixProd_eq_mul g T.y, show g - (d + 1) + 1 = g - d by omega,
              ihd (by omega), hBy _ (by omega) (by omega)]
            group
        have := key (g - (n + 1)) le_rfl
        rw [Nat.sub_sub_self (by omega)] at this
        rw [Twist.center, this, ← e]
        group
      have hc : Commute ((k n)⁻¹ * k (n + 1)) (suffixProd g X (n + 1)) :=
        commute_of_conj_eq (hk n (by omega)).2.2 (hk (n + 1) (by omega)).2.1
      have ht : IsTorsionFreeTrace (sTr (suffixProd g X (n + 1))) := by
        rw [← sTr_conj (k (n + 1)), (hk (n + 1) (by omega)).2.1]
        exact hT.lower (n + 1) (by omega)
      refine hcongr _ _ (fun i _ => ?_) (fun i _ => ?_)
        (hact (.outer (n + 1)) (by simp only [Twist.Valid]; omega) ((k n)⁻¹ * k (n + 1)) B
          (by rw [hcent]; exact hc) (by rw [hcent]; exact ht) (ih (by omega)))
      · rfl
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp [Twist.act, B, show ¬ n ≤ i by omega, show ¬ n < i by omega]
      · simp [Twist.act, B]
      · simp only [Twist.act, B, if_pos (show n ≤ i by omega),
          if_pos (show n + 1 ≤ i by omega)]
        group
  set B₀ : Tuple SL(2, K) := ⟨T.x, fun i => (k 0)⁻¹ * k i * (q i)⁻¹⟩
  have hB₀ : Q B₀ :=
    hcongr _ B₀ (fun i _ => rfl) (fun i _ => by simp [B₀]) (outer 0 hg)
  have hyB : ∀ i < g, B₀.y i = (k 0)⁻¹ * T.y i * k 0 := fun i hi => by
    rw [← conj_conj_inv (hk i hi).1, ← hyA i hi]
    simp only [B₀, Tuple.y]
    group
  set C : Tuple SL(2, K) := ⟨T.x, fun i => k i * (q i)⁻¹⟩
  have hC : Q C := by
    have e := (hk 0 hg).2.1
    rw [suffixProd_zero, suffixProd_zero, hWX, hrel] at e
    have hcent : Twist.center g (.outer 0) B₀ = prefixProd T.x g := by
      rw [Twist.center, suffixProd_zero, prefixProd_congr hyB]
      nth_rw 2 [← inv_inv (k 0)]
      rw [prefixProd_conj, hrel, inv_inv]
      conv_lhs => rw [← e]
      group
    have hc : Commute (k 0) (prefixProd T.x g) := mul_inv_eq_iff_eq_mul.1 e
    refine hcongr _ _ (fun i _ => ?_) (fun i _ => ?_)
      (hact (.outer 0) (Nat.zero_le g) (k 0) B₀ (by rw [hcent]; exact hc)
        (by rw [hcent]; exact hT.upper g hg le_rfl) hB₀)
    · rfl
    · simp [Twist.act, B₀, C, mul_assoc]
  -- the holes
  have handles : ∀ n ≤ g, Q ⟨T.x, fun i => if i < n then T.s i else k i * (q i)⁻¹⟩ := by
    intro n hn
    induction n with
    | zero => exact hcongr C _ (fun i _ => rfl) (fun i _ => by simp [C]) hC
    | succ n ih =>
      have hc : Commute ((k n * (q n)⁻¹)⁻¹ * T.s n) (T.x n) := by
        refine commute_of_conj_eq (w := T.y n) ?_ rfl
        rw [← (hk n (by omega)).1, ← hyA n (by omega)]
        group
      refine hcongr _ _ (fun i _ => ?_) (fun i _ => ?_)
        (hact (.handle n) (by simp only [Twist.Valid]; omega) _
          ⟨T.x, fun i => if i < n then T.s i else k i * (q i)⁻¹⟩ hc
          (hT.hole n (by omega)) (ih (by omega)))
      · rfl
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp [Twist.act, hi, hi.ne, show i < n + 1 by omega]
      · simp [Twist.act, ← mul_assoc]
      · simp [Twist.act, hi.ne', show ¬ i < n by omega, show ¬ i < n + 1 by omega]
  refine hcongr _ T (fun i _ => ?_) (fun i hi => ?_) (handles g le_rfl)
  · rfl
  · exact if_pos hi

end Canon.CharacterVariety.HandlebodyDensity
