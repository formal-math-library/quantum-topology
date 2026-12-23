/-
The graphical vectors of quantum `sl₂` in the coordinates of words: independence and spanning.
-/
import Canon.Lemmas.QuantumSl2.GraphicalInvariant
import Canon.Lemmas.QuantumSl2.BallotMatching
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.PiLex

/-!
# The graphical vectors span the invariants, in word coordinates

Let `k` be a field and `q` a unit of `k`. In the word model of
`Canon.Lemmas.QuantumSl2.GraphicalWords`:

* `QuantumSl2.WordModel.linearIndependent_arcCoeff`: the graphical vectors `arcCoeff q a` of the
  crossingless matchings `a` of `m` points are linearly independent, for every unit `q`: the word
  of `a`, with `0` at the left end and `1` at the right end of each arc, is the first word of
  `arcCoeff q a` in the lexicographic order, and its coefficient is `1`;
* `QuantumSl2.WordModel.mem_span_arcCoeff`: when `q` is not a root of unity, every function on the
  words of length `2n` that lives on the words of weight zero and is killed by `raiseOp` is a
  combination of graphical vectors.  Its leading word, in the order that compares two words at
  their last difference, is a ballot word, hence the word of a matching `a`; subtracting a
  multiple of `arcCoeff q a` moves the leading word up.

Read from the right, these are statements on the tensor powers of the fundamental weight module:

* `QuantumSl2.linearIndependent_matchingVector`: the vectors `matchingVector q a` are linearly
  independent;
* `QuantumSl2.span_matchingVector`: when `q` is not a root of unity they span the invariants of the
  `2n`-th tensor power.
-/

namespace QuantumSl2

namespace WordModel

variable {k : Type*} [Field k] (q : kˣ)

section Independent

variable {m : ℕ}

/-- The word of a matching: `0` at the left end of each arc and `1` at its right end. -/
def arcWord (a : Spider.CrossinglessMatching m) (i : Fin m) : Fin 2 :=
  if i < a.partner i then 0 else 1

theorem arcWord_eq_zero_iff (a : Spider.CrossinglessMatching m) (i : Fin m) :
    arcWord a i = 0 ↔ i < a.partner i := by
  unfold arcWord
  split_ifs with h <;> simp [h]

/-- A crossingless matching is determined by the left ends of its arcs. -/
theorem arcWord_injective : Function.Injective (arcWord (m := m)) := by
  intro a b h
  have hiff : ∀ i, i < a.partner i ↔ i < b.partner i := fun i => by
    rw [← arcWord_eq_zero_iff, ← arcWord_eq_zero_iff, h]
  have key : ∀ d : ℕ, ∀ i : Fin m, i < a.partner i → (a.partner i : ℕ) - i = d →
      b.partner i = a.partner i := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi hd
      have hib : i < b.partner i := (hiff i).1 hi
      rcases lt_trichotomy (b.partner i) (a.partner i) with hlt | heq | hgt
      · exfalso
        obtain ⟨h1, h2⟩ := partner_mem_Ioo a ⟨hib, hlt⟩
        have h3 : ¬ b.partner i < a.partner (b.partner i) := fun h3 => by
          have := (hiff (b.partner i)).1 h3
          rw [b.involutive i] at this
          exact lt_asymm this hib
        have h4 : a.partner (b.partner i) < b.partner i :=
          lt_of_le_of_ne (not_lt.1 h3) (a.ne_self _)
        have h5 := ih ((a.partner (a.partner (b.partner i)) : ℕ) - (a.partner (b.partner i) : ℕ))
          (by rw [a.involutive]; subst hd; simp only [Fin.lt_def] at h1 hlt h4 hi; omega)
          (a.partner (b.partner i)) (by rw [a.involutive]; exact h4) rfl
        rw [a.involutive] at h5
        exact ne_of_gt h1 (b.involutive.injective h5)
      · exact heq
      · exfalso
        have hai : a.partner (a.partner i) = i := a.involutive i
        obtain ⟨h1, h2⟩ := partner_mem_Ioo b ⟨hi, hgt⟩
        have h3 : ¬ a.partner i < b.partner (a.partner i) := fun h3 => by
          have := (hiff (a.partner i)).2 h3
          rw [hai] at this
          exact lt_asymm this hi
        have h4 : b.partner (a.partner i) < a.partner i :=
          lt_of_le_of_ne (not_lt.1 h3) (b.ne_self _)
        have h6 : b.partner (a.partner i) < a.partner (b.partner (a.partner i)) :=
          (hiff _).2 (by rw [b.involutive]; exact h4)
        obtain ⟨h7, h8⟩ := partner_mem_Ioo a ⟨h1, h4⟩
        have h5 := ih ((a.partner (b.partner (a.partner i)) : ℕ) - (b.partner (a.partner i) : ℕ))
          (by subst hd; simp only [Fin.lt_def] at h1 h4 h6 h7 h8 hi; omega)
          (b.partner (a.partner i)) h6 rfl
        rw [b.involutive] at h5
        exact ne_of_lt h8 h5.symm
  refine Spider.CrossinglessMatching.ext (funext fun i => ?_)
  rcases lt_or_gt_of_ne (a.ne_self i) with hlt | hgt
  · have h1 := congrArg b.partner (key _ (a.partner i) (by rw [a.involutive]; exact hlt) rfl)
    rw [a.involutive, b.involutive] at h1
    exact h1
  · exact (key _ i hgt rfl).symm

/-- The word of `a` has coefficient `1` in the graphical vector of `a`. -/
theorem arcCoeff_arcWord (a : Spider.CrossinglessMatching m) :
    arcCoeff q a (arcWord a) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs with h
  · have h2 : arcWord a (a.partner i) = 1 := by
      unfold arcWord
      rw [a.involutive, if_neg (lt_asymm h)]
    rw [(arcWord_eq_zero_iff a i).2 h, h2, cupCoeff_zero_one]
  · rfl

/-- Every other word in the graphical vector of `b` is larger than the word of `b` in the
lexicographic order: the first difference is at the left end of an arc. -/
theorem toLex_arcWord_lt {b : Spider.CrossinglessMatching m} {f : Fin m → Fin 2}
    (h : arcCoeff q b f ≠ 0) (hne : f ≠ arcWord b) : toLex (arcWord b) < toLex f := by
  have harc : ∀ i, i < b.partner i → f i ≠ f (b.partner i) := fun i hi e => by
    refine h (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [if_pos hi, e, cupCoeff_self]
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => f i ≠ arcWord b i)
    id (by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      exact hne (funext fun i => not_not.1 (hempty (Finset.mem_univ i))))
  rw [Finset.mem_filter] at hp
  have hbefore : ∀ j, j < p → arcWord b j = f j := fun j hj => by
    by_contra hj'
    exact absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, fun e => hj' e.symm⟩))
      (not_le.2 hj)
  have hleft : p < b.partner p := by
    by_contra hc
    have hq : b.partner p < p := lt_of_le_of_ne (not_lt.1 hc) (b.ne_self p)
    have h1 : arcWord b (b.partner p) = 0 :=
      (arcWord_eq_zero_iff b _).2 (by rw [b.involutive]; exact hq)
    have h2 := harc (b.partner p) (by rw [b.involutive]; exact hq)
    rw [b.involutive, ← hbefore _ hq, h1] at h2
    have h3 : arcWord b p = 1 := by
      unfold arcWord
      rw [if_neg hc]
    apply hp.2
    rw [h3]
    revert h2
    generalize f p = x
    fin_cases x <;> simp
  refine ⟨p, fun j hj => hbefore j hj, ?_⟩
  have h1 := (arcWord_eq_zero_iff b p).2 hleft
  have h2 := hp.2
  show arcWord b p < f p
  rw [h1] at h2 ⊢
  revert h2
  generalize f p = x
  fin_cases x <;> simp

/-- The graphical vectors of the crossingless matchings of `m` points are linearly independent:
in the lexicographic order on words their coordinates form a unitriangular matrix. -/
theorem linearIndependent_arcCoeff :
    LinearIndependent k (fun a : Spider.CrossinglessMatching m => arcCoeff q a) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg b₁ hb₁s
  by_contra hb₁
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image (s.filter fun b => g b ≠ 0)
    (fun b => toLex (arcWord b)) ⟨b₁, Finset.mem_filter.2 ⟨hb₁s, hb₁⟩⟩
  rw [Finset.mem_filter] at hb₀
  have hcoord := congrFun hg (arcWord b₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
  rw [Finset.sum_eq_single_of_mem b₀ hb₀.1 (fun b hb hbne => ?_), arcCoeff_arcWord,
    mul_one] at hcoord
  · exact hb₀.2 hcoord
  · by_cases hgb : g b = 0
    · rw [hgb, zero_mul]
    · by_contra hc
      have h2 : arcCoeff q b (arcWord b₀) ≠ 0 := fun e => hc (by rw [e, mul_zero])
      have h3 := toLex_arcWord_lt q h2 (fun e => hbne (arcWord_injective e.symm))
      exact absurd (hmin b (Finset.mem_filter.2 ⟨hb, hgb⟩)) (not_le.2 h3)

end Independent

section Kernel

theorem height_eq_totalWeight {m : ℕ} (g : Fin m → Fin 2) : Ballot.height g m = totalWeight g :=
  Finset.sum_congr rfl fun i _ => by rw [if_pos i.isLt]; rfl

theorem totalWeight_update {m : ℕ} (g : Fin m → Fin 2) (i : Fin m) (hi : g i = 0) :
    totalWeight (Function.update g i 1) = totalWeight g - 2 := by
  unfold totalWeight
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => letterWeight (g j)) (Finset.mem_univ i),
    Function.update_self, hi,
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  simp only [letterWeight]
  norm_num
  ring

/-- `E K = q⁻² K E`. -/
theorem raiseOp_diagOp (m : ℕ) (c : (Fin m → Fin 2) → k) :
    raiseOp q m (diagOp q m c) = qpow q (-2) • diagOp q m (raiseOp q m c) := by
  funext g
  rw [Pi.smul_apply, smul_eq_mul, diagOp_apply, raiseOp_apply, raiseOp_apply, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [diagOp_apply, totalWeight_update g i h, sub_eq_add_neg, qpow_add]
    ring
  · rw [mul_zero, mul_zero]

theorem lastOp_one_raiseOp_pow (m r : ℕ) (c : (Fin (m + 1) → Fin 2) → k) :
    lastOp m 1 ((raiseOp q (m + 1) ^ r) c) = (raiseOp q m ^ r) (lastOp m 1 c) := by
  induction r with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, lastOp_one_raiseOp, ih, pow_succ', Module.End.mul_apply]

/-- The scalars `1 + q⁻² + ⋯ + q^{-2(r-1)}`. -/
def geomCoeff : ℕ → k
  | 0 => 0
  | r + 1 => geomCoeff r * qpow q (-2) + 1

theorem geomCoeff_succ (r : ℕ) : geomCoeff q (r + 1) = geomCoeff q r * qpow q (-2) + 1 := rfl

theorem geomCoeff_mul (r : ℕ) :
    geomCoeff q r * (qpow q (-2) - 1) = qpow q (-2 * (r : ℤ)) - 1 := by
  induction r with
  | zero => rw [geomCoeff, zero_mul, Nat.cast_zero, mul_zero, qpow_zero, sub_self]
  | succ r ih =>
    rw [geomCoeff_succ, add_mul, one_mul, mul_right_comm, ih,
      show (-2 : ℤ) * ((r + 1 : ℕ) : ℤ) = -2 * (r : ℤ) + -2 by push_cast; ring, qpow_add]
    ring

/-- When `q` is not a root of unity the scalars `1 + q⁻² + ⋯ + q^{-2r}` do not vanish. -/
theorem geomCoeff_succ_ne_zero (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) (r : ℕ) :
    geomCoeff q (r + 1) ≠ 0 := fun h => by
  have h1 := geomCoeff_mul q (r + 1)
  rw [h, zero_mul] at h1
  have h2 : q ^ (-2 * ((r + 1 : ℕ) : ℤ)) = 1 :=
    Units.ext (by rw [Units.val_one]; exact sub_eq_zero.1 h1.symm)
  have h3 := hq _ h2
  push_cast at h3
  omega

theorem lastOp_zero_raiseOp_pow (m r : ℕ) (c : (Fin (m + 1) → Fin 2) → k) :
    lastOp m 0 ((raiseOp q (m + 1) ^ (r + 1)) c) = (raiseOp q m ^ (r + 1)) (lastOp m 0 c) +
      geomCoeff q (r + 1) • diagOp q m ((raiseOp q m ^ r) (lastOp m 1 c)) := by
  have e1 : ∀ (s : ℕ) (y : (Fin m → Fin 2) → k),
      raiseOp q m ((raiseOp q m ^ s) y) = (raiseOp q m ^ (s + 1)) y := fun s y => by
    rw [pow_succ', Module.End.mul_apply]
  induction r with
  | zero =>
    rw [pow_one, pow_one, pow_zero, Module.End.one_apply, lastOp_zero_raiseOp, geomCoeff_succ,
      geomCoeff, zero_mul, zero_add, one_smul]
  | succ r ih =>
    rw [pow_succ' _ (r + 1), Module.End.mul_apply, lastOp_zero_raiseOp, ih,
      lastOp_one_raiseOp_pow, map_add, map_smul, raiseOp_diagOp, e1, e1,
      geomCoeff_succ q (r + 1), add_smul, one_smul, smul_smul, add_assoc]

/-- When `q` is not a root of unity, `E ^ r` is injective on the functions that live on the words
of weight at most `-r`. -/
theorem eq_zero_of_raiseOp_pow_eq_zero (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) :
    ∀ (m r : ℕ) (w : ℤ), w ≤ -(r : ℤ) →
    ∀ c : (Fin m → Fin 2) → k, (∀ f, c f ≠ 0 → Ballot.height f m = w) →
    (raiseOp q m ^ r) c = 0 → c = 0 := by
  intro m
  induction m with
  | zero =>
    intro r w hw c hsupp hpow
    funext f
    by_contra hf
    have hw0 := hsupp f hf
    rw [Ballot.height_zero] at hw0
    obtain rfl : r = 0 := by omega
    rw [pow_zero] at hpow
    exact hf (congrFun hpow f)
  | succ m ih =>
    intro r w hw c hsupp hpow
    have hsupp0 : ∀ f, lastOp m 0 c f ≠ 0 → Ballot.height f m = w - 1 := fun f hf => by
      have h : Ballot.height (Fin.snoc f 0 : Fin (m + 1) → Fin 2) (m + 1) = w := hsupp _ hf
      rw [Ballot.height_snoc, if_pos (Nat.lt_succ_self m), Ballot.step_zero,
        Ballot.height_of_le f (Nat.le_succ m)] at h
      omega
    have hsupp1 : ∀ f, lastOp m 1 c f ≠ 0 → Ballot.height f m = w + 1 := fun f hf => by
      have h : Ballot.height (Fin.snoc f 1 : Fin (m + 1) → Fin 2) (m + 1) = w := hsupp _ hf
      rw [Ballot.height_snoc, if_pos (Nat.lt_succ_self m), Ballot.step_one,
        Ballot.height_of_le f (Nat.le_succ m)] at h
      omega
    cases r with
    | zero =>
      rw [pow_zero] at hpow
      exact hpow
    | succ r =>
      have h1 : (raiseOp q m ^ (r + 1)) (lastOp m 1 c) = 0 := by
        rw [← lastOp_one_raiseOp_pow, hpow, map_zero]
      have h0 : (raiseOp q m ^ (r + 1)) (lastOp m 0 c) +
          geomCoeff q (r + 1) • diagOp q m ((raiseOp q m ^ r) (lastOp m 1 c)) = 0 := by
        rw [← lastOp_zero_raiseOp_pow, hpow, map_zero]
      have hx0 : (raiseOp q m ^ (r + 2)) (lastOp m 0 c) = 0 := by
        have h := congrArg (raiseOp q m) h0
        rw [map_add, map_smul, raiseOp_diagOp, ← Module.End.mul_apply, ← pow_succ',
          ← Module.End.mul_apply (raiseOp q m) (raiseOp q m ^ r), ← pow_succ', h1, map_zero,
          smul_zero, smul_zero, add_zero, map_zero] at h
        exact h
      have e0 : lastOp m 0 c = 0 :=
        ih (r + 2) (w - 1) (by push_cast at hw ⊢; omega) _ hsupp0 hx0
      rw [e0, map_zero, zero_add] at h0
      have hx1 : (raiseOp q m ^ r) (lastOp m 1 c) = 0 := by
        funext g
        have h : geomCoeff q (r + 1) * (qpow q (totalWeight g) *
            (raiseOp q m ^ r) (lastOp m 1 c) g) = 0 := congrFun h0 g
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left
          (geomCoeff_succ_ne_zero q hq r))).resolve_left (qpow_ne_zero q _)
      have e1 : lastOp m 1 c = 0 := ih r (w + 1) (by push_cast at hw ⊢; omega) _ hsupp1 hx1
      funext f
      rw [← Fin.snoc_init_self f]
      rcases Fin.exists_fin_two.1 ⟨f (Fin.last m), rfl⟩ with e | e
      · rw [e]
        exact congrFun e0 (Fin.init f)
      · rw [e]
        exact congrFun e1 (Fin.init f)

/-- The order of the words in which the leading word of a highest weight vector is found:
the words are compared at their last difference, where the word with `1` comes first. -/
def wordKey {m : ℕ} (f : Fin m → Fin 2) : Lex (Fin m → (Fin 2)ᵒᵈ) :=
  toLex fun i => OrderDual.toDual (f (Fin.rev i))

theorem wordKey_injective {m : ℕ} : Function.Injective (wordKey (m := m)) := by
  intro f g h
  funext i
  have h1 := congrFun (toLex.injective h) (Fin.rev i)
  simp only [Fin.rev_rev] at h1
  exact OrderDual.toDual.injective h1

theorem wordKey_lt_iff {m : ℕ} {f g : Fin m → Fin 2} :
    wordKey f < wordKey g ↔ ∃ p, (∀ j, p < j → f j = g j) ∧ f p = 1 ∧ g p = 0 := by
  constructor
  · rintro ⟨i, hi1, hi2⟩
    have h2 : g (Fin.rev i) < f (Fin.rev i) := hi2
    refine ⟨Fin.rev i, fun j hj => ?_, ?_, ?_⟩
    · have h1 : OrderDual.toDual (f (Fin.rev (Fin.rev j))) =
          OrderDual.toDual (g (Fin.rev (Fin.rev j))) :=
        hi1 (Fin.rev j) (by rw [← Fin.rev_rev i]; exact Fin.rev_lt_rev.2 hj)
      rw [Fin.rev_rev] at h1
      exact OrderDual.toDual.injective h1
    · rcases Fin.exists_fin_two.1 ⟨f (Fin.rev i), rfl⟩ with e | e
      · rw [e] at h2
        exact absurd h2 (Fin.not_lt_zero _)
      · exact e
    · rcases Fin.exists_fin_two.1 ⟨g (Fin.rev i), rfl⟩ with e | e
      · exact e
      · rw [e] at h2
        exact absurd (Fin.le_last (n := 1) (f (Fin.rev i))) (not_le.2 h2)
  · rintro ⟨p, hp1, hp2, hp3⟩
    refine ⟨Fin.rev p, fun j hj => ?_, ?_⟩
    · show OrderDual.toDual (f (Fin.rev j)) = OrderDual.toDual (g (Fin.rev j))
      rw [hp1 (Fin.rev j) (by rw [← Fin.rev_rev p]; exact Fin.rev_lt_rev.2 hj)]
    · show OrderDual.toDual (f (Fin.rev (Fin.rev p))) < OrderDual.toDual (g (Fin.rev (Fin.rev p)))
      rw [Fin.rev_rev, hp2, hp3]
      exact OrderDual.toDual_lt_toDual.2 (by decide)

theorem wordKey_snoc_one_lt_snoc_zero {m : ℕ} (g f : Fin m → Fin 2) :
    wordKey (Fin.snoc g 1 : Fin (m + 1) → Fin 2) < wordKey (Fin.snoc f 0 : Fin (m + 1) → Fin 2) :=
  wordKey_lt_iff.2 ⟨Fin.last m, fun j hj => absurd (Fin.le_last j) (not_le.2 hj),
    Fin.snoc_last _ _, Fin.snoc_last _ _⟩

theorem wordKey_snoc_lt_snoc {m : ℕ} {g f : Fin m → Fin 2} (h : wordKey g < wordKey f)
    (x : Fin 2) :
    wordKey (Fin.snoc g x : Fin (m + 1) → Fin 2) <
      wordKey (Fin.snoc f x : Fin (m + 1) → Fin 2) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := wordKey_lt_iff.1 h
  refine wordKey_lt_iff.2 ⟨p.castSucc, fun j hj => ?_, by rw [Fin.snoc_castSucc]; exact hp2,
    by rw [Fin.snoc_castSucc]; exact hp3⟩
  induction j using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hp1 j (Fin.castSucc_lt_castSucc_iff.1 hj)

/-- When `q` is not a root of unity, the leading word of a nonzero function of weight `w ≥ 0`
that `E` kills is a ballot word: none of its prefixes has more `1` than `0`. -/
theorem height_nonneg_of_minimal (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) :
    ∀ (m : ℕ) (w : ℤ), 0 ≤ w →
    ∀ c : (Fin m → Fin 2) → k, (∀ f, c f ≠ 0 → Ballot.height f m = w) → raiseOp q m c = 0 →
    ∀ f, c f ≠ 0 → (∀ g, wordKey g < wordKey f → c g = 0) → ∀ j, 0 ≤ Ballot.height f j := by
  intro m
  induction m with
  | zero =>
    intro w hw c hsupp hE f hf hmin j
    rw [Ballot.height, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    intro w hw c hsupp hE f hf hmin j
    have hsupp0 : ∀ f, lastOp m 0 c f ≠ 0 → Ballot.height f m = w - 1 := fun f hf => by
      have h : Ballot.height (Fin.snoc f 0 : Fin (m + 1) → Fin 2) (m + 1) = w := hsupp _ hf
      rw [Ballot.height_snoc, if_pos (Nat.lt_succ_self m), Ballot.step_zero,
        Ballot.height_of_le f (Nat.le_succ m)] at h
      omega
    have hsupp1 : ∀ f, lastOp m 1 c f ≠ 0 → Ballot.height f m = w + 1 := fun f hf => by
      have h : Ballot.height (Fin.snoc f 1 : Fin (m + 1) → Fin 2) (m + 1) = w := hsupp _ hf
      rw [Ballot.height_snoc, if_pos (Nat.lt_succ_self m), Ballot.step_one,
        Ballot.height_of_le f (Nat.le_succ m)] at h
      omega
    have hf' := Fin.snoc_init_self f
    rcases Fin.exists_fin_two.1 ⟨f (Fin.last m), rfl⟩ with e | e
    · rw [e] at hf'
      have hx1 : lastOp m 1 c = 0 := by
        funext g
        exact hmin _ (by rw [← hf']; exact wordKey_snoc_one_lt_snoc_zero g _)
      have hE0 : raiseOp q m (lastOp m 0 c) = 0 := by
        have h := lastOp_zero_raiseOp q m c
        rw [hE, map_zero, hx1, map_zero, add_zero] at h
        exact h.symm
      have hf0 : lastOp m 0 c (Fin.init f) ≠ 0 := by
        rw [lastOp_apply, hf']
        exact hf
      have hmin0 : ∀ g, wordKey g < wordKey (Fin.init f) → lastOp m 0 c g = 0 := fun g hg =>
        hmin _ (by rw [← hf']; exact wordKey_snoc_lt_snoc hg 0)
      rcases eq_or_lt_of_le hw with hw0 | hw1
      · exfalso
        have h := eq_zero_of_raiseOp_pow_eq_zero q hq m 1 (w - 1) (by rw [← hw0]; norm_num) _
          hsupp0 (by rw [pow_one]; exact hE0)
        exact hf0 (congrFun h _)
      · have hb := ih (w - 1) (by omega) _ hsupp0 hE0 _ hf0 hmin0 j
        rw [← hf', Ballot.height_snoc, Ballot.step_zero]
        split_ifs <;> omega
    · rw [e] at hf'
      have hE1 : raiseOp q m (lastOp m 1 c) = 0 := by
        rw [← lastOp_one_raiseOp, hE, map_zero]
      have hf1 : lastOp m 1 c (Fin.init f) ≠ 0 := by
        rw [lastOp_apply, hf']
        exact hf
      have hmin1 : ∀ g, wordKey g < wordKey (Fin.init f) → lastOp m 1 c g = 0 := fun g hg =>
        hmin _ (by rw [← hf']; exact wordKey_snoc_lt_snoc hg 1)
      have hb := ih (w + 1) (by omega) _ hsupp1 hE1 _ hf1 hmin1
      rw [← hf', Ballot.height_snoc, Ballot.step_one]
      split_ifs with hj
      · have h1 := hsupp1 _ hf1
        rw [Ballot.height_of_le _ (le_of_lt hj), h1]
        omega
      · have := hb j
        omega

/-- Every other word in the graphical vector of `b` comes after the word of `b` in the order
`wordKey`: their last difference is at the right end of an arc. -/
theorem wordKey_arcWord_lt {m : ℕ} {b : Spider.CrossinglessMatching m} {f : Fin m → Fin 2}
    (h : arcCoeff q b f ≠ 0) (hne : f ≠ arcWord b) : wordKey (arcWord b) < wordKey f := by
  have harc : ∀ i, i < b.partner i → f i ≠ f (b.partner i) := fun i hi e => by
    refine h (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [if_pos hi, e, cupCoeff_self]
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => f i ≠ arcWord b i)
    id (by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      exact hne (funext fun i => not_not.1 (hempty (Finset.mem_univ i))))
  rw [Finset.mem_filter] at hp
  have hafter : ∀ j, p < j → arcWord b j = f j := fun j hj => by
    by_contra hj'
    exact absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, fun e => hj' e.symm⟩))
      (not_le.2 hj)
  have hright : ¬ p < b.partner p := by
    intro hc
    have h1 : arcWord b (b.partner p) = 1 := by
      unfold arcWord
      rw [b.involutive, if_neg (lt_asymm hc)]
    have h2 := harc p hc
    rw [← hafter _ hc, h1] at h2
    apply hp.2
    rw [(arcWord_eq_zero_iff b p).2 hc]
    revert h2
    generalize f p = x
    fin_cases x <;> simp
  have h1 : arcWord b p = 1 := by
    unfold arcWord
    rw [if_neg hright]
  refine wordKey_lt_iff.2 ⟨p, hafter, h1, ?_⟩
  have h2 := hp.2
  rw [h1] at h2
  revert h2
  generalize f p = x
  fin_cases x <;> simp

/-- A crossingless matching of `2n` points on a line given by its pairing, as a matching of the
spider. -/
def ofPairing {n : ℕ} (a : CrossinglessMatching n) : Spider.CrossinglessMatching (2 * n) where
  partner := a.pair
  involutive := a.involutive
  ne_self := a.pair_ne
  noncrossing i j h := a.noncrossing i j h.1 h.2.1 h.2.2

/-- A function on words that lives in weight zero, is killed by `E` and has leading word `f` is a
combination of graphical vectors: `f` is the word of a matching `a`, and subtracting the multiple
of the graphical vector of `a` that cancels the value at `f` leaves a function of the same kind
with a later leading word. -/
theorem mem_span_arcCoeff_of_minimal (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) {n : ℕ} :
    ∀ f : Fin (2 * n) → Fin 2, ∀ c : (Fin (2 * n) → Fin 2) → k,
      (∀ g, c g ≠ 0 → totalWeight g = 0) → raiseOp q (2 * n) c = 0 → c f ≠ 0 →
      (∀ g, wordKey g < wordKey f → c g = 0) →
      c ∈ Submodule.span k
        (Set.range fun a : Spider.CrossinglessMatching (2 * n) => arcCoeff q a) := by
  classical
  intro f
  refine (InvImage.wf (wordKey (m := 2 * n)) wellFounded_gt).induction
    (C := fun f => ∀ c : (Fin (2 * n) → Fin 2) → k,
      (∀ g, c g ≠ 0 → totalWeight g = 0) → raiseOp q (2 * n) c = 0 → c f ≠ 0 →
      (∀ g, wordKey g < wordKey f → c g = 0) →
      c ∈ Submodule.span k
        (Set.range fun a : Spider.CrossinglessMatching (2 * n) => arcCoeff q a)) f ?_
  intro f ih c hsupp hE hf hmin
  have hsupp' : ∀ g, c g ≠ 0 → Ballot.height g (2 * n) = 0 := fun g hg =>
    (height_eq_totalWeight g).trans (hsupp g hg)
  have h0 := hsupp' f hf
  have hb := height_nonneg_of_minimal q hq (2 * n) 0 le_rfl c hsupp' hE f hf hmin
  obtain ⟨a₀, ha₀⟩ := Ballot.exists_crossinglessMatching hb h0
  obtain ⟨a, ha⟩ : ∃ a : Spider.CrossinglessMatching (2 * n), a = ofPairing a₀ := ⟨_, rfl⟩
  have hfa : arcWord a = f := by
    funext i
    unfold arcWord
    rw [ha]
    split_ifs with h
    · exact ((ha₀ i).1 h).symm
    · rcases Fin.exists_fin_two.1 ⟨f i, rfl⟩ with e | e
      · exact absurd ((ha₀ i).2 e) h
      · exact e.symm
  obtain ⟨c', hc'⟩ : ∃ c' : (Fin (2 * n) → Fin 2) → k, c' = c - c f • arcCoeff q a := ⟨_, rfl⟩
  have hval : ∀ g, c' g = c g - c f * arcCoeff q a g := fun g => by
    rw [hc', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsupp1 : ∀ g, c' g ≠ 0 → totalWeight g = 0 := by
    intro g hg
    by_cases h1 : c g = 0
    · have h2 : arcCoeff q a g ≠ 0 := fun e => hg (by rw [hval, h1, e, mul_zero, sub_zero])
      exact totalWeight_eq_zero_of_arcCoeff_ne_zero q a h2
    · exact hsupp g h1
  have hE1 : raiseOp q (2 * n) c' = 0 := by
    rw [hc', map_sub, map_smul, hE, raiseOp_arcCoeff, smul_zero, sub_zero]
  have hzero : ∀ g, wordKey g ≤ wordKey f → c' g = 0 := by
    intro g hg
    rw [hval]
    rcases eq_or_lt_of_le hg with e | hlt
    · obtain rfl := wordKey_injective e
      have h1 := arcCoeff_arcWord q a
      rw [hfa] at h1
      rw [h1, mul_one, sub_self]
    · rw [hmin g hlt, zero_sub, neg_eq_zero]
      by_contra hc
      have hne : arcCoeff q a g ≠ 0 := fun e => hc (by rw [e, mul_zero])
      have h1 := wordKey_arcWord_lt q hne (fun e => ne_of_lt hlt (by rw [e, hfa]))
      rw [hfa] at h1
      exact lt_asymm h1 hlt
  have hc_eq : c = c' + c f • arcCoeff q a := by
    rw [hc', sub_add_cancel]
  rw [hc_eq]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  by_cases hc0 : c' = 0
  · rw [hc0]
    exact Submodule.zero_mem _
  · have hne : (Finset.univ.filter fun g => c' g ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      exact hc0 (funext fun g => not_not.1 (hempty (Finset.mem_univ g)))
    obtain ⟨f', hf', hmin'⟩ := Finset.exists_min_image _ wordKey hne
    rw [Finset.mem_filter] at hf'
    refine ih f' ?_ c' hsupp1 hE1 hf'.2 fun g hg => ?_
    · show wordKey f < wordKey f'
      by_contra hc
      exact hf'.2 (hzero f' (not_lt.1 hc))
    · by_contra hc
      exact absurd (hmin' g (Finset.mem_filter.2 ⟨Finset.mem_univ g, hc⟩)) (not_le.2 hg)

/-- When `q` is not a root of unity, every function on the words of length `2n` that lives on the
words of weight zero and is killed by `E` is a combination of the graphical vectors of the
crossingless matchings of `2n` points. -/
theorem mem_span_arcCoeff (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) {n : ℕ}
    (c : (Fin (2 * n) → Fin 2) → k) (hsupp : ∀ g, c g ≠ 0 → totalWeight g = 0)
    (hE : raiseOp q (2 * n) c = 0) :
    c ∈ Submodule.span k
      (Set.range fun a : Spider.CrossinglessMatching (2 * n) => arcCoeff q a) := by
  classical
  by_cases hc0 : c = 0
  · rw [hc0]
    exact Submodule.zero_mem _
  · have hne : (Finset.univ.filter fun g => c g ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      exact hc0 (funext fun g => not_not.1 (hempty (Finset.mem_univ g)))
    obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image _ wordKey hne
    rw [Finset.mem_filter] at hf
    refine mem_span_arcCoeff_of_minimal q hq f c hsupp hE hf.2 fun g hg => ?_
    by_contra hc
    exact absurd (hmin g (Finset.mem_filter.2 ⟨Finset.mem_univ g, hc⟩)) (not_le.2 hg)

end Kernel

end WordModel

open WordModel

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The functions on the words of length `m` and the coordinate vectors of the `m`-th tensor
power of the fundamental module correspond, a basis vector being read from the right. -/
def wordCoordEquiv (m : ℕ) :
    ((Fin m → Fin 2) → k) ≃ₗ[k] ((BraidRep.tensorPow (stdModule q) m).ι → k) :=
  LinearEquiv.funCongrLeft k k (revWordEquiv q m)

theorem wordCoordEquiv_apply (m : ℕ) (c : (Fin m → Fin 2) → k)
    (s : (BraidRep.tensorPow (stdModule q) m).ι) :
    wordCoordEquiv q m c s = c (revWord q m s) := rfl

theorem wordCoordEquiv_arcCoeff {m : ℕ} (a : Spider.CrossinglessMatching m) :
    wordCoordEquiv q m (arcCoeff q a) = matchingVector q a.reverse :=
  funext fun s => by
    rw [wordCoordEquiv_apply, matchingVector_eq_arcCoeff,
      Spider.CrossinglessMatching.reverse_reverse]

/-- The vectors of the crossingless matchings of the `m` tensor factors are linearly
independent, for every unit `q`. -/
theorem linearIndependent_matchingVector {m : ℕ} :
    LinearIndependent k (fun a : Spider.CrossinglessMatching m => matchingVector q a) := by
  have h1 : LinearIndependent k
      (fun a : Spider.CrossinglessMatching m => arcCoeff q a.reverse) :=
    (linearIndependent_arcCoeff q).comp _ fun a b h => by
      rw [← Spider.CrossinglessMatching.reverse_reverse a, h,
        Spider.CrossinglessMatching.reverse_reverse]
  have h2 := h1.map' (wordCoordEquiv q m).toLinearMap (LinearEquiv.ker _)
  have h3 : (⇑(wordCoordEquiv q m).toLinearMap ∘
      fun a : Spider.CrossinglessMatching m => arcCoeff q a.reverse) =
      fun a : Spider.CrossinglessMatching m => matchingVector q a :=
    funext fun a => by
      rw [Function.comp_apply, LinearEquiv.coe_coe, wordCoordEquiv_arcCoeff,
        Spider.CrossinglessMatching.reverse_reverse]
  rw [← h3]
  exact h2

/-- When `q` is not a root of unity, the vectors of the crossingless matchings of the `2n`
tensor factors span the invariants of the `2n`-th tensor power of the fundamental module. -/
theorem span_matchingVector (hq : ∀ j : ℤ, q ^ j = 1 → j = 0) (n : ℕ) :
    Submodule.span k
        (Set.range fun a : Spider.CrossinglessMatching (2 * n) => matchingVector q a) =
      (BraidRep.tensorPow (stdModule q) (2 * n)).invariants := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨a, rfl⟩
    exact matchingVector_mem_invariants q a
  · obtain ⟨hE, -, hK⟩ := (WeightModuleB.mem_ker_inf_iff _ _).1 hv
    have hc : (fun w => v (ofRevWord q (2 * n) w)) ∈ Submodule.span k
        (Set.range fun a : Spider.CrossinglessMatching (2 * n) => arcCoeff q a) := by
      refine mem_span_arcCoeff q hq _ (fun w hw => ?_) (funext fun w => ?_)
      · have h1 := congrFun hK (ofRevWord q (2 * n) w)
        rw [WeightModuleB.K_mulVec] at h1
        have h2 : ((q ^ (BraidRep.tensorPow (stdModule q) (2 * n)).wt (ofRevWord q (2 * n) w) :
            kˣ) : k) = 1 := mul_right_cancel₀ hw (h1.trans (one_mul _).symm)
        have h3 := hq _ (Units.ext (h2.trans Units.val_one.symm))
        rw [tensorPow_wt, revWord_ofRevWord] at h3
        exact h3
      · have h1 := tensorPow_E_mulVec q (2 * n) v (ofRevWord q (2 * n) w)
        rw [revWord_ofRevWord, hE] at h1
        exact h1.symm
    have hv' : v = wordCoordEquiv q (2 * n) (fun w => v (ofRevWord q (2 * n) w)) :=
      funext fun s => by rw [wordCoordEquiv_apply, ofRevWord_revWord]
    rw [hv']
    have h4 := Submodule.mem_map_of_mem (f := (wordCoordEquiv q (2 * n)).toLinearMap) hc
    rw [Submodule.map_span] at h4
    refine Submodule.span_mono ?_ h4
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.reverse, (wordCoordEquiv_arcCoeff q a).symm⟩

end QuantumSl2
