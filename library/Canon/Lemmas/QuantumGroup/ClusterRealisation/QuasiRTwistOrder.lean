import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistPairs
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRProduct

/-!
# The quasi R-matrix in the order of the half twist

The factors of the flipped image of the quasi R-matrix are those met by the half twist, and two
factors whose order differs commute, so the product may be taken in the order of the half twist.

## Main result

* `flipCompletion_quasiRMatrix_image_eq_halfTwist`: this product.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein QuantumGroup.TypeAStraightening QuasiRFactorisation

/-- Two orders of the members of a list give the same product if the members whose order differs
commute. -/
theorem list_prod_map_eq_of_reorder {α M : Type*} [Monoid M] (f : α → M) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) {R S : α → α → Prop} (h₁ : l₁.Pairwise R) (h₂ : l₂.Pairwise S)
    (h : ∀ a ∈ l₁, ∀ b ∈ l₁, R a b → S b a → Commute (f a) (f b)) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction l₂ generalizing l₁ with
  | nil => simp [hp.eq_nil]
  | cons b l ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (hp.mem_iff.2 List.mem_cons_self)
    have hp' : (s ++ t).Perm l := ((List.perm_middle.symm.trans hp)).cons_inv
    rw [List.pairwise_cons] at h₂
    obtain ⟨hs, ht, hst⟩ := List.pairwise_append.1 h₁
    rw [List.pairwise_cons] at ht
    have hc : ∀ a ∈ s, Commute (f a) (f b) := fun a ha =>
      h a (List.mem_append_left _ ha) b (List.mem_append_right _ List.mem_cons_self)
        (hst a ha b List.mem_cons_self) (h₂.1 a (hp'.subset (List.mem_append_left _ ha)))
    have hc' : Commute (f b) (s.map f).prod := by
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact (hc a ha).symm
    rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ← mul_assoc, ← hc'.eq,
      mul_assoc, ← List.prod_append, ← List.map_append, List.map_cons, List.prod_cons]
    refine congrArg _ (ih hp' (List.pairwise_append.2 ⟨hs, ht.2, fun a ha c hc =>
      hst a ha c (List.mem_cons_of_mem _ hc)⟩) h₂.2 fun a ha c hc => h a ?_ c ?_)
    · exact List.perm_middle.symm.subset (List.mem_cons_of_mem _ ha)
    · exact List.perm_middle.symm.subset (List.mem_cons_of_mem _ hc)

/-- Quantum dilogarithms of orthogonal monomials commute. -/
theorem commute_hahnDilog {k : Type*} [Field k] {t : kˣ} {Λ : Type*} [AddCommGroup Λ]
    {ω : Λ →+ Λ →+ ℤ} {φ : Λ →+ ℤ} (hω : ∀ a b, ω b a = -ω a b) {a b : Λ} (ha : 0 < φ a)
    (hb : 0 < φ b) (h : ω a b = 0) :
    Commute (hahnDilog t ω φ a) (hahnDilog t ω φ b) :=
  (NoncommutativeDilog.commute_dilog_dilog (constantCoeff_gradedMonomial hb)
    (constantCoeff_gradedMonomial ha) (commute_gradedMonomial hω ha hb h)).map
    (HahnSeries.ofPowerSeries ℤ _)

variable {n : ℕ}

/-- A pair of partial products of a common node, by the `Λ`-path, its length and the length of the
`V`-path. -/
abbrev PairIndex (n : ℕ) : Type := (Fin n × ℕ) × ℕ

/-- The exponent of a pair. -/
def tripleExponent (t : PairIndex n) : DiscVertex n ⊕ DiscVertex n → ℤ :=
  Sum.elim (pathExponent true t.1.1 t.1.2) (pathExponent false t.1.1.rev t.2)

/-- The lengths are those of partial products. -/
def IsPairIndex (t : PairIndex n) : Prop :=
  (1 ≤ t.1.2 ∧ t.1.2 ≤ 2 * (t.1.1 : ℕ) + 2) ∧ 1 ≤ t.2 ∧ t.2 ≤ 2 * (t.1.1.rev : ℕ) + 2

/-- The pairs in the order of the factorisation. -/
def wordPairs (n : ℕ) : List (PairIndex n) :=
  (pathWord n).flatMap fun p => (List.range' 1 (2 * (p.1.rev : ℕ) + 2)).map fun j => (p, j)

/-- The pairs in the order of the half twist: for each of the four flips, by its steps. -/
def twistPairs (n : ℕ) : List (PairIndex n) :=
  [(0, 0), (1, 0), (0, 1), (1, 1)].flatMap fun h : ℕ × ℕ =>
    (List.finRange n).flatMap fun s : Fin n =>
      (List.finRange ((s : ℕ) + 1)).flatMap fun a₀ : Fin ((s : ℕ) + 1) =>
        (List.finRange (n - (s : ℕ))).map fun b₀ : Fin (n - (s : ℕ)) =>
        let a := turnIndex h a₀
        let b := turnIndex h b₀
        let j : Fin n := ⟨(a : ℕ) + b, by have := a.isLt; have := b.isLt; omega⟩
        ((j.rev, (s : ℕ) - a + 1 + h.1 * (n - a - b)), (a : ℕ) + 1 + h.2 * ((a : ℕ) + b + 1))

/-- The order of the factorisation. -/
def WordBefore (t t' : PairIndex n) : Prop :=
  (t.1.1 = t'.1.1 ∧ t.1.2 = t'.1.2 ∧ t.2 < t'.2) ∨ Precedes t.1 t'.1

/-- The flip of a pair, as a number: whether the `V`-part reaches the second half, then whether
the `Λ`-part does. -/
def flipNumber (t : PairIndex n) : ℕ :=
  (if (t.1.1.rev : ℕ) + 1 < t.2 then 2 else 0) + (if (t.1.1 : ℕ) + 1 < t.1.2 then 1 else 0)

/-- The length of the `Λ`-part inside its half. -/
def leftPart (t : PairIndex n) : ℕ :=
  if (t.1.1 : ℕ) + 1 < t.1.2 then t.1.2 - (t.1.1 + 1) else t.1.2

/-- The length of the `V`-part inside its half. -/
def rightPart (t : PairIndex n) : ℕ :=
  if (t.1.1.rev : ℕ) + 1 < t.2 then t.2 - (t.1.1.rev + 1) else t.2

/-- The order of the half twist by flip and by step; two pairs of one step are in either
order. -/
def TwistBefore (t t' : PairIndex n) : Prop :=
  flipNumber t ≤ flipNumber t' ∧
    (flipNumber t = flipNumber t' → leftPart t + rightPart t ≤ leftPart t' + rightPart t')

/-- The members of `wordPairs`. -/
theorem mem_wordPairs {t : PairIndex n} : t ∈ wordPairs n ↔ IsPairIndex t := by
  obtain ⟨p, j⟩ := t
  simp only [wordPairs, List.mem_flatMap, List.mem_map, List.mem_range'_1, Prod.mk.injEq,
    mem_pathWord, IsPairIndex]
  constructor
  · rintro ⟨p', hp, j', hj, rfl, rfl⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hj⟩
    exact ⟨p, hp, j, by omega, rfl, rfl⟩

/-- `wordPairs` is ordered by `WordBefore`. -/
theorem pairwise_wordPairs : (wordPairs n).Pairwise WordBefore := by
  rw [wordPairs, List.pairwise_flatMap]
  refine ⟨fun p _ => List.pairwise_map.2
    ((List.pairwise_lt_range' (s := 1)).imp fun h => Or.inl ⟨rfl, rfl, h⟩), ?_⟩
  refine pairwise_pathWord.imp fun {p p'} h t ht t' ht' => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 ht'
  exact Or.inr h

/-- The coordinates of a pair of the half twist. -/
theorem twistPair_coordinates {h : ℕ × ℕ} (hh : h ∈ [(0, 0), (1, 0), (0, 1), (1, 1)]) {s a b : ℕ}
    (ha : a ≤ s) (hb : b + s < n) (t : PairIndex n) (e₁ : (t.1.1 : ℕ) = n - (a + b + 1))
    (e₂ : t.1.2 = s - a + 1 + h.1 * (n - a - b)) (e₃ : t.2 = a + 1 + h.2 * (a + b + 1)) :
    IsPairIndex t ∧ flipNumber t = 2 * h.2 + h.1 ∧ leftPart t + rightPart t = s + 2 ∧
      rightPart t = a + 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  simp only [IsPairIndex, flipNumber, leftPart, rightPart, Fin.val_rev]
  rcases hh with rfl | rfl | rfl | rfl <;> simp only [zero_mul, one_mul] at e₂ e₃ ⊢ <;>
    refine ⟨by omega, ?_, ?_, ?_⟩ <;> simp (disch := omega) only [if_pos, if_neg] <;> omega

/-- `twistPairs` is ordered by `TwistBefore` and has no repetitions. -/
theorem pairwise_twistPairs : (twistPairs n).Pairwise fun t t' => TwistBefore t t' ∧ t ≠ t' := by
  have co : ∀ {h : ℕ × ℕ}, h ∈ [(0, 0), (1, 0), (0, 1), (1, 1)] → ∀ (s : Fin n)
      (a : Fin ((s : ℕ) + 1)) (b : Fin (n - (s : ℕ))) (hj : (a : ℕ) + b < n),
      let j : Fin n := ⟨(a : ℕ) + b, hj⟩
      let t : PairIndex n :=
        ((j.rev, (s : ℕ) - a + 1 + h.1 * (n - a - b)), (a : ℕ) + 1 + h.2 * ((a : ℕ) + b + 1))
      IsPairIndex t ∧ flipNumber t = 2 * h.2 + h.1 ∧ leftPart t + rightPart t = (s : ℕ) + 2 ∧
        rightPart t = (a : ℕ) + 1 := fun {h} hh s a b hj => by
    have := a.isLt
    have := b.isLt
    exact twistPair_coordinates hh (by omega) (show (b : ℕ) + s < n by omega) _
      (Fin.val_rev _) rfl rfl
  have inj : ∀ (h : ℕ × ℕ) {m : ℕ} {a a' : Fin m},
      (turnIndex h a : ℕ) = turnIndex h a' → a = a' := fun h m a a' e => by
    rw [← turnIndex_turnIndex h a, Fin.ext e, turnIndex_turnIndex]
  rw [twistPairs, List.pairwise_flatMap]
  refine ⟨fun h hh => ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun s _ => ?_, (List.pairwise_lt_finRange n).imp fun {s s'} hs t ht t' ht' => ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun a _ => ?_,
        (List.pairwise_lt_finRange _).imp fun {a a'} ha t ht t' ht' => ?_⟩
      · refine List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun {b b'} hb => ?_)
        have := (turnIndex h a).isLt
        have := (turnIndex h b).isLt
        have := (turnIndex h b').isLt
        obtain ⟨-, f, l, -⟩ := co hh s (turnIndex h a) (turnIndex h b) (by omega)
        obtain ⟨-, f', l', -⟩ := co hh s (turnIndex h a) (turnIndex h b') (by omega)
        refine ⟨⟨(f.trans f'.symm).le, fun _ => (l.trans l'.symm).le⟩, fun e => ?_⟩
        have e' : (turnIndex h a : ℕ) + turnIndex h b = (turnIndex h a : ℕ) + turnIndex h b' := by
          simpa using congrArg (fun t : PairIndex n => t.1.1) e
        exact hb.ne (inj h (by omega))
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
        obtain ⟨b', -, rfl⟩ := List.mem_map.1 ht'
        obtain ⟨-, f, l, r⟩ := co hh s (turnIndex h a) (turnIndex h b) _
        obtain ⟨-, f', l', r'⟩ := co hh s (turnIndex h a') (turnIndex h b') _
        refine ⟨⟨(f.trans f'.symm).le, fun _ => (l.trans l'.symm).le⟩, fun e => ?_⟩
        have e' := congrArg rightPart e
        dsimp only at r r' e'
        exact ha.ne (inj h (by omega))
    · simp only [List.mem_flatMap, List.mem_map] at ht ht'
      obtain ⟨a, -, b, -, rfl⟩ := ht
      obtain ⟨a', -, b', -, rfl⟩ := ht'
      obtain ⟨-, f, l, -⟩ := co hh s (turnIndex h a) (turnIndex h b) _
      obtain ⟨-, f', l', -⟩ := co hh s' (turnIndex h a') (turnIndex h b') _
      rw [Fin.lt_def] at hs
      refine ⟨⟨(f.trans f'.symm).le, fun _ => ?_⟩, fun e => ?_⟩
      · omega
      · have e' := congrArg (fun t : PairIndex n => leftPart t + rightPart t) e
        omega
  · have order : List.Pairwise (fun h h' : ℕ × ℕ => 2 * h.2 + h.1 < 2 * h'.2 + h'.1)
        [(0, 0), (1, 0), (0, 1), (1, 1)] := by decide
    refine order.imp_of_mem fun {h h'} hh hh' hlt t ht t' ht' => ?_
    simp only [List.mem_flatMap, List.mem_map] at ht ht'
    obtain ⟨s, -, a, -, b, -, rfl⟩ := ht
    obtain ⟨s', -, a', -, b', -, rfl⟩ := ht'
    obtain ⟨-, f, -, -⟩ := co hh s (turnIndex h a) (turnIndex h b) _
    obtain ⟨-, f', -, -⟩ := co hh' s' (turnIndex h' a') (turnIndex h' b') _
    refine ⟨⟨?_, fun e => ?_⟩, fun e => ?_⟩
    · omega
    · exfalso
      omega
    · have e' := congrArg flipNumber e
      omega

/-- The members of `twistPairs`. -/
theorem mem_twistPairs {t : PairIndex n} : t ∈ twistPairs n ↔ IsPairIndex t := by
  constructor
  · intro ht
    simp only [twistPairs, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨h, hh, s, -, a, -, b, -, rfl⟩ := ht
    have := (turnIndex h b).isLt
    exact (twistPair_coordinates hh (Nat.lt_succ_iff.1 (turnIndex h a).isLt) (by omega) _
      (Fin.val_rev _) rfl rfl).1
  · obtain ⟨⟨i, L⟩, J⟩ := t
    intro hv
    simp only [IsPairIndex, Fin.val_rev] at hv
    have hi := i.isLt
    set h1 := if (i : ℕ) + 1 < L then 1 else 0 with h1_def
    set h2 := if (i.rev : ℕ) + 1 < J then 1 else 0 with h2_def
    set a := if (i.rev : ℕ) + 1 < J then J - ((i.rev : ℕ) + 1) - 1 else J - 1 with a_def
    set s := a + (if (i : ℕ) + 1 < L then L - ((i : ℕ) + 1) - 1 else L - 1) with s_def
    simp only [Fin.val_rev] at h2_def a_def
    have hs : s < n := by rw [s_def, a_def]; split_ifs <;> omega
    have hb : n - (i + 1) - a < n - s := by rw [s_def, a_def]; split_ifs <;> omega
    have ha : a ≤ n - (i + 1) := by rw [a_def]; split_ifs <;> omega
    simp only [twistPairs, List.mem_flatMap, List.mem_map]
    refine ⟨(h1, h2), ?_, ⟨s, hs⟩, List.mem_finRange _, turnIndex (h1, h2) ⟨a, by simp [s_def]⟩,
      List.mem_finRange _, turnIndex (h1, h2) ⟨n - (i + 1) - a, hb⟩, List.mem_finRange _, ?_⟩
    · rw [h1_def, h2_def]; split_ifs <;> simp
    · simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_rev, turnIndex_turnIndex]
      rw [h1_def, h2_def, s_def, a_def]
      refine ⟨⟨by split_ifs <;> omega, ?_⟩, ?_⟩ <;> split_ifs <;> omega

/-- `halfTwistPairs` lists the exponents of `twistPairs`. -/
theorem halfTwistPairs_eq_map : halfTwistPairs n = (twistPairs n).map tripleExponent := by
  simp only [halfTwistPairs, twistPairs, List.map_flatMap, List.map_map, Function.comp_def,
    tripleExponent, Fin.rev_rev]

/-- `flippedPairExponents` lists the exponents of `wordPairs`. -/
theorem flippedPairExponents_eq_map :
    flippedPairExponents n = (wordPairs n).map tripleExponent := by
  simp only [flippedPairExponents, wordPairs, List.map_flatMap, List.map_map, Function.comp_def,
    tripleExponent]

/-- The values of the form on the two sides cancel, for the upper path in the first pair. -/
theorem form_upper_lower {i i' : Fin n} (c : (i : ℕ) = i' + 1) {A A' B B' : ℕ}
    (hA : A ≤ 2 * (i : ℕ) + 1) (hA' : A' ≤ 2 * (i' : ℕ) + 1) (hB : B ≤ 2 * (i.rev : ℕ) + 1)
    (hB' : B' ≤ 2 * (i'.rev : ℕ) + 1) (h₁ : A ≤ A' + 1 ∧ (A < (i : ℕ) + 1 → A ≤ A'))
    (h₂ : TwistBefore ((i', A' + 1), B' + 1) ((i, A + 1), B + 1)) :
    quiverForm (discMatrix n) (pathExponent true i (A + 1))
        (pathExponent true i' (A' + 1)) +
      quiverForm (discMatrix n) (pathExponent false i.rev (B + 1))
        (pathExponent false i'.rev (B' + 1)) = 0 := by
  have := i.isLt
  obtain ⟨h₂, h₃⟩ := h₂
  simp only [flipNumber, leftPart, rightPart] at h₂ h₃
  rw [form_pathExponent_succ true i' i c (by omega) (by omega), form_discMatrix_swap,
    form_pathExponent_succ false i.rev i'.rev (by simp only [Fin.val_rev]; omega)
      (by omega) (by omega)]
  simp only [Fin.val_rev] at *
  by_cases p : (i : ℕ) + 1 < A + 1 <;> by_cases q : n - ((i : ℕ) + 1) + 1 < B + 1 <;>
    by_cases p' : (i' : ℕ) + 1 < A' + 1 <;> by_cases q' : n - ((i' : ℕ) + 1) + 1 < B' + 1 <;>
    simp (disch := omega) only [if_pos, if_neg, true_implies] at h₂ h₃ ⊢ <;>
    (try split_ifs) <;> omega

/-- The values of the form on the two sides cancel, for the lower path in the first pair. -/
theorem form_lower_upper {i i' : Fin n} (c : (i : ℕ) + 1 = i') {A A' B B' : ℕ}
    (hA : A ≤ 2 * (i : ℕ) + 1) (hA' : A' ≤ 2 * (i' : ℕ) + 1) (hB : B ≤ 2 * (i.rev : ℕ) + 1)
    (hB' : B' ≤ 2 * (i'.rev : ℕ) + 1)
    (h₁ : ¬ (A' ≤ A + 1 ∧ (A' < (i' : ℕ) + 1 → A' ≤ A)))
    (h₂ : TwistBefore ((i', A' + 1), B' + 1) ((i, A + 1), B + 1)) :
    quiverForm (discMatrix n) (pathExponent true i (A + 1))
        (pathExponent true i' (A' + 1)) +
      quiverForm (discMatrix n) (pathExponent false i.rev (B + 1))
        (pathExponent false i'.rev (B' + 1)) = 0 := by
  have := i'.isLt
  obtain ⟨h₂, h₃⟩ := h₂
  simp only [flipNumber, leftPart, rightPart] at h₂ h₃
  rw [form_discMatrix_swap, form_pathExponent_succ true i i' c.symm (by omega) (by omega),
    form_pathExponent_succ false i'.rev i.rev (by simp only [Fin.val_rev]; omega)
      (by omega) (by omega)]
  simp only [Fin.val_rev] at *
  by_cases p : (i : ℕ) + 1 < A + 1 <;> by_cases q : n - ((i : ℕ) + 1) + 1 < B + 1 <;>
    by_cases p' : (i' : ℕ) + 1 < A' + 1 <;> by_cases q' : n - ((i' : ℕ) + 1) + 1 < B' + 1 <;>
    simp (disch := omega) only [if_pos, if_neg, true_implies] at h₂ h₃ ⊢ <;>
    (try split_ifs) <;> omega

/-- Two pairs in the opposite orders are orthogonal. -/
theorem form_tripleExponent_eq_zero {t t' : PairIndex n} (ht : IsPairIndex t)
    (ht' : IsPairIndex t') (h₁ : WordBefore t t') (h₂ : TwistBefore t' t) :
    quiverForm (doubleMatrix n) (tripleExponent t) (tripleExponent t') = 0 := by
  obtain ⟨⟨i, L⟩, J⟩ := t
  obtain ⟨⟨i', L'⟩, J'⟩ := t'
  simp only [IsPairIndex, WordBefore, Precedes] at ht ht' h₁
  rw [tripleExponent, tripleExponent, form_doubleMatrix]
  obtain ⟨A, rfl⟩ : ∃ A, L = A + 1 := ⟨L - 1, by omega⟩
  obtain ⟨A', rfl⟩ : ∃ A', L' = A' + 1 := ⟨L' - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, J = B + 1 := ⟨J - 1, by omega⟩
  obtain ⟨B', rfl⟩ : ∃ B', J' = B' + 1 := ⟨J' - 1, by omega⟩
  have := i.isLt
  have := i'.isLt
  rcases (show (i : ℕ) = i' ∨ (i : ℕ) = i' + 1 ∨ (i : ℕ) + 1 = i' ∨
      ((i : ℕ) + 1 < i' ∨ (i' : ℕ) + 1 < i) by omega) with c | c | c | c
  · obtain rfl := Fin.ext c
    have hh : (A = A' ∧ B < B') ∨ A < A' := by
      rcases h₁ with ⟨-, h, h'⟩ | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (by have := h.1 rfl; omega)
    simp only [TwistBefore, flipNumber, leftPart, rightPart, Fin.val_rev] at h₂ ht ht'
    rcases hh with ⟨rfl, hB⟩ | hA
    · exfalso
      split_ifs at h₂ <;> omega
    · have hB : B' < B := by split_ifs at h₂ <;> omega
      rw [form_pathExponent_self true i hA (by omega),
        form_discMatrix_swap (pathExponent false i.rev (B' + 1)),
        form_pathExponent_self false i.rev hB (by rw [Fin.val_rev]; omega)]
      norm_num
  · refine form_upper_lower c (by omega) (by omega) (by omega) (by omega) ?_ h₂
    rcases h₁ with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [h] at c; omega
    · have := h c; omega
  · refine form_lower_upper c (by omega) (by omega) (by omega) (by omega) ?_ h₂
    rcases h₁ with ⟨h, -⟩ | ⟨-, -, h⟩
    · rw [h] at c; omega
    · have := h c; omega
  · rw [form_pathExponent_far true i i' c (by omega) (by omega),
      form_pathExponent_far false i.rev i'.rev (by simp only [Fin.val_rev]; omega)
        (by omega) (by omega), add_zero]

/-- The two orders have the same members, once each. -/
theorem perm_wordPairs_twistPairs : (wordPairs n).Perm (twistPairs n) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun t => by rw [mem_wordPairs, mem_twistPairs]
  · refine pairwise_wordPairs.imp fun {t t'} h => ?_
    rintro rfl
    rcases h with ⟨-, -, h⟩ | h
    · omega
    · exact lt_irrefl _ (h.1 rfl)
  · exact pairwise_twistPairs.imp fun h => h.2

variable {k : Type*} [Field k] {v : kˣ}

/-- **The flipped image of the quasi R-matrix in the order of the half twist.** -/
theorem flipCompletion_quasiRMatrix_image_eq_halfTwist (hq : IsGeneric ((v : k) ^ 2)) :
    flipCompletion v (quasiRMatrix (n := n) v) =
      ((halfTwistPairs n).map fun c =>
        dilogSeries v (v ^ 2) (toCompletion v (QuantumTorus.e v _ c))).prod := by
  rw [flipCompletion_quasiRMatrix_image hq, flippedPairExponents_eq_map,
    halfTwistPairs_eq_map, List.map_map, List.map_map]
  refine list_prod_map_eq_of_reorder _ perm_wordPairs_twistPairs pairwise_wordPairs
    (pairwise_twistPairs.imp fun h => h.1) fun t ht t' ht' h₁ h₂ => ?_
  rw [mem_wordPairs] at ht ht'
  have pos : ∀ {t : PairIndex n}, IsPairIndex t → 0 < totalDegree n (tripleExponent t) := by
    intro t ht
    show 0 < ∑ x, Sum.elim (pathExponent true t.1.1 t.1.2) (pathExponent false t.1.1.rev t.2) x
    obtain ⟨h, h'⟩ := ht
    simp [Fintype.sum_sum_type, sum_pathExponent true t.1.1 (j := t.1.2) (by omega),
      sum_pathExponent false t.1.1.rev (j := t.2) (by omega)]
    omega
  simp only [Function.comp_apply]
  rw [dilogSeries_toCompletion_e hq (pos ht), dilogSeries_toCompletion_e hq (pos ht')]
  exact commute_hahnDilog form_doubleMatrix_swap (pos ht) (pos ht')
    (form_tripleExponent_eq_zero ht ht' h₁ h₂)

end QuantumGroup.ClusterRealisation
