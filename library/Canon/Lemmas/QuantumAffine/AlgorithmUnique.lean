import Canon.Lemmas.QuantumAffine.WeightOrder

/-!
# The result of the algorithm does not depend on the order

Whatever strict order of the monomials is used, as long as expansions go down in it and a
monomial is expanded when none left is higher, two finished runs from the same monomial have the
same coefficients and colours: both satisfy one recursion along the order. Total orders of the
weights are the case of the source.

## Main statements

* `QuantumGroup.QuantumAffine.RunInvariant.expansion`: a step keeps the invariant.
* `QuantumGroup.QuantumAffine.RunInvariant.finished_eq`: finished states agree.
* `QuantumGroup.QuantumAffine.finished_runs_eq`: the case of orders of the weights.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine (monomialWeight)
open _root_.QuantumAffine.Algorithm (State start)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Expansions have only lower monomials beside the one they start from, for every order of the
weights. -/
theorem IsSl2Expansion.lt_of_ne (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {j : I}
    {m n : I × ℂˣ →₀ ℤ} {L : (I × ℂˣ →₀ ℤ) →₀ ℕ} (hL : IsSl2Expansion C q j m L) (hne : n ≠ m)
    (hn : L n ≠ 0) : MonomialBelow C n m := by
  obtain ⟨β, rfl⟩ := (hL.spec hq).2.1 n hn
  refine monomialBelow_of_aProduct (q := q) hC (β := β.mapDomain (Prod.mk j))
    (fun h0 => hne ?_) (sub_sum_add_aProduct β)
  have h1 := sub_sum_add_aProduct (C := C) (q := q) (j := j) (m := m) β
  rwa [h0, show aProduct C q 0 = 0 from Finsupp.sum_zero_index, add_zero] at h1

variable {top : I × ℂˣ →₀ ℤ} {E : I → (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ}

/-- What the runs keep: with `p j n` the colour that `n` has received at `j` from the other
monomials, the recursion for `p` and for the coefficients, and the fact that the work goes from
the top down. -/
structure RunInvariant (R : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → Prop) (top : I × ℂˣ →₀ ℤ)
    (E : I → (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ) (S : State I)
    (p : I → (I × ℂˣ →₀ ℤ) → ℕ) : Prop where
  /-- The colours received. -/
  received : ∀ j n, p j n = ∑ m ∈ S.done.erase n, (S.s m - p j m) * E j m n
  /-- The coefficients. -/
  coeff : ∀ n, S.s n = max (if n = top then 1 else 0) (Finset.univ.sup fun j => p j n)
  /-- The colours of the monomials not expanded. -/
  colour : ∀ n ∉ S.done, ∀ j, S.c j n = p j n
  /-- The colours of the expanded monomials. -/
  colour_done : ∀ n ∈ S.done, ∀ j, S.c j n = S.s n
  /-- Expansions went downwards. -/
  lower : ∀ n m, m ∈ S.done → n ≠ m → ∀ j, (S.s m - p j m) * E j m n ≠ 0 → R n m
  /-- No monomial left is higher than an expanded one. -/
  downwards : ∀ n ∈ S.done, ∀ m ∉ S.done, S.s m ≠ 0 → ¬ R n m

variable {R : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → Prop}

/-- The start satisfies the invariant for every order. -/
theorem runInvariant_start : RunInvariant R top E (start top) fun _ _ => 0 where
  received := by simp [start]
  coeff n := by
    by_cases hn : n = top
    · subst hn
      simp [start]
    · rw [if_neg hn]
      simp [start, Finsupp.single_eq_of_ne hn]
  colour := by simp [start]
  colour_done := by simp [start]
  lower := by simp [start]
  downwards := by simp [start]

/-- Expanding a monomial with none higher left keeps the invariant, when expansions go down. -/
theorem RunInvariant.expansion [IsStrictOrder (I × ℂˣ →₀ ℤ) R]
    (hE : ∀ j m L, IsSl2Expansion C q j m L → L = E j m)
    (hlt : ∀ j m n L, IsSl2Expansion C q j m L → n ≠ m → L n ≠ 0 → R n m)
    {S S' : State I} {x : I × ℂˣ →₀ ℤ} {p : I → (I × ℂˣ →₀ ℤ) → ℕ}
    (hp : RunInvariant R top E S p) (hxd : x ∉ S.done)
    (hxup : ∀ m, R x m → S.s m ≠ 0 → m ∈ S.done) (hE' : IsExpansion C q S x S') :
    ∃ p, RunInvariant R top E S' p := by
  classical
  obtain ⟨-, hx0, L, hL, rfl⟩ := hE'
  have hmul : ∀ j n, (S.s x - S.c j x) * L j n = (S.s x - p j x) * E j x n := fun j n => by
    by_cases hj : S.c j x < S.s x
    · rw [hE j x _ (hL j hj), hp.colour x hxd]
    · rw [← hp.colour x hxd j, Nat.sub_eq_zero_of_le (not_lt.1 hj), zero_mul, zero_mul]
  have hlow : ∀ j n, n ≠ x → (S.s x - p j x) * E j x n ≠ 0 →
      R n x := fun j n hne h0 => by
    rw [← hmul] at h0
    exact hlt j x n _ (hL j (by have := left_ne_zero_of_mul h0; omega)) hne
      (right_ne_zero_of_mul h0)
  let p' : I → (I × ℂˣ →₀ ℤ) → ℕ := fun j n =>
    if n = x then p j n else p j n + (S.s x - p j x) * E j x n
  have hp'done : ∀ n ∈ S.done, ∀ j, p' j n = p j n := fun n hn j => by
    have hne : n ≠ x := fun e => hxd (e ▸ hn)
    simp only [p', if_neg hne, Nat.add_eq_left]
    by_contra h0
    exact hp.downwards n hn x hxd hx0 (hlow j n hne h0)
  have hs : ∀ n, n ∈ S.done ∨ n = x → (S.process C q L x hx0 hL).s n = S.s n := fun n hn => by
    simp only [State.process, Finsupp.onFinset_apply]
    split_ifs with he
    · rw [he]
    · refine max_eq_left (Finset.sup_le fun j _ => ?_)
      have hnd := hn.resolve_right he
      rw [State.newColour, if_neg he, hmul, hp.colour_done n hnd j]
      have := hp'done n hnd j
      simp only [p', if_neg he, Nat.add_eq_left] at this
      omega
  refine ⟨p', fun j n => ?_, fun n => ?_, fun n hn j => ?_, fun n hn j => ?_,
    fun n m hm hne j h0 => ?_, fun n hn m hm hm0 hnm => ?_⟩
  · have hold : ∀ m ∈ S.done, ((S.process C q L x hx0 hL).s m - p' j m) * E j m n =
        (S.s m - p j m) * E j m n := fun m hm => by
      rw [hs m (.inl hm), hp'done m hm]
    show p' j n = ∑ m ∈ (insert x S.done).erase n, _
    by_cases hn : n = x
    · subst hn
      rw [Finset.erase_insert hxd, Finset.sum_congr rfl hold]
      simp only [p', if_true]
      rw [hp.received, Finset.erase_eq_of_notMem hxd]
    · rw [Finset.erase_insert_of_ne (Ne.symm hn), Finset.sum_insert
        (fun h => hxd (Finset.mem_of_mem_erase h)), hs x (.inr rfl),
        Finset.sum_congr rfl fun m hm => hold m (Finset.mem_of_mem_erase hm), ← hp.received]
      simp only [p', if_true, if_neg hn, add_comm]
  · by_cases hn : n = x
    · subst hn
      rw [hs n (.inr rfl), hp.coeff]
      simp [p']
    · simp only [State.process, Finsupp.onFinset_apply, if_neg hn]
      by_cases hd : n ∈ S.done
      · have := hs n (.inl hd)
        simp only [State.process, Finsupp.onFinset_apply, if_neg hn] at this
        rw [this, hp.coeff]
        simp only [hp'done n hd]
      · rw [hp.coeff, max_assoc]
        congr 1
        rw [← Finset.sup_sup]
        refine Finset.sup_congr rfl fun j _ => ?_
        simp only [State.newColour, if_neg hn, p', hp.colour n hd, hmul]
        exact max_eq_right (Nat.le_add_right _ _)
  · simp only [State.process, Finset.mem_insert, not_or] at hn ⊢
    simp only [State.newColour, if_neg hn.1, p', hp.colour n hn.2, hmul]
  · rcases Finset.mem_insert.1 hn with rfl | hd
    · rw [hs n (.inr rfl)]
      simp [State.process, State.newColour]
    · rw [hs n (.inl hd)]
      have hne : n ≠ x := fun e => hxd (e ▸ hd)
      have := hp'done n hd j
      simp only [p', if_neg hne, Nat.add_eq_left] at this
      simp only [State.process, State.newColour, if_neg hne, hmul, this, hp.colour_done n hd]
      rfl
  · rcases Finset.mem_insert.1 hm with rfl | hd
    · simp only [p', if_true] at h0
      rw [hs m (.inr rfl)] at h0
      exact hlow j n hne h0
    · rw [hs m (.inl hd), hp'done m hd] at h0
      exact hp.lower n m hd hne j h0
  · simp only [State.process, Finset.mem_insert, not_or] at hm
    by_cases hm' : S.s m ≠ 0
    · rcases Finset.mem_insert.1 hn with rfl | hd
      · exact hm.2 (hxup m hnm hm')
      · exact hp.downwards n hd m hm.2 hm' hnm
    · -- `m` is new, so it lies below `x`
      push Not at hm'
      simp only [State.process, Finsupp.onFinset_apply, if_neg hm.1, hm'] at hm0
      obtain ⟨j, hj⟩ : ∃ j, S.newColour L x j m ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (le_antisymm (max_le le_rfl (Finset.sup_le fun j _ => (hall j).le))
          (Nat.zero_le _))
      have hc : S.c j m = 0 := Nat.eq_zero_of_le_zero (hm' ▸ S.c_le j m)
      simp only [State.newColour, if_neg hm.1, hc, zero_add, hmul] at hj
      have hmx := hlow j m hm.1 hj
      have hnx : R n x := _root_.trans (r := R) hnm hmx
      rcases Finset.mem_insert.1 hn with rfl | hd
      · exact irrefl (r := R) _ hnx
      · exact hp.downwards n hd x hxd hx0 hnx

/-- Finished states that satisfy the invariant agree. -/
theorem RunInvariant.finished_eq {R' : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → Prop}
    [IsStrictOrder (I × ℂˣ →₀ ℤ) R] (hlt : ∀ j m n, n ≠ m → E j m n ≠ 0 → R n m)
    {S S' : State I} {p p' : I → (I × ℂˣ →₀ ℤ) → ℕ}
    (hp : RunInvariant R top E S p) (hp' : RunInvariant R' top E S' p')
    (hf : S.IsFinished) (hf' : S'.IsFinished) : S.s = S'.s ∧ S.c = S'.c := by
  classical
  have hzero : ∀ {T : State I} {ρ : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → Prop} {g : I → (I × ℂˣ →₀ ℤ) → ℕ},
      RunInvariant ρ top E T g → T.IsFinished → ∀ n ∉ T.done, T.s n = 0 ∧ ∀ j, g j n = 0 :=
    fun {T ρ g} hT hfT n hn => by
      have h0 : T.s n = 0 := by_contra fun h0 => hn (hfT n h0)
      refine ⟨h0, fun j => Nat.eq_zero_of_le_zero ?_⟩
      rw [← h0, hT.coeff n]
      exact le_max_of_le_right (Finset.le_sup (f := fun j => g j n) (Finset.mem_univ j))
  have key : ∀ n, S.s n = S'.s n ∧ ∀ j, p j n = p' j n := by
    by_contra hbad
    push Not at hbad
    obtain ⟨n₀, hn₀⟩ := hbad
    let B := (S.done ∪ S'.done).filter fun n => ¬ (S.s n = S'.s n ∧ ∀ j, p j n = p' j n)
    have hB : ∀ n, ¬ (S.s n = S'.s n ∧ ∀ j, p j n = p' j n) → n ∈ B := fun n hn => by
      refine Finset.mem_filter.2 ⟨?_, hn⟩
      by_contra hu
      simp only [Finset.mem_union, not_or] at hu
      obtain ⟨h1, h2⟩ := hzero hp hf n hu.1
      obtain ⟨h3, h4⟩ := hzero hp' hf' n hu.2
      exact hn ⟨h1.trans h3.symm, fun j => (h2 j).trans (h4 j).symm⟩
    have : IsStrictOrder (I × ℂˣ →₀ ℤ) (Function.swap R) :=
      { irrefl := fun a ha => irrefl (r := R) a ha
        trans := fun a b c hab hbc => _root_.trans (r := R) hbc hab }
    obtain ⟨⟨n, hn⟩, -, hmax⟩ := (B.finite_toSet.wellFoundedOn :
      (B : Set (I × ℂˣ →₀ ℤ)).WellFoundedOn
        (Function.swap R)).has_min Set.univ
          ⟨⟨n₀, hB n₀ fun he => by obtain ⟨j, hj⟩ := hn₀ he.1; exact hj (he.2 j)⟩, trivial⟩
    have habove : ∀ m, R n m →
        S.s m = S'.s m ∧ ∀ j, p j m = p' j m := fun m hm =>
      by_contra fun hne => hmax ⟨m, hB m hne⟩ trivial hm
    have hp_eq : ∀ j, p j n = p' j n := fun j => by
      have hE' : ∀ m, m ≠ n → E j m n ≠ 0 → R n m :=
        fun m hne h0 => hlt j m n (Ne.symm hne) h0
      rw [hp.received, hp'.received]
      refine Finset.sum_bij_ne_zero (fun m _ _ => m) (fun m hm h0 => ?_) (fun _ _ _ _ _ _ h => h)
        (fun m hm h0 => ⟨m, ?_, ?_, rfl⟩) (fun m hm h0 => ?_)
      · obtain ⟨hne, hmd⟩ := Finset.mem_erase.1 hm
        refine Finset.mem_erase.2 ⟨hne, hf' m ?_⟩
        rw [← (habove m (hE' m hne (right_ne_zero_of_mul h0))).1]
        exact S.done_occurs m hmd
      · obtain ⟨hne, hmd⟩ := Finset.mem_erase.1 hm
        refine Finset.mem_erase.2 ⟨hne, hf m ?_⟩
        rw [(habove m (hE' m hne (right_ne_zero_of_mul h0))).1]
        exact S'.done_occurs m hmd
      · obtain ⟨e1, e2⟩ := habove m (hE' m (Finset.mem_erase.1 hm).1 (right_ne_zero_of_mul h0))
        rwa [e1, e2 j]
      · obtain ⟨e1, e2⟩ := habove m (hE' m (Finset.mem_erase.1 hm).1 (right_ne_zero_of_mul h0))
        rw [e1, e2 j]
    refine (Finset.mem_filter.1 hn).2 ⟨?_, hp_eq⟩
    rw [hp.coeff, hp'.coeff]
    simp only [hp_eq]
  refine ⟨Finsupp.ext fun n => (key n).1, funext fun j => funext fun n => ?_⟩
  have hcol : ∀ {T : State I} {ρ : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) → Prop} {g : I → (I × ℂˣ →₀ ℤ) → ℕ},
      RunInvariant ρ top E T g → T.IsFinished → T.c j n = T.s n := fun {T ρ g} hT hfT => by
    by_cases hn : n ∈ T.done
    · exact hT.colour_done n hn j
    · rw [hT.colour n hn, (hzero hT hfT n hn).2 j, (hzero hT hfT n hn).1]
  rw [hcol hp hf, hcol hp' hf', (key n).1]

/-- The chosen expansion at a node, or `0` where there is none. -/
noncomputable def chosenExpansion (C : CartanDatum I) (q : ℂˣ) (j : I) (m : I × ℂˣ →₀ ℤ) :
    (I × ℂˣ →₀ ℤ) →₀ ℕ :=
  open Classical in if hm : ∃ L, IsSl2Expansion C q j m L then hm.choose else 0

/-- Every expansion is the chosen one. -/
theorem eq_chosenExpansion (hq : ¬ IsOfFinOrder q) (j : I) (m : I × ℂˣ →₀ ℤ)
    (L : (I × ℂˣ →₀ ℤ) →₀ ℕ) (hL : IsSl2Expansion C q j m L) : L = chosenExpansion C q j m := by
  rw [chosenExpansion, dif_pos ⟨L, hL⟩]
  exact hL.eq hq (Exists.choose_spec (⟨L, hL⟩ : ∃ L, IsSl2Expansion C q j m L))

/-- Where expansions go down in an order, the chosen one does. -/
theorem chosenExpansion_lt (hlt : ∀ j m n L, IsSl2Expansion C q j m L → n ≠ m → L n ≠ 0 → R n m)
    (j : I) (m n : I × ℂˣ →₀ ℤ) (hne : n ≠ m) (h0 : chosenExpansion C q j m n ≠ 0) : R n m := by
  rw [chosenExpansion] at h0
  split_ifs at h0 with hm
  · exact hlt j m n _ hm.choose_spec hne h0
  · simp at h0

/-- The relation of monomials that an order of the weights gives. -/
abbrev weightRel (r : (I → ℤ) → (I → ℤ) → Prop) (a b : I × ℂˣ →₀ ℤ) : Prop :=
  r (monomialWeight a) (monomialWeight b)

/-- An order of the weights orders the monomials strictly. -/
theorem isStrictOrder_weightRel {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r) :
    IsStrictOrder (I × ℂˣ →₀ ℤ) (weightRel r) :=
  have : IsStrictTotalOrder (I → ℤ) r := hr.1
  { irrefl := fun a ha => irrefl (r := r) (monomialWeight a) ha
    trans := fun _ _ _ hab hbc => _root_.trans (r := r) hab hbc }

/-- Every state that a run along an order of the weights reaches satisfies the invariant. -/
theorem exists_runInvariant (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    (hE : ∀ j m L, IsSl2Expansion C q j m L → L = E j m) {S : State I} {k : ℕ}
    (h : AlgorithmReaches C q r top S k) : ∃ p, RunInvariant (weightRel r) top E S p := by
  have := isStrictOrder_weightRel hr
  induction h with
  | start => exact ⟨_, runInvariant_start⟩
  | step _ hx hE' ih =>
    obtain ⟨p, hp⟩ := ih
    exact hp.expansion hE (fun _ _ _ _ hL hne h0 => hr.2 _ _ (hL.lt_of_ne hC hq hne h0)) hx.2.1
      hx.2.2.2 hE'

/-- **The result does not depend on the order**: finished runs for any two orders of the weights
have the same coefficients and colours. -/
theorem finished_runs_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {r r' : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r) (hr' : IsWeightOrder C r')
    {S S' : State I} {k k' : ℕ} (h : AlgorithmReaches C q r top S k)
    (h' : AlgorithmReaches C q r' top S' k') (hf : S.IsFinished) (hf' : S'.IsFinished) :
    S.s = S'.s ∧ S.c = S'.c := by
  obtain ⟨p, hp⟩ := exists_runInvariant hC hq hr (eq_chosenExpansion hq) h
  obtain ⟨p', hp'⟩ := exists_runInvariant hC hq hr' (eq_chosenExpansion hq) h'
  have := isStrictOrder_weightRel hr
  exact hp.finished_eq (chosenExpansion_lt
    fun _ _ _ _ hL hne h0 => hr.2 _ _ (hL.lt_of_ne hC hq hne h0)) hp' hf hf'

end QuantumGroup.QuantumAffine
