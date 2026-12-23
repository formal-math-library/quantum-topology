import Canon.Lemmas.Quantum.Wire.StraightLine

/-!
# A table looked up by two one-hot selectors

A reversible program, made of doubly controlled negations into fresh wires, that writes an entry
of a table of bit strings. The entry is chosen by two numbers, each held in one-hot form by a
row of wires: the wire `sa + a` tells whether the first number is `a`, and the wire `sc + c`
whether the second number is `c`. The bit `j` of the entry `tab a c` is written on the wire
`out + j`: for every pair `(a, c)` whose entry has the bit `j`, this wire is negated under the
control of the wires `sa + a` and `sc + c`. The table itself is not computed by the program: it
decides which negations the program is made of.

## Main declarations

* `Quantum.Wire.lookupAssign`: the assignments of the lookup, built from `List.range`,
  `List.flatMap`, `List.map` and sums.
* `Quantum.Wire.lookup_of_solution`: on bits that satisfy the assignments and whose selector
  rows hold the numbers `a₀` and `c₀` in one-hot form, the wire `out + j` holds the bit `j` of
  `tab a₀ c₀`.
* `Quantum.Wire.pairwise_lookupAssign`, `Quantum.Wire.lookupAssign_ctl`,
  `Quantum.Wire.le_of_mem_lookupAssign`: the targets of the assignments increase, the terms
  have two distinct control wires less than the target, and the targets are the wires `out + j`.
-/

namespace Quantum

namespace Wire

/-- A list of terms each of which has a control wire that holds `false` has the value
`false`. -/
theorem termsVal_eq_false {terms : List (List ℕ)} {s : ℕ → Bool}
    (h : ∀ ctl ∈ terms, ctl.all s = false) : termsVal terms s = false := by
  induction terms with
  | nil => rfl
  | cons ctl terms ih =>
    rw [termsVal_cons, h ctl List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

/-- The value of the terms of a family of lists of terms, all but the one of index `k₀` having
the value `false`: the value of the list of index `k₀`, if it is in the family. -/
theorem termsVal_flatMap_range (n : ℕ) (f : ℕ → List (List ℕ)) (s : ℕ → Bool) (k₀ : ℕ)
    (h : ∀ k < n, k ≠ k₀ → termsVal (f k) s = false) :
    termsVal ((List.range n).flatMap f) s = if k₀ < n then termsVal (f k₀) s else false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, termsVal_append,
      ih fun k hk => h k (Nat.lt_succ_of_lt hk), List.flatMap_singleton]
    by_cases hn : n = k₀
    · subst hn
      simp
    · rw [h n (Nat.lt_succ_self n) hn, Bool.xor_false]
      have : k₀ < n + 1 ↔ k₀ < n := by omega
      simp only [this]

/-- The terms of the bit `j` of the lookup of the table `tab` with `A` rows and `C` columns: one
term, with the control wires `sa + a` and `sc + c`, for every entry `tab a c` that has the
bit `j`. -/
def lookupTerms (A C : ℕ) (tab : ℕ → ℕ → List Bool) (sa sc j : ℕ) : List (List ℕ) :=
  (List.range A).flatMap fun a => (List.range C).flatMap fun c =>
    if (tab a c).getD j false then [[sa + a, sc + c]] else []

/-- The assignments of the lookup of the first `W` bits of the entries of the table `tab` with
`A` rows and `C` columns: the wire `out + j` receives the terms of the bit `j`. -/
def lookupAssign (W A C : ℕ) (tab : ℕ → ℕ → List Bool) (sa sc out : ℕ) :
    List (ℕ × List (List ℕ)) :=
  (List.range W).map fun j => (out + j, lookupTerms A C tab sa sc j)

/-- The terms of the lookup are pairs of a wire of the first selector and a wire of the second
selector. -/
theorem exists_of_mem_lookupTerms {A C : ℕ} {tab : ℕ → ℕ → List Bool} {sa sc j : ℕ}
    {ctl : List ℕ} (h : ctl ∈ lookupTerms A C tab sa sc j) :
    ∃ a < A, ∃ c < C, ctl = [sa + a, sc + c] := by
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
  split_ifs at h
  · rw [List.mem_singleton] at h
    exact ⟨a, List.mem_range.1 ha, c, List.mem_range.1 hc, h⟩
  · exact absurd h List.not_mem_nil

/-- The value of the terms of a bit of the lookup, when the selector rows hold the numbers `a₀`
and `c₀` in one-hot form: the bit of the entry `tab a₀ c₀`. -/
theorem termsVal_lookupTerms {A C : ℕ} (tab : ℕ → ℕ → List Bool) {sa sc : ℕ} {s : ℕ → Bool}
    {a₀ c₀ : ℕ} (ha₀ : a₀ < A) (hc₀ : c₀ < C) (hsa : ∀ a < A, s (sa + a) = decide (a = a₀))
    (hsc : ∀ c < C, s (sc + c) = decide (c = c₀)) (j : ℕ) :
    termsVal (lookupTerms A C tab sa sc j) s = (tab a₀ c₀).getD j false := by
  rw [lookupTerms, termsVal_flatMap_range A _ s a₀, if_pos ha₀,
    termsVal_flatMap_range C _ s c₀, if_pos hc₀]
  · split_ifs with hbit
    · rw [hbit]
      simp [hsa a₀ ha₀, hsc c₀ hc₀]
    · rw [Bool.not_eq_true] at hbit
      rw [hbit]
      rfl
  · intro c hc hne
    refine termsVal_eq_false fun ctl hctl => ?_
    split_ifs at hctl
    · rw [List.mem_singleton] at hctl
      simp [hctl, hsc c hc, hne]
    · exact absurd hctl List.not_mem_nil
  · intro a ha hne
    refine termsVal_eq_false fun ctl hctl => ?_
    obtain ⟨c, hc, hctl⟩ := List.mem_flatMap.1 hctl
    split_ifs at hctl
    · rw [List.mem_singleton] at hctl
      simp [hctl, hsa a ha, hne]
    · exact absurd hctl List.not_mem_nil

/-- The targets of the assignments of a lookup increase. -/
theorem pairwise_lookupAssign (W A C : ℕ) (tab : ℕ → ℕ → List Bool) (sa sc out : ℕ) :
    (lookupAssign W A C tab sa sc out).Pairwise fun a b => a.1 < b.1 := by
  rw [lookupAssign, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by simpa using h

/-- The targets of the assignments of a lookup are the wires `out + j`, `j < W`. -/
theorem le_of_mem_lookupAssign {W A C : ℕ} {tab : ℕ → ℕ → List Bool} {sa sc out : ℕ}
    {a : ℕ × List (List ℕ)} (ha : a ∈ lookupAssign W A C tab sa sc out) :
    out ≤ a.1 ∧ a.1 < out + W := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  have := List.mem_range.1 hj
  simp only
  omega

/-- The terms of the assignments of a lookup have two control wires, which are distinct and
less than the targets, when the wires of the first selector come before those of the second
selector and these come before the targets. -/
theorem lookupAssign_ctl {W A C : ℕ} {tab : ℕ → ℕ → List Bool} {sa sc out : ℕ}
    (hsa : sa + A ≤ sc) (hsc : sc + C ≤ out) (a : ℕ × List (List ℕ))
    (ha : a ∈ lookupAssign W A C tab sa sc out) (ctl : List ℕ) (hc : ctl ∈ a.2) :
    ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ i ∈ ctl, i < out := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, c, hc', rfl⟩ := exists_of_mem_lookupTerms hc
  refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

/-- **The lookup.** On bits that satisfy the assignments of the lookup and whose selector rows
hold the numbers `a₀ < A` and `c₀ < C` in one-hot form, the wire `out + j`, `j < W`, holds the
bit `j` of the entry `tab a₀ c₀`. -/
theorem lookup_of_solution {W A C : ℕ} {tab : ℕ → ℕ → List Bool} {sa sc out : ℕ}
    {s' : ℕ → Bool} (h : ∀ a ∈ lookupAssign W A C tab sa sc out, s' a.1 = termsVal a.2 s')
    {a₀ c₀ : ℕ} (ha₀ : a₀ < A) (hc₀ : c₀ < C) (hsa : ∀ a < A, s' (sa + a) = decide (a = a₀))
    (hsc : ∀ c < C, s' (sc + c) = decide (c = c₀)) {j : ℕ} (hj : j < W) :
    s' (out + j) = (tab a₀ c₀).getD j false := by
  rw [h (out + j, lookupTerms A C tab sa sc j)
    (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)]
  exact termsVal_lookupTerms tab ha₀ hc₀ hsa hsc j

end Wire

end Quantum
