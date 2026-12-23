/-
An abstract state sum: a function defined by recursion along triples is well defined.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# State sums by recursion along triples

Let `𝒟` be a set of objects of a complexity `n : 𝒟 → ℕ`, with an equivalence `iso`, a relation
`T D DA DB` saying that `DA` and `DB` are two simplifications of `D` at one place, and a relation
`L D D'` saying that `D'` is `D` with one piece removed.  If simplifications at different places
commute up to `iso`, simplifications at the same place agree up to `iso`, and simplification is
compatible with `iso` and with removal, then every function `z₀` on the objects of complexity
`0` that is invariant under `iso` and multiplied by `δ` under removal extends to all objects, with
`Z D = a • Z DA + a' • Z DB`, invariant under `iso`, and multiplied by `δ` under removal.

This is the combinatorial heart of the state sum of Kauffman for the bracket polynomial.

## Main results

* `Skein.TripleRecursion.Axioms`: the hypotheses on `iso`, `T`, `L`, `n`.
* `Skein.TripleRecursion.exists_stateSum`: existence of the extension `Z`.
-/

namespace Skein

namespace TripleRecursion

variable {𝒟 : Type*}

/-- The hypotheses for a state sum: `n` is a complexity, `iso` preserves it, `L` preserves it, a
triple `T D DA DB` lowers it and exists when it is positive; two triples on the same object
either agree up to `iso` or commute up to `iso`; triples are carried along `iso`, and along `L`
up to `iso`. -/
structure Axioms (iso : 𝒟 → 𝒟 → Prop) (T : 𝒟 → 𝒟 → 𝒟 → Prop) (L : 𝒟 → 𝒟 → Prop) (n : 𝒟 → ℕ) :
    Prop where
  n_triple : ∀ {D DA DB}, T D DA DB → n DA < n D ∧ n DB < n D
  exists_triple : ∀ {D}, 0 < n D → ∃ DA DB, T D DA DB
  n_iso : ∀ {D D'}, iso D D' → n D = n D'
  n_loop : ∀ {D D'}, L D D' → n D' = n D
  triple_triple : ∀ {D DA DB DA' DB'}, T D DA DB → T D DA' DB' →
    (iso DA DA' ∧ iso DB DB') ∨
      ∃ DA₁ DB₁ DA₁' DB₁' DAA DAB DBA DBB, iso DA DA₁ ∧ iso DB DB₁ ∧ iso DA' DA₁' ∧ iso DB' DB₁' ∧
        T DA₁ DAA DAB ∧ T DB₁ DBA DBB ∧ T DA₁' DAA DBA ∧ T DB₁' DAB DBB
  triple_iso : ∀ {D DA DB D'}, T D DA DB → iso D D' →
    ∃ DA' DB', T D' DA' DB' ∧ iso DA DA' ∧ iso DB DB'
  triple_loop : ∀ {D DA DB D'}, T D DA DB → L D D' →
    ∃ DA₁ DB₁ DA₁' DB₁', iso DA DA₁ ∧ iso DB DB₁ ∧ T D' DA₁' DB₁' ∧ L DA₁ DA₁' ∧ L DB₁ DB₁'

variable {iso : 𝒟 → 𝒟 → Prop} {T : 𝒟 → 𝒟 → 𝒟 → Prop} {L : 𝒟 → 𝒟 → Prop} {n : 𝒟 → ℕ}
  {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The state sum: on an object of positive complexity it is `a • Z DA + a' • Z DB` for a chosen
triple, on an object of complexity `0` it is the given function. -/
noncomputable def stateSum (ax : Axioms iso T L n) (a a' : R) (z₀ : 𝒟 → M) (D : 𝒟) : M :=
  if h : 0 < n D then
    a • stateSum ax a a' z₀ (ax.exists_triple h).choose +
      a' • stateSum ax a a' z₀ (ax.exists_triple h).choose_spec.choose
  else z₀ D
termination_by n D
decreasing_by
  · exact (ax.n_triple (ax.exists_triple h).choose_spec.choose_spec).1
  · exact (ax.n_triple (ax.exists_triple h).choose_spec.choose_spec).2

theorem stateSum_of_eq_zero (ax : Axioms iso T L n) (a a' : R) (z₀ : 𝒟 → M) {D : 𝒟}
    (h : n D = 0) : stateSum ax a a' z₀ D = z₀ D := by
  rw [stateSum, dif_neg h.le.not_gt]

theorem stateSum_of_pos (ax : Axioms iso T L n) (a a' : R) (z₀ : 𝒟 → M) {D : 𝒟}
    (h : 0 < n D) : ∃ DA DB, T D DA DB ∧
      stateSum ax a a' z₀ D = a • stateSum ax a a' z₀ DA + a' • stateSum ax a a' z₀ DB := by
  refine ⟨_, _, (ax.exists_triple h).choose_spec.choose_spec, ?_⟩
  rw [stateSum, dif_pos h]

/-- The state sum satisfies the recursion for every triple, is invariant under `iso`, and is
multiplied by `δ` under removal. -/
theorem stateSum_spec (ax : Axioms iso T L n) (a a' δ : R) (z₀ : 𝒟 → M)
    (h_iso : ∀ D D', n D = 0 → iso D D' → z₀ D = z₀ D')
    (h_loop : ∀ D D', n D = 0 → L D D' → z₀ D = δ • z₀ D') (k : ℕ) :
    ∀ D, n D = k →
      (∀ DA DB, T D DA DB →
        stateSum ax a a' z₀ D = a • stateSum ax a a' z₀ DA + a' • stateSum ax a a' z₀ DB) ∧
      (∀ D', iso D D' → stateSum ax a a' z₀ D = stateSum ax a a' z₀ D') ∧
      (∀ D', L D D' → stateSum ax a a' z₀ D = δ • stateSum ax a a' z₀ D') := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have key : ∀ D, n D = k → ∀ DA DB, T D DA DB →
      stateSum ax a a' z₀ D = a • stateSum ax a a' z₀ DA + a' • stateSum ax a a' z₀ DB := by
    intro D hD DA DB hT
    have hpos : 0 < n D := lt_of_le_of_lt (Nat.zero_le _) (ax.n_triple hT).1
    obtain ⟨DA₀, DB₀, hT₀, hZ⟩ := stateSum_of_pos ax a a' z₀ hpos
    have hA₀ := (ax.n_triple hT₀).1
    have hB₀ := (ax.n_triple hT₀).2
    have hA := (ax.n_triple hT).1
    have hB := (ax.n_triple hT).2
    rw [hZ]
    rcases ax.triple_triple hT₀ hT with ⟨hiA, hiB⟩ | ⟨DA₁, DB₁, DA₁', DB₁', DAA, DAB, DBA, DBB,
      i1, i2, i3, i4, t1, t2, t3, t4⟩
    · rw [(ih (n DA₀) (hD ▸ hA₀) DA₀ rfl).2.1 DA hiA, (ih (n DB₀) (hD ▸ hB₀) DB₀ rfl).2.1 DB hiB]
    · rw [(ih (n DA₀) (hD ▸ hA₀) DA₀ rfl).2.1 DA₁ i1, (ih (n DB₀) (hD ▸ hB₀) DB₀ rfl).2.1 DB₁ i2,
        (ih (n DA) (hD ▸ hA) DA rfl).2.1 DA₁' i3, (ih (n DB) (hD ▸ hB) DB rfl).2.1 DB₁' i4,
        (ih (n DA₁) (by rw [← ax.n_iso i1]; exact hD ▸ hA₀) DA₁ rfl).1 DAA DAB t1,
        (ih (n DB₁) (by rw [← ax.n_iso i2]; exact hD ▸ hB₀) DB₁ rfl).1 DBA DBB t2,
        (ih (n DA₁') (by rw [← ax.n_iso i3]; exact hD ▸ hA) DA₁' rfl).1 DAA DBA t3,
        (ih (n DB₁') (by rw [← ax.n_iso i4]; exact hD ▸ hB) DB₁' rfl).1 DAB DBB t4]
      simp only [smul_add, smul_smul]
      rw [mul_comm a' a]
      abel
  intro D hD
  refine ⟨key D hD, fun D' hi => ?_, fun D' hl => ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [stateSum_of_eq_zero ax a a' z₀ (hD.trans hk),
        stateSum_of_eq_zero ax a a' z₀ ((ax.n_iso hi).symm.trans (hD.trans hk))]
      exact h_iso D D' (hD.trans hk) hi
    · obtain ⟨DA₀, DB₀, hT₀, hZ⟩ := stateSum_of_pos ax a a' z₀ (hD ▸ hk)
      obtain ⟨DA', DB', hT', iA, iB⟩ := ax.triple_iso hT₀ hi
      rw [hZ, key D' ((ax.n_iso hi).symm.trans hD) DA' DB' hT',
        (ih (n DA₀) (hD ▸ (ax.n_triple hT₀).1) DA₀ rfl).2.1 DA' iA,
        (ih (n DB₀) (hD ▸ (ax.n_triple hT₀).2) DB₀ rfl).2.1 DB' iB]
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [stateSum_of_eq_zero ax a a' z₀ (hD.trans hk),
        stateSum_of_eq_zero ax a a' z₀ ((ax.n_loop hl).trans (hD.trans hk))]
      exact h_loop D D' (hD.trans hk) hl
    · obtain ⟨DA₀, DB₀, hT₀, hZ⟩ := stateSum_of_pos ax a a' z₀ (hD ▸ hk)
      obtain ⟨DA₁, DB₁, DA₁', DB₁', iA, iB, hT', lA, lB⟩ := ax.triple_loop hT₀ hl
      have hA₀ := (ax.n_triple hT₀).1
      have hB₀ := (ax.n_triple hT₀).2
      rw [hZ, key D' ((ax.n_loop hl).trans hD) DA₁' DB₁' hT',
        (ih (n DA₀) (hD ▸ hA₀) DA₀ rfl).2.1 DA₁ iA, (ih (n DB₀) (hD ▸ hB₀) DB₀ rfl).2.1 DB₁ iB,
        (ih (n DA₁) (by rw [← ax.n_iso iA]; exact hD ▸ hA₀) DA₁ rfl).2.2 DA₁' lA,
        (ih (n DB₁) (by rw [← ax.n_iso iB]; exact hD ▸ hB₀) DB₁ rfl).2.2 DB₁' lB]
      simp only [smul_add, smul_smul]
      rw [mul_comm a δ, mul_comm a' δ]

/-- **Existence of the state sum.**  Under the hypotheses `Skein.TripleRecursion.Axioms`, a function `z₀` on
the objects of complexity `0`, invariant under `iso` and multiplied by `δ` under removal, extends
to a function `Z` on all objects with `Z D = a • Z DA + a' • Z DB` for every triple, invariant
under `iso` and multiplied by `δ` under removal. -/
theorem exists_stateSum (ax : Axioms iso T L n) (a a' δ : R) (z₀ : 𝒟 → M)
    (h_iso : ∀ D D', n D = 0 → iso D D' → z₀ D = z₀ D')
    (h_loop : ∀ D D', n D = 0 → L D D' → z₀ D = δ • z₀ D') :
    ∃ Z : 𝒟 → M, (∀ D, n D = 0 → Z D = z₀ D) ∧
      (∀ D DA DB, T D DA DB → Z D = a • Z DA + a' • Z DB) ∧
      (∀ D D', iso D D' → Z D = Z D') ∧ ∀ D D', L D D' → Z D = δ • Z D' :=
  ⟨stateSum ax a a' z₀, fun _ h => stateSum_of_eq_zero ax a a' z₀ h,
    fun D => (stateSum_spec ax a a' δ z₀ h_iso h_loop (n D) D rfl).1,
    fun D => (stateSum_spec ax a a' δ z₀ h_iso h_loop (n D) D rfl).2.1,
    fun D => (stateSum_spec ax a a' δ z₀ h_iso h_loop (n D) D rfl).2.2⟩

end TripleRecursion

end Skein
