/-
Tests of the exceptional class of Seifert manifolds.
-/
import Canon.Manifold3.ExceptionalList.Sanity
import Canon.Manifold3.SeifertExceptional

/-!
# Tests of exceptional Seifert manifolds

Symbols: one member of each of the six kinds and their neighbours off the list, among them the
Poincaré sphere and the 3-torus; on normalised symbols the six kinds are read off the orbifold Euler
characteristic of the base, less its uniquely fibred cases; cut down to positive characteristic or
Euler number 0 they are the list of exceptions to uniqueness of fibrations, with the Hantzsche–Wendt
symbol; they ignore `b`, the `β_i` and the order of the pairs and are kept by reversal of
orientation.

Manifolds: the 3-sphere, lens spaces, `S² × S¹`, prism manifolds and the half-turn manifold are
exceptional, and on the last two the invariants depend on the fibration; the class does not depend
on atlas and orientation and is carried by homeomorphisms; an exceptional manifold without boundary
has a fibration of one of the six kinds, but not conversely, is connected and has first Betti number
at most two, so two disjoint pieces are not exceptional and neither is the 3-torus; with boundary
there are two exceptional manifolds.
-/

namespace Manifold3.SeifertExceptionalTests

open FurtherTheory.ExceptionalListTests
open scoped Manifold

/-! ### Symbols -/

/-- The first kind: the 3-sphere and lens spaces, with at most two exceptional fibres. -/
theorem kind_lens (b : ℤ) :
    SeifertSymbol.IsExceptional ⟨b, true, 0, 0⟩ ∧
      SeifertSymbol.IsExceptional ⟨b, true, 0, {(5, 2)}⟩ ∧
      SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (7, 3)}⟩ := by
  refine ⟨Or.inl ⟨rfl, rfl, ?_⟩, Or.inl ⟨rfl, rfl, ?_⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩ <;> simp

/-- The second kind: prism manifolds, with multiplicities `2, 2, n`, in any order. -/
theorem kind_prism (b : ℤ) :
    SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (2, 1), (7, 3)}⟩ ∧
      SeifertSymbol.IsExceptional ⟨b, true, 0, {(7, 3), (2, 1), (2, 1)}⟩ ∧
      SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (2, 1), (2, 1)}⟩ := by
  refine ⟨Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩), Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩),
    Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)⟩ <;> simp

/-- The third kind: at most one exceptional fibre over the projective plane. -/
theorem kind_projective (b : ℤ) :
    SeifertSymbol.IsExceptional ⟨b, false, 1, 0⟩ ∧
      SeifertSymbol.IsExceptional ⟨b, false, 1, {(3, 2)}⟩ := by
  refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))⟩ <;>
    simp

/-- The last three kinds, with the half-turn and Hantzsche–Wendt manifolds among them. -/
theorem kind_flat (b : ℤ) :
    SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩ ∧
      SeifertSymbol.IsExceptional ⟨b, false, 1, {(2, 1), (2, 1)}⟩ ∧
      SeifertSymbol.IsExceptional ⟨b, false, 2, 0⟩ := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))))⟩ <;> simp

/-- Off the list: the Poincaré sphere, the Euclidean triangle groups, and neighbours of the
kinds with four, or with two, exceptional fibres. -/
theorem not_small_base (b : ℤ) :
    ¬SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (4, 1), (4, 1)}⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (2, 1), (2, 1), (3, 1)}⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, false, 1, {(2, 1), (3, 1)}⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SeifertSymbol.IsExceptional]

/-- Off the list: the tetrahedral and octahedral spherical bases, uniquely fibred although their
manifolds are covered by the 3-sphere; on it: four fibres of multiplicity 2 with `e ≠ 0`, whose
manifolds are not flat. -/
theorem not_geometry (b : ℤ) :
    ¬SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (3, 1), (3, 2)}⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (3, 1), (4, 3)}⟩ ∧
      SeifertSymbol.IsExceptional ⟨0, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [SeifertSymbol.IsExceptional]

/-- Off the list: larger bases, among them that of the 3-torus, and more exceptional fibres. -/
theorem not_large_base (b : ℤ) :
    ¬SeifertSymbol.IsExceptional ⟨b, true, 1, 0⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, false, 3, 0⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, false, 2, {(2, 1)}⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, false, 1, {(2, 1), (2, 1), (2, 1)}⟩ ∧
      ¬SeifertSymbol.IsExceptional ⟨b, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1), (2, 1)}⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [SeifertSymbol.IsExceptional]

/-- Only the multiplicities are compared with `2`, not the `β_i`. -/
theorem not_beta_two (b : ℤ) :
    ¬SeifertSymbol.IsExceptional ⟨b, true, 0, {(3, 2), (5, 2), (7, 2)}⟩ := by
  simp [SeifertSymbol.IsExceptional]

/-- For multiplicities at least 2 the defects `1 - 1/α` sum to at least half their number, with
equality only when all multiplicities are 2. -/
theorem card_div_two_le (s : Multiset (ℕ × ℤ)) (h : ∀ x ∈ s, 2 ≤ x.1) :
    (Multiset.card s : ℚ) / 2 ≤ (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum ∧
      ((s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum ≤ (Multiset.card s : ℚ) / 2 →
        ∀ x ∈ s, x.1 = 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha : (2 : ℚ) ≤ a.1 := by exact_mod_cast h a (Multiset.mem_cons_self a s)
    have hi : (a.1 : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos ha
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
    refine ⟨by linarith, fun hle x hx => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · have he : (x.1 : ℚ)⁻¹ = 2⁻¹ := le_antisymm hi (by linarith)
      exact_mod_cast inv_inj.1 he
    · exact h2 (by linarith) x hx

/-- On normalised symbols the list is the class of bases of non-negative orbifold Euler
characteristic, less the uniquely fibred ones: the torus and the sphere with three cone points, at
most one of order 2. -/
theorem isExceptional_iff_orbifold (I : SeifertSymbol) (hI : I.IsNormalised) :
    I.IsExceptional ↔
      0 ≤ (if I.orientableBase then 2 - 2 * (I.genus : ℚ) else 2 - (I.genus : ℚ)) -
          (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum ∧
      (I.orientableBase = true → I.genus ≠ 1) ∧ (I.orientableBase = false → I.genus ≠ 0) ∧
      ¬(I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 3 ∧
        Multiset.count 2 (I.pairs.map Prod.fst) < 2) := by
  obtain ⟨b, o, g, s⟩ := I
  have h2 : ∀ x ∈ s, 2 ≤ x.1 := fun x hx => by
    obtain ⟨h0, h1, -⟩ := hI x hx
    omega
  obtain ⟨hle, heq⟩ := card_div_two_le s h2
  have hup : ∀ t : Multiset (ℕ × ℤ),
      (t.map fun x => 1 - (x.1 : ℚ)⁻¹).sum ≤ Multiset.card t := fun t => by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have : 0 ≤ (a.1 : ℚ)⁻¹ := by positivity
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
      linarith
  have htwo : (∀ x ∈ s, x.1 = 2) →
      (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum = (Multiset.card s : ℚ) / 2 := fun h => by
    rw [Multiset.map_congr rfl fun x hx => by rw [h x hx]]
    simp
    ring
  have h := hup s
  dsimp only
  constructor
  · rintro (⟨ho, hg, hr⟩ | ⟨ho, hg, hr, hc⟩ | ⟨ho, hg, hr⟩ | ⟨ho, hg, hr, ha⟩ | ⟨ho, hg, hr, ha⟩ |
        ⟨ho, hg, hr⟩) <;> simp only at ho hg hr ⊢ <;> subst ho hg
    · have : (Multiset.card s : ℚ) ≤ 2 := by exact_mod_cast hr
      exact ⟨by simp only [if_true, Nat.cast_zero]; linarith, by simp, by simp,
        fun h => absurd h.2.2.1 (by omega)⟩
    · refine ⟨?_, by simp, by simp, fun h => absurd h.2.2.2 (Nat.not_lt.2 hc)⟩
      obtain ⟨a, c, d, rfl⟩ := Multiset.card_eq_three.1 hr
      have hnn : ∀ n : ℕ, (0 : ℚ) ≤ (n : ℚ)⁻¹ := fun n => by positivity
      have := hnn a.1; have := hnn c.1; have := hnn d.1
      simp at hc ⊢
      by_cases ha : a.1 = 2 <;> by_cases hb : c.1 = 2 <;> by_cases hd : d.1 = 2 <;>
        simp [ha, hb, hd, eq_comm] at hc ⊢ <;> linarith
    · have : (Multiset.card s : ℚ) ≤ 1 := by exact_mod_cast hr
      exact ⟨by simp only [Bool.false_eq_true, if_false, Nat.cast_one]; linarith, by simp, by simp,
        by simp⟩
    · exact ⟨by simp [htwo ha, hr]; norm_num, by simp, by simp,
        fun h => absurd h.2.2.1 (by omega)⟩
    · exact ⟨by simp [htwo ha, hr]; norm_num, by simp, by simp, by simp⟩
    · rw [Multiset.card_eq_zero] at hr
      subst hr
      simp
  · rintro ⟨hχ, ht, hn, h3⟩
    have hg : (0 : ℚ) ≤ g := g.cast_nonneg
    cases o
    · simp only [Bool.false_eq_true, if_false, forall_const] at hn hχ
      have : g ≤ 2 := by exact_mod_cast (by linarith : (g : ℚ) ≤ 2)
      obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
      · have : Multiset.card s ≤ 2 := by
          exact_mod_cast (by push_cast at hχ ⊢; linarith : (Multiset.card s : ℚ) ≤ (2 : ℕ))
        rcases (show Multiset.card s ≤ 1 ∨ Multiset.card s = 2 by omega) with hr | hr
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr⟩))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr, heq ?_⟩))))
          rw [hr]; push_cast at hχ ⊢; linarith
      · have : Multiset.card s = 0 := by
          exact Nat.le_zero.1 (by
            exact_mod_cast (by push_cast at hχ ⊢; linarith : (Multiset.card s : ℚ) ≤ (0 : ℕ)))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, this⟩))))
    · simp only [if_true, forall_const] at ht hχ
      obtain rfl : g = 0 := by
        have : g ≤ 1 := by exact_mod_cast (by linarith : (g : ℚ) ≤ 1)
        omega
      have : Multiset.card s ≤ 4 := by
        exact_mod_cast (by push_cast at hχ ⊢; linarith : (Multiset.card s : ℚ) ≤ (4 : ℕ))
      rcases (show Multiset.card s ≤ 2 ∨ Multiset.card s = 3 ∨ Multiset.card s = 4 by omega)
        with hr | hr | hr
      · exact Or.inl ⟨rfl, rfl, hr⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, hr, not_lt.1 fun hc => h3 ⟨rfl, rfl, hr, hc⟩⟩)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr, heq ?_⟩)))
        rw [hr]; push_cast at hχ ⊢; linarith

/-- A normalised pair of multiplicity 2 is `(2, 1)`. -/
theorem pairs_eq_replicate {I : SeifertSymbol} (hI : I.IsNormalised)
    (h : ∀ x ∈ I.pairs, x.1 = 2) :
    I.pairs = Multiset.replicate (Multiset.card I.pairs) (2, 1) := by
  refine Multiset.eq_replicate.2 ⟨rfl, fun x hx => Prod.ext (h x hx) ?_⟩
  obtain ⟨h0, h1, -⟩ := hI x hx
  have := h x hx
  show x.2 = 1
  omega

/-- Where the base has positive orbifold characteristic or the Euler number `b + Σ β/α` is 0, the
list is the closed part of the exceptions to uniqueness of fibrations up to isomorphism: at most
two fibres over the sphere, `2, 2, n` over the sphere, at most one over the projective plane, and
the flat manifold fibred both as `(-2; o, 0; 4 × (2, 1))` and as `(0; n, 2)`; one symbol more,
`(-1; n, 1; 2 × (2, 1))`, is that of the Hantzsche–Wendt manifold. -/
theorem cited_list (I : SeifertSymbol) (hI : I.IsNormalised) :
    (I.IsExceptional ∧
      (0 < (if I.orientableBase then 2 - 2 * (I.genus : ℚ) else 2 - (I.genus : ℚ)) -
          (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum ∨
        (I.b : ℚ) + (I.pairs.map fun x => (x.2 : ℚ) / x.1).sum = 0)) ↔
      (I.orientableBase = true ∧ I.genus = 0 ∧ (Multiset.card I.pairs ≤ 2 ∨
        Multiset.card I.pairs = 3 ∧ 2 ≤ Multiset.count 2 (I.pairs.map Prod.fst))) ∨
      (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs ≤ 1) ∨
      I = ⟨-2, true, 0, Multiset.replicate 4 (2, 1)⟩ ∨ I = ⟨0, false, 2, 0⟩ ∨
      I = ⟨-1, false, 1, Multiset.replicate 2 (2, 1)⟩ := by
  have h2 : ∀ x ∈ I.pairs, 2 ≤ x.1 := fun x hx => by
    obtain ⟨h0, h1, -⟩ := hI x hx
    omega
  obtain ⟨b, o, g, s⟩ := I
  simp only at h2 ⊢
  have hnn : ∀ n : ℕ, 2 ≤ n → (0 : ℚ) < (n : ℚ)⁻¹ := fun n hn => by positivity
  constructor
  · rintro ⟨(⟨ho, hg, hr⟩ | ⟨ho, hg, hr, hc⟩ | ⟨ho, hg, hr⟩ | ⟨ho, hg, hr, ha⟩ |
      ⟨ho, hg, hr, ha⟩ | ⟨ho, hg, hr⟩), he⟩ <;> simp only at ho hg hr <;> subst ho hg
    · exact Or.inl ⟨rfl, rfl, Or.inl hr⟩
    · exact Or.inl ⟨rfl, rfl, Or.inr ⟨hr, hc⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hr⟩)
    · have hs := pairs_eq_replicate hI ha
      simp only [hr] at hs
      subst hs
      norm_num [Multiset.replicate_succ] at he
      refine Or.inr (Or.inr (Or.inl ?_))
      have : b = -2 := by exact_mod_cast (by linarith : (b : ℚ) = -2)
      rw [this]
    · have hs := pairs_eq_replicate hI ha
      simp only [hr] at hs
      subst hs
      norm_num [Multiset.replicate_succ] at he
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      have : b = -1 := by exact_mod_cast (by linarith : (b : ℚ) = -1)
      rw [this]
    · rw [Multiset.card_eq_zero] at hr
      subst hr
      norm_num at he
      exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [he]))))
  · rintro (⟨ho, hg, hr | ⟨hr, hc⟩⟩ | ⟨ho, hg, hr⟩ | h | h | h)
    · subst ho hg
      refine ⟨Or.inl ⟨rfl, rfl, hr⟩, Or.inl ?_⟩
      rcases (show Multiset.card s = 0 ∨ Multiset.card s = 1 ∨ Multiset.card s = 2 by omega)
        with h | h | h
      · simp [Multiset.card_eq_zero.1 h]
      · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h
        have := hnn a.1 (h2 a (by simp))
        simp
        linarith
      · obtain ⟨a, c, rfl⟩ := Multiset.card_eq_two.1 h
        have := hnn a.1 (h2 a (by simp))
        have := hnn c.1 (h2 c (by simp))
        simp
        linarith
    · subst ho hg
      refine ⟨Or.inr (Or.inl ⟨rfl, rfl, hr, hc⟩), Or.inl ?_⟩
      obtain ⟨a, c, d, rfl⟩ := Multiset.card_eq_three.1 hr
      have := hnn a.1 (h2 a (by simp))
      have := hnn c.1 (h2 c (by simp))
      have := hnn d.1 (h2 d (by simp))
      simp at hc ⊢
      by_cases ha : a.1 = 2 <;> by_cases hb : c.1 = 2 <;> by_cases hd : d.1 = 2 <;>
        simp [ha, hb, hd, eq_comm] at hc ⊢ <;> linarith
    · subst ho hg
      refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hr⟩)), Or.inl ?_⟩
      rcases (show Multiset.card s = 0 ∨ Multiset.card s = 1 by omega) with h | h
      · simp [Multiset.card_eq_zero.1 h]
      · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h
        have := hnn a.1 (h2 a (by simp))
        simp
        linarith
    all_goals
      obtain ⟨rfl, rfl, rfl, rfl⟩ := SeifertSymbol.mk.injEq .. ▸ h
      refine ⟨by simp [SeifertSymbol.IsExceptional, Multiset.replicate_succ], Or.inr ?_⟩
      norm_num [Multiset.replicate_succ]

/-- The geometric clause, read off a symbol by positive characteristic, or characteristic and
Euler number both 0, selects the part of the list that `cited_list` names and three uniquely
fibred kinds besides: the 3-torus and the triangular bases, spherical or Euclidean. -/
theorem geometric_clause (I : SeifertSymbol) (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) (χ e : ℚ)
    (hχ : χ = (if I.orientableBase then 2 - 2 * (I.genus : ℚ) else 2 - (I.genus : ℚ)) -
      (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum)
    (he : e = (I.b : ℚ) + (I.pairs.map fun x => (x.2 : ℚ) / x.1).sum) :
    (0 < χ ∨ χ = 0 ∧ e = 0) ↔
      (I.IsExceptional ∧ (0 < χ ∨ e = 0)) ∨ I = ⟨0, true, 1, 0⟩ ∨
      (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 3 ∧
        Multiset.count 2 (I.pairs.map Prod.fst) < 2 ∧ (0 < χ ∨ χ = 0 ∧ e = 0)) := by
  have hiff := isExceptional_iff_orbifold I hI
  rw [← hχ] at hiff
  constructor
  · intro h
    have hnn : 0 ≤ χ := h.elim le_of_lt fun h => h.1.ge
    by_cases hX : I.IsExceptional
    · exact Or.inl ⟨hX, h.imp id And.right⟩
    refine Or.inr (Classical.or_iff_not_imp_left.2 fun hT => ?_)
    by_contra hC
    refine hX (hiff.2 ⟨hnn, fun ho hg1 => ?_, hg, fun ⟨ho, h0, hr, hc⟩ =>
      hC ⟨ho, h0, hr, hc, h⟩⟩)
    obtain ⟨b, o, g, s⟩ := I
    simp only at ho hg1 hχ he hnn
    subst ho hg1
    have hle := (card_div_two_le s fun x hx => by
      obtain ⟨h0, h1, -⟩ := hI x hx
      omega).1
    rw [if_pos rfl, Nat.cast_one] at hχ
    have : Multiset.card s = 0 := Nat.le_zero.1 (by
      exact_mod_cast (by push_cast; linarith : (Multiset.card s : ℚ) ≤ (0 : ℕ)))
    rw [Multiset.card_eq_zero] at this
    subst this
    simp at hχ he
    rcases h with h | ⟨-, h⟩
    · exact absurd hχ h.ne'
    · exact hT (by rw [show b = 0 by exact_mod_cast he.symm.trans h])
  · rintro (⟨hX, hp | hp⟩ | rfl | ⟨-, -, -, -, h⟩)
    · exact Or.inl hp
    · exact (hiff.1 hX).1.lt_or_eq.imp id fun h => ⟨h.symm, hp⟩
    · exact Or.inr (by simp [hχ, he])
    · exact h

/-- Reversing the orientation, `(b; (α, β)) ↦ (-b - r; (α, α - β))`, keeps a symbol on or off the
list. -/
theorem reversal_iff (I : SeifertSymbol) :
    SeifertSymbol.IsExceptional ⟨-I.b - Multiset.card I.pairs, I.orientableBase, I.genus,
        I.pairs.map fun x => (x.1, (x.1 : ℤ) - x.2)⟩ ↔ I.IsExceptional := by
  simp only [SeifertSymbol.IsExceptional, Multiset.card_map, Multiset.map_map, Function.comp_def,
    Multiset.forall_mem_map_iff]

/-! ### Manifolds -/

/-- The 3-sphere is exceptional. -/
theorem sphere_isExceptional : IsExceptionalSeifert (Manifold.sphereOrientation 3) :=
  sphere

open Manifold in
/-- The half-turn manifold is exceptional for either orientation through each of two fibrations,
whose normalised invariants differ: here the invariants do not belong to the manifold. -/
theorem halfTurn_two_symbols (o : Manifold.Orientation (𝓡 3) HalfTurn) :
    IsExceptionalSeifert o ∧ ∃ (S S' : SeifertFibration HalfTurn) (I I' : SeifertSymbol),
      I.IsNormalised ∧ S.HasInvariants o I ∧ I.IsExceptional ∧
      I'.IsNormalised ∧ S'.HasInvariants o I' ∧ I'.IsExceptional ∧
      I.orientableBase = true ∧ I'.orientableBase = false ∧ I ≠ I' := by
  obtain ⟨h, S, S', I, I', hI, hS, hX, hI', hS', hX', ho, ho'⟩ := halfTurn o
  exact ⟨h, S, S', I, I', hI, hS, (six_kinds I hI).2 (Or.inl hX), hI', hS',
    (six_kinds I' hI').2 (Or.inl hX'), ho, ho', fun e => by simp [e, ho'] at ho⟩

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {o : Manifold.Orientation (𝓡 3) M}
  {o' : Manifold.Orientation (𝓡 3) M'}

/-- One fibration with normalised invariants on the list suffices, whatever other fibrations the
manifold has. -/
theorem of_hasInvariants {S : SeifertFibration M} {I : SeifertSymbol} (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) (h : FurtherTheory.IsExceptionalManifold.IsSymbol I) :
    IsExceptionalSeifert o :=
  Or.inr (Or.inr ⟨_, inferInstance, o, S, I, hI, hS, h⟩)

/-- Lens spaces are exceptional for every atlas and orientation. -/
theorem of_lensSpace {p : ℕ} {q : ℤ} (hp : 0 < p) (h : IsCoprime (p : ℤ) q)
    (e : LensSpace p q ≃ₜ M) : IsExceptionalSeifert o :=
  of_homeomorph e (lensSpace hp h)

/-- `S² × S¹` is exceptional for every atlas and orientation. -/
theorem of_sphereCircle (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ M) :
    IsExceptionalSeifert o :=
  of_homeomorph e sphereCircle

/-- Prism manifolds are exceptional, given by either of their two fibrations. -/
theorem of_prism {r : ℚ} (hr : r ≠ 0)
    (h : IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] M ∨ IsSeifertManifold (-1) 0 [r⁻¹] M) :
    IsExceptionalSeifert o :=
  h.elim prism_manifold (prism_manifold_crosscap hr).2

/-- The class is carried by homeomorphisms, whatever they do to the orientation: with a manifold its
mirror image is exceptional. -/
theorem iff_of_homeomorph (e : M ≃ₜ M') : IsExceptionalSeifert o ↔ IsExceptionalSeifert o' :=
  ⟨of_homeomorph e, of_homeomorph e.symm⟩

/-- An exceptional manifold has a fibration of one of the six kinds. -/
theorem exists_kind (h : IsExceptionalSeifert o) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) 1 M)
      (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) (I : SeifertSymbol),
      I.IsNormalised ∧ S.HasInvariants o I ∧ I.IsExceptional :=
  exists_isExceptional h

/-- An exceptional manifold is connected: its base and its fibres are. -/
theorem preconnectedSpace (h : IsExceptionalSeifert o) : PreconnectedSpace M :=
  (connectedSpace h).toPreconnectedSpace

/-- A manifold in two pieces is not exceptional. -/
theorem not_isExceptional_of_isClopen {s : Set M} (hs : IsClopen s) (hne : s.Nonempty)
    (hne' : sᶜ.Nonempty) : ¬IsExceptionalSeifert o := fun h => by
  have := preconnectedSpace h
  rcases isClopen_iff.1 hs with rfl | rfl
  · exact hne.ne_empty rfl
  · simp at hne'

/-- The empty manifold has no fibre, so it is not exceptional. -/
theorem not_isExceptional_of_isEmpty [IsEmpty M] : ¬IsExceptionalSeifert o := fun h =>
  not_isEmpty_of_nonempty M (h := (connectedSpace h).toNonempty) ‹_›

/-- An exceptional manifold has first Betti number at most two: of three maps to the circle a
non-trivial combination has a logarithm. -/
theorem betti_le_two (h : IsExceptionalSeifert o) (g : Fin 3 → C(M, Circle)) :
    ∃ a : Fin 3 → ℤ, a ≠ 0 ∧ Bruschlinsky.IsNull (g 0 ^ a 0 * g 1 ^ a 1 * g 2 ^ a 2) := by
  have := connectedSpace h
  obtain ⟨_, _, -, S, I, -, ⟨hB, -⟩, hX⟩ := exists_isExceptional h
  refine S.exists_combination_isNull (fun u v =>
    Surface.exists_combination_isNull_of_small hB ?_ u v) g
  rcases hX with h | h | h | h | h | h <;> simp [h.1, h.2.1]

/-- The 3-torus, the product of a surface of genus one and a circle, is not exceptional. -/
theorem not_isExceptional_torus : ¬IsExceptionalSeifert (Manifold.FlatTorus.orientation 3) :=
  not_torus

/-- The class is narrower than that of the manifolds with a fibration of one of the six kinds: four
fibres of multiplicity 2 over the sphere with `b = 0` make a manifold that is not exceptional. -/
theorem exists_kind_not_isExceptional :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (S : SeifertFibration N.carrier) (I : SeifertSymbol),
      I.IsNormalised ∧ S.HasInvariants N.orientation I ∧ I.IsExceptional ∧
        ¬IsExceptionalSeifert N.orientation := by
  obtain ⟨N, S, -, hS, -⟩ := SeifertFibration.exists_hasInvariants 0 (α := fun _ : Fin 4 => 2)
    (β := fun _ => 1) (fun _ => le_rfl) fun _ => isCoprime_one_right
  refine ⟨N, S, _, fun x hx => ?_, hS, (kind_flat 0).1, not_four_two (by norm_num) hS⟩
  obtain rfl : x = (2, 1) := by simpa using hx
  exact ⟨by norm_num, by norm_num, isCoprime_one_right⟩

/-! ### Manifolds with boundary -/

/-- The interval bundle over the Klein bottle is exceptional. -/
theorem exists_isExceptional_boundary :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
        (Quotient FurtherTheory.IsExceptionalManifold.twistedInterval))
      (_ : IsManifold (𝓡∂ 3) 1 (Quotient FurtherTheory.IsExceptionalManifold.twistedInterval))
      (o : Manifold.Orientation (𝓡∂ 3)
        (Quotient FurtherTheory.IsExceptionalManifold.twistedInterval)),
      IsExceptionalSeifert o := by
  obtain ⟨-, -, C, hC, ⟨o⟩⟩ := twisted_bundle.1
  exact ⟨C, hC, o, Or.inr (Or.inl ⟨Homeomorph.refl _⟩)⟩

section

variable {H N : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] {o : Manifold.Orientation I N}

/-- The exceptional manifolds with boundary are the solid torus, `M(0, 1; r)` for every slope `r`,
and the interval bundle over the Klein bottle, `M(-1, 1; )`. -/
theorem isExceptional_iff_of_boundary (hN : (TopManifold.boundary 3 N).Nonempty) (r : ℚ) :
    IsExceptionalSeifert o ↔ IsSeifertManifold 0 1 [r] N ∨ IsSeifertManifold (-1) 1 [] N :=
  bounded_iff hN r

/-- The torus times the interval is not exceptional. -/
theorem not_isExceptional_torus_interval (e : N ≃ₜ (Circle × Circle) × unitInterval) :
    ¬IsExceptionalSeifert o :=
  fun h => not_torus_interval (of_homeomorph e h)

end

end Manifold3.SeifertExceptionalTests
