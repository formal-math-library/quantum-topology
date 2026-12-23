/-
The bases of non-exceptional Seifert symbols.
-/
import Canon.Manifold3.SeifertExceptional
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The bases of non-exceptional symbols

The orbifold characteristic of a symbol is the characteristic of its base less the defects
`1 - 1 / α` of its pairs. A normalised symbol off the exceptional list has negative
characteristic, or its base is the torus without cone points, or the sphere with three cone
points of one of six triples of multiplicities: three of characteristic zero and three positive.

## Main definitions

* `NormalSurfaces.SeifertClass.baseChar`: the orbifold characteristic.
* `Manifold3.HasExceptionalSymbol`: some fibration of a manifold has an exceptional symbol.

## Main results

* `NormalSurfaces.SeifertClass.baseChar_cases`: the bases off the list.
* `NormalSurfaces.SeifertClass.baseChar_of_triple`: their characteristic over three cone points.
-/

namespace NormalSurfaces.SeifertClass

open Manifold3

/-- The orbifold characteristic of the base of a symbol. -/
def baseChar (I : SeifertSymbol) : ℚ :=
  (if I.orientableBase then 2 - 2 * (I.genus : ℚ) else 2 - (I.genus : ℚ)) -
    (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum

/-- The multiplicities of a normalised symbol are at least two. -/
theorem two_le_of_mem {I : SeifertSymbol} (hI : I.IsNormalised) {x : ℕ × ℤ} (hx : x ∈ I.pairs) :
    2 ≤ x.1 := by
  obtain ⟨h0, h1, -⟩ := hI x hx
  omega

/-- The defects of multiplicities at least two are at least half each; together they exceed half
their number unless all multiplicities are two. -/
theorem card_div_two_lt_sum {s : Multiset (ℕ × ℤ)} (h : ∀ x ∈ s, 2 ≤ x.1) :
    (Multiset.card s : ℚ) / 2 ≤ (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum ∧
      ((∃ x ∈ s, x.1 ≠ 2) → (Multiset.card s : ℚ) / 2 < (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h₁, h₂⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha : (2 : ℚ) ≤ a.1 := by exact_mod_cast h a (Multiset.mem_cons_self a s)
    have hi : (a.1 : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos ha
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
    refine ⟨by linarith, fun ⟨x, hx, hne⟩ => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · have hlt : (2 : ℚ) < x.1 := by
        exact_mod_cast lt_of_le_of_ne (h x (Multiset.mem_cons_self x s)) (Ne.symm hne)
      have : (x.1 : ℚ)⁻¹ < 2⁻¹ := inv_strictAnti₀ two_pos hlt
      linarith
    · have := h₂ ⟨x, hx, hne⟩
      linarith

/-- Three numbers from two on, in order, not the first two of them two, with reciprocals adding
up to at least one, are one of six triples. -/
theorem triple_cases {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h2 : b ≠ 2)
    (h : 1 ≤ (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) :
    (a, b, c) ∈ [(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 4, 4), (3, 3, 3)] := by
  have hb : 3 ≤ b := by omega
  have hbQ : (c : ℚ)⁻¹ ≤ (b : ℚ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast hbc)
  have haQ : (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab)
  have ha3 : a ≤ 3 := by
    by_contra hlt
    have : (a : ℚ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (not_le.1 hlt))
    linarith
  interval_cases a
  · have hb4 : b ≤ 4 := by
      by_contra hlt
      have : (b : ℚ)⁻¹ ≤ 5⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (not_le.1 hlt))
      linarith
    have hc6 : c ≤ 6 := by
      by_contra hlt
      have hc : (c : ℚ)⁻¹ ≤ 7⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (not_le.1 hlt))
      have : (b : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb)
      linarith
    interval_cases b <;> interval_cases c <;> first | decide | norm_num at h
  · have hb3 : b ≤ 3 := by
      by_contra hlt
      have : (b : ℚ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (not_le.1 hlt))
      linarith
    have hc3 : c ≤ 3 := by
      by_contra hlt
      have : (c : ℚ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (not_le.1 hlt))
      have : (b : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hb)
      linarith
    interval_cases b; interval_cases c; decide

/-- The six triples of multiplicities of bases of characteristic at least zero off the list. -/
def rigidTriples : List (Multiset ℕ) :=
  [{2, 3, 3}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 4}, {3, 3, 3}]

/-- Over the sphere at most two cone points give an exceptional symbol. -/
theorem isExceptional_of_sphere {I : SeifertSymbol} (ho : I.orientableBase = true)
    (hg : I.genus = 0) (h : Multiset.card I.pairs ≤ 2) : I.IsExceptional :=
  Or.inl ⟨ho, hg, h⟩

/-- Over the projective plane at most one cone point gives an exceptional symbol. -/
theorem isExceptional_of_projectivePlane {I : SeifertSymbol} (ho : I.orientableBase = false)
    (hg : I.genus = 1) (h : Multiset.card I.pairs ≤ 1) : I.IsExceptional :=
  Or.inr (Or.inr (Or.inl ⟨ho, hg, h⟩))

/-- Three cone points over the sphere, at most one of order two, are not exceptional. -/
theorem not_isExceptional_of_triple {I : SeifertSymbol} (ho : I.orientableBase = true)
    (hc : Multiset.card I.pairs = 3) (h2 : Multiset.count 2 (I.pairs.map Prod.fst) ≤ 1) :
    ¬ I.IsExceptional := by
  simp [SeifertSymbol.IsExceptional, ho, hc]
  omega

open scoped Manifold in
/-- Some Seifert fibration of the manifold oriented by `o` has normalised invariants of one of the
six exceptional kinds. -/
def _root_.Manifold3.HasExceptionalSymbol {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∃ (S : SeifertFibration M) (I : SeifertSymbol),
    I.IsNormalised ∧ S.HasInvariants o I ∧ I.IsExceptional

open scoped Manifold in
/-- Normalised invariants of a manifold without exceptional symbols are off the list. -/
theorem not_isExceptional_of_not_hasExceptionalSymbol {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}
    (hX : ¬ HasExceptionalSymbol o) (hI : I.IsNormalised) (hS : S.HasInvariants o I) :
    ¬ I.IsExceptional :=
  fun h => hX ⟨S, I, hI, hS, h⟩

/-- **The bases off the exceptional list**: negative characteristic, the torus without cone
points, or the sphere with one of six triples. -/
theorem baseChar_cases {I : SeifertSymbol} (hI : I.IsNormalised) (hX : ¬ I.IsExceptional)
    (hg : I.orientableBase = false → I.genus ≠ 0) :
    baseChar I < 0 ∨ (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) ∨
      (I.orientableBase = true ∧ I.genus = 0 ∧ I.pairs.map Prod.fst ∈ rigidTriples) := by
  refine or_iff_not_imp_left.2 fun hneg => ?_
  rw [not_lt] at hneg
  obtain ⟨b, o, g, s⟩ := I
  simp only [SeifertSymbol.IsExceptional, not_or, not_and] at hX
  obtain ⟨hX₁, hX₂, hX₃, hX₄, hX₅, hX₆⟩ := hX
  obtain ⟨hle, hlt⟩ := card_div_two_lt_sum (s := s) fun x hx => two_le_of_mem hI hx
  simp only [baseChar] at hneg
  have hg0 : (0 : ℚ) ≤ g := g.cast_nonneg
  have hs0 : (0 : ℚ) ≤ Multiset.card s := Nat.cast_nonneg _
  cases o
  · exfalso
    simp only [Bool.false_eq_true, if_false, forall_const] at hg hneg hX₃ hX₅ hX₆
    have : g ≤ 2 := by exact_mod_cast (by linarith : (g : ℚ) ≤ 2)
    obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
    · simp only [forall_const] at hX₃ hX₅
      have : Multiset.card s ≤ 2 := by
        exact_mod_cast (by push_cast at hneg ⊢; linarith : (Multiset.card s : ℚ) ≤ (2 : ℕ))
      have hs : Multiset.card s = 2 := by omega
      obtain ⟨x, hx, hne⟩ : ∃ x ∈ s, x.1 ≠ 2 := by
        by_contra! h
        exact hX₅ hs h
      have := hlt ⟨_, hx, hne⟩
      rw [hs] at this
      push_cast at hneg this
      linarith
    · simp only [forall_const] at hX₆
      have : Multiset.card s ≤ 0 := by
        exact_mod_cast (by push_cast at hneg ⊢; linarith : (Multiset.card s : ℚ) ≤ (0 : ℕ))
      exact hX₆ (by omega)
  · simp only [if_true] at hneg
    simp only [true_and]
    have : g ≤ 1 := by exact_mod_cast (by linarith : (g : ℚ) ≤ 1)
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · simp only [forall_const] at hX₁ hX₂ hX₄
      refine Or.inr ⟨rfl, ?_⟩
      have : Multiset.card s ≤ 4 := by
        exact_mod_cast (by push_cast at hneg ⊢; linarith : (Multiset.card s : ℚ) ≤ (4 : ℕ))
      have hs : Multiset.card s = 3 := by
        refine (by omega : Multiset.card s = 3 ∨ Multiset.card s = 4).resolve_right fun hs => ?_
        obtain ⟨x, hx, hne⟩ : ∃ x ∈ s, x.1 ≠ 2 := by
          by_contra! h
          exact hX₄ hs h
        have := hlt ⟨_, hx, hne⟩
        rw [hs] at this
        push_cast at hneg this
        linarith
      have hcount := hX₂ hs
      set m := s.map Prod.fst
      have hsum : (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum =
          (m.map fun a : ℕ => 1 - (a : ℚ)⁻¹).sum := by
        rw [Multiset.map_map]
        rfl
      have h2m : ∀ a ∈ m, 2 ≤ a := fun a ha => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
        exact two_le_of_mem hI hx
      obtain ⟨l, hl, hsort⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = m ∧ l.Pairwise (· ≤ ·) :=
        ⟨m.sort (· ≤ ·), m.sort_eq (· ≤ ·), m.pairwise_sort (· ≤ ·)⟩
      have hlen : l.length = 3 := by rw [← Multiset.coe_card, hl, Multiset.card_map, hs]
      obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hlen
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hsort
      rw [hsum, ← hl] at hneg
      simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at hneg
      have hb2 : b ≠ 2 := fun hb => hcount <| by
        rw [← hl, Multiset.coe_count]
        have : a = 2 := le_antisymm (hb ▸ hsort.1.1) (h2m a (by simp [← hl]))
        simp [this, hb]
      rcases List.mem_cons.1 (triple_cases (h2m a (by simp [← hl])) hsort.1.1 hsort.2.1 hb2
        (by push_cast at hneg ⊢; linarith)) with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [← hl]
        exact List.mem_cons_self
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ <;>
          simp [← hl, rigidTriples, ← Multiset.cons_coe]
    · have : Multiset.card s ≤ 0 := by
        exact_mod_cast (by push_cast at hneg ⊢; linarith : (Multiset.card s : ℚ) ≤ (0 : ℕ))
      exact Or.inl ⟨rfl, Multiset.card_eq_zero.1 (Nat.le_zero.1 this)⟩

/-- Over the sphere with three cone points the characteristic is the sum of the reciprocals less
one. -/
theorem baseChar_of_triple {I : SeifertSymbol} (ho : I.orientableBase = true) (hg : I.genus = 0)
    {a b c : ℕ} (h : I.pairs.map Prod.fst = {a, b, c}) :
    baseChar I = (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ - 1 := by
  have hsum : (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum =
      ((I.pairs.map Prod.fst).map fun a : ℕ => 1 - (a : ℚ)⁻¹).sum := by
    rw [Multiset.map_map]
    rfl
  simp only [baseChar, ho, hg, hsum, h, if_true, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_zero]
  ring

end NormalSurfaces.SeifertClass
