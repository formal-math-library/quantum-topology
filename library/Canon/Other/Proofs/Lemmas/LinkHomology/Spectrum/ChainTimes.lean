import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimCells
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic

/-!
# Times of a chain as a function on the poset

Whatever is given on chains with times and forgets an element of time `1` depends only on the
times, read as a function on the poset that is `1` off the chain: the cells of a homotopy
colimit, the maps of a diagram and the boxes of a refinement are of this kind. So a chain can be
replaced by any other that contains all elements whose time is not `1`.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval

variable {P : Type} [PartialOrder P]

/-- A strictly decreasing list with all its elements subject to a condition. -/
def IsListIn (p : P → Prop) {m : ℕ} (c : Fin m → P) : Prop :=
  (∀ i, p (c i)) ∧ ∀ i j, i < j → c j < c i

/-- A strictly decreasing list has no repetitions. -/
theorem IsListIn.injective {p : P → Prop} {m : ℕ} {c : Fin m → P} (hc : IsListIn p c) :
    Function.Injective c :=
  (StrictAnti.injective fun i j h => hc.2 i j h)

/-- Omitting an element leaves a strictly decreasing list. -/
theorem IsListIn.removeNth {p : P → Prop} {m : ℕ} {c : Fin (m + 1) → P} (hc : IsListIn p c)
    (i : Fin (m + 1)) : IsListIn p (c ∘ i.succAbove) :=
  ⟨fun _ => hc.1 _, fun _ _ h => hc.2 _ _ (Fin.strictMono_succAbove i h)⟩

/-- A finite set of comparable elements is a strictly decreasing list. -/
theorem exists_isListIn (p : P → Prop) (s : Finset P) (hp : ∀ a ∈ s, p a)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a) :
    ∃ (m : ℕ) (c : Fin m → P), IsListIn p c ∧ Set.range c = s := by
  classical
  induction hn : s.card generalizing s with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    exact ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := s.exists_maximal (Finset.card_pos.1 (by omega))
    have htop : ∀ b ∈ s, b ≤ a := fun b hb =>
      (hs a ha.1 b hb).elim (fun h => ha.2 hb h) id
    obtain ⟨m, c, hc, hrange⟩ := ih (s.erase a) (fun b hb => hp b (Finset.mem_of_mem_erase hb))
      (fun b hb b' hb' => hs b (Finset.mem_of_mem_erase hb) b' (Finset.mem_of_mem_erase hb'))
      (by rw [Finset.card_erase_of_mem ha.1]; omega)
    have hlt : ∀ j, c j < a := fun j => by
      have : c j ∈ s.erase a := by rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self j
      exact lt_of_le_of_ne (htop _ (Finset.mem_of_mem_erase this)) (Finset.ne_of_mem_erase this)
    refine ⟨m + 1, Fin.cons a c, ⟨Fin.cases (hp a ha.1) hc.1, fun i j h => ?_⟩, ?_⟩
    · induction j using Fin.cases with
      | zero => exact absurd h (Nat.not_lt_zero _)
      | succ j =>
        induction i using Fin.cases with
        | zero => exact hlt j
        | succ i => exact hc.2 i j (Fin.succ_lt_succ_iff.1 h)
    · rw [Fin.range_cons, hrange, ← Finset.coe_insert, Finset.insert_erase ha.1]

/-- Two strictly decreasing lists with the same elements are equal. -/
theorem IsListIn.eq_of_range_eq {p : P → Prop} {m m' : ℕ} {c : Fin m → P} {c' : Fin m' → P}
    (hc : IsListIn p c) (hc' : IsListIn p c') (h : Set.range c = Set.range c') :
    ∃ e : m = m', c = c' ∘ Fin.cast e := by
  obtain rfl : m = m' := by
    have hm := Nat.card_range_of_injective hc.injective
    rw [h, Nat.card_range_of_injective hc'.injective] at hm
    simpa using hm.symm
  refine ⟨rfl, ?_⟩
  have hanti : ∀ {c : Fin m → P}, IsListIn p c → StrictMono (OrderDual.toDual ∘ c) :=
    fun hc i j hij => hc.2 i j hij
  exact (StrictMono.range_inj (hanti hc) (hanti hc')).1 (by
    rw [Set.range_comp, Set.range_comp, h])

/-- Data on strictly decreasing lists with times that forget an element of time `1` depend only
on the times as a function on the poset. -/
theorem eq_of_forgets_one {α : Sort*} (p : P → Prop)
    (f : ∀ {m : ℕ} (c : Fin m → P), IsListIn p c → (Fin m → I) → α)
    (hf : ∀ {m : ℕ} (c : Fin (m + 1) → P) (hc : IsListIn p c) (i : Fin (m + 1))
      (t : Fin (m + 1) → I), t i = 1 → f c hc t = f _ (hc.removeNth i) (t ∘ i.succAbove))
    (T : P → I) {m m' : ℕ} {c : Fin m → P} {c' : Fin m' → P} (hc : IsListIn p c)
    (hc' : IsListIn p c') (h : ∀ i, T (c i) ≠ 1 → c i ∈ Set.range c')
    (h' : ∀ i, T (c' i) ≠ 1 → c' i ∈ Set.range c) :
    f c hc (T ∘ c) = f c' hc' (T ∘ c') := by
  classical
  have reduce : ∀ (m : ℕ) (c : Fin m → P) (hc : IsListIn p c),
      ∃ (m₀ : ℕ) (c₀ : Fin m₀ → P) (hc₀ : IsListIn p c₀),
        Set.range c₀ = {a | a ∈ Set.range c ∧ T a ≠ 1} ∧ f c hc (T ∘ c) = f c₀ hc₀ (T ∘ c₀) := by
    intro m
    induction m with
    | zero => exact fun c hc => ⟨0, c, hc, by ext a; simp, rfl⟩
    | succ m ih =>
      intro c hc
      by_cases hex : ∃ i, T (c i) = 1
      · obtain ⟨i, hi⟩ := hex
        obtain ⟨m₀, c₀, hc₀, hrange, heq⟩ := ih _ (hc.removeNth i)
        refine ⟨m₀, c₀, hc₀, hrange.trans ?_, (hf c hc i (T ∘ c) hi).trans heq⟩
        ext a
        simp only [Set.mem_ofPred_eq, Set.range_comp, Fin.range_succAbove]
        refine ⟨fun ⟨⟨j, _, hj⟩, ha⟩ => ⟨⟨j, hj⟩, ha⟩, fun ⟨⟨j, hj⟩, ha⟩ => ⟨⟨j, ?_, hj⟩, ha⟩⟩
        rintro rfl
        exact ha (hj ▸ hi)
      · refine ⟨m + 1, c, hc, ?_, rfl⟩
        ext a
        exact ⟨fun ⟨j, hj⟩ => ⟨⟨j, hj⟩, hj ▸ fun h => hex ⟨j, h⟩⟩, fun h => h.1⟩
  obtain ⟨m₀, c₀, hc₀, hr, he⟩ := reduce m c hc
  obtain ⟨m₁, c₁, hc₁, hr', he'⟩ := reduce m' c' hc'
  obtain ⟨rfl, rfl⟩ := hc₀.eq_of_range_eq hc₁ (by
    rw [hr, hr']
    ext a
    exact ⟨fun ⟨⟨j, hj⟩, ha⟩ => ⟨hj ▸ h j (hj ▸ ha), ha⟩,
      fun ⟨⟨j, hj⟩, ha⟩ => ⟨hj ▸ h' j (hj ▸ ha), ha⟩⟩)
  exact he.trans he'.symm

namespace HomotopyCoherentDiagram

variable {E : HomotopyCoherentDiagram P}

/-- The class of a point of a cell, its times given by a function on the poset. -/
theorem cellClass_eq_of_times {x : P} {m m' : ℕ} {c : Fin m → P} {c' : Fin m' → P}
    (hc : IsListIn (· < x) c) (hc' : IsListIn (· < x) c') (T : P → I)
    (h : ∀ i, T (c i) ≠ 1 → c i ∈ Set.range c') (h' : ∀ i, T (c' i) ≠ 1 → c' i ∈ Set.range c)
    (y : E.space x) :
    E.cellClass ⟨x, m, c, hc⟩ (T ∘ c, y) = E.cellClass ⟨x, m', c', hc'⟩ (T ∘ c', y) :=
  eq_of_forgets_one (· < x) (fun {m} c hc t => E.cellClass ⟨x, m, c, hc⟩ (t, y))
    (fun {m} c hc i t ht => Quot.sound (.inl ⟨x, m, c, hc.1, hc.2, i, t, y, ht, rfl, rfl⟩))
    T hc hc' h h'

end HomotopyCoherentDiagram

/-- A list strictly between two elements is a chain between them. -/
theorem IsListIn.isChainBetween {u w : P} (huw : w < u) {m : ℕ} {c : Fin m → P}
    (hc : IsListIn (fun a => a < u ∧ w < a) c) : IsChainBetween u c w :=
  ⟨huw, fun i => (hc.1 i).1, fun i => (hc.1 i).2, hc.2⟩

/-- The boxes of a chain depend only on its times as a function on the cube. -/
theorem SpatialRefinement.boxes_eq_of_times {n k : ℕ} {F : BurnsideCubeFunctor n}
    (r : SpatialRefinement F k) {u w : CubeVertex n} {m m' : ℕ} {c : Fin m → CubeVertex n}
    {c' : Fin m' → CubeVertex n} (hc : IsChainBetween u c w) (hc' : IsChainBetween u c' w)
    (T : CubeVertex n → I) (h : ∀ i, T (c i) ≠ 1 → c i ∈ Set.range c')
    (h' : ∀ i, T (c' i) ≠ 1 → c' i ∈ Set.range c) (a : F.hom u w hc.1) :
    (r.boxes hc (T ∘ c)).box a = (r.boxes hc' (T ∘ c')).box a :=
  eq_of_forgets_one (fun v => v < u ∧ w < v)
    (fun _ h t => (r.boxes (IsListIn.isChainBetween hc.1 h) t).box a)
    (fun _ h i t ht => r.boxes_one (IsListIn.isChainBetween hc.1 h) i t ht a) T
    ⟨fun i => ⟨hc.2.1 i, hc.2.2.1 i⟩, hc.2.2.2⟩ ⟨fun i => ⟨hc'.2.1 i, hc'.2.2.1 i⟩, hc'.2.2.2⟩ h h'

end Canon.LinkHomology

end
