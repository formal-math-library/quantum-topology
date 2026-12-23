/-
The slots of the ends of the pieces of a band.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.BandPiece
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BlockSlots
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ReturnWord

/-!
# The slots of the pieces of a band

The pieces across a band step by at most two neighbouring numbers of holes. From a cut they fill,
with the pieces round the slits, three blocks: those of the lower step, those of the higher and
those round. Counted downwards from any cut these are the loops of a part of three classes.

## Main results

* `Manifold3.SeifertIsotopy.IsBandChords.exists_piece_slots`
* `Manifold3.SeifertIsotopy.exists_partLoops_reflect`
-/

open Set Function

namespace Manifold3.SeifertIsotopy

variable {A : Set (ℝ × ℝ)} {C : Bool → Set (ℝ × ℝ)} {r : Bool} {G G' H H' : ℤ}
  {y σ σ' τ τ' : ℝ}

private theorem add_one_le_or_eq (m n : ℤ) : m = n ∨ (m : ℝ) + 1 ≤ n ∨ (n : ℝ) + 1 ≤ m := by
  rcases lt_trichotomy m n with h | h | h
  exacts [.inr (.inl (by exact_mod_cast h)), .inl h, .inr (.inr (by exact_mod_cast h))]

/-- The translates of an end. -/
theorem IsBandStart.add (h : IsBandChords A C) (hy : IsBandStart C r y G σ) (n : ℤ) :
    IsBandStart C r (y + n) (G + n) σ := by
  rcases hy with ⟨hy, rfl⟩ | ⟨g, hg, ⟨hy, hc, rfl⟩ | ⟨hy, hc, rfl⟩⟩
  · exact .inl ⟨by simpa [add_sub_add_right_eq_sub] using hy, by push_cast; ring⟩
  · refine .inr ⟨g + n, by simpa [add_sub_add_right_eq_sub] using hg, .inl ⟨?_,
      h.chord_add r _ hc n, by push_cast; ring⟩⟩
    simpa [add_sub_add_right_eq_sub] using hy
  · refine .inr ⟨g + n, by simpa [add_sub_add_right_eq_sub] using hg, .inr ⟨?_,
      h.chord_add r _ hc n, by push_cast; ring⟩⟩
    rwa [show y + n - (((G + n : ℤ) : ℝ) + 1) = y - ((G : ℝ) + 1) by push_cast; ring]

namespace IsBandChords

/-- An end has one hole and one place. -/
theorem start_unique (h : IsBandChords A C) (hy : IsBandStart C r y G σ)
    (hy' : IsBandStart C r y H τ) : G = H ∧ σ = τ := by
  rcases hy with ⟨⟨a₁, a₂⟩, rfl⟩ | ⟨g, ⟨b₁, b₂⟩, ⟨⟨a₁, a₂⟩, hg, rfl⟩ | ⟨⟨a₁, a₂⟩, hg, rfl⟩⟩ <;>
    rcases hy' with ⟨⟨c₁, c₂⟩, rfl⟩ |
      ⟨g', ⟨d₁, d₂⟩, ⟨⟨c₁, c₂⟩, hg', rfl⟩ | ⟨⟨c₁, c₂⟩, hg', rfl⟩⟩
  · rcases add_one_le_or_eq G H with rfl | e | e
    · exact ⟨rfl, rfl⟩
    all_goals linarith
  · rcases add_one_le_or_eq G H with rfl | e | e <;> linarith
  · rcases add_one_le_or_eq G H with rfl | e | e <;> linarith
  · rcases add_one_le_or_eq G H with rfl | e | e <;> linarith
  · rcases add_one_le_or_eq G H with rfl | e | e <;> try linarith
    have := h.chord_eq r _ hg _ hg' rfl
    exact ⟨rfl, by simp only at this; linarith⟩
  · exfalso
    have hlt : g' < y := by linarith
    have := h.chord_nest r _ hg' _ hg hlt le_rfl
    simp only at this
    linarith
  · rcases add_one_le_or_eq G H with rfl | e | e <;> linarith
  · exfalso
    have hlt : g < y := by linarith
    have := h.chord_nest r _ hg _ hg' hlt le_rfl
    simp only at this
    linarith
  · rcases add_one_le_or_eq G H with rfl | e | e <;> try linarith
    rcases lt_trichotomy g g' with l | rfl | l
    · have := h.chord_nest r _ hg _ hg' l (by simp only; linarith)
      simp at this
    · exact ⟨rfl, rfl⟩
    · have := h.chord_nest r _ hg' _ hg l (by simp only; linarith)
      simp at this

/-- The pieces across keep the order of their holes and places. -/
theorem end_lt (h : IsBandChords A C) {p q : ℝ × ℝ} (hp : p ∈ A) (hq : q ∈ A)
    (hσ : IsBandStart C true p.1 G σ) (hσ' : IsBandStart C false p.2 G' σ')
    (hτ : IsBandStart C true q.1 H τ) (hτ' : IsBandStart C false q.2 H' τ')
    (hlt : (G : ℝ) + σ < H + τ) : (G' : ℝ) + σ' < H' + τ' := by
  rcases lt_trichotomy p.1 q.1 with l | l | l
  · exact h.start_lt hσ' hτ' (h.across_mono _ hp _ hq l)
  · obtain ⟨rfl, rfl⟩ := h.start_unique hσ (l ▸ hτ)
    exact absurd hlt (lt_irrefl _)
  · exact absurd (h.start_lt hτ hσ l) hlt.le.not_gt

/-- Two pieces across, the places at the starts less than a period apart and the hole `H` of the
second moved to `G + d`. -/
private theorem end_lt_moved (h : IsBandChords A C) {p q : ℝ × ℝ} (hp : p ∈ A) (hq : q ∈ A)
    (hσ : IsBandStart C true p.1 G σ) (hσ' : IsBandStart C false p.2 G' σ')
    (hτ : IsBandStart C true q.1 H τ) (hτ' : IsBandStart C false q.2 H' τ') (d : ℤ)
    (hlt : σ < d + τ) : (G' : ℝ) - G + σ' < H' - H + d + τ' := by
  have := h.end_lt (q := (q.1 + ((G + d - H : ℤ) : ℝ), q.2 + ((G + d - H : ℤ) : ℝ))) hp
    (h.across_add _ hq _) hσ hσ' (hτ.add h _) (hτ'.add h _) (by push_cast; linarith)
  push_cast at this
  linarith

/-- The steps of two pieces across differ by one at most. -/
theorem step_le (h : IsBandChords A C) {p q : ℝ × ℝ} (hp : p ∈ A) (hq : q ∈ A)
    (hσ : IsBandStart C true p.1 G σ) (hσ' : IsBandStart C false p.2 G' σ')
    (hτ : IsBandStart C true q.1 H τ) (hτ' : IsBandStart C false q.2 H' τ') :
    G' - G ≤ H' - H + 1 := by
  have := h.end_lt_moved hp hq hσ hσ' hτ hτ' 1 (by push_cast; linarith [h.start_sub_lt hσ hτ])
  have h' := h.start_sub_lt hτ' hσ'
  push_cast at this
  have : ((G' - G : ℤ) : ℝ) < ((H' - H + 2 : ℤ) : ℝ) := by push_cast; linarith
  have : G' - G < H' - H + 2 := by exact_mod_cast this
  omega

/-- **The slots of the pieces.** -/
theorem exists_piece_slots (h : IsBandChords A C) {ι P : Type*} [Fintype ι] [Fintype P]
    {φ : ι → ℝ} (hφ : Injective fun x => Int.fract (φ x)) {s t : P → ι}
    (hst : Bijective (Sum.elim s t)) {x y : P → ℤ} {a b : P → ℝ}
    (ha : ∀ p, ∃ n : ℤ, φ (s p) = a p + n) (hb : ∀ p, ∃ n : ℤ, φ (t p) = b p + n)
    (hp : ∀ p, IsBandPiece A C (x p) (y p) (a p) (b p)) :
    ∃ (c : ℝ) (j : ℤ) (m₀ m₁ m₂ : ℕ), (Injective fun z => Int.fract (φ z - c)) ∧
      m₀ + m₁ + m₂ = Fintype.card P ∧ ∀ p, ∃ o m i : ℕ, i < m ∧
        circleSlot φ c (s p) = o + i ∧
        circleSlot φ c (t p) + i + 1 = Fintype.card P + o + m ∧
        (o = 0 ∧ m = m₀ ∧ x p = 1 ∧ y p = j ∨ o = m₀ ∧ m = m₁ ∧ x p = 1 ∧ y p = j + 1 ∨
          o = m₀ + m₁ ∧ m = m₂ ∧ x p = 0 ∧ y p = 1) := by
  classical
  -- the lower step
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ∀ p, x p = 1 → j ≤ y p ∧ y p ≤ j + 1 := by
    rcases ({p | x p = 1} : Finset P).eq_empty_or_nonempty with he | hne
    · exact ⟨0, fun p hx => absurd (show p ∈ ({p | x p = 1} : Finset P) by simpa using hx)
        (by rw [he]; simp)⟩
    obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image _ y hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₀ hmin
    refine ⟨y p₀, fun p hx => ⟨hmin p hx, ?_⟩⟩
    rcases hp p with ⟨-, u, hu, G, G', σ', hσ, hσ', e, -⟩ | ⟨e, -⟩
    · rcases hp p₀ with ⟨-, v, hv, H, H', τ', hτ, hτ', e', -⟩ | ⟨e', -⟩
      · rw [e, e']
        exact h.step_le hu hv hσ hσ' hτ hτ'
      · omega
    · omega
  set cls : P → ℕ := fun p => if x p = 1 then (if y p = j then 0 else 1) else 2 with hcls
  have hab : ∀ p q, a p < b q ∧ b q < a p + 1 := fun p q => by
    rcases hp p with ⟨-, u, hu, G, G', σ', hσ, hσ', -, -⟩ | ⟨-, -, hl⟩ <;>
      rcases hp q with ⟨-, v, hv, H, H', τ', hτ, hτ', -, hbq⟩ | ⟨-, -, hl'⟩
    · obtain ⟨g, g'⟩ := h.start_mem hu hv hσ hτ'
      constructor <;> linarith
    · exact (h.start_lt_loop hu hσ hl').2
    · obtain ⟨⟨g, g'⟩, -⟩ := h.mirror.start_lt_loop (p := v.swap) hv hτ' (loop_mirror hl)
      constructor <;> linarith
    · exact ⟨(h.loop_mem hl hl').1, (h.loop_mem hl hl').2.1⟩
  have hca : ∀ p q, a p < a q → cls p ≤ cls q := fun p q hlt => by
    by_contra hgt
    rcases hp p with ⟨ex, u, hu, G, G', σ', hσ, hσ', e, -⟩ | ⟨ex, ey, hl⟩ <;>
      rcases hp q with ⟨ex', v, hv, H, H', τ', hτ, hτ', e', -⟩ | ⟨ex', ey', hl'⟩
    · have hy : y p = j + 1 ∧ y q = j := by
        have := hj p ex
        simp only [hcls, ex, ex', if_true] at hgt
        split_ifs at hgt <;> omega
      have := h.end_lt_moved hu hv hσ hσ' hτ hτ' 0 (by push_cast; linarith)
      have h' := h.start_sub_lt hτ' hσ'
      have e1 : ((G' : ℝ) - G) = (j : ℝ) + 1 := by exact_mod_cast (e.symm.trans hy.1)
      have e2 : ((H' : ℝ) - H) = (j : ℝ) := by exact_mod_cast (e'.symm.trans hy.2)
      push_cast at this
      linarith
    · simp only [hcls, ex, ex', if_true, zero_ne_one, if_false] at hgt
      split_ifs at hgt <;> omega
    · linarith [(h.start_lt_loop hv hτ hl).1.1]
    · simp [hcls, ex, ex'] at hgt
  have hcb : ∀ p q, b p < b q → cls p ≤ cls q := fun p q hlt => by
    by_contra hgt
    rcases hp p with ⟨ex, u, hu, G, G', σ', hσ, hσ', e, ebp⟩ | ⟨ex, ey, hl⟩ <;>
      rcases hp q with ⟨ex', v, hv, H, H', τ', hτ, hτ', e', ebq⟩ | ⟨ex', ey', hl'⟩
    · have hy : y p = j + 1 ∧ y q = j := by
        have := hj p ex
        simp only [hcls, ex, ex', if_true] at hgt
        split_ifs at hgt <;> omega
      have := h.end_lt_moved hu hv hσ hσ' hτ hτ' 1
        (by push_cast; linarith [h.start_sub_lt hσ hτ])
      have e1 : ((G' : ℝ) - G) = (j : ℝ) + 1 := by exact_mod_cast (e.symm.trans hy.1)
      have e2 : ((H' : ℝ) - H) = (j : ℝ) := by exact_mod_cast (e'.symm.trans hy.2)
      push_cast at this
      linarith
    · simp only [hcls, ex, ex', if_true, zero_ne_one, if_false] at hgt
      split_ifs at hgt <;> omega
    · linarith [(h.mirror.start_lt_loop (p := v.swap) hv hτ' (loop_mirror hl)).2.2]
    · simp [hcls, ex, ex'] at hgt
  have hnest : ∀ p q, cls p = cls q → a p < a q → b q < b p := fun p q he hlt => by
    rcases hp p with ⟨ex, u, hu, G, G', σ', hσ, hσ', e, ebp⟩ | ⟨ex, ey, hl⟩ <;>
      rcases hp q with ⟨ex', v, hv, H, H', τ', hτ, hτ', e', ebq⟩ | ⟨ex', ey', hl'⟩
    · have hy : y p = y q := by
        have := hj p ex
        have := hj q ex'
        simp only [hcls, ex, ex', if_true] at he
        split_ifs at he <;> omega
      have := h.end_lt_moved hu hv hσ hσ' hτ hτ' 0 (by push_cast; linarith)
      have e1 : ((G' : ℝ) - G) = (H' : ℝ) - H := by
        exact_mod_cast (e.symm.trans (hy.trans e'))
      push_cast at this
      linarith
    · simp only [hcls, ex, ex', if_true, zero_ne_one, if_false] at he
      split_ifs at he
      omega
    · simp only [hcls, ex, ex', if_true, zero_ne_one, if_false] at he
      split_ifs at he
      omega
    · exact h.loop_nested hl hl' hlt
  obtain ⟨c, hc, hslot⟩ := exists_block_slots hφ hst cls ha hb hab hca hcb hnest
  refine ⟨c, j, Finset.card {p | cls p = 0}, Finset.card {p | cls p = 1},
    Finset.card {p | cls p = 2}, hc, ?_, fun p => ?_⟩
  · have hcls3 : ∀ p, cls p = 0 ∨ cls p = 1 ∨ cls p = 2 := fun p => by
      simp only [hcls]
      split_ifs <;> simp
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ g g' => by omega),
      ← Finset.card_union_of_disjoint (by
        rw [← Finset.filter_or]
        exact Finset.disjoint_filter.2 fun p _ g g' => by omega), ← Finset.filter_or,
      ← Finset.filter_or, Finset.filter_true_of_mem fun p _ => by
        rcases hcls3 p with g | g | g <;> simp [g], Finset.card_univ]
  obtain ⟨i, hi, hs, ht⟩ := hslot p
  refine ⟨_, _, i, hi, hs, ht, ?_⟩
  rcases hp p with ⟨ex, -⟩ | ⟨ex, ey, -⟩
  · have := hj p ex
    by_cases hy : y p = j
    · have e : cls p = 0 := by simp [hcls, ex, hy]
      exact .inl ⟨by simp [e], by simp [e], ex, hy⟩
    · have e : cls p = 1 := by simp [hcls, ex, hy]
      exact .inr (.inl ⟨by simp [e], by simp [e], ex, by omega⟩)
  · have e : cls p = 2 := by simp [hcls, ex]
    refine .inr (.inr ⟨?_, by simp [e], ex, ey⟩)
    rw [e, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun p _ g g' => by omega), ← Finset.filter_or]
    exact congrArg _ (Finset.filter_congr fun q _ => by omega)

end IsBandChords

/-- The loops of a part run backwards. -/
private theorem isPartLoop_swap {N s m₀ m₁ m₂ : ℕ} {g₀ g₁ g₂ g : ℤ} {x y : ℕ}
    (h : IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g) :
    IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ y x (-g) :=
  ⟨h.2.1, h.1, h.2.2.symm.imp
    (Or.imp (And.imp_right (by omega)) (Or.imp (And.imp_right (by omega))
      (And.imp_right (by omega))))
    (Or.imp (And.imp_right (by omega)) (Or.imp (And.imp_right (by omega))
      (And.imp_right (by omega))))⟩

/-- **Three blocks counted downwards** are the loops of a part: the gaps are `α + β j + β` and
`α + β j` with the signs changed, and `β`. -/
theorem exists_partLoops_reflect {ι P : Type*} [Fintype ι] [Fintype P] {N : ℕ}
    (hι : Fintype.card ι = 2 * N) (hP : Fintype.card P = N) (hN : 0 < N) {φ ψ : ι → ℝ} {c : ℝ}
    (hc : Injective fun z => Int.fract (φ z - c)) (hψ : ∀ z, ∃ n : ℤ, ψ z = -φ z + n) (c' : ℝ)
    {s t : P → ι} {x y : P → ℤ} {j : ℤ} {m₀ m₁ m₂ : ℕ} (hm : m₀ + m₁ + m₂ = N)
    (hslot : ∀ p, ∃ o m i : ℕ, i < m ∧ circleSlot φ c (s p) = o + i ∧
      circleSlot φ c (t p) + i + 1 = Fintype.card P + o + m ∧
      (o = 0 ∧ m = m₀ ∧ x p = 1 ∧ y p = j ∨ o = m₀ ∧ m = m₁ ∧ x p = 1 ∧ y p = j + 1 ∨
        o = m₀ + m₁ ∧ m = m₂ ∧ x p = 0 ∧ y p = 1)) (α β : ℤ) :
    ∃ s' < 2 * N, ∃ u : ℤ, (¬β ∣ α → ¬β ∣ u) ∧ ∀ p,
      IsPartLoop N s' m₁ m₀ m₂ u (u + β) β (circleSlot ψ c' (s p)) (circleSlot ψ c' (t p))
          (α * x p + β * y p) ∧
        IsPartLoop N s' m₁ m₀ m₂ u (u + β) β (circleSlot ψ c' (t p)) (circleSlot ψ c' (s p))
          (-(α * x p + β * y p)) := by
  obtain ⟨k, hk⟩ := exists_circleSlot_reflect c c' hc hψ
  refine ⟨(k + m₂) % (2 * N), Nat.mod_lt _ (by omega), -(α + β * (j + 1)),
    fun hα h => hα ((Int.dvd_add_left (b := α) (dvd_mul_right β (j + 1))).1 (dvd_neg.1 h)),
    fun p => ?_⟩
  suffices key : IsPartLoop N ((k + m₂) % (2 * N)) m₁ m₀ m₂ (-(α + β * (j + 1)))
      (-(α + β * (j + 1)) + β) β (circleSlot ψ c' (s p)) (circleSlot ψ c' (t p))
      (α * x p + β * y p) from ⟨key, isPartLoop_swap key⟩
  obtain ⟨o, m, i, hi, hs, ht, hcase⟩ := hslot p
  have hls := circleSlot_lt ψ c' (s p)
  have hlt := circleSlot_lt ψ c' (t p)
  have hks := hk (s p)
  have hkt := hk (t p)
  rw [hι] at hls hlt hks hkt
  rw [hP] at ht
  rw [hs] at hks
  have hmod := Nat.div_add_mod (k + m₂) (2 * N)
  have hmlt := Nat.mod_lt (k + m₂) (show 2 * N > 0 by omega)
  have hq : (k + m₂) / (2 * N) ≤ 1 ∨ 2 * N * 2 ≤ k + m₂ := by
    rcases le_or_gt ((k + m₂) / (2 * N)) 1 with g | g
    · exact .inl g
    · exact .inr ((Nat.mul_le_mul_left _ g).trans (Nat.mul_div_le _ _))
  obtain hs' | hs' : (k + m₂) % (2 * N) = k + m₂ ∨ (k + m₂) % (2 * N) + 2 * N = k + m₂ := by
    rcases hq with g | g
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 g with e | e <;> rw [e] at hmod <;> omega
    · omega
  all_goals
    refine ⟨hls, hlt, ?_⟩
    rcases hcase with ⟨ho, hm', hx, hy⟩ | ⟨ho, hm', hx, hy⟩ | ⟨ho, hm', hx, hy⟩ <;>
      subst o m <;> rw [hx, hy]
    · exact .inr (.inr (.inl ⟨⟨i, hi, by omega, by omega⟩, by ring⟩))
    · exact .inr (.inl ⟨⟨i, hi, by omega, by omega⟩, by ring⟩)
    · exact .inl (.inr (.inr ⟨⟨m₂ - 1 - i, by omega, by omega, by omega⟩, by ring⟩))

end Manifold3.SeifertIsotopy
