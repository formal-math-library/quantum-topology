import Canon.Models.TangleStacking.FourPlacings

open Set

noncomputable section

namespace TangleStacking

/-- The join of `a` (left of `p`) and `b` moved by `nA` (right of `p + ½`), bridged by a straight
piece. -/
def rowJoin (a b : ℝ → ℝ) (nA : ℕ) (x : ℝ) : ℝ :=
  a (min x ((nA : ℝ) - 3 / 4)) +
    2 * (b (-1 / 4) - a ((nA : ℝ) - 3 / 4)) *
      (max ((nA : ℝ) - 3 / 4) (min x ((nA : ℝ) - 1 / 4)) - ((nA : ℝ) - 3 / 4)) +
    (b (max x ((nA : ℝ) - 1 / 4) - nA) - b (-1 / 4))

/-- Left of the last segment's right end the join is `a`. -/
theorem rowJoin_of_le (a b : ℝ → ℝ) (nA : ℕ) {x : ℝ} (hx : x ≤ (nA : ℝ) - 3 / 4) :
    rowJoin a b nA x = a x := by
  have h1 : min x ((nA : ℝ) - 3 / 4) = x := min_eq_left hx
  have h2 : min x ((nA : ℝ) - 1 / 4) = x := min_eq_left (by linarith)
  have h3 : max ((nA : ℝ) - 3 / 4) x = (nA : ℝ) - 3 / 4 := max_eq_left hx
  have h4 : max x ((nA : ℝ) - 1 / 4) = (nA : ℝ) - 1 / 4 := max_eq_right (by linarith)
  simp only [rowJoin, h1, h2, h3, h4]
  ring_nf

/-- Right of the first moved segment's left end the join is `b` moved by `nA`. -/
theorem rowJoin_of_ge (a b : ℝ → ℝ) (nA : ℕ) {x : ℝ} (hx : (nA : ℝ) - 1 / 4 ≤ x) :
    rowJoin a b nA x = b (x - nA) := by
  have h1 : min x ((nA : ℝ) - 3 / 4) = (nA : ℝ) - 3 / 4 := min_eq_right (by linarith)
  have h2 : min x ((nA : ℝ) - 1 / 4) = (nA : ℝ) - 1 / 4 := min_eq_right hx
  have h3 : max ((nA : ℝ) - 3 / 4) ((nA : ℝ) - 1 / 4) = (nA : ℝ) - 1 / 4 :=
    max_eq_right (by linarith)
  have h4 : max x ((nA : ℝ) - 1 / 4) = x := max_eq_left hx
  simp only [rowJoin, h1, h2, h3, h4]
  ring_nf

/-- The join is continuous. -/
theorem continuous_rowJoin {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (nA : ℕ) :
    Continuous (rowJoin a b nA) := by
  unfold rowJoin
  fun_prop

/-- The join is strictly increasing when `a` ends below where `b` starts. -/
theorem strictMono_rowJoin {a b : ℝ → ℝ} (ha : StrictMono a) (hb : StrictMono b) (nA : ℕ)
    (hab : a ((nA : ℝ) - 3 / 4) < b (-1 / 4)) : StrictMono (rowJoin a b nA) := by
  intro x y hxy
  set p : ℝ := (nA : ℝ) - 3 / 4 with hp
  set q : ℝ := (nA : ℝ) - 1 / 4 with hq
  have hpq : p < q := by rw [hp, hq]; linarith
  have hΔ : 0 < 2 * (b (-1 / 4) - a p) := by linarith
  have m1 : a (min x p) ≤ a (min y p) := ha.monotone (min_le_min_right _ hxy.le)
  have m2 : max p (min x q) ≤ max p (min y q) :=
    max_le_max le_rfl (min_le_min_right _ hxy.le)
  have m3 : b (max x q - nA) ≤ b (max y q - nA) :=
    hb.monotone (by linarith [max_le_max (hxy.le) (le_refl q)])
  have m2' := mul_le_mul_of_nonneg_left (sub_le_sub_right m2 p) hΔ.le
  show a (min x p) + 2 * (b (-1 / 4) - a p) * (max p (min x q) - p) +
      (b (max x q - nA) - b (-1 / 4)) <
    a (min y p) + 2 * (b (-1 / 4) - a p) * (max p (min y q) - p) +
      (b (max y q - nA) - b (-1 / 4))
  rcases lt_or_ge x p with h1 | h1
  · have : a (min x p) < a (min y p) := by
      apply ha
      rw [min_eq_left h1.le]
      exact lt_min hxy h1
    linarith
  rcases lt_or_ge x q with h2 | h2
  · have e1 : max p (min x q) = x := by
      rw [min_eq_left h2.le, max_eq_right h1]
    have e2 : x < max p (min y q) :=
      lt_of_lt_of_le (lt_min hxy h2) (le_max_right _ _)
    have : 2 * (b (-1 / 4) - a p) * (max p (min x q) - p) <
        2 * (b (-1 / 4) - a p) * (max p (min y q) - p) := by
      rw [e1]
      exact mul_lt_mul_of_pos_left (by linarith) hΔ
    linarith
  · have : b (max x q - nA) < b (max y q - nA) := by
      apply hb
      rw [max_eq_left h2, max_eq_left (h2.trans hxy.le)]
      linarith
    linarith

/-- A point of segment `k` moved by `nA` lies on segment `nA + k`. -/
theorem inSeg_add {k : ℕ} {y : ℝ} (hy : InSeg k y) (nA : ℕ) :
    InSeg (nA + k) (y + nA) := by
  obtain ⟨h1, h2⟩ := hy
  constructor <;> push_cast <;> linarith

/-- Segment facts for one increasing map carrying a row onto itself. -/
theorem row_seg_facts {n : ℕ} {g : ℝ → ℝ} (hg : StrictMono g) (hc : Continuous g)
    (hU : ∀ x, InRow n x → InRow n (g x)) (hU' : ∀ y, InRow n y → ∃ x, InRow n x ∧ g x = y)
    (k : Fin n) :
    (∀ x, InSeg k x → InSeg k (g x)) ∧ g ((k : ℝ) - 1 / 4) = (k : ℝ) - 1 / 4 ∧
      g ((k : ℝ) + 1 / 4) = (k : ℝ) + 1 / 4 :=
  ⟨fun _ hx => inSeg_self hg hc hU hU' k hx, fix_left hg hc hU hU' k, fix_right hg hc hU hU' k⟩

/-- A point of the row of `nA + nB` segments lies on one of the first `nA`, or is a point of the
row of `nB` moved by `nA`. -/
theorem inRow_add_cases {nA nB : ℕ} {x : ℝ} (hx : InRow (nA + nB) x) :
    InRow nA x ∨ InRow nB (x - nA) := by
  obtain ⟨⟨k, hk⟩, hxk⟩ := hx
  rcases Nat.lt_or_ge k nA with h | h
  · exact Or.inl ⟨⟨k, h⟩, hxk⟩
  · refine Or.inr ⟨⟨k - nA, by omega⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hxk
    have e : ((k - nA : ℕ) : ℝ) = (k : ℝ) - nA := by rw [Nat.cast_sub h]
    constructor <;> simp only [e] <;> linarith

/-- A point of the row of `nA` lies on the row of `nA + nB`. -/
theorem inRow_add_left {nA : ℕ} (nB : ℕ) {x : ℝ} (hx : InRow nA x) : InRow (nA + nB) x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨Fin.castAdd nB k, hk⟩

/-- A point of the row of `nB` moved by `nA` lies on the row of `nA + nB`. -/
theorem inRow_add_right (nA : ℕ) {nB : ℕ} {y : ℝ} (hy : InRow nB y) :
    InRow (nA + nB) (y + nA) := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨Fin.natAdd nA k, inSeg_add hk nA⟩

/-- The segment facts for two maps placed side by side, from any continuous increasing `g` that
is `a` on the row of `nA` and `b` moved by `nA` on the row of `nB` moved by `nA`. -/
theorem juxtaposed_row_of_join {nA nB : ℕ} {a b g : ℝ → ℝ} (hg : StrictMono g)
    (hc : Continuous g) (hA : ∀ x, InRow nA x → InRow (nA + nB) (a x))
    (hB : ∀ y, InRow nB y → InRow (nA + nB) (b y))
    (hcov : ∀ z, InRow (nA + nB) z → (∃ x, InRow nA x ∧ a x = z) ∨ ∃ y, InRow nB y ∧ b y = z)
    (hga : ∀ x, InRow nA x → g x = a x) (hgb : ∀ y, InRow nB y → g (y + nA) = b y) :
    (∀ k : Fin nA, (∀ x, InSeg k x → InSeg k (a x)) ∧
      a ((k : ℝ) - 1 / 4) = (k : ℝ) - 1 / 4 ∧ a ((k : ℝ) + 1 / 4) = (k : ℝ) + 1 / 4) ∧
    ∀ k : Fin nB, (∀ y, InSeg k y → InSeg (nA + k) (b y)) ∧
      b ((k : ℝ) - 1 / 4) = ((nA + k : ℕ) : ℝ) - 1 / 4 ∧
      b ((k : ℝ) + 1 / 4) = ((nA + k : ℕ) : ℝ) + 1 / 4 := by
  have hU : ∀ x, InRow (nA + nB) x → InRow (nA + nB) (g x) := fun x hx => by
    rcases inRow_add_cases hx with h | h
    · rw [hga x h]
      exact hA x h
    · have := hgb _ h
      rw [sub_add_cancel] at this
      rw [this]
      exact hB _ h
  have hU' : ∀ y, InRow (nA + nB) y → ∃ x, InRow (nA + nB) x ∧ g x = y := fun z hz => by
    rcases hcov z hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨x, inRow_add_left nB hx, hga x hx⟩
    · exact ⟨y + nA, inRow_add_right nA hy, hgb y hy⟩
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := row_seg_facts hg hc hU hU' (Fin.castAdd nB k)
    have e : ((Fin.castAdd nB k : Fin (nA + nB)) : ℕ) = k := rfl
    rw [e] at h1 h2 h3
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [← hga x ⟨k, hx⟩]
      exact h1 x hx
    · rw [← hga _ ⟨k, inSeg_left k⟩]
      exact h2
    · rw [← hga _ ⟨k, inSeg_right k⟩]
      exact h3
  · obtain ⟨h1, h2, h3⟩ := row_seg_facts hg hc hU hU' (Fin.natAdd nA k)
    have e : ((Fin.natAdd nA k : Fin (nA + nB)) : ℕ) = nA + k := rfl
    rw [e] at h1 h2 h3
    have ec : ((nA + k : ℕ) : ℝ) = (k : ℝ) + nA := by push_cast; ring
    refine ⟨fun y hy => ?_, ?_, ?_⟩
    · rw [← hgb y ⟨k, hy⟩]
      exact h1 _ (inSeg_add hy nA)
    · rw [← hgb _ ⟨k, inSeg_left k⟩, ← h2, ec]
      ring_nf
    · rw [← hgb _ ⟨k, inSeg_right k⟩, ← h3, ec]
      ring_nf

/-- Side by side near a plane: `a` keeps each of the first `nA` segments and `b` carries segment
`k` onto segment `nA + k`, fixing the endpoints, when the two maps carry their rows into the row of
`nA + nB` segments, meet all of it, and keep `a`'s values left of `b`'s. -/
theorem juxtaposed_row_facts {nA nB : ℕ} {a b : ℝ → ℝ} (ha : StrictMono a) (hac : Continuous a)
    (hb : StrictMono b) (hbc : Continuous b) (hA : ∀ x, InRow nA x → InRow (nA + nB) (a x))
    (hB : ∀ y, InRow nB y → InRow (nA + nB) (b y))
    (hsep : ∀ x y, InRow nA x → InRow nB y → a x < b y)
    (hcov : ∀ z, InRow (nA + nB) z → (∃ x, InRow nA x ∧ a x = z) ∨ ∃ y, InRow nB y ∧ b y = z) :
    (∀ k : Fin nA, (∀ x, InSeg k x → InSeg k (a x)) ∧
      a ((k : ℝ) - 1 / 4) = (k : ℝ) - 1 / 4 ∧ a ((k : ℝ) + 1 / 4) = (k : ℝ) + 1 / 4) ∧
    ∀ k : Fin nB, (∀ y, InSeg k y → InSeg (nA + k) (b y)) ∧
      b ((k : ℝ) - 1 / 4) = ((nA + k : ℕ) : ℝ) - 1 / 4 ∧
      b ((k : ℝ) + 1 / 4) = ((nA + k : ℕ) : ℝ) + 1 / 4 := by
  rcases Nat.eq_zero_or_pos nA with hnA | hnA
  · refine juxtaposed_row_of_join (g := fun x => b (x - nA))
      (fun x y hxy => hb (by linarith)) (hbc.comp (continuous_id.sub continuous_const))
      hA hB hcov (fun x ⟨k, _⟩ => ?_) (fun y _ => by simp only [add_sub_cancel_right])
    subst hnA
    exact k.elim0
  rcases Nat.eq_zero_or_pos nB with hnB | hnB
  · refine juxtaposed_row_of_join (g := a) ha hac hA hB hcov (fun x _ => rfl)
      (fun y ⟨k, _⟩ => ?_)
    subst hnB
    exact k.elim0
  have hlast : InRow nA ((nA : ℝ) - 3 / 4) := by
    refine ⟨⟨nA - 1, by omega⟩, ?_, ?_⟩ <;>
      simp only [Nat.cast_sub (show 1 ≤ nA by omega), Nat.cast_one] <;> linarith
  have hfirst : InRow nB (-1 / 4) := ⟨⟨0, hnB⟩, by norm_num [InSeg]⟩
  refine juxtaposed_row_of_join (g := rowJoin a b nA)
    (strictMono_rowJoin ha hb nA (hsep _ _ hlast hfirst)) (continuous_rowJoin hac hbc nA)
    hA hB hcov (fun x ⟨k, hk⟩ => rowJoin_of_le a b nA ?_) (fun y ⟨k, hk⟩ => ?_)
  · have : ((k : ℕ) : ℝ) + 1 ≤ nA := by exact_mod_cast k.2
    linarith [hk.2]
  · rw [rowJoin_of_ge a b nA (by linarith [hk.1, (Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]),
      add_sub_cancel_right]

end TangleStacking
