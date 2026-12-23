/-
Flipping the saddles of an interior point with three saddles.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.FlipPage
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Merge

/-!
# The flip of a movie

An interior point `p` has the chord `p s₃` on the `j` pages after the page `x`, the chord `p s₂`
on `x` and `p s₄` on the page after them, with `s₂` and `s₄` on different sides of `p s₃`. These
pages are run side by side, the side of `s₄` first. In between come two new saddles, only the
first of them at `p`. All other events stay, each on its side.

## Main definitions

* `LowDimensionalTopology.Movie.IsFlippable`: the hypotheses at `p`.
* `LowDimensionalTopology.Movie.flipPages`: the pages of the flipped movie, counted from `x`.
* `LowDimensionalTopology.Movie.flipStep`: the new place of an old step.

## Main results

* `LowDimensionalTopology.Movie.IsFlippable.changed_flipPages`
* `LowDimensionalTopology.Movie.IsFlippable.flipPages_idle`
* `LowDimensionalTopology.Movie.IsFlippable.isPage_flipPages`
-/

open Finset Function

noncomputable section

open scoped Classical

namespace LowDimensionalTopology.Movie

variable {M T : ℕ} {m : Movie M T}

/-- A page of a movie counted from a page. -/
def pageFrom (m : Movie M T) (x : ZMod T) (i : ℕ) : Fin M → Fin M := m.mate (x + i)

/-- The changed points between two pages counted from a page. -/
theorem changed_pageFrom (x : ZMod T) (i : ℕ) :
    changed (m.pageFrom x i) (m.pageFrom x (i + 1)) = m.changedAt (x + i) := by
  simp [pageFrom, changedAt, add_assoc]

/-- The pages counted from a page are pages. -/
theorem isPage_pageFrom (x : ZMod T) (i : ℕ) : IsPage (m.pageFrom x i) :=
  m.isPage _

/-- The interior point `p` passes from `s₂` at `x` to `s₃` for `j` pages and then to `s₄`, and
`s₂`, `s₄` are on different sides of `p s₃`. -/
structure IsFlippable [NeZero T] (m : Movie M T) (p s₂ s₃ s₄ : Fin M) (x : ZMod T) (j : ℕ) :
    Prop where
  /-- The middle chord lasts some pages. -/
  pos : 0 < j
  /-- Its pages and the two beside them are different. -/
  lt : j + 1 < T
  /-- The point is interior. -/
  mem_interior : p ∈ m.interior
  /-- The first chord. -/
  first : m.pageFrom x 0 p = s₂
  /-- The middle chord. -/
  middle : ∀ i, 0 < i → i ≤ j → m.pageFrom x i p = s₃
  /-- The last chord. -/
  last : m.pageFrom x (j + 1) p = s₄
  /-- The partners are three. -/
  ne₂₃ : s₂ ≠ s₃
  /-- The partners are three. -/
  ne₃₄ : s₃ ≠ s₄
  /-- The middle chord separates the other partners. -/
  sep : s₂ ∉ sideSet p s₃ s₄

variable [NeZero T]

/-- The page between the two new saddles. -/
def flipMiddle (m : Movie M T) (p s₂ s₃ s₄ : Fin M) (x : ZMod T) (j : ℕ) (z : Fin M) : Fin M :=
  if z = p then s₄
  else if z = s₄ then p
  else if z = s₂ then m.pageFrom x j s₄
  else if z = m.pageFrom x j s₄ then s₂
  else (sideSet p s₃ s₄).piecewise (m.pageFrom x j) (m.pageFrom x 0) z

/-- **The pages of the flip**, counted from `x`: the side of `s₄` runs, then the side of `s₂`. -/
def flipPages (m : Movie M T) (p s₂ s₃ s₄ : Fin M) (x : ZMod T) (j k : ℕ) : Fin M → Fin M :=
  if k = 0 then m.pageFrom x 0
  else if k ≤ j then (sideSet p s₃ s₄).piecewise (m.pageFrom x k) (m.pageFrom x 0)
  else if k = j + 1 then flipMiddle m p s₂ s₃ s₄ x j
  else if k ≤ 2 * j + 1 then
    (sideSet p s₃ s₂).piecewise (m.pageFrom x (k - (j + 1))) (m.pageFrom x (j + 1))
  else m.pageFrom x (k - (j + 1))

/-- The new place of the step after the page `i` from `x`: the events on the side of `s₄` keep it,
those after them move on, and the two saddles at the ends meet. -/
def flipStep (m : Movie M T) (p s₃ s₄ : Fin M) (x : ZMod T) (j i : ℕ) : ℕ :=
  if i = 0 then j
  else if i = j then j + 1
  else if i < j ∧ ∀ z ∈ m.changedAt (x + (i : ZMod T)), z ∈ sideSet p s₃ s₄ then i
  else i + (j + 1)

namespace IsFlippable

variable {p s₂ s₃ s₄ : Fin M} {x : ZMod T} {j : ℕ} (h : m.IsFlippable p s₂ s₃ s₄ x j)
include h

/-- The three partners are not the point. -/
theorem ne_point : s₂ ≠ p ∧ s₃ ≠ p ∧ s₄ ≠ p := by
  have := Movie.mem_interior.1 h.mem_interior
  exact ⟨h.first ▸ this _, h.middle 1 one_pos h.pos ▸ this _, h.last ▸ this _⟩

/-- The saddle at the start of the middle chord. -/
theorem first_saddle : IsSaddle (m.pageFrom x 0) (m.pageFrom x 1) ∧
    changed (m.pageFrom x 0) (m.pageFrom x 1) = {p, s₂, s₃, m.pageFrom x 0 s₃} ∧
      m.pageFrom x 1 s₂ = m.pageFrom x 0 s₃ := by
  have hp₀ := h.first
  have hp₁ := h.middle 1 one_pos h.pos
  have hc : p ∈ changed (m.pageFrom x 0) (m.pageFrom x 1) := by simp [hp₀, hp₁, h.ne₂₃]
  have hs : IsSaddle (m.pageFrom x 0) (m.pageFrom x 1) := by
    have := isSaddleAt_of_active (m := m) (t := x + ((0 : ℕ) : ZMod T)) (p := p)
      (by rw [← changed_pageFrom]; exact hc) (Movie.mem_interior.1 h.mem_interior _)
      (Movie.mem_interior.1 h.mem_interior _)
    simpa [IsSaddleAt, pageFrom] using this
  obtain ⟨e, e', -⟩ := hs.changed_eq (m.involutive _) (m.involutive _) hc
  rw [hp₀, hp₁] at e e'
  exact ⟨hs, e, e'⟩

/-- The saddle at the end of the middle chord. -/
theorem last_saddle : IsSaddle (m.pageFrom x j) (m.pageFrom x (j + 1)) ∧
    changed (m.pageFrom x j) (m.pageFrom x (j + 1)) = {p, s₃, s₄, m.pageFrom x j s₄} ∧
      m.pageFrom x (j + 1) s₃ = m.pageFrom x j s₄ := by
  have hp₀ := h.middle j h.pos le_rfl
  have hc : p ∈ changed (m.pageFrom x j) (m.pageFrom x (j + 1)) := by simp [hp₀, h.last, h.ne₃₄]
  have hs : IsSaddle (m.pageFrom x j) (m.pageFrom x (j + 1)) := by
    have := isSaddleAt_of_active (m := m) (t := x + (j : ZMod T)) (p := p)
      (by rw [← changed_pageFrom]; exact hc) (Movie.mem_interior.1 h.mem_interior _)
      (Movie.mem_interior.1 h.mem_interior _)
    simpa [IsSaddleAt, pageFrom, add_assoc] using this
  obtain ⟨e, e', -⟩ := hs.changed_eq (m.involutive _) (m.involutive _) hc
  rw [hp₀, h.last] at e e'
  exact ⟨hs, e, e'⟩

/-- Off the middle chord the sides are complementary. -/
theorem mem_side_iff {z : Fin M} (h₁ : z ≠ p) (h₂ : z ≠ s₃) :
    z ∈ sideSet p s₃ s₂ ↔ z ∉ sideSet p s₃ s₄ := by
  have hsep := h.sep
  obtain ⟨g₂, -, g₄⟩ := h.ne_point
  simp only [sideSet, Set.mem_ofPred_eq, ne_eq, h₁, h₂, g₂, h.ne₂₃, not_false_eq_true, true_and]
    at hsep ⊢
  tauto

/-- A point of one side is not on the other. -/
theorem notMem_side {z : Fin M} (hz : z ∈ sideSet p s₃ s₂) : z ∉ sideSet p s₃ s₄ :=
  (h.mem_side_iff hz.1 hz.2.1).1 hz

/-- The partners are on their sides. -/
theorem mem_side_self : s₂ ∈ sideSet p s₃ s₂ ∧ s₄ ∈ sideSet p s₃ s₄ :=
  ⟨⟨h.ne_point.1, h.ne₂₃, Iff.rfl⟩, ⟨h.ne_point.2.2, h.ne₃₄.symm, Iff.rfl⟩⟩

/-- A page with the middle chord keeps the sides. -/
theorem mapsTo_side {i : ℕ} (hi : 0 < i) (hij : i ≤ j) (w : Fin M) :
    Set.MapsTo (m.pageFrom x i) (sideSet p s₃ w) (sideSet p s₃ w) :=
  (isPage_pageFrom x i).mapsTo_sideSet (h.middle i hi hij) w

/-- The fifth and sixth corner are on the sides of their partners. -/
theorem mem_side_corner :
    m.pageFrom x 0 s₃ ∈ sideSet p s₃ s₂ ∧ m.pageFrom x j s₄ ∈ sideSet p s₃ s₄ :=
  ⟨h.first_saddle.2.2 ▸ h.mapsTo_side one_pos h.pos _ h.mem_side_self.1,
    h.mapsTo_side h.pos le_rfl _ h.mem_side_self.2⟩

/-- The six corners are different. -/
theorem nodup_corners :
    [p, s₂, s₃, s₄, m.pageFrom x 0 s₃, m.pageFrom x j s₄].Nodup := by
  obtain ⟨g₂, g₃, g₄⟩ := h.ne_point
  obtain ⟨a₂, a₄⟩ := h.mem_side_self
  obtain ⟨a₅, a₆⟩ := h.mem_side_corner
  have hne : ∀ {u v}, u ∈ sideSet p s₃ s₂ → v ∈ sideSet p s₃ s₄ → u ≠ v := fun hu hv e =>
    h.notMem_side hu (e ▸ hv)
  have e₁ := h.first_saddle.1.1
  rw [h.first_saddle.2.1] at e₁
  have e₂ := h.last_saddle.1.1
  rw [h.last_saddle.2.1] at e₂
  have n₂₅ : s₂ ≠ m.pageFrom x 0 s₃ := fun e => by
    rw [← e] at e₁
    simp [g₂.symm, g₃.symm, h.ne₂₃, h.ne₂₃.symm] at e₁
  have n₄₆ : s₄ ≠ m.pageFrom x j s₄ := fun e => by
    rw [← e] at e₂
    simp [g₃.symm, g₄.symm, h.ne₃₄] at e₂
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  exact ⟨⟨g₂.symm, g₃.symm, g₄.symm, a₅.1.symm, a₆.1.symm⟩,
    ⟨h.ne₂₃, hne a₂ a₄, n₂₅, hne a₂ a₆⟩, ⟨h.ne₃₄, a₅.2.1.symm, a₆.2.1.symm⟩,
    ⟨(hne a₅ a₄).symm, n₄₆⟩, hne a₅ a₆⟩

/-- The first saddle changes nothing on the side of `s₄`, the last one nothing on that of `s₂`. -/
theorem side_unchanged {z : Fin M} :
    (z ∈ sideSet p s₃ s₄ → m.pageFrom x 1 z = m.pageFrom x 0 z) ∧
      (z ∈ sideSet p s₃ s₂ → m.pageFrom x j z = m.pageFrom x (j + 1) z) := by
  obtain ⟨a₂, a₄⟩ := h.mem_side_self
  obtain ⟨a₅, a₆⟩ := h.mem_side_corner
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have : z ∉ changed (m.pageFrom x 0) (m.pageFrom x 1) := by
      rw [h.first_saddle.2.1]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hz.1, fun e => h.notMem_side a₂ (e ▸ hz), hz.2.1,
        fun e => h.notMem_side a₅ (e ▸ hz)⟩
    simpa [eq_comm] using this
  · have : z ∉ changed (m.pageFrom x j) (m.pageFrom x (j + 1)) := by
      rw [h.last_saddle.2.1]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hz.1, hz.2.1, fun e => h.notMem_side hz (e ▸ a₄),
        fun e => h.notMem_side hz (e ▸ a₆)⟩
    simpa using this

/-- An event under the middle chord is on one side of it. -/
theorem event_side {i : ℕ} (hi : 0 < i) (hij : i < j) :
    (∀ z ∈ m.changedAt (x + (i : ZMod T)), z ∈ sideSet p s₃ s₄) ∨
      ∀ z ∈ m.changedAt (x + (i : ZMod T)), z ∈ sideSet p s₃ s₂ := by
  rw [← changed_pageFrom]
  set f := m.pageFrom x i
  set g := m.pageFrom x (i + 1)
  have hf : Involutive f := m.involutive _
  have hg : Involutive g := m.involutive _
  have fp : f p = s₃ := h.middle i hi hij.le
  have gp : g p = s₃ := h.middle (i + 1) (by omega) hij
  have hoff : ∀ z ∈ changed f g, z ≠ p ∧ z ≠ s₃ := fun z hz => by
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> refine mem_changed.1 hz ?_
    · rw [fp, gp]
    · conv_lhs => rw [← fp, hf]
      conv_rhs => rw [← gp, hg]
  rcases (changed f g).eq_empty_or_nonempty with e | ⟨y, hy⟩
  · exact .inl fun z hz => by simp [e] at hz
  have hall : ∀ w, y ∈ sideSet p s₃ w → ∀ z ∈ changed f g, z ∈ sideSet p s₃ w := by
    intro w hw z hz
    have hfw := h.mapsTo_side hi hij.le w
    have hgw := h.mapsTo_side (i := i + 1) (by omega) hij w
    have hstep : IsStep f g := by
      simpa [f, g, pageFrom, add_assoc] using m.step (x + (i : ZMod T))
    rcases hstep with e | e | e | e
    · simp [e] at hy
    · rw [(e.changed_eq hf hg hy).1] at hz
      rcases mem_insert.1 hz with rfl | hz
      exacts [hw, mem_singleton.1 hz ▸ hgw hw]
    · rw [(e.changed_eq hf hg hy).1] at hz
      rcases mem_insert.1 hz with rfl | hz
      exacts [hw, mem_singleton.1 hz ▸ hfw hw]
    · rw [(e.changed_eq hf hg hy).1] at hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hw, hfw hw, hgw hw, hfw (hgw hw)]
  by_cases hB : y ∈ sideSet p s₃ s₄
  · exact .inl (hall _ hB)
  · exact .inr (hall _ ((h.mem_side_iff (hoff y hy).1 (hoff y hy).2).2 hB))

omit h

omit [NeZero T] in
/-- The pages before the middle one. -/
theorem flipPages_first {k : ℕ} (hk : 0 < k) (hkj : k ≤ j) :
    flipPages m p s₂ s₃ s₄ x j k =
      (sideSet p s₃ s₄).piecewise (m.pageFrom x k) (m.pageFrom x 0) := by
  rw [flipPages, if_neg hk.ne', if_pos hkj]

omit [NeZero T] in
/-- The middle page. -/
theorem flipPages_middle :
    flipPages m p s₂ s₃ s₄ x j (j + 1) = flipMiddle m p s₂ s₃ s₄ x j := by
  rw [flipPages, if_neg (by omega), if_neg (by omega), if_pos rfl]

omit [NeZero T] in
/-- The pages after the middle one. -/
theorem flipPages_second {i : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    flipPages m p s₂ s₃ s₄ x j (i + (j + 1)) =
      (sideSet p s₃ s₂).piecewise (m.pageFrom x i) (m.pageFrom x (j + 1)) := by
  rw [flipPages, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel]

omit [NeZero T] in
/-- The old pages that stay. -/
theorem flipPages_rest {i : ℕ} (hi : j < i) :
    flipPages m p s₂ s₃ s₄ x j (i + (j + 1)) = m.pageFrom x i := by
  rw [flipPages, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    Nat.add_sub_cancel]

omit [NeZero T] in
/-- Patched pages change where the patch changes. -/
theorem changed_piecewise (S : Set (Fin M)) (f f' g : Fin M → Fin M) :
    changed (S.piecewise f g) (S.piecewise f' g) = (changed f f').filter (· ∈ S) := by
  ext z
  by_cases hz : z ∈ S <;> simp [hz]

include h

/-- The middle page at the six corners and elsewhere. -/
theorem flipMiddle_eq {z : Fin M} :
    flipMiddle m p s₂ s₃ s₄ x j p = s₄ ∧ flipMiddle m p s₂ s₃ s₄ x j s₄ = p ∧
      flipMiddle m p s₂ s₃ s₄ x j s₂ = m.pageFrom x j s₄ ∧
      flipMiddle m p s₂ s₃ s₄ x j (m.pageFrom x j s₄) = s₂ ∧
      (z ∉ ({p, s₂, s₄, m.pageFrom x j s₄} : Finset (Fin M)) →
        flipMiddle m p s₂ s₃ s₄ x j z =
          (sideSet p s₃ s₄).piecewise (m.pageFrom x j) (m.pageFrom x 0) z) := by
  have hne := h.nodup_corners
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨n₁, n₂, n₃, n₄, n₅⟩, ⟨n₆, n₇, n₈, n₉⟩, ⟨n₁₀, n₁₁, n₁₂⟩, ⟨n₁₃, n₁₄⟩, n₁₅⟩ := hne
  refine ⟨by simp [flipMiddle], by simp [flipMiddle, Ne.symm n₃],
    by simp [flipMiddle, Ne.symm n₁, n₇],
    by simp [flipMiddle, Ne.symm n₅, Ne.symm n₁₄, Ne.symm n₉], fun hz => ?_⟩
  simp only [mem_insert, mem_singleton, not_or] at hz
  simp [flipMiddle, hz]

/-- The first page after `x` is the old one, the last before the rest too. -/
theorem piecewise_ends :
    (sideSet p s₃ s₄).piecewise (m.pageFrom x 1) (m.pageFrom x 0) = m.pageFrom x 0 ∧
      (sideSet p s₃ s₂).piecewise (m.pageFrom x j) (m.pageFrom x (j + 1)) =
        m.pageFrom x (j + 1) := by
  constructor <;> funext z
  · by_cases hz : z ∈ sideSet p s₃ s₄
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, h.side_unchanged.1 hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]
  · by_cases hz : z ∈ sideSet p s₃ s₂
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, h.side_unchanged.2 hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]

/-- The pages of the flip at the corners, on the two pages beside the middle one. -/
theorem beside_middle :
    (flipPages m p s₂ s₃ s₄ x j j p = s₂ ∧ flipPages m p s₂ s₃ s₄ x j j s₂ = p ∧
        flipPages m p s₂ s₃ s₄ x j j s₄ = m.pageFrom x j s₄ ∧
        flipPages m p s₂ s₃ s₄ x j j (m.pageFrom x j s₄) = s₄) ∧
      flipPages m p s₂ s₃ s₄ x j (1 + (j + 1)) s₃ = m.pageFrom x j s₄ ∧
        flipPages m p s₂ s₃ s₄ x j (1 + (j + 1)) (m.pageFrom x j s₄) = s₃ ∧
        flipPages m p s₂ s₃ s₄ x j (1 + (j + 1)) s₂ = m.pageFrom x 0 s₃ ∧
        flipPages m p s₂ s₃ s₄ x j (1 + (j + 1)) (m.pageFrom x 0 s₃) = s₂ := by
  obtain ⟨a₂, a₄⟩ := h.mem_side_self
  obtain ⟨a₅, a₆⟩ := h.mem_side_corner
  have hp : p ∉ sideSet p s₃ s₄ := fun g => g.1 rfl
  have h₂ : s₂ ∉ sideSet p s₃ s₄ := h.notMem_side a₂
  have h₃ : s₃ ∉ sideSet p s₃ s₂ := fun g => g.2.1 rfl
  have h₆ : m.pageFrom x j s₄ ∉ sideSet p s₃ s₂ := fun g => h.notMem_side g a₆
  rw [flipPages_first h.pos le_rfl, flipPages_second one_pos h.pos]
  simp only [Set.piecewise_eq_of_notMem _ _ _ hp, Set.piecewise_eq_of_notMem _ _ _ h₂,
    Set.piecewise_eq_of_mem _ _ _ a₄, Set.piecewise_eq_of_mem _ _ _ a₆,
    Set.piecewise_eq_of_notMem _ _ _ h₃, Set.piecewise_eq_of_notMem _ _ _ h₆,
    Set.piecewise_eq_of_mem _ _ _ a₂, Set.piecewise_eq_of_mem _ _ _ a₅,
    h.first, h.last_saddle.2.2, h.first_saddle.2.2]
  refine ⟨⟨trivial, ?_, trivial, m.involutive _ _⟩, trivial, ?_, trivial, ?_⟩
  · rw [← h.first]; exact m.involutive _ p
  · rw [← h.last_saddle.2.2]; exact m.involutive _ s₃
  · rw [← h.first_saddle.2.2]; exact m.involutive _ s₂

/-- **The two new saddles.** -/
theorem changed_middle :
    changed (flipPages m p s₂ s₃ s₄ x j j) (flipPages m p s₂ s₃ s₄ x j (j + 1)) =
        {p, s₂, s₄, m.pageFrom x j s₄} ∧
      changed (flipPages m p s₂ s₃ s₄ x j (j + 1)) (flipPages m p s₂ s₃ s₄ x j (1 + (j + 1))) =
        {s₂, s₃, m.pageFrom x 0 s₃, m.pageFrom x j s₄} := by
  have hne := h.nodup_corners
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨n₁, n₂, n₃, n₄, n₅⟩, ⟨n₆, n₇, n₈, n₉⟩, ⟨n₁₀, n₁₁, n₁₂⟩, ⟨n₁₃, n₁₄⟩, n₁₅⟩ := hne
  obtain ⟨⟨a₁, a₂, a₄, a₆⟩, b₃, b₆, b₂, b₅⟩ := h.beside_middle
  obtain ⟨c₁, c₄, c₂, c₆, -⟩ := h.flipMiddle_eq (z := p)
  have hout := fun z => (h.flipMiddle_eq (z := z)).2.2.2.2
  rw [flipPages_middle] at *
  constructor <;> ext z <;> rw [mem_changed]
  · by_cases hz : z ∈ ({p, s₂, s₄, m.pageFrom x j s₄} : Finset (Fin M))
    · simp only [hz, iff_true]
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [a₁, c₁]; exact n₇
      · rw [a₂, c₂]; exact n₅
      · rw [a₄, c₄]; exact Ne.symm n₅
      · rw [a₆, c₆]; exact Ne.symm n₇
    · rw [hout z hz, flipPages_first h.pos le_rfl]
      simp [hz]
  · by_cases hz : z ∈ ({s₂, s₃, m.pageFrom x 0 s₃, m.pageFrom x j s₄} : Finset (Fin M))
    · simp only [hz, iff_true]
      have d₃ : flipMiddle m p s₂ s₃ s₄ x j s₃ = m.pageFrom x 0 s₃ := by
        rw [hout _ (by simp [Ne.symm n₂, Ne.symm n₆, n₁₀, n₁₂]),
          Set.piecewise_eq_of_notMem _ _ _ fun g => g.2.1 rfl]
      have d₅ : flipMiddle m p s₂ s₃ s₄ x j (m.pageFrom x 0 s₃) = s₃ := by
        rw [hout _ (by simp [Ne.symm n₄, Ne.symm n₈, Ne.symm n₁₃, n₁₅]),
          Set.piecewise_eq_of_notMem _ _ _ (h.notMem_side h.mem_side_corner.1)]
        exact m.involutive _ _
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [b₂, c₂]; exact Ne.symm n₁₅
      · rw [b₃, d₃]; exact n₁₅
      · rw [b₅, d₅]; exact Ne.symm n₆
      · rw [b₆, c₆]; exact n₆
    · simp only [mem_insert, mem_singleton, not_or] at hz
      obtain ⟨z₂, z₃, z₅, z₆⟩ := hz
      simp only [mem_insert, mem_singleton, z₂, z₃, z₅, z₆, or_self, iff_false, not_not]
      rw [flipPages_second one_pos h.pos]
      have hA₁ : ∀ y, y ≠ p → y ≠ s₂ → y ≠ s₃ → y ≠ m.pageFrom x 0 s₃ →
          m.pageFrom x 1 y = m.pageFrom x 0 y := fun y y₁ y₂ y₃ y₅ => by
        have : y ∉ changed (m.pageFrom x 0) (m.pageFrom x 1) := by
          rw [h.first_saddle.2.1]; simp [y₁, y₂, y₃, y₅]
        simpa [eq_comm] using this
      have hB₂ : ∀ y, y ≠ p → y ≠ s₃ → y ≠ s₄ → y ≠ m.pageFrom x j s₄ →
          m.pageFrom x j y = m.pageFrom x (j + 1) y := fun y y₁ y₃ y₄ y₆ => by
        have : y ∉ changed (m.pageFrom x j) (m.pageFrom x (j + 1)) := by
          rw [h.last_saddle.2.1]; simp [y₁, y₃, y₄, y₆]
        simpa using this
      by_cases zp : z = p
      · subst zp
        rw [c₁, Set.piecewise_eq_of_notMem _ _ _ fun g => g.1 rfl, h.last]
      by_cases z₄ : z = s₄
      · subst z₄
        rw [c₄, Set.piecewise_eq_of_notMem _ _ _ fun g => h.notMem_side g h.mem_side_self.2,
          ← h.last]
        exact (m.involutive _ p).symm
      rw [hout z (by simp [zp, z₂, z₄, z₆])]
      by_cases hzB : z ∈ sideSet p s₃ s₄
      · rw [Set.piecewise_eq_of_mem _ _ _ hzB,
          Set.piecewise_eq_of_notMem _ _ _ fun g => h.notMem_side g hzB, hB₂ z zp z₃ z₄ z₆]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hzB,
          Set.piecewise_eq_of_mem _ _ _ ((h.mem_side_iff zp z₃).2 hzB), hA₁ z zp z₂ z₃ z₅]

/-- **The new saddles are saddles.** -/
theorem isSaddle_middle :
    IsSaddle (flipPages m p s₂ s₃ s₄ x j j) (flipPages m p s₂ s₃ s₄ x j (j + 1)) ∧
      IsSaddle (flipPages m p s₂ s₃ s₄ x j (j + 1))
        (flipPages m p s₂ s₃ s₄ x j (1 + (j + 1))) := by
  have hne := h.nodup_corners
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨n₁, n₂, n₃, n₄, n₅⟩, ⟨n₆, n₇, n₈, n₉⟩, ⟨n₁₀, n₁₁, n₁₂⟩, ⟨n₁₃, n₁₄⟩, n₁₅⟩ := hne
  obtain ⟨⟨a₁, a₂, a₄, a₆⟩, b₃, b₆, b₂, b₅⟩ := h.beside_middle
  obtain ⟨c₁, c₄, c₂, c₆, -⟩ := h.flipMiddle_eq (z := p)
  have hout := fun z => (h.flipMiddle_eq (z := z)).2.2.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h.changed_middle.1]
    simp [n₁, n₃, n₅, n₇, n₉, n₁₄]
  · rw [h.changed_middle.1, flipPages_middle]
    simp only [forall_mem_insert, mem_singleton, forall_eq, a₁, a₂, a₄, a₆, c₁, c₂, c₄, c₆]
    exact ⟨⟨Ne.symm n₁, Ne.symm n₃⟩, ⟨n₁, Ne.symm n₉⟩, ⟨Ne.symm n₁₄, n₃⟩, ⟨n₁₄, n₉⟩⟩
  · rw [h.changed_middle.2]
    simp [n₆, n₈, n₉, n₁₁, n₁₂, n₁₅]
  · rw [h.changed_middle.2, flipPages_middle]
    simp only [forall_mem_insert, mem_singleton, forall_eq, b₂, b₃, b₅, b₆, c₂, c₆]
    rw [hout s₃ (by simp [Ne.symm n₂, Ne.symm n₆, n₁₀, n₁₂]),
      Set.piecewise_eq_of_notMem _ _ _ fun g => g.2.1 rfl,
      hout _ (by simp [Ne.symm n₄, Ne.symm n₈, Ne.symm n₁₃, n₁₅]),
      Set.piecewise_eq_of_notMem _ _ _ (h.notMem_side h.mem_side_corner.1),
      show m.pageFrom x 0 (m.pageFrom x 0 s₃) = s₃ from m.involutive _ _]
    exact ⟨⟨Ne.symm n₉, Ne.symm n₈⟩, ⟨Ne.symm n₁₁, Ne.symm n₁₂⟩, ⟨n₁₁, n₈⟩, ⟨n₉, n₁₂⟩⟩

omit [NeZero T] h in
/-- The events under the middle chord, read on the two halves of the flip. -/
theorem changed_halves {i : ℕ} (hi : 0 < i) (hij : i < j) :
    changed (flipPages m p s₂ s₃ s₄ x j i) (flipPages m p s₂ s₃ s₄ x j (i + 1)) =
        (m.changedAt (x + (i : ZMod T))).filter (· ∈ sideSet p s₃ s₄) ∧
      changed (flipPages m p s₂ s₃ s₄ x j (i + (j + 1)))
          (flipPages m p s₂ s₃ s₄ x j (i + (j + 1) + 1)) =
        (m.changedAt (x + (i : ZMod T))).filter (· ∈ sideSet p s₃ s₂) := by
  rw [flipPages_first hi hij.le, flipPages_first (by omega) hij, flipPages_second hi hij.le,
    show i + (j + 1) + 1 = i + 1 + (j + 1) by omega, flipPages_second (by omega) hij,
    changed_piecewise, changed_piecewise, changed_pageFrom]
  exact ⟨rfl, rfl⟩

/-- **The events at their new places.** Off the two saddles at the ends, an event keeps its changed
points and their chords. -/
theorem changed_flipPages {i : ℕ} (hi : 0 < i) (hij : i ≠ j) :
    changed (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i))
        (flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i + 1)) =
      m.changedAt (x + (i : ZMod T)) ∧
    ∀ z ∈ m.changedAt (x + (i : ZMod T)),
      flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i) z = m.pageFrom x i z ∧
        flipPages m p s₂ s₃ s₄ x j (flipStep m p s₃ s₄ x j i + 1) z =
          m.pageFrom x (i + 1) z := by
  unfold flipStep
  rw [if_neg hi.ne', if_neg hij]
  split_ifs with g
  · refine ⟨by rw [(changed_halves hi g.1).1, filter_true_of_mem g.2], fun z hz => ?_⟩
    rw [flipPages_first hi g.1.le, flipPages_first (by omega) g.1,
      Set.piecewise_eq_of_mem _ _ _ (g.2 z hz), Set.piecewise_eq_of_mem _ _ _ (g.2 z hz)]
    exact ⟨rfl, rfl⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hA := (h.event_side hi hlt).resolve_left fun g' => g ⟨hlt, g'⟩
      refine ⟨by rw [(changed_halves hi hlt).2, filter_true_of_mem hA], fun z hz => ?_⟩
      rw [show i + (j + 1) + 1 = i + 1 + (j + 1) by omega, flipPages_second hi hlt.le,
        flipPages_second (by omega) hlt, Set.piecewise_eq_of_mem _ _ _ (hA z hz),
        Set.piecewise_eq_of_mem _ _ _ (hA z hz)]
      exact ⟨rfl, rfl⟩
    · rw [show i + (j + 1) + 1 = i + 1 + (j + 1) by omega, flipPages_rest hgt,
        flipPages_rest (by omega)]
      exact ⟨changed_pageFrom x i, fun z _ => ⟨rfl, rfl⟩⟩

/-- **All other steps of the flip are idle.** -/
theorem flipPages_idle {k : ℕ} (hk : k < T + (j + 1))
    (hout : ∀ i < T, flipStep m p s₃ s₄ x j i ≠ k) :
    changed (flipPages m p s₂ s₃ s₄ x j k) (flipPages m p s₂ s₃ s₄ x j (k + 1)) = ∅ := by
  have hj := h.pos
  have hT := h.lt
  have same : ∀ f : Fin M → Fin M, changed f f = ∅ := fun f => by ext; simp
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · rw [zero_add, flipPages_first one_pos hj, h.piecewise_ends.1, flipPages, if_pos rfl]
    exact same _
  have e₀ : flipStep m p s₃ s₄ x j 0 = j := if_pos rfl
  have eⱼ : flipStep m p s₃ s₄ x j j = j + 1 := by
    rw [flipStep, if_neg hj.ne', if_pos rfl]
  have n₀ : k ≠ j := fun e => hout 0 (by omega) (e₀.trans e.symm)
  have n₁ : k ≠ j + 1 := fun e => hout j (by omega) (eⱼ.trans e.symm)
  rcases lt_or_gt_of_ne n₀ with hlt | hgt
  · rw [(changed_halves hk₀ hlt).1, filter_eq_empty_iff]
    intro z hz hzB
    refine hout k (by omega) ?_
    have hB : ∀ y ∈ m.changedAt (x + (k : ZMod T)), y ∈ sideSet p s₃ s₄ :=
      (h.event_side hk₀ hlt).resolve_right fun g => h.notMem_side (g z hz) hzB
    rw [flipStep, if_neg hk₀.ne', if_neg hlt.ne, if_pos ⟨hlt, hB⟩]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + (j + 1) := ⟨k - (j + 1), by omega⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [(changed_halves (by omega) hij).2, filter_eq_empty_iff]
      intro z hz hzA
      refine hout i (by omega) ?_
      rw [flipStep, if_neg (by omega), if_neg hij.ne, if_neg]
      exact fun g => h.notMem_side hzA (g.2 z hz)
    · rw [show i + (i + 1) + 1 = i + 1 + (i + 1) by omega, flipPages_second hj le_rfl,
        flipPages_rest (by omega), h.piecewise_ends.2]
      exact same _
    · exact absurd (by rw [flipStep, if_neg (by omega), if_neg (by omega), if_neg (by omega)])
        (hout i (by omega))

omit [NeZero T] h in
/-- Different steps have different places. -/
theorem flipStep_injective (hj : 0 < j) {i i' : ℕ}
    (e : flipStep m p s₃ s₄ x j i = flipStep m p s₃ s₄ x j i') : i = i' := by
  simp only [flipStep] at e
  split_ifs at e <;> omega

omit [NeZero T] h in
/-- The places are among the steps of the flip. -/
theorem flipStep_lt (hj : j + 1 < T) {i : ℕ} (hi : i < T) :
    flipStep m p s₃ s₄ x j i < T + (j + 1) := by
  simp only [flipStep]
  split_ifs <;> omega

/-- **The pages of the flip are pages.** -/
theorem isPage_flipPages (k : ℕ) : IsPage (flipPages m p s₂ s₃ s₄ x j k) := by
  have hj := h.pos
  have hout := fun z => (h.flipMiddle_eq (z := z)).2.2.2.2
  obtain ⟨c₁, c₄, c₂, c₆, -⟩ := h.flipMiddle_eq (z := p)
  obtain ⟨⟨a₁, a₂, a₄, a₆⟩, -⟩ := h.beside_middle
  have hne := h.nodup_corners
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hne
  obtain ⟨⟨n₁, n₂, n₃, n₄, n₅⟩, ⟨n₆, n₇, n₈, n₉⟩, ⟨n₁₀, n₁₁, n₁₂⟩, ⟨n₁₃, n₁₄⟩, n₁₅⟩ := hne
  have hY : ∀ i, 0 < i → i ≤ j →
      IsPage ((sideSet p s₃ s₄).piecewise (m.pageFrom x i) (m.pageFrom x 0)) := fun i hi hij =>
    (isPage_pageFrom x i).piecewise_sideSet (isPage_pageFrom x 0) _ _ _ (h.mapsTo_side hi hij _)
      fun z hz => h.side_unchanged.1 hz ▸ h.mapsTo_side one_pos hj _ hz
  have hZ : ∀ i, 0 < i → i ≤ j →
      IsPage ((sideSet p s₃ s₂).piecewise (m.pageFrom x i) (m.pageFrom x (j + 1))) :=
    fun i hi hij => (isPage_pageFrom x i).piecewise_sideSet (isPage_pageFrom x (j + 1)) _ _ _
      (h.mapsTo_side hi hij _) fun z hz => h.side_unchanged.2 hz ▸ h.mapsTo_side hj le_rfl _ hz
  unfold flipPages
  split_ifs with k₀ kj kj₁ k₂
  · exact isPage_pageFrom x 0
  · exact hY k (by omega) kj
  · rw [flipPages_first hj le_rfl] at a₁ a₂ a₄ a₆
    have hh : Involutive (flipMiddle m p s₂ s₃ s₄ x j) := fun z => by
      by_cases hz : z ∈ ({p, s₂, s₄, m.pageFrom x j s₄} : Finset (Fin M))
      · simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        exacts [by rw [c₁, c₄], by rw [c₂, c₆], by rw [c₄, c₁], by rw [c₆, c₂]]
      · have hinv := (hY j hj le_rfl).involutive
        rw [hout z hz, hout _ ?_, hinv]
        simp only [mem_insert, mem_singleton, not_or] at hz ⊢
        refine ⟨fun e => hz.2.1 ?_, fun e => hz.1 ?_, fun e => hz.2.2.2 ?_, fun e => hz.2.2.1 ?_⟩
        exacts [(by rw [← hinv z, e, a₁]), (by rw [← hinv z, e, a₂]), (by rw [← hinv z, e, a₄]),
          (by rw [← hinv z, e, a₆])]
    have d₃ : flipMiddle m p s₂ s₃ s₄ x j s₃ = m.pageFrom x 0 s₃ := by
      rw [hout _ (by simp [Ne.symm n₂, Ne.symm n₆, n₁₀, n₁₂]),
        Set.piecewise_eq_of_notMem _ _ _ fun g => g.2.1 rfl]
    refine ((isPage_pageFrom x 0).flip (isPage_pageFrom x 1) (isPage_pageFrom x j)
      (isPage_pageFrom x (j + 1)) h.first rfl (h.middle 1 one_pos hj) h.first_saddle.2.2
      (h.middle j hj le_rfl) rfl h.last h.last_saddle.2.2 (fun z hz => ?_) (fun z hz => ?_)
      h.nodup_corners h.sep hh c₁ d₃ c₂ fun z hz => ?_).2.1
    · have : z ∉ changed (m.pageFrom x 0) (m.pageFrom x 1) := by
        rw [h.first_saddle.2.1]
        simpa using hz
      simpa [eq_comm] using this
    · have : z ∉ changed (m.pageFrom x j) (m.pageFrom x (j + 1)) := by
        rw [h.last_saddle.2.1]
        simpa using hz
      simpa using this
    · refine hout z fun g => hz ?_
      simp only [mem_insert, mem_singleton] at g
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · exact hZ _ (by omega) (by omega)
  · exact isPage_pageFrom x _

end IsFlippable

end LowDimensionalTopology.Movie
