/-
The diagram of a braid of graphs over the height: the sign words of its levels, its crossings,
and the word of a braid of graphs whose crossings lie at pairwise different heights.
-/
import Canon.Lemmas.Tangle.GraphBraid.Basic
import Canon.Lemmas.Tangle.MorseWordStatics

/-!
# The word of a braid of graphs

At every height a braid of graphs has exactly one point on each strand, so its levels are read
off from the positions of the strands:

* `TangleB.IsGraphBraid.isStrandWord_tangle`: the sign word of a window of a level, from the list
  of the strands that pass through the window, in the order of their `x`-coordinates;
* `TangleB.IsGraphBraid.isCross_tangle`: a crossing of two strands;
* `TangleB.IsGraphBraid.exists_isLevelWord_tangle`: a level at which the strands lie over
  pairwise different points is regular;
* `TangleB.IsGraphBraid.isMorseWord_tangle`: the word of a braid of graphs whose crossings are
  listed by increasing height, each with the strands on its left and on its right.
-/

open Set Autonomous.WordCat

namespace TangleB

/-- A crossing of a braid of graphs with `n` strands: its height, the strand with the larger
slope, the other strand, and the strands that pass on the left and on the right of the crossing
at this height, from left to right. -/
structure GraphCrossing (n : ℕ) where
  /-- the height of the crossing -/
  height : ℝ
  /-- the strand with the larger slope `dx / dz` -/
  over : Fin n
  /-- the strand with the smaller slope -/
  under : Fin n
  /-- the strands on the left of the crossing, from left to right -/
  left : List (Fin n)
  /-- the strands on the right of the crossing, from left to right -/
  right : List (Fin n)

/-- A list of images is the concatenation of the one-element lists of the images. -/
theorem map_eq_flatten_map_singleton {α β : Type*} (f : α → β) (l : List α) :
    l.map f = (l.map fun a => [f a]).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

namespace IsGraphBraid

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- The point of the `i`-th strand of a braid of graphs at the height `z`, with its velocity. -/
noncomputable def jet (_ : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) (z : ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (((P i z).1, (P i z).2, z),
    (if d i then -H else H) • ((deriv (P i) z).1, (deriv (P i) z).2, (1 : ℝ)))

theorem jet_mem_jets (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) H) : h.jet d i z ∈ (h.tangle d).jets :=
  (h.mem_jets_tangle d).2 ⟨i, z, hz, rfl⟩

theorem exists_eq_jet (h : IsGraphBraid W H P) (d : Fin n → Bool)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (h.tangle d).jets) :
    ∃ i, j = h.jet d i j.1.2.2 ∧ j.1.2.2 ∈ Icc (0 : ℝ) H := by
  obtain ⟨i, z, hz, rfl⟩ := (h.mem_jets_tangle d).1 hj
  exact ⟨i, rfl, hz⟩

theorem jet_snd_snd_snd (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) (z : ℝ) :
    (h.jet d i z).2.2.2 = if d i then -H else H := by
  unfold jet
  cases d i <;> simp

theorem jet_snd_snd_snd_ne_zero (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) (z : ℝ) :
    (h.jet d i z).2.2.2 ≠ 0 := by
  rw [h.jet_snd_snd_snd]
  have := h.height_pos
  cases d i <;> simp <;> linarith

theorem decide_jet_snd_snd_snd (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) (z : ℝ) :
    decide ((h.jet d i z).2.2.2 < 0) = d i := by
  rw [h.jet_snd_snd_snd]
  have := h.height_pos
  cases d i
  · simpa using this.le
  · simpa using this

/-- The slope `dx / dz` of a strand of a braid of graphs. -/
theorem jet_slope (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) (z : ℝ) :
    (h.jet d i z).2.1 / (h.jet d i z).2.2.2 = (deriv (P i) z).1 := by
  have hH := h.height_pos
  unfold jet
  cases d i
  · simp only [Bool.false_eq_true, if_false, Prod.smul_mk, smul_eq_mul, mul_one]
    field_simp
  · simp only [if_true, Prod.smul_mk, smul_eq_mul, mul_one]
    field_simp

/-- **The sign word of a window of a level of a braid of graphs.** If `σ` lists the strands
whose points at the height `z` lie over the window from `x₀` to `x₁`, by increasing
`x`-coordinate, then the window reads the directions of these strands. -/
theorem isStrandWord_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) H) {x₀ x₁ : ℝ} {σ : List (Fin n)}
    (hσ : σ.Pairwise fun i k => (P i z).1 < (P k z).1)
    (hmem : ∀ i, i ∈ σ ↔ x₀ < (P i z).1 ∧ (P i z).1 < x₁) :
    (h.tangle d).IsStrandWord x₀ x₁ z (σ.map d) := by
  refine ⟨σ.map fun i => h.jet d i z, fun j => ?_, List.pairwise_map.2 hσ, fun j hj => ?_, ?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨h.jet_mem_jets d i hz, rfl, (hmem i).1 hi⟩
    · rintro ⟨hj, hjz, hx⟩
      obtain ⟨i, e, -⟩ := h.exists_eq_jet d hj
      rw [hjz] at e
      refine ⟨i, (hmem i).2 ?_, e.symm⟩
      rw [e] at hx
      exact hx
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    exact h.jet_snd_snd_snd_ne_zero d i z
  · unfold jetSigns
    rw [List.map_map]
    exact List.map_congr_left fun i _ => (h.decide_jet_snd_snd_snd d i z).symm

/-- **A crossing of a braid of graphs.** If at the height `z` exactly the strands `i` and `k`
pass over the same point of the plane, at different depths, and the slope of `i` is larger than
that of `k`, then this point is a crossing of the diagram, with first branch `i`. -/
theorem isCross_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) H) {i k : Fin n} (hx : (P i z).1 = (P k z).1)
    (hy : (P i z).2 ≠ (P k z).2) (honly : ∀ m, (P m z).1 = (P i z).1 → m = i ∨ m = k)
    (hslope : (deriv (P k) z).1 < (deriv (P i) z).1) :
    (h.tangle d).IsCross ((P i z).1, z) (decide ((P i z).2 < (P k z).2)) (d i) (d k) := by
  refine ⟨h.jet d i z, h.jet_mem_jets d i hz, h.jet d k z, h.jet_mem_jets d k hz, rfl, ?_, hy,
    fun j hj hq => ?_, h.jet_snd_snd_snd_ne_zero d i z, h.jet_snd_snd_snd_ne_zero d k z, ?_, ?_,
    ?_, ?_⟩
  · show ((P k z).1, z) = ((P i z).1, z)
    rw [hx]
  · obtain ⟨m, e, -⟩ := h.exists_eq_jet d hj
    have hq2 : j.1.2.2 = z := (Prod.ext_iff.1 hq).2
    have hq1 : j.1.1 = (P i z).1 := (Prod.ext_iff.1 hq).1
    rw [hq2] at e
    rw [e] at hq1 ⊢
    rcases honly m hq1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [h.jet_slope, h.jet_slope]
    exact hslope
  · exact decide_eq_true_iff
  · rw [← h.decide_jet_snd_snd_snd d i z]
    exact decide_eq_true_iff
  · rw [← h.decide_jet_snd_snd_snd d k z]
    exact decide_eq_true_iff

/-- A level of a braid of graphs at which the strands lie over pairwise different points of the
plane is regular. -/
theorem exists_isLevelWord_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {z : ℝ}
    (hinj : ∀ i k, (P i z).1 = (P k z).1 → i = k) :
    ∃ l, (h.tangle d).IsLevelWord 0 (h.tangle d).width z l := by
  refine (h.tangle d).exists_isLevelWord_of_alone fun j hj hjz => ?_
  obtain ⟨i, e, -⟩ := h.exists_eq_jet d hj
  rw [hjz] at e
  refine ⟨by rw [e]; exact h.jet_snd_snd_snd_ne_zero d i z, fun j' hj' hp => ?_⟩
  obtain ⟨k, e', -⟩ := h.exists_eq_jet d hj'
  have hp2 : j'.1.2.2 = j.1.2.2 := (Prod.ext_iff.1 hp).2
  have hp1 : j'.1.1 = j.1.1 := (Prod.ext_iff.1 hp).1
  rw [hp2, hjz] at e'
  rw [e, e'] at hp1 ⊢
  have hik : k = i := hinj k i hp1
  rw [hik]

/-- **The word of a braid of graphs.** Let `E` list crossings of a braid of graphs by increasing
height, each strictly inside the box: at the height of a crossing exactly its two strands pass
over the same point of the plane, at different depths and with different slopes, and the
crossing comes with the strands on its left and on its right, ordered from left to right. If at
every other height the strands lie over pairwise different points, then the diagram of the braid
reads as the word of these crossings: a crossing is in front when its first strand, the one with
the larger slope, is in front. -/
theorem isMorseWord_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool)
    (E : List (GraphCrossing n)) (hsorted : E.Pairwise fun e e' => e.height < e'.height)
    (hheight : ∀ e ∈ E, 0 < e.height ∧ e.height < H)
    (hx : ∀ e ∈ E, (P e.over e.height).1 = (P e.under e.height).1)
    (hy : ∀ e ∈ E, (P e.over e.height).2 ≠ (P e.under e.height).2)
    (honly : ∀ e ∈ E, ∀ m, (P m e.height).1 = (P e.over e.height).1 → m = e.over ∨ m = e.under)
    (hslope : ∀ e ∈ E, (deriv (P e.under) e.height).1 < (deriv (P e.over) e.height).1)
    (hleft : ∀ e ∈ E, e.left.Pairwise (fun i k => (P i e.height).1 < (P k e.height).1) ∧
      ∀ i, i ∈ e.left ↔ (P i e.height).1 < (P e.over e.height).1)
    (hright : ∀ e ∈ E, e.right.Pairwise (fun i k => (P i e.height).1 < (P k e.height).1) ∧
      ∀ i, i ∈ e.right ↔ (P e.over e.height).1 < (P i e.height).1)
    (hreg : ∀ z ∈ Icc (0 : ℝ) H, (∀ e ∈ E, e.height ≠ z) →
      ∀ i k, (P i z).1 = (P k z).1 → i = k) :
    (h.tangle d).IsMorseWord (E.map fun e => ⟨e.left.map d,
      .box (decide ((P e.over e.height).2 < (P e.under e.height).2), d e.over, d e.under),
      e.right.map d⟩) := by
  refine ⟨E.map fun e => e.height, E.map fun e => [⟨e.left.map d,
      .box (decide ((P e.over e.height).2 < (P e.under e.height).2), d e.over, d e.under),
      e.right.map d⟩], List.pairwise_map.2 hsorted, fun z hz => ?_, ?_, ?_, fun z hz hn => ⟨?_,
      fun m hm => absurd hm List.not_mem_nil⟩⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    exact hheight e he
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun e he => isItemAt_nil_iff.2 ⟨_, ⟨?_, ?_⟩, rfl⟩
    · exact (h.tangle d).isClearLevel_zero_width _
    · have hz : e.height ∈ Icc (0 : ℝ) H := ⟨(hheight e he).1.le, (hheight e he).2.le⟩
      have hm := h.mem e.over e.height hz
      refine ⟨(P e.over e.height).1, hm.1, hm.2.1,
        h.isCross_tangle d hz (hx e he) (hy e he) (honly e he) (hslope e he), ?_, ?_⟩
      · refine h.isStrandWord_tangle d hz (hleft e he).1 fun i => ?_
        rw [(hleft e he).2 i]
        exact ⟨fun hi => ⟨(h.mem i e.height hz).1, hi⟩, fun hi => hi.2⟩
      · refine h.isStrandWord_tangle d hz (hright e he).1 fun i => ?_
        rw [(hright e he).2 i]
        exact ⟨fun hi => ⟨hi, (h.mem i e.height hz).2.1⟩, fun hi => hi.1⟩
  · exact map_eq_flatten_map_singleton _ E
  · refine h.exists_isLevelWord_tangle d (hreg z hz fun e he hez => hn ?_)
    exact List.mem_map.2 ⟨e, he, hez⟩

/-- **The sign word of a level of a braid of graphs.** If `σ` lists all the strands by
increasing `x`-coordinate at the height `z`, then the level reads the directions of the strands
in this order. -/
theorem isLevelWord_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) H) {σ : List (Fin n)}
    (hσ : σ.Pairwise fun i k => (P i z).1 < (P k z).1) (hall : ∀ i, i ∈ σ) :
    (h.tangle d).IsLevelWord 0 W z (σ.map d) :=
  ⟨(h.tangle d).isClearLevel_zero_width z, h.isStrandWord_tangle d hz hσ fun i =>
    ⟨fun _ => ⟨(h.mem i z hz).1, (h.mem i z hz).2.1⟩, fun _ => hall i⟩⟩

/-- The word on the bottom line of a braid of graphs: the directions of the strands, listed by
increasing `x`-coordinate at the bottom. -/
theorem botWord_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {σ : List (Fin n)}
    (hσ : σ.Pairwise fun i k => (P i 0).1 < (P k 0).1) (hall : ∀ i, i ∈ σ) :
    (h.tangle d).botWord = σ.map d :=
  (IsLevelWord.eq_botWord (h.isLevelWord_tangle d ⟨le_rfl, h.height_pos.le⟩ hσ hall)).symm

/-- The word on the top line of a braid of graphs: the directions of the strands, listed by
increasing `x`-coordinate at the top. -/
theorem topWord_tangle (h : IsGraphBraid W H P) (d : Fin n → Bool) {σ : List (Fin n)}
    (hσ : σ.Pairwise fun i k => (P i H).1 < (P k H).1) (hall : ∀ i, i ∈ σ) :
    (h.tangle d).topWord = σ.map d :=
  (IsLevelWord.eq_topWord (h.isLevelWord_tangle d ⟨h.height_pos.le, le_rfl⟩ hσ hall)).symm

end IsGraphBraid

end TangleB
