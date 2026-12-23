/-
A block cut along a chord, and glued again along another pair.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Balance

/-!
# After cutting a block

When a block of balanced blocks is cut along a chord, the kept pairs stay admissible; glued again
along a pair of that block which now joins its two sides, the blocks are balanced once more.

## Main results

* `SkeinStructure.Guts.Blocks.IsSplit`: the blocks are cut along a chord.
* `SkeinStructure.Guts.Blocks.IsSplit.exists_merge_balanced`: cut and glued again.
-/

open Set Topology Metric Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- Arcs with the same points have their angles a whole number of turns apart. -/
theorem exists_int_of_rimArc_eq {a b a' b' : ℝ} (h : ∀ t, rimArc a b t = rimArc a' b' t) :
    ∃ n : ℤ, a' = a + n * (2 * π) ∧ b' = b + n * (2 * π) := by
  obtain ⟨n, hn⟩ := anglePoint_eq_iff.1 (h 0).symm
  simp only [Icc.coe_zero, zero_mul, add_zero] at hn
  refine ⟨n, hn, ?_⟩
  have hd : b' - a' = b - a := by
    by_contra hne
    let d := (b' - a') - (b - a)
    have hd : 0 < |d| := abs_pos.2 (sub_ne_zero.2 hne)
    have hq : 0 < π / (|d| + 1) := div_pos Real.pi_pos (by linarith)
    let t : I := ⟨min 1 (π / (|d| + 1)), le_min zero_le_one hq.le, min_le_left _ _⟩
    have ht : (0 : ℝ) < t := lt_min zero_lt_one hq
    have hlt : |(t : ℝ) * d| < 2 * π := by
      rw [abs_mul, abs_of_pos ht]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg d)) ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    obtain ⟨m, hm⟩ := anglePoint_eq_iff.1 (h t).symm
    have hm0 : (t : ℝ) * d = (m - n : ℤ) * (2 * π) := by
      push_cast
      simp only [d]
      linarith
    rw [hm0, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hlt : |m - n| < 1), Int.cast_zero, zero_mul,
      mul_eq_zero] at hm0
    exact hm0.elim ht.ne' (abs_pos.1 hd)
  linarith

/-- An angle of a half turn is off the chord. -/
theorem anglePoint_notMem_chord {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (o : Bool) :
    anglePoint θ ∉ range (rimArc (if o then 2 * π else π) (if o then π else 2 * π)) := by
  have h := Blocks.disjoint_chord_angles hθ hθ o
  exact fun hm => disjoint_left.1 h ⟨0, rimArc_zero θ θ⟩ hm

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ}

section Refines

variable {side : Bool → Fin (b + 1)} {f l : Bool → ℝ} {C : Blocks P W b k}
  {F : Blocks P W (b + 1) (k + 1)} {e : Fin (k + 1)} {M : ChordModel side f l}

/-- A point off the finer arcs goes off the coarser ones. -/
theorem Refines.notMem_arc_coarse (h : Refines C F e M) {x : Fin (b + 1)}
    {z : closedBall (0 : ℂ) 1} (hz : ∀ j, F.owner j = x → z ∉ range (F.arc j)) :
    ∀ j, C.owner j = M.index x → M.map x z ∉ range (C.arc j) := by
  rintro ⟨i, o⟩ hj ⟨t, ht⟩
  obtain ⟨ho, ha⟩ := h.arc_eq hj ht
  exact hz _ ho ⟨t, ha⟩

/-- A point off the coarser arcs and the chord comes from a point off the finer arcs. -/
theorem Refines.notMem_arc_fine (h : Refines C F e M) {x : Fin (b + 1)}
    {z : closedBall (0 : ℂ) 1} (hz : ∀ j, C.owner j = M.index x → M.map x z ∉ range (C.arc j))
    (hc : ∀ o, side o = x → z ∉ range (rimArc (f o) (l o))) :
    ∀ j, F.owner j = x → z ∉ range (F.arc j) := by
  rintro ⟨i, o⟩ hj ⟨t, ht⟩
  rcases Fin.eq_self_or_eq_succAbove e i with rfl | ⟨i, rfl⟩
  · rw [h.owner_chord] at hj
    rw [h.arc_chord] at ht
    exact hc o hj ⟨t, ht⟩
  · refine hz (i, o) (by rw [h.owner_succAbove, hj]) ⟨t, ?_⟩
    rw [h.arc_succAbove, hj, ht]

end Refines

/-- The blocks `F` are the blocks `B` with the block `r` cut between the angles `φ` and `ψ`. -/
structure IsSplit (B : Blocks P W b k) (r : Fin b) (φ ψ : ℝ) (F : Blocks P W (b + 1) (k + 1))
    (M : ChordModel (fun o => if o then Fin.last b else r.castSucc)
      (fun o => if o then 2 * π else π) fun o => if o then π else 2 * π) : Prop where
  refines : Refines B F (Fin.last k) M
  index_first : M.index r.castSucc = r
  index_last : M.index (Fin.last b) = r
  index_other (r' : Fin b) (h : r' ≠ r) : M.index r'.castSucc = r'
  map_first (θ : ℝ) (h : θ ∈ Icc φ ψ) :
    M.map r.castSucc (anglePoint (π * ((θ - φ) / (ψ - φ)))) = anglePoint θ
  map_last (θ : ℝ) (h : θ ∈ Icc ψ (φ + 2 * π)) :
    M.map (Fin.last b) (anglePoint (π * ((θ - ψ) / (φ + 2 * π - ψ)))) = anglePoint θ

/-- A block can be cut at two angles off its arcs. -/
theorem exists_isSplit (B : Blocks P W b k) (r : Fin b) {φ ψ : ℝ} (h1 : φ < ψ)
    (h2 : ψ < φ + 2 * π) (hφ : ∀ j, B.owner j = r → anglePoint φ ∉ range (B.arc j))
    (hψ : ∀ j, B.owner j = r → anglePoint ψ ∉ range (B.arc j)) :
    ∃ F M, IsSplit B r φ ψ F M := by
  obtain ⟨F, M, h, a, c, d, g, g'⟩ := B.exists_split r h1 h2 hφ hψ
  exact ⟨F, M, ⟨h, a, c, d, g, g'⟩⟩

section IsSplit

variable {B : Blocks P W b k} {r : Fin b} {φ ψ : ℝ} {F : Blocks P W (b + 1) (k + 1)}
  {M : ChordModel (fun o => if o then Fin.last b else r.castSucc)
    (fun o => if o then 2 * π else π) fun o => if o then π else 2 * π}

/-- An old arc goes to a block over its own. -/
theorem IsSplit.index_owner (h : IsSplit B r φ ψ F M) (i : Fin k) (o : Bool) :
    M.index (F.owner (i.castSucc, o)) = B.owner (i, o) := by
  rw [h.refines.owner_succAbove, Fin.succAbove_last]

/-- The first side of the chord. -/
theorem IsSplit.owner_chord_false (h : IsSplit B r φ ψ F M) :
    F.owner (Fin.last k, false) = r.castSucc :=
  h.refines.owner_chord false

/-- The second side of the chord. -/
theorem IsSplit.owner_chord_true (h : IsSplit B r φ ψ F M) :
    F.owner (Fin.last k, true) = Fin.last b :=
  h.refines.owner_chord true

/-- Over the block that is cut lie its two sides. -/
theorem IsSplit.eq_side (h : IsSplit B r φ ψ F M) {x : Fin (b + 1)} (hx : M.index x = r) :
    x = r.castSucc ∨ x = Fin.last b := by
  induction x using Fin.lastCases with
  | last => exact Or.inr rfl
  | cast x =>
    by_cases hr : x = r
    · exact Or.inl (hr ▸ rfl)
    · exact absurd ((h.index_other x hr).symm.trans hx) hr

/-- Over another block lies that block alone. -/
theorem IsSplit.eq_castSucc (h : IsSplit B r φ ψ F M) {x : Fin (b + 1)} {r' : Fin b}
    (hr : r' ≠ r) (hx : M.index x = r') : x = r'.castSucc := by
  induction x using Fin.lastCases with
  | last => exact absurd (hx.symm.trans h.index_last) hr
  | cast x =>
    by_cases hxr : x = r
    · subst hxr; exact absurd (hx.symm.trans h.index_first) hr
    · rw [← hx, h.index_other x hxr]

/-- An arc among the angles of the first side is on the first side. -/
theorem IsSplit.arc_first (h : IsSplit B r φ ψ F M) {i : Fin k} {o : Bool} {t : I} {θ : ℝ}
    (hj : B.owner (i, o) = r) (hθ : θ ∈ Icc φ ψ) (ht : B.arc (i, o) t = anglePoint θ) :
    F.owner (i.castSucc, o) = r.castSucc ∧
      F.arc (i.castSucc, o) t = anglePoint (π * ((θ - φ) / (ψ - φ))) := by
  have := h.refines.arc_eq (i := i) (o := o) (t := t) (hj.trans h.index_first.symm)
    (ht.trans (h.map_first θ hθ).symm)
  rwa [Fin.succAbove_last] at this

/-- An arc among the angles of the second side is on the second side. -/
theorem IsSplit.arc_last (h : IsSplit B r φ ψ F M) {i : Fin k} {o : Bool} {t : I} {θ : ℝ}
    (hj : B.owner (i, o) = r) (hθ : θ ∈ Icc ψ (φ + 2 * π))
    (ht : B.arc (i, o) t = anglePoint θ) : F.owner (i.castSucc, o) = Fin.last b := by
  have := h.refines.arc_eq (i := i) (o := o) (t := t) (hj.trans h.index_last.symm)
    (ht.trans (h.map_last θ hθ).symm)
  rw [Fin.succAbove_last] at this
  exact this.1

/-- The first side of a marked angle. -/
theorem IsSplit.marked_first (h : IsSplit B r φ ψ F M) {θ : ℝ} (hθ : θ ∈ Icc φ ψ)
    (hm : anglePoint θ ∈ B.marked r) :
    anglePoint (π * ((θ - φ) / (ψ - φ))) ∈ F.marked r.castSucc := by
  rw [h.refines.marked_iff, h.index_first, h.map_first θ hθ]
  exact hm

/-- The second side of a marked angle. -/
theorem IsSplit.marked_last (h : IsSplit B r φ ψ F M) {θ : ℝ} (hθ : θ ∈ Icc ψ (φ + 2 * π))
    (hm : anglePoint θ ∈ B.marked r) :
    anglePoint (π * ((θ - ψ) / (φ + 2 * π - ψ))) ∈ F.marked (Fin.last b) := by
  rw [h.refines.marked_iff, h.index_last, h.map_last θ hθ]
  exact hm

/-- Marked ends make the ends of the chord marked. -/
theorem IsSplit.chord_ends (h : IsSplit B r φ ψ F M) (h1 : φ < ψ) (h2 : ψ < φ + 2 * π)
    (hφ : anglePoint φ ∈ B.marked r) (hψ : anglePoint ψ ∈ B.marked r) (o : Bool) (t : I)
    (ht : t = 0 ∨ t = 1) :
    F.arc (Fin.last k, o) t ∈ F.marked (F.owner (Fin.last k, o)) := by
  have hd : ψ - φ ≠ 0 := by linarith
  have hd' : φ + 2 * π - ψ ≠ 0 := by linarith
  have h0 : anglePoint (2 * π) = anglePoint 0 := by
    simpa using anglePoint_add_two_pi 0
  have e1 := h.marked_first (left_mem_Icc.2 h1.le) hφ
  have e2 := h.marked_first (right_mem_Icc.2 h1.le) hψ
  have e3 := h.marked_last (left_mem_Icc.2 h2.le) hψ
  have e4 := h.marked_last (right_mem_Icc.2 h2.le)
    (θ := φ + 2 * π) (by rw [anglePoint_add_two_pi]; exact hφ)
  simp only [sub_self, zero_div, mul_zero, div_self hd, div_self hd', mul_one] at e1 e2 e3 e4
  rw [h.refines.arc_chord, h.refines.owner_chord]
  cases o <;> rcases ht with rfl | rfl <;> simp [h0, e1, e2, e3, e4]

/-- The old kept pairs stay admissible. -/
theorem IsSplit.admissible (h : IsSplit B r φ ψ F M) {keep : Finset (Fin k)}
    {keepF : Finset (Fin (k + 1))} (hk : ∀ i : Fin k, i.castSucc ∈ keepF ↔ i ∈ keep)
    (ha : B.Admissible keep)
    (hc : Fin.last k ∈ keepF → (∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      F.arc (Fin.last k, o) t ∈ F.marked (F.owner (Fin.last k, o))) ∧
      IsEssentialProductDisc P (F.rectangle (Fin.last k))) : F.Admissible keepF where
  ends e he o t ht := by
    induction e using Fin.lastCases with
    | last => exact (hc he).1 o t ht
    | cast i =>
      have := (h.refines.end_marked_iff i o t).1 (ha.ends i ((hk i).1 he) o t ht)
      rwa [Fin.succAbove_last] at this
  essential e he := by
    induction e using Fin.lastCases with
    | last => exact (hc he).2
    | cast i =>
      rw [← Fin.succAbove_last, ← h.refines.rectangle_eq]
      exact ha.essential i ((hk i).1 he)

/-- Each block of cut balanced blocks has a marked point, once the two sides have. -/
theorem IsSplit.marked_nonempty (h : IsSplit B r φ ψ F M) {keep : Finset (Fin k)}
    (hB : B.Balanced keep) (hA : (F.marked r.castSucc).Nonempty)
    (hZ : (F.marked (Fin.last b)).Nonempty) (x : Fin (b + 1)) : (F.marked x).Nonempty := by
  induction x using Fin.lastCases with
  | last => exact hZ
  | cast r' =>
    by_cases hr : r' = r
    · exact hr ▸ hA
    · obtain ⟨w, hw⟩ := hB.marked r'
      obtain ⟨x, z, hx, rfl⟩ := M.surjective r' w
      obtain rfl := h.eq_castSucc hr hx
      refine ⟨z, (h.refines.marked_iff _ z).2 ?_⟩
      rw [hx]
      exact hw

/-- **Cut and glued again.**  A pair of the cut block that joins the two sides may be glued; the
blocks are then balanced. -/
theorem IsSplit.exists_merge_balanced (h : IsSplit B r φ ψ F M) {keep : Finset (Fin k)}
    (hB : B.Balanced keep) {keepF : Finset (Fin (k + 1))}
    (hk : ∀ i : Fin k, i.castSucc ∈ keepF ↔ i ∈ keep) (ha : F.Admissible keepF)
    (hm : ∀ x, (F.marked x).Nonempty) {i₀ : Fin k} (hi₀ : i₀ ∉ keep)
    (hne : F.owner (i₀.castSucc, false) ≠ F.owner (i₀.castSucc, true))
    (htwo : ∃ p, p ∉ keep ∧ p ≠ i₀ ∧ B.owner (p, false) = r) :
    ∃ (G : Blocks P W b k) (M' : ChordModel (fun o => F.owner (i₀.castSucc, o))
        (fun o => F.first (i₀.castSucc, o)) fun o => F.last (i₀.castSucc, o)),
      Refines G F i₀.castSucc M' ∧
      (∀ o : Bool, ∀ θ ∈ Icc (max (F.first (i₀.castSucc, o)) (F.last (i₀.castSucc, o)))
          (min (F.first (i₀.castSucc, o)) (F.last (i₀.castSucc, o)) + 2 * π),
        M'.map (F.owner (i₀.castSucc, o)) (anglePoint θ) = anglePoint ((if o then π else 0) + π *
          sideShare (F.flip i₀.castSucc) o
            ((θ - max (F.first (i₀.castSucc, o)) (F.last (i₀.castSucc, o))) /
              (min (F.first (i₀.castSucc, o)) (F.last (i₀.castSucc, o)) + 2 * π -
                max (F.first (i₀.castSucc, o)) (F.last (i₀.castSucc, o)))))) ∧
      G.Balanced (Finset.univ.filter fun i => i₀.castSucc.succAbove i ∈ keepF) := by
  obtain ⟨G, M', hG, hang⟩ := F.exists_merge i₀.castSucc hne
  refine ⟨G, M', hG, hang, ?_⟩
  have hr : B.owner (i₀, false) = r := by
    by_contra hr
    refine hne ?_
    rw [h.eq_castSucc hr (h.index_owner i₀ false),
      h.eq_castSucc hr ((h.index_owner i₀ true).trans (hB.self i₀ hi₀).symm)]
  have hsides : M'.index r.castSucc = M'.index (Fin.last b) := by
    have hs : M'.index (F.owner (i₀.castSucc, false)) = M'.index (F.owner (i₀.castSucc, true)) :=
      M'.index_side
    rcases h.eq_side ((h.index_owner i₀ false).trans hr) with h0 | h0 <;>
      rcases h.eq_side ((h.index_owner i₀ true).trans ((hB.self i₀ hi₀).symm.trans hr)) with
        h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [← h0, ← h1, hs]
    · rw [← h0, ← h1, hs]
    · exact absurd (h0.trans h1.symm) hne
  have hclass : ∀ x x', M.index x = M.index x' → M'.index x = M'.index x' := by
    intro x x' hx
    by_cases hxr : M.index x = r
    · rcases h.eq_side hxr with rfl | rfl <;> rcases h.eq_side (hx ▸ hxr) with rfl | rfl <;>
        first | rfl | exact hsides | exact hsides.symm
    · rw [h.eq_castSucc hxr rfl, h.eq_castSucc hxr hx.symm]
  refine ⟨hG.admissible_coarse ha, fun i hi => ?_, fun y => ?_, fun y => ?_⟩
  · have hi' : i₀.castSucc.succAbove i ∉ keepF := fun h' =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    rw [hG.owner_succAbove, hG.owner_succAbove]
    refine hclass _ _ ?_
    generalize i₀.castSucc.succAbove i = e at hi' ⊢
    induction e using Fin.lastCases with
    | last => rw [h.owner_chord_false, h.owner_chord_true, h.index_first, h.index_last]
    | cast p =>
      rw [h.index_owner, h.index_owner]
      exact hB.self p fun hp => hi' ((hk p).2 hp)
  · obtain ⟨x, -, rfl, -⟩ := M'.surjective y ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨p, hp, hpi, hpo⟩ : ∃ p, p ∉ keep ∧ p ≠ i₀ ∧ B.owner (p, false) = M.index x := by
      by_cases hx : M.index x = r
      · rw [hx]; exact htwo
      · obtain ⟨p, hp, hpo⟩ := hB.hasSelf (M.index x)
        exact ⟨p, hp, fun h' => hx (by rw [← hpo, h', hr]), hpo⟩
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq
      (fun h' : p.castSucc = i₀.castSucc => hpi (Fin.castSucc_injective k h'))
    refine ⟨i, fun h' => hp ((hk p).1 (hi ▸ (Finset.mem_filter.1 h').2)), ?_⟩
    rw [hG.owner_succAbove, hi]
    exact hclass _ _ ((h.index_owner p false).trans hpo)
  · obtain ⟨x, -, rfl, -⟩ := M'.surjective y ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨z, hz⟩ := hm x
    exact ⟨_, (hG.marked_iff x z).1 hz⟩

end IsSplit

end Blocks

end SkeinStructure.Guts

end
