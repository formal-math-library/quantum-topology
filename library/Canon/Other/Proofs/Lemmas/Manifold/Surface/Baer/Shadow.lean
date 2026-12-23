import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.FrameArcs

/-!
# The shadow of a run

The shadow of a run in a frame is the segment of the circle between its ends with the segments of
the arcs below its other crossings. A piece of the curve which enters the quarter of a piece of
the run through the shadow leaves it through the shadow.

## Main definitions

* `Canon.Necklace.Frame.IsShadow`: the coordinates of a run.

## Main results

* `Canon.Necklace.IsPosition.exists_piece`: a crossing starts a piece in each quarter next to it.
* `Canon.Necklace.Frame.IsShadow.classify`: a piece entering the shadow stays in it.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n}

/-- The sides of a quarter may be given in either order. -/
theorem sides_not (b u v : Bool) : sides (!b) v u = sides b u v := by cases b <;> rfl

namespace IsPosition

variable {P : Set F} {β : SimpleClosedCurve (𝓡 2) F} (hβ : N.IsPosition P β)
include hβ

/-- After a meeting there is a next one within a period. -/
theorem exists_next {τ : ℝ} (hτ : β τ ∈ N.graph) :
    ∃ τ' > τ, β τ' ∈ N.graph ∧ ∀ s ∈ Ioo τ τ', β s ∉ N.graph := by
  have hfin : (Ioc τ (τ + 1) ∩ N.events β).Finite :=
    (hβ.finite_events τ (τ + 1)).subset (inter_subset_inter_left _ Ioc_subset_Icc_self)
  obtain ⟨τ', ⟨h1, h2⟩, hmin⟩ := hfin.exists_minimal
    ⟨τ + 1, ⟨by linarith, le_rfl⟩, by
      show β (τ + 1) ∈ N.graph
      rw [β.periodic]; exact hτ⟩
  exact ⟨τ', h1.1, h2, fun s hs hm => hs.2.not_ge
    (hmin ⟨⟨hs.1, hs.2.le.trans h1.2⟩, hm⟩ hs.2.le)⟩

/-- Before a meeting there is a previous one within a period. -/
theorem exists_prev {τ : ℝ} (hτ : β τ ∈ N.graph) :
    ∃ τ' < τ, β τ' ∈ N.graph ∧ ∀ s ∈ Ioo τ' τ, β s ∉ N.graph := by
  have hfin : (Ico (τ - 1) τ ∩ N.events β).Finite :=
    (hβ.finite_events (τ - 1) τ).subset (inter_subset_inter_left _ Ico_subset_Icc_self)
  obtain ⟨τ', ⟨h1, h2⟩, hmax⟩ := hfin.exists_maximal
    ⟨τ - 1, ⟨le_rfl, by linarith⟩, by
      show β (τ - 1) ∈ N.graph
      rw [β.periodic.sub_eq]; exact hτ⟩
  exact ⟨τ', h1.2, h2, fun s hs hm => hs.1.not_ge
    (hmax ⟨⟨h1.1.trans hs.1.le, hs.2⟩, hm⟩ hs.1.le)⟩

/-- A crossing starts a piece in each of the two quarters next to it. -/
theorem exists_piece {τ : ℝ} {j : ZMod n} (hc : N.IsCrossing β τ j) (hτ : β τ ∈ N.graph)
    (w : Bool) :
    ∃ τ', N.IsPiece β (sides (!N.plane j) (N.side (!N.plane j) (β τ)) w) τ τ' := by
  have hcont := β.contMDiff_toFun.continuous
  obtain ⟨a, ha, ha1, ha2⟩ := hβ.exists_prev hτ
  obtain ⟨b, hb, hb1, hb2⟩ := hβ.exists_next hτ
  obtain ⟨u, hu⟩ := exists_mapsTo_quarter hcont ha2
  obtain ⟨v, hv⟩ := exists_mapsTo_quarter hcont hb2
  obtain ⟨e1, e2, e3⟩ := hc.side_eq ha hb hu hv
  by_cases hw : u (N.plane j) = w
  · refine ⟨a, ha.ne', hτ, ha1, fun s hs => ?_⟩
    rw [uIoo_of_gt ha] at hs
    refine N.mem_quarter_sides (ha2 s hs) ?_ ?_
    · rw [hu s hs, e1]
    · rw [Bool.not_not, hu s hs, hw]
  · refine ⟨b, hb.ne, hτ, hb1, fun s hs => ?_⟩
    rw [uIoo_of_lt hb] at hs
    refine N.mem_quarter_sides (hb2 s hs) ?_ ?_
    · rw [hv s hs, e2]
    · rw [Bool.not_not, hv s hs, e3]
      cases hu' : u (N.plane j) <;> cases w <;> simp_all

end IsPosition

/-- A meeting off the vertices with a circle is a crossing of it. -/
theorem IsPosition.isCrossing_of_mem [T2Space F] {J : Set (ZMod n)}
    {β : SimpleClosedCurve (𝓡 2) F} (hβ : N.IsPosition (N.cores J) β)
    (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k) {τ : ℝ} {k : ZMod n}
    (hk : β τ ∈ N.core k) (hv : ∀ l, β τ ≠ N.vertex l) : N.IsCrossing β τ k := by
  obtain ⟨j, hj⟩ := hβ.crossing τ (mem_iUnion.2 ⟨k, hk⟩) fun hm =>
    (hP τ hm).elim fun l hl => hv l hl
  rwa [hj.mem_core_iff.1 hk]

namespace Frame

variable {i : ZMod n} (Φ : N.Frame i)

/-- A run with the coordinates of its ends and of its other crossings, from left to right. -/
structure IsShadow (β : ℝ → F) (l m : ℕ) (t : ℕ → ℝ) (a b : ℝ) (s : ℕ → ℝ) : Prop where
  isRun : Φ.IsRun β l m t
  mem_a : a ∈ Ioo (((l : ℝ) - 1) / 2) ((l : ℝ) / 2)
  eq_a : β (t 0) = Φ.band (a, 0)
  mem_b : b ∈ Ioo ((((l + m : ℕ) : ℝ) - 1) / 2) (((l + m : ℕ) : ℝ) / 2)
  eq_b : β (t (m + 1)) = Φ.band (b, 0)
  lt : a < b
  mem_s : ∀ k, 1 ≤ k → k ≤ m → s k ∈ Ioo (0 : ℝ) (1 / 2)
  eq_s : ∀ k, 1 ≤ k → k ≤ m → β (t k) = Φ.arc (decide (Even (l + k))) (s k, 0)

variable [T2Space F]

omit [T2Space F] in
/-- A middle point off the vertices lies in the half turn of some piece, whose quarters are next
to it. -/
theorem side_band_axis {j : ℕ} {x : ℝ} (hx : x ∈ Ioo (((j : ℝ) - 1) / 2) ((j : ℝ) / 2)) :
    sides (!N.plane i) (N.side (!N.plane i) (Φ.band (x, 0))) Φ.above = Φ.piece j := by
  obtain ⟨h0, hi⟩ := Frame.sin_neg_iff hx
  rw [Φ.side_other _ _ h0, sides_not, piece]
  simp only [hi]

omit [T2Space F] in
/-- A point of the first half of an arc is next to the pieces on both sides. -/
theorem side_arc_axis (j : ℕ) {b : Bool} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    sides (!N.plane (Φ.nbr b)) (N.side (!N.plane (Φ.nbr b)) (Φ.arc b (r, 0)))
      (bif decide (Even j) then Φ.other else !Φ.other) = Φ.piece j := by
  rw [Φ.plane_nbr, Bool.not_not, Φ.side_arc b r hr, piece]

variable {Φ} {β : SimpleClosedCurve (𝓡 2) F} {l m : ℕ} {t : ℕ → ℝ} {a b : ℝ} {s : ℕ → ℝ}
  {J : Set (ZMod n)} (h : Φ.IsShadow β l m t a b s) (hβ : N.IsPosition (N.cores J) β)
  (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k)
include h

/-- The first crossing is one of the circle. -/
theorem IsShadow.crossing_first : N.IsCrossing β (t 0) i := by
  obtain ⟨j, hj⟩ := h.isRun.isCrossing 0 (Nat.zero_le _)
  rwa [← hj.mem_core_iff.1 (h.eq_a ▸ Φ.isCircleBand.apply_mem_core a)] at hj

/-- So is the last. -/
theorem IsShadow.crossing_last : N.IsCrossing β (t (m + 1)) i := by
  obtain ⟨j, hj⟩ := h.isRun.isCrossing (m + 1) le_rfl
  rwa [← hj.mem_core_iff.1 (h.eq_b ▸ Φ.isCircleBand.apply_mem_core b)] at hj

/-- The others are crossings of the neighbours. -/
theorem IsShadow.crossing_middle {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    N.IsCrossing β (t k) (Φ.nbr (decide (Even (l + k)))) := by
  obtain ⟨j, hj⟩ := h.isRun.isCrossing k (by omega)
  rwa [← hj.mem_core_iff.1 (h.eq_s k hk1 hkm ▸ (Φ.isCircleBand_arc _).apply_mem_core _)] at hj

/-- The pieces of the run. -/
theorem IsShadow.isPiece {k : ℕ} (hk : k ≤ m) :
    N.IsPiece β (Φ.piece (l + k)) (t k) (t (k + 1)) := by
  have hmem : ∀ k ≤ m + 1, β (t k) ∈ N.graph := fun k hk => by
    obtain ⟨j, hj⟩ := h.isRun.isCrossing k hk
    exact mem_iUnion.2 ⟨j, hj.mem_core_iff.2 rfl⟩
  exact ⟨h.isRun.ne k hk, hmem k (by omega), hmem (k + 1) (by omega), h.isRun.mapsTo k hk⟩

omit [T2Space F] in
/-- The edge under a piece of a run leads from one end of the piece to the other. -/
theorem IsShadow.exists_edge {k : ℕ} (hk : k ≤ m) : ∃ lo hi sl sr : ℝ,
    lo = (if k = 0 then a else (((l + k : ℕ) : ℝ) - 1) / 2) ∧
    hi = (if k = m then b else ((l + k : ℕ) : ℝ) / 2) ∧
    sl = (if k = 0 then -1 else s k) ∧ sr = (if k = m then -1 else s (k + 1)) ∧
    ((((l + k : ℕ) : ℝ) - 1) / 2 ≤ lo ∧ lo < hi ∧ hi ≤ ((l + k : ℕ) : ℝ) / 2) ∧
    (sl < 0 ∨ sl ∈ Ioo 0 (1 / 2) ∧ lo = (((l + k : ℕ) : ℝ) - 1) / 2) ∧
    (sr < 0 ∨ sr ∈ Ioo 0 (1 / 2) ∧ hi = ((l + k : ℕ) : ℝ) / 2) ∧
    Φ.edgeLeft (l + k) lo sl = β (t k) ∧ Φ.edgeRight (l + k) hi sr = β (t (k + 1)) := by
  set lo : ℝ := if k = 0 then a else (((l + k : ℕ) : ℝ) - 1) / 2 with hlo
  set hi : ℝ := if k = m then b else ((l + k : ℕ) : ℝ) / 2 with hhi
  set sl : ℝ := if k = 0 then -1 else s k with hsl
  set sr : ℝ := if k = m then -1 else s (k + 1) with hsr
  have ha := h.mem_a
  have hb := h.mem_b
  have hlol : (((l + k : ℕ) : ℝ) - 1) / 2 ≤ lo := by
    rw [hlo]; split_ifs with e
    · subst e; simpa using ha.1.le
    · exact le_rfl
  have hhir : hi ≤ ((l + k : ℕ) : ℝ) / 2 := by
    rw [hhi]; split_ifs with e
    · subst e; exact hb.2.le
    · exact le_rfl
  have hlt : lo < hi := by
    rw [hlo, hhi]; split_ifs with e e' e'
    · exact h.lt
    · subst e; simpa using ha.2
    · subst e'; exact hb.1
    · linarith
  have hl : sl < 0 ∨ sl ∈ Ioo 0 (1 / 2) ∧ lo = (((l + k : ℕ) : ℝ) - 1) / 2 := by
    rcases eq_or_ne k 0 with e | e
    · exact .inl (by rw [hsl, if_pos e]; norm_num)
    · exact .inr ⟨by rw [hsl, if_neg e]; exact h.mem_s k (by omega) hk, by rw [hlo, if_neg e]⟩
  have hr : sr < 0 ∨ sr ∈ Ioo 0 (1 / 2) ∧ hi = ((l + k : ℕ) : ℝ) / 2 := by
    rcases eq_or_ne k m with e | e
    · exact .inl (by rw [hsr, if_pos e]; norm_num)
    · exact .inr ⟨by rw [hsr, if_neg e]; exact h.mem_s (k + 1) (by omega) (by omega),
        by rw [hhi, if_neg e]⟩
  have hL : Φ.edgeLeft (l + k) lo sl = β (t k) := by
    rcases eq_or_ne k 0 with e | e
    · subst e; simp [edgeLeft, hsl, hlo, h.eq_a]
    · rw [edgeLeft, hsl, hlo, if_neg e, if_neg e, if_neg (h.mem_s k (by omega) hk).1.not_gt,
        h.eq_s k (by omega) hk]
  have hR : Φ.edgeRight (l + k) hi sr = β (t (k + 1)) := by
    rcases eq_or_ne k m with e | e
    · subst e; simp [edgeRight, hsr, hhi, h.eq_b]
    · rw [edgeRight, hsr, hhi, if_neg e, if_neg e,
        if_neg (h.mem_s (k + 1) (by omega) (by omega)).1.not_gt,
        h.eq_s (k + 1) (by omega) (by omega), add_assoc]
  exact ⟨lo, hi, sl, sr, hlo, hhi, hsl, hsr, ⟨hlol, hlt, hhir⟩, hl, hr, hL, hR⟩

include hβ hP

/-- The curve avoids the vertices under a run. -/
theorem IsShadow.vertex_notMem {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Φ.band ((((l + k : ℕ) : ℝ) - 1) / 2, 0) ∉ range β := by
  rintro ⟨τ, hτ⟩
  have h1 : β τ ∈ N.core i := hτ ▸ Φ.isCircleBand.apply_mem_core _
  have h2 : β τ ∈ N.core (Φ.nbr (decide (Even (l + k)))) := by
    rw [hτ, ← Φ.arc_even_zero]
    exact (Φ.isCircleBand_arc _).apply_mem_core 0
  by_cases hm : β τ ∈ N.cores J
  · obtain ⟨j, hj, hjm⟩ := mem_iUnion₂.1 hm
    have hnot : ∀ {k τ'}, N.IsCrossing β τ' k → k ∉ J := fun hc hk' =>
      hc.notMem_cores hP (mem_iUnion₂.2 ⟨_, hk', hc.mem_core_iff.2 rfl⟩)
    rcases eq_or_ne (N.plane j) (N.plane i) with e | e
    · refine hnot h.crossing_first (?_ : i ∈ J)
      rwa [by_contra fun hne => disjoint_left.1 (N.disjoint_of_plane_eq i j hne e.symm) h1 hjm]
    · refine hnot (h.crossing_middle hk1 hkm) (?_ : Φ.nbr _ ∈ J)
      rwa [by_contra fun hne => disjoint_left.1 (N.disjoint_of_plane_eq
        (Φ.nbr (decide (Even (l + k)))) j hne (by rw [Φ.plane_nbr, ← Bool.eq_not.2 e])) h2 hjm]
  · obtain ⟨j, hj⟩ := hβ.crossing τ (mem_iUnion.2 ⟨i, h1⟩) hm
    have := congrArg N.plane ((hj.mem_core_iff.1 h2).trans (hj.mem_core_iff.1 h1).symm)
    rw [Φ.plane_nbr] at this
    exact Bool.not_ne_self _ this

/-- **A piece entering the shadow stays in it.** A piece of the quarter of the piece `k` of the
run which starts inside the shadow ends at a crossing of the circle under the run or at a crossing
of an arc next to it below that of the run. -/
theorem IsShadow.classify {k : ℕ} (hk : k ≤ m) {σ σ' : ℝ}
    (hp : N.IsPiece β (Φ.piece (l + k)) σ σ')
    (hσ : (∃ x ∈ Ioo a b, x ∈ Ioo ((((l + k : ℕ) : ℝ) - 1) / 2) (((l + k : ℕ) : ℝ) / 2) ∧
        β σ = Φ.band (x, 0)) ∨
      (1 ≤ k ∧ ∃ r ∈ Ioo 0 (s k), β σ = Φ.arc (decide (Even (l + k))) (r, 0)) ∨
      (k < m ∧ ∃ r ∈ Ioo 0 (s (k + 1)), β σ = Φ.arc (decide (Even (l + k + 1))) (r, 0))) :
    (∃ x ∈ Ioo a b, x ∈ Ioo ((((l + k : ℕ) : ℝ) - 1) / 2) (((l + k : ℕ) : ℝ) / 2) ∧
        β σ' = Φ.band (x, 0) ∧ N.IsCrossing β σ' i) ∨
      (1 ≤ k ∧ ∃ r ∈ Ioo 0 (s k), β σ' = Φ.arc (decide (Even (l + k))) (r, 0) ∧
        N.IsCrossing β σ' (Φ.nbr (decide (Even (l + k))))) ∨
      (k < m ∧ ∃ r ∈ Ioo 0 (s (k + 1)), β σ' = Φ.arc (decide (Even (l + k + 1))) (r, 0) ∧
        N.IsCrossing β σ' (Φ.nbr (decide (Even (l + k + 1))))) := by
  obtain ⟨lo, hi, sl, sr, hlo, hhi, hsl, hsr, ⟨hlol, hlt, hhir⟩, hl, hr, hL, hR⟩ :=
    h.exists_edge hk
  have hsin : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) (1 / 2) → Real.sin (2 * π * r) ≠ 0 := fun hr =>
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hr.1, Real.pi_pos])
      (by nlinarith [hr.2, Real.pi_pos])).ne'
  have ha := h.mem_a
  have hb := h.mem_b
  obtain ⟨hiff, hpre⟩ := Φ.mem_edge_diff hlol hlt hhir hl hr
  rw [hL, hR] at hiff hpre
  have hA := Φ.edge_subset hlol hhir
    (hl.elim (fun e => e.trans (by norm_num)) fun e => e.1.2)
    (hr.elim (fun e => e.trans (by norm_num)) fun e => e.1.2) (sl := sl) (sr := sr)
  have hAc := Φ.isPreconnected_edge hlt.le (hl.imp_right And.right) (hr.imp_right And.right)
  have h0 : β (t k) ∈ Φ.edge (l + k) lo hi sl sr := by
    rw [← hL, edgeLeft]; split_ifs with e
    · exact .inl (.inl ⟨lo, ⟨le_rfl, hlt.le⟩, rfl⟩)
    · exact .inl (.inr ⟨sl, ⟨not_lt.1 e, le_rfl⟩, rfl⟩)
  have h1 : β (t (k + 1)) ∈ Φ.edge (l + k) lo hi sl sr := by
    rw [← hR, edgeRight]; split_ifs with e
    · exact .inl (.inl ⟨hi, ⟨hlt.le, le_rfl⟩, rfl⟩)
    · exact .inr ⟨sr, ⟨not_lt.1 e, le_rfl⟩, rfl⟩
  have hin : β σ ∈ Φ.edge (l + k) lo hi sl sr \ {β (t k), β (t (k + 1))} := by
    rw [hiff]
    rcases hσ with ⟨x, hx, hxI, e⟩ | ⟨hk1, r, hr', e⟩ | ⟨hkm, r, hr', e⟩
    · refine .inl ⟨x, ⟨?_, ?_⟩, fun hs => ?_, fun hs => ?_, e⟩
      · rw [hlo]; split_ifs
        exacts [hx.1.le, hxI.1.le]
      · rw [hhi]; split_ifs
        exacts [hx.2.le, hxI.2.le]
      · rw [hlo]; split_ifs with e'
        exacts [hx.1, hxI.1]
      · rw [hhi]; split_ifs with e'
        exacts [hx.2, hxI.2]
    · exact .inr (.inl ⟨r, ⟨hr'.1.le, by rw [hsl, if_neg (by omega)]; exact hr'.2⟩, e⟩)
    · exact .inr (.inr ⟨r, ⟨hr'.1.le, by rw [hsr, if_neg hkm.ne]; exact hr'.2⟩, e⟩)
  have hcσ : ∃ j, N.IsCrossing β σ j := by
    rcases hσ with ⟨x, -, hxI, e⟩ | ⟨hk1, r, hr', e⟩ | ⟨hkm, r, hr', e⟩
    · exact ⟨i, hβ.isCrossing_of_mem hP (e ▸ Φ.isCircleBand.apply_mem_core x) fun q =>
        e ▸ Φ.isCircleBand.ne_vertex (Frame.sin_neg_iff hxI).1 q⟩
    · exact ⟨_, hβ.isCrossing_of_mem hP (e ▸ (Φ.isCircleBand_arc _).apply_mem_core r) fun q =>
        e ▸ (Φ.isCircleBand_arc _).ne_vertex
          (hsin ⟨hr'.1, hr'.2.trans (h.mem_s k hk1 hk).2⟩) q⟩
    · exact ⟨_, hβ.isCrossing_of_mem hP (e ▸ (Φ.isCircleBand_arc _).apply_mem_core r) fun q =>
        e ▸ (Φ.isCircleBand_arc _).ne_vertex
          (hsin ⟨hr'.1, hr'.2.trans (h.mem_s (k + 1) (by omega) (by omega)).2⟩) q⟩
  obtain ⟨jσ, hjσ⟩ := hcσ
  obtain ⟨j, hj⟩ := h.isRun.isCrossing k (by omega)
  obtain ⟨j', hj'⟩ := h.isRun.isCrossing (k + 1) (by omega)
  have hout := (h.isPiece hk).mem_of_mem β.periodic β.contMDiff_toFun.continuous β.injective_mod
    hj hj' hp hjσ hA hAc h0 h1 hpre hin
  rw [hiff] at hout
  have hva : ∀ {q}, 1 ≤ q → q ≤ m →
      β σ' ≠ Φ.band ((((l + q : ℕ) : ℝ) - 1) / 2, 0) := fun h1' h2' e =>
    h.vertex_notMem hβ hP h1' h2' ⟨σ', e⟩
  rcases hout with ⟨x, hx, hx0, hx1, e⟩ | ⟨r, hr', e⟩ | ⟨r, hr', e⟩
  · have hxa : a < x ∧ (((l + k : ℕ) : ℝ) - 1) / 2 < x := by
      rcases eq_or_ne k 0 with ek | ek
      · have := hx0 (by rw [hsl, if_pos ek]; norm_num)
        rw [hlo, if_pos ek] at this
        exact ⟨this, by subst ek; simpa using ha.1.trans this⟩
      · have h1' : (((l + k : ℕ) : ℝ) - 1) / 2 ≤ x := hlol.trans hx.1
        have h2' := h1'.lt_of_ne' (fun e' => hva (by omega) hk (e'.symm ▸ e))
        refine ⟨ha.2.trans_le (le_trans ?_ h1'), h2'⟩
        have : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ek
        push_cast; linarith
    have hxb : x < b ∧ x < ((l + k : ℕ) : ℝ) / 2 := by
      rcases eq_or_ne k m with ek | ek
      · have := hx1 (by rw [hsr, if_pos ek]; norm_num)
        rw [hhi, if_pos ek] at this
        exact ⟨this, by subst ek; exact this.trans hb.2⟩
      · have h1' : x ≤ ((l + k : ℕ) : ℝ) / 2 := hx.2.trans hhir
        have h2' := h1'.lt_of_ne (fun e' => hva (q := k + 1) (by omega) (by omega) (by
          rw [e, e']; congr 2; push_cast; ring))
        refine ⟨lt_of_le_of_lt (h1'.trans ?_) hb.1, h2'⟩
        have : ((k : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by
          exact_mod_cast Nat.lt_of_le_of_ne hk ek
        push_cast; linarith
    exact .inl ⟨x, ⟨hxa.1, hxb.1⟩, ⟨hxa.2, hxb.2⟩, e, hβ.isCrossing_of_mem hP
      (e ▸ Φ.isCircleBand.apply_mem_core x) fun q =>
        e ▸ Φ.isCircleBand.ne_vertex (Frame.sin_neg_iff (k := l + k) ⟨hxa.2, hxb.2⟩).1 q⟩
  · have hk1 : k ≠ 0 := fun ek => by rw [hsl, if_pos ek] at hr'; linarith [hr'.1, hr'.2]
    rw [hsl, if_neg hk1] at hr'
    have hr0 : 0 < r := hr'.1.lt_of_ne fun e' => hva (by omega) hk (by
      rw [e, ← e', Φ.arc_even_zero])
    exact .inr (.inl ⟨by omega, r, ⟨hr0, hr'.2⟩, e, hβ.isCrossing_of_mem hP
      (e ▸ (Φ.isCircleBand_arc _).apply_mem_core r) fun q => e ▸ (Φ.isCircleBand_arc _).ne_vertex
        (hsin ⟨hr0, hr'.2.trans (h.mem_s k (by omega) hk).2⟩) q⟩)
  · have hk1 : k ≠ m := fun ek => by rw [hsr, if_pos ek] at hr'; linarith [hr'.1, hr'.2]
    rw [hsr, if_neg hk1] at hr'
    have hr0 : 0 < r := hr'.1.lt_of_ne fun e' => hva (q := k + 1) (by omega) (by omega) (by
      rw [e, ← e', Φ.arc_even_zero]; rfl)
    exact .inr (.inr ⟨by omega, r, ⟨hr0, hr'.2⟩, e, hβ.isCrossing_of_mem hP
      (e ▸ (Φ.isCircleBand_arc _).apply_mem_core r) fun q => e ▸ (Φ.isCircleBand_arc _).ne_vertex
        (hsin ⟨hr0, hr'.2.trans (h.mem_s (k + 1) (by omega) (by omega)).2⟩) q⟩)

end Frame

end Canon.Necklace

end
