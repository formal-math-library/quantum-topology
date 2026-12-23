import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Pieces

/-!
# The frontier arcs of the pieces of a frame

The part of the frontier of a quarter under a piece of a run consists of a segment of the circle
with possibly segments of the two neighbours at its ends. In the frame these are intervals of the
coordinates, and pieces of the quarter cannot interleave with them.

## Main definitions

* `Canon.Necklace.Frame.edge`: such an arc.

## Main results

* `Canon.Necklace.Frame.edge_subset`: it lies in the frontier of the quarter.
* `Canon.Necklace.Frame.mem_edge_diff`: its points other than the ends.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {N : Necklace F n}

/-- Away from the vertices a middle point of a band is on its circle only. -/
theorem IsCircleBand.eq_of_mem_core {e : ℝ × ℝ → F} {i k : ZMod n} (he : N.IsCircleBand e i)
    {x : ℝ} (hx : Real.sin (2 * π * x) ≠ 0) (h : e (x, 0) ∈ N.core k) : k = i := by
  obtain ⟨ε, η, m, hε, -, he⟩ := he
  rw [he, mul_zero, N.mem_band_iff] at h
  rcases h with ⟨-, h⟩ | ⟨⟨p, hp⟩, -⟩ | ⟨⟨p, hp⟩, -⟩
  · exact h
  · exact absurd ((sin_flip_eq_zero_iff hε m).1 (sin_two_pi_mul_eq_zero_iff.2 ⟨p, .inl hp⟩)) hx
  · exact absurd ((sin_flip_eq_zero_iff hε m).1 (sin_two_pi_mul_eq_zero_iff.2 ⟨p, .inr hp⟩)) hx

/-- Away from its vertices a circle has no vertex. -/
theorem IsCircleBand.ne_vertex {e : ℝ × ℝ → F} {i : ZMod n} (he : N.IsCircleBand e i) {x : ℝ}
    (hx : Real.sin (2 * π * x) ≠ 0) (l : ZMod n) : e (x, 0) ≠ N.vertex l := fun h => by
  have h1 := he.eq_of_mem_core hx (k := l) (h ▸ ⟨1 / 2, rfl⟩)
  have h2 := he.eq_of_mem_core hx (k := l + 1) (h ▸ ⟨0, (N.band_half l).symm⟩)
  have := congrArg N.plane (h2.trans h1.symm)
  rw [N.plane_add_one] at this
  exact Bool.not_ne_self _ this

namespace Frame

variable {i : ZMod n} (Φ : N.Frame i)

omit [T2Space F] in
/-- The two neighbours differ. -/
theorem nbr_ne : Φ.nbr false ≠ Φ.nbr true := fun h => by
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    rcases Φ.nbr_eq with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h
    · push_cast; linear_combination -h
    · push_cast; linear_combination h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have := N.four_le
  omega

omit [T2Space F] in
/-- An arc starts at the vertex to the left of its piece. -/
theorem arc_even_zero (j : ℕ) :
    Φ.arc (decide (Even j)) (0, 0) = Φ.band (((j : ℝ) - 1) / 2, 0) := by
  have hb := Φ.isCircleBand.isAnnularBand
  rw [Φ.arc_zero]
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := j.even_or_odd
  · rw [show ((((k + k : ℕ) : ℝ)) - 1) / 2 = 1 / 2 + ((k - 1 : ℤ) : ℝ) by push_cast; ring,
      hb.apply_add_int]
    simp
  · rw [show ((((2 * k + 1 : ℕ) : ℝ)) - 1) / 2 = 0 + ((k : ℤ) : ℝ) by push_cast; ring,
      hb.apply_add_int]
    simp [Nat.not_even_iff_odd.2 ⟨k, rfl⟩]

/-- The arc `edge j lo hi sl sr` of the frontier under the piece `j`: the segment of the circle
over `[lo, hi]` and the segments of length `sl` and `sr` of the arcs at its ends, which are absent
if these numbers are negative. -/
def edge (j : ℕ) (lo hi sl sr : ℝ) : Set F :=
  (fun x => Φ.band (x, 0)) '' Icc lo hi ∪ (fun s => Φ.arc (decide (Even j)) (s, 0)) '' Icc 0 sl ∪
    (fun s => Φ.arc (decide (Even (j + 1))) (s, 0)) '' Icc 0 sr

/-- The left end of an edge. -/
def edgeLeft (j : ℕ) (lo sl : ℝ) : F :=
  if sl < 0 then Φ.band (lo, 0) else Φ.arc (decide (Even j)) (sl, 0)

/-- The right end of an edge. -/
def edgeRight (j : ℕ) (hi sr : ℝ) : F :=
  if sr < 0 then Φ.band (hi, 0) else Φ.arc (decide (Even (j + 1))) (sr, 0)

/-- The middle line over a half turn is in the closed quarter of the piece, not in the open one. -/
theorem band_mem_closedQuarter {j : ℕ} {x : ℝ}
    (hx : x ∈ Icc (((j : ℝ) - 1) / 2) ((j : ℝ) / 2)) :
    Φ.band (x, 0) ∈ N.closedQuarter (Φ.piece j) \ N.quarter (Φ.piece j) := by
  refine ⟨?_, fun h => N.notMem_graph_of_mem_quarter h
    ((Φ.isCircleBand.mem_graph_iff x 0).2 (.inl rfl))⟩
  have hS : Ioo (((j : ℝ) - 1) / 2) ((j : ℝ) / 2) ×ˢ Ioi (0 : ℝ) ⊆
      Φ.band ⁻¹' N.closedQuarter (Φ.piece j) := fun q hq =>
    N.quarter_subset_closedQuarter _ (Φ.band_mem_piece hq.1 hq.2)
  refine ((N.isClosed_closedQuarter _).preimage
    Φ.isCircleBand.isAnnularBand.contMDiff.continuous).closure_subset_iff.2 hS ?_
  rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioi]
  exact ⟨hx, mem_Ici.2 le_rfl⟩

omit [T2Space F] in
/-- The first half of an arc is in the closed quarters on both sides of it, not in the open
ones. -/
theorem arc_mem_closedQuarter (j : ℕ) (b : Bool) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 2)) :
    Φ.arc b (s, 0) ∈ N.closedQuarter (Φ.piece j) \ N.quarter (Φ.piece j) := by
  have hcore : Φ.arc b (s, 0) ∈ N.core (Φ.nbr b) := (Φ.isCircleBand_arc b).apply_mem_core s
  refine ⟨?_, fun h => N.notMem_graph_of_mem_quarter h (mem_iUnion.2 ⟨_, hcore⟩)⟩
  have h0 : N.height (!N.plane i) (Φ.arc b (s, 0)) = 0 := by
    rw [← Φ.plane_nbr b]
    exact N.height_eq_zero hcore
  have h1 : 0 ≤ (bif Φ.above then 1 else -1) * N.height (N.plane i) (Φ.arc b (s, 0)) := by
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [Φ.arc_zero, N.height_eq_zero (Φ.isCircleBand.apply_mem_core _), mul_zero]
    have := Φ.side_arc b s ⟨hs0, hs.2⟩
    cases ha : Φ.above <;> simp only [ha, side, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
      at this <;> simp only [cond_true, cond_false] <;> linarith
  cases hp : N.plane i <;> simp only [hp, Bool.not_false, Bool.not_true] at h0 h1 <;>
    simp only [closedQuarter, piece, hp, sides, cond_true, cond_false, mem_ofPred_eq, h0,
      mul_zero, le_refl, and_true, true_and] <;> exact h1

/-- An edge lies in the frontier of the quarter of its piece. -/
theorem edge_subset {j : ℕ} {lo hi sl sr : ℝ} (hlo : ((j : ℝ) - 1) / 2 ≤ lo)
    (hhi : hi ≤ (j : ℝ) / 2) (hsl : sl < 1 / 2) (hsr : sr < 1 / 2) :
    Φ.edge j lo hi sl sr ⊆ N.closedQuarter (Φ.piece j) \ N.quarter (Φ.piece j) := by
  rintro z ((⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
  · exact Φ.band_mem_closedQuarter ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  · exact Φ.arc_mem_closedQuarter j _ ⟨hs.1, hs.2.trans_lt hsl⟩
  · exact Φ.arc_mem_closedQuarter j _ ⟨hs.1, hs.2.trans_lt hsr⟩

omit [T2Space F] in
/-- An edge is preconnected. -/
theorem isPreconnected_edge {j : ℕ} {lo hi sl sr : ℝ} (hle : lo ≤ hi)
    (hl : sl < 0 ∨ lo = ((j : ℝ) - 1) / 2) (hr : sr < 0 ∨ hi = (j : ℝ) / 2) :
    IsPreconnected (Φ.edge j lo hi sl sr) := by
  have hbc : IsPreconnected ((fun x => Φ.band (x, 0)) '' Icc lo hi) :=
    isPreconnected_Icc.image _
      (Φ.isCircleBand.isAnnularBand.contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hac : ∀ b r, IsPreconnected ((fun s => Φ.arc b (s, 0)) '' Icc 0 r) := fun b r =>
    isPreconnected_Icc.image _
      ((Φ.isCircleBand_arc b).isAnnularBand.contMDiff.continuous.comp (by fun_prop)).continuousOn
  have e₀ := Φ.arc_even_zero (j + 1)
  rw [show (((j + 1 : ℕ) : ℝ) - 1) / 2 = (j : ℝ) / 2 by push_cast; ring] at e₀
  rcases lt_or_ge sl 0 with h | h <;> rcases lt_or_ge sr 0 with h' | h'
  · simpa [edge, Icc_eq_empty h.not_ge, Icc_eq_empty h'.not_ge] using hbc
  · rw [edge, Icc_eq_empty h.not_ge, image_empty, union_empty]
    exact hbc.union (Φ.band (hi, 0)) ⟨hi, ⟨hle, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, h'⟩, by
      rw [hr.resolve_left h'.not_gt]; exact e₀⟩ (hac _ _)
  · rw [edge, Icc_eq_empty h'.not_ge, image_empty, union_empty]
    exact hbc.union (Φ.band (lo, 0)) ⟨lo, ⟨le_rfl, hle⟩, rfl⟩ ⟨0, ⟨le_rfl, h⟩, by
      rw [hl.resolve_left h.not_gt]; exact Φ.arc_even_zero j⟩ (hac _ _)
  · rw [edge]
    have h1 := hbc.union (Φ.band (lo, 0)) (show Φ.band (lo, 0) ∈
      (fun x => Φ.band (x, 0)) '' Icc lo hi from ⟨lo, ⟨le_rfl, hle⟩, rfl⟩) (show Φ.band (lo, 0) ∈
      (fun s => Φ.arc (decide (Even j)) (s, 0)) '' Icc 0 sl from ⟨0, ⟨le_rfl, h⟩, by
        rw [hl.resolve_left h.not_gt]; exact Φ.arc_even_zero j⟩) (hac _ _)
    exact h1.union (Φ.band (hi, 0)) (.inl ⟨hi, ⟨hle, le_rfl⟩, rfl⟩)
      (show Φ.band (hi, 0) ∈ (fun s => Φ.arc (decide (Even (j + 1))) (s, 0)) '' Icc 0 sr from
        ⟨0, ⟨le_rfl, h'⟩, by rw [hr.resolve_left h'.not_gt]; exact e₀⟩) (hac _ _)

/-- Off its ends an edge is the open segment of the circle with the half open segments of the
arcs, and this set is preconnected. -/
theorem mem_edge_diff {j : ℕ} {lo hi sl sr : ℝ} (hlo : ((j : ℝ) - 1) / 2 ≤ lo) (hle : lo < hi)
    (hhi : hi ≤ (j : ℝ) / 2) (hl : sl < 0 ∨ sl ∈ Ioo 0 (1 / 2) ∧ lo = ((j : ℝ) - 1) / 2)
    (hr : sr < 0 ∨ sr ∈ Ioo 0 (1 / 2) ∧ hi = (j : ℝ) / 2) :
    (∀ z, z ∈ Φ.edge j lo hi sl sr \ {Φ.edgeLeft j lo sl, Φ.edgeRight j hi sr} ↔
      (∃ x ∈ Icc lo hi, (sl < 0 → lo < x) ∧ (sr < 0 → x < hi) ∧ z = Φ.band (x, 0)) ∨
      (∃ s ∈ Ico 0 sl, z = Φ.arc (decide (Even j)) (s, 0)) ∨
      ∃ s ∈ Ico 0 sr, z = Φ.arc (decide (Even (j + 1))) (s, 0)) ∧
    IsPreconnected (Φ.edge j lo hi sl sr \ {Φ.edgeLeft j lo sl, Φ.edgeRight j hi sr}) := by
  set B := fun x : ℝ => Φ.band (x, 0)
  set L := fun s : ℝ => Φ.arc (decide (Even j)) (s, 0)
  set R := fun s : ℝ => Φ.arc (decide (Even (j + 1))) (s, 0)
  set I : Set ℝ := {x | x ∈ Icc lo hi ∧ (sl < 0 → lo < x) ∧ (sr < 0 → x < hi)}
  set S : Set F := B '' I ∪ L '' Ico 0 sl ∪ R '' Ico 0 sr
  have hL0 : L 0 = B (((j : ℝ) - 1) / 2) := Φ.arc_even_zero j
  have hR0 : R 0 = B ((j : ℝ) / 2) := by
    show Φ.arc _ (0, 0) = _
    rw [Φ.arc_even_zero]
    show Φ.band _ = Φ.band _
    congr 2
    push_cast; ring
  have hinjB : ∀ {x y : ℝ}, x ∈ Icc lo hi → y ∈ Icc lo hi → B x = B y → x = y := by
    intro x y hx hy e
    obtain ⟨-, k, hk⟩ := Φ.isCircleBand.isAnnularBand.injective_mod (x, 0) (y, 0) e
    simp only at hk
    have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    rw [← Int.cast_abs] at this
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa [hk0, eq_comm] using hk
  have hinjA : ∀ {b : Bool} {s r : ℝ}, s ∈ Ico (0 : ℝ) (1 / 2) → r ∈ Ico (0 : ℝ) (1 / 2) →
      Φ.arc b (s, 0) = Φ.arc b (r, 0) → s = r := by
    intro b s r hs hr e
    obtain ⟨-, k, hk⟩ := (Φ.isCircleBand_arc b).isAnnularBand.injective_mod (s, 0) (r, 0) e
    simp only at hk
    have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.1, hs.2, hr.1, hr.2],
      by linarith [hs.1, hs.2, hr.1, hr.2]⟩
    rw [← Int.cast_abs] at this
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa [hk0, eq_comm] using hk
  have hne : ∀ {b : Bool} {s x : ℝ}, s ∈ Ioo (0 : ℝ) (1 / 2) → Φ.arc b (s, 0) ≠ Φ.band (x, 0) := by
    intro b s x hs e
    have hsin : Real.sin (2 * π * s) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [hs.1, Real.pi_pos]) (by nlinarith [hs.2, Real.pi_pos])).ne'
    have h := (Φ.isCircleBand_arc b).eq_of_mem_core hsin (e ▸ Φ.isCircleBand.apply_mem_core x)
    have := congrArg N.plane h
    rw [Φ.plane_nbr] at this
    exact Bool.not_ne_self _ this.symm
  have hne' : ∀ {s r : ℝ}, s ∈ Ioo (0 : ℝ) (1 / 2) → r ∈ Ico (0 : ℝ) (1 / 2) →
      ∀ b, Φ.arc b (s, 0) ≠ Φ.arc (!b) (r, 0) := by
    intro s r hs hr b e
    rcases hr.1.eq_or_lt with rfl | hr0
    · rw [Φ.arc_zero] at e
      exact hne hs e
    have hsin : Real.sin (2 * π * r) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [hr.2, Real.pi_pos])).ne'
    have h := (Φ.isCircleBand_arc (!b)).eq_of_mem_core hsin
      (e ▸ (Φ.isCircleBand_arc b).apply_mem_core s)
    cases b <;> first | exact Φ.nbr_ne h | exact Φ.nbr_ne h.symm
  have hpar : decide (Even (j + 1)) = !decide (Even j) := by
    rw [← decide_not, decide_eq_decide, Nat.even_add_one]
  have key : Φ.edge j lo hi sl sr \ {Φ.edgeLeft j lo sl, Φ.edgeRight j hi sr} = S := by
    ext z
    simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨(⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩, h1, h2⟩
      · refine .inl (.inl ⟨x, ⟨hx, fun h => hx.1.lt_of_ne fun e => h1 ?_,
          fun h => hx.2.lt_of_ne fun e => h2 ?_⟩, rfl⟩)
        · simp [edgeLeft, h, e]
        · simp [edgeRight, h, e]
      · refine .inl (.inr ⟨s, ⟨hs.1, hs.2.lt_of_ne fun e => h1 ?_⟩, rfl⟩)
        simp [edgeLeft, not_lt.2 (hs.1.trans hs.2), e]
      · refine .inr ⟨s, ⟨hs.1, hs.2.lt_of_ne fun e => h2 ?_⟩, rfl⟩
        simp [edgeRight, not_lt.2 (hs.1.trans hs.2), e]
    · have hlom : lo ∈ Icc lo hi := ⟨le_rfl, hle.le⟩
      have him : hi ∈ Icc lo hi := ⟨hle.le, le_rfl⟩
      rintro ((⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
      · refine ⟨.inl (.inl ⟨x, hx.1, rfl⟩), ?_, ?_⟩
        · rcases hl with h | ⟨h, -⟩
          · simp only [edgeLeft, if_pos h]
            exact fun e => (hx.2.1 h).ne' (hinjB hx.1 hlom e)
          · simp only [edgeLeft, if_neg h.1.not_gt]
            exact fun e => hne h e.symm
        · rcases hr with h | ⟨h, -⟩
          · simp only [edgeRight, if_pos h]
            exact fun e => (hx.2.2 h).ne (hinjB hx.1 him e)
          · simp only [edgeRight, if_neg h.1.not_gt]
            exact fun e => hne h e.symm
      · obtain ⟨h, hlo'⟩ := hl.resolve_left (not_lt.2 (hs.1.trans hs.2.le))
        have hs' : s ∈ Ico (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans h.2⟩
        refine ⟨.inl (.inr ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩), ?_, ?_⟩
        · simp only [edgeLeft, if_neg h.1.not_gt]
          exact fun e => hs.2.ne (hinjA hs' (Ioo_subset_Ico_self h) e)
        · rcases hr with h' | ⟨h', -⟩
          · simp only [edgeRight, if_pos h']
            rcases hs.1.eq_or_lt with rfl | hs0
            · exact fun e => hle.ne (hinjB hlom him (hlo' ▸ hL0.symm.trans e))
            · exact hne ⟨hs0, hs'.2⟩
          · simp only [edgeRight, if_neg h'.1.not_gt, hpar]
            intro e
            exact hne' h' hs' (!decide (Even j)) (by rw [Bool.not_not]; exact e.symm)
      · obtain ⟨h, hhi'⟩ := hr.resolve_left (not_lt.2 (hs.1.trans hs.2.le))
        have hs' : s ∈ Ico (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans h.2⟩
        refine ⟨.inr ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, ?_, ?_⟩
        · rcases hl with h' | ⟨h', -⟩
          · simp only [edgeLeft, if_pos h']
            rcases hs.1.eq_or_lt with rfl | hs0
            · exact fun e => hle.ne' (hinjB him hlom (hhi' ▸ hR0.symm.trans e))
            · exact hne ⟨hs0, hs'.2⟩
          · simp only [edgeLeft, if_neg h'.1.not_gt]
            exact fun e => hne' h' hs' (decide (Even j)) (e.symm.trans (by simp only [R, hpar]))
        · simp only [edgeRight, if_neg h.1.not_gt]
          exact fun e => hs.2.ne (hinjA hs' (Ioo_subset_Ico_self h) e)
  rw [key]
  refine ⟨fun z => ?_, ?_⟩
  · simp only [S, I, mem_union, mem_image, mem_ofPred_eq, eq_comm (b := z), or_assoc]
    simp [B, L, R, and_assoc]
  have hI : IsPreconnected I := OrdConnected.isPreconnected ⟨fun x hx y hy z hz =>
    ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, fun h => (hx.2.1 h).trans_le hz.1,
      fun h => hz.2.trans_lt (hy.2.2 h)⟩⟩
  have hBI : IsPreconnected (B '' I) := hI.image _
    (Φ.isCircleBand.isAnnularBand.contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hac : ∀ b r, IsPreconnected ((fun s => Φ.arc b (s, 0)) '' Ico 0 r) := fun b r =>
    isPreconnected_Ico.image _
      ((Φ.isCircleBand_arc b).isAnnularBand.contMDiff.continuous.comp (by fun_prop)).continuousOn
  have h1 : IsPreconnected (B '' I ∪ L '' Ico 0 sl) := by
    rcases lt_or_ge 0 sl with h | h
    · obtain ⟨-, e⟩ := hl.resolve_left h.not_gt
      exact hBI.union _ ⟨lo, ⟨⟨le_rfl, hle.le⟩, fun h' => absurd h' h.not_gt, fun _ => hle⟩, rfl⟩
        ⟨0, ⟨le_rfl, h⟩, e ▸ hL0⟩ (hac _ _)
    · simpa [Ico_eq_empty h.not_gt] using hBI
  rcases lt_or_ge 0 sr with h | h
  · obtain ⟨-, e⟩ := hr.resolve_left h.not_gt
    exact h1.union _ (.inl ⟨hi, ⟨⟨hle.le, le_rfl⟩, fun _ => hle, fun h' => absurd h' h.not_gt⟩,
      rfl⟩) ⟨0, ⟨le_rfl, h⟩, e ▸ hR0⟩ (hac _ _)
  · simpa [S, Ico_eq_empty h.not_gt] using h1

end Frame

end Canon.Necklace

end
