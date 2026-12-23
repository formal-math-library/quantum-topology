/-
A naming for a summand of normal coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellPieces
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Naming

/-!
# Namings for a summand

A summand `y` of compatible coordinates `x` names cells in its numbers: the pieces of a type, the
arcs at a corner and, from one chosen end, the points of an edge that come first.

## Main results

* `NormalSurfaces.Haken.exists_naming`: a naming with the pieces of `y`.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x y : τ × Fin 10 → ℕ}

/-- The numbers below `m` are `m` among the numbers below `n`. -/
theorem count_decide_lt {n m : ℕ} (h : m ≤ n) :
    Nat.count (fun i => decide (i < m) = true) n = m := by
  induction n generalizing m with
  | zero => simp [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Nat.count_iff_forall.2 fun i hi => decide_eq_true hi
    · rw [Nat.count_succ, ih (Nat.lt_succ_iff.1 h), if_neg (by simp; omega), add_zero]

/-- A summand has no more arcs. -/
theorem arcSum_mono (hle : y ≤ x) (f : τ × Fin 4) (b : Fin 4) : arcSum y f b ≤ arcSum x f b :=
  Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (hle _)

/-- A summand has no more points. -/
theorem edgeCount_mono (hle : y ≤ x) (o : OrientedEdge τ) : edgeCount y o ≤ edgeCount x o :=
  Nat.add_le_add (arcSum_mono hle _ _) (arcSum_mono hle _ _)

/-- The name of the piece of a flag: it comes among the first `y`. -/
noncomputable def pieceName (hc : IsCompatible x) (y : τ × Fin 10 → ℕ) (φ : CellFlag x) : Bool :=
  decide ((φ.pieceOf hc).2.2 < y ((φ.pieceOf hc).1, (φ.pieceOf hc).2.1))

/-- The pieces named at a corner are the arcs of `y` there. -/
theorem count_cornerStack_pieceName (hc : IsCompatible x) (hle : y ≤ x) (t : τ) {a b e : Fin 4}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    Nat.count (fun i => cornerStack (pieceName hc y) t hab hae hbe i = true)
      (arcSum x (t, a) b) = arcSum y (t, a) b := by
  classical
  have key : arcSum y (t, a) b = ((Finset.univ.filter fun k : Fin 10 => arcNumber k a b = 1).sigma
      fun k => Finset.range (y (t, k))).card := by
    rw [Finset.card_sigma, arcSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := arcNumber_le_one k a b
    split_ifs with hk
    · simp [hk]
    · simp [show arcNumber k a b = 0 by omega]
  rw [key, Nat.count_eq_card_filter_range]
  refine (Finset.card_bij (fun p _ => pieceLayer x t p.1 p.2 b) ?_ ?_ ?_).symm
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hp ⊢
    have harc : IsPieceArc x (t, k, j) a b (pieceLayer x t k j b) :=
      ⟨hp.2.trans_le (hle _), hp.1, rfl⟩
    refine ⟨harc.lt_arcSum, ?_⟩
    rw [cornerStack, dif_pos harc.lt_arcSum, pieceName]
    rw [← CellFlag.eq_pieceOf hc (⟨t, a, b, e, _, hab, hae, hbe, harc.lt_arcSum⟩ : CellFlag x)
      (p := (t, k, j)) rfl harc]
    exact decide_eq_true hp.2
  · rintro ⟨k, j⟩ hp ⟨l, i⟩ hq h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hp hq
    have := hc.isPieceArc_inj (p := (t, k, j)) (q := (t, l, i)) (a := a) (b := b)
      ⟨hp.2.trans_le (hle _), hp.1, rfl⟩ ⟨hq.2.trans_le (hle _), hq.1, h.symm⟩ rfl
    simp only [Prod.mk.injEq, true_and] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hi, hm⟩ := hi
    rw [cornerStack, dif_pos hi, pieceName, decide_eq_true_eq] at hm
    set φ : CellFlag x := ⟨t, a, b, e, i, hab, hae, hbe, hi⟩
    obtain ⟨ht, -, hk, hl⟩ := φ.pieceOf_spec hc
    refine ⟨⟨(φ.pieceOf hc).2.1, (φ.pieceOf hc).2.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      rw [show (φ.pieceOf hc).1 = t from ht] at hm
      exact ⟨hk, hm⟩
    · exact (congrArg (fun u => pieceLayer x u _ _ b) ht.symm).trans hl

variable (g : TetrahedralGluing τ)

/-- A choice of one end for every edge of a gluing without reversed edge. -/
theorem exists_edge_direction [Finite τ] (hrev : g.HasNoReversedEdge) :
    ∃ P : g.EdgeClass → Bool, ∀ o, P (g.edgeClass o.reverse) = !P (g.edgeClass o) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin g.EdgeClass
  refine ⟨fun C => decide (e C < e (g.reverseClass C)), fun o => ?_⟩
  have hne : e (g.edgeClass o.reverse) ≠ e (g.edgeClass o) := fun h => by
    obtain ⟨⟨t, a, b⟩, hab⟩ := o
    exact hrev t a b hab (Subtype.ext_iff.1 (e.injective h)).symm
  have h₁ : g.reverseClass (g.edgeClass o) = g.edgeClass o.reverse := g.reverseClass_edgeClass o
  have h₂ : g.reverseClass (g.edgeClass o.reverse) = g.edgeClass o :=
    g.reverseClass_edgeClass o.reverse
  simp only [h₁, h₂]
  rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.le]

/-- **Every summand has a naming.** -/
theorem exists_naming [Finite τ] (hrev : g.HasNoReversedEdge) (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) (hle : y ≤ x) :
    ∃ N : Naming g hx, N.piece = pieceName hc y := by
  obtain ⟨P, hP⟩ := exists_edge_direction g hrev
  let marked : OrientedEdge τ → ℕ → Bool := fun o i =>
    if P (g.edgeClass o) then decide (i < edgeCount y o)
    else decide (oppositeIndex (edgeCount x o) i < edgeCount y o)
  have hmr : ∀ o i, i < edgeCount x o →
      marked o.reverse (oppositeIndex (edgeCount x o) i) = marked o i := fun o i hi => by
    simp only [marked, hP, edgeCount_reverse, (oppositeIndex_lt hi).2]
    cases P (g.edgeClass o) <;> simp
  let point : CellFlag x → Bool := fun φ => marked φ.edge φ.index
  have hpoint : ∀ o c hca hcb i hi, point (flagAt x o c hca hcb i hi) = marked o i := by
    intro o c hca hcb i hi
    by_cases h : i < arcSum x (o.1.1, c) o.1.2.1
    · exact congrArg point (flagAt_of_lt o c hca hcb i hi h)
    · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb i hi h
      exact (congrArg point e).trans (hmr o i hi)
  let arc : CellFlag x → Bool := fun φ =>
    decide (φ.index < arcSum y (φ.tetrahedron, φ.face) φ.corner)
  have hcorner : ∀ t (a b e : Fin 4) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e),
      Nat.count (fun i => cornerStack arc t hab hae hbe i = true) (arcSum x (t, a) b) =
        arcSum y (t, a) b := fun t a b e hab hae hbe => by
    rw [count_congr (v := fun i => decide (i < arcSum y (t, a) b))
      fun i hi => cornerStack_eq arc hab hae hbe hi]
    exact count_decide_lt (arcSum_mono hle _ _)
  refine ⟨{
    piece := pieceName hc y
    arc := arc
    point := point
    piece_endFlip := fun φ => by
      unfold pieceName
      rw [show φ.endFlip.pieceOf hc = φ.pieceOf hc from (φ.endPerm_pieceOf hc).1]
    piece_sideFlip := fun φ => by
      unfold pieceName
      rw [show φ.sideFlip.pieceOf hc = φ.pieceOf hc from (φ.sidePerm_pieceOf hc hoct).1]
    arc_endFlip := fun φ => rfl
    arc_sheetFlip := fun φ => by
      show decide (_ < arcSum y (g.partner (φ.tetrahedron, φ.face))
        (g.vertexMap (φ.tetrahedron, φ.face) φ.corner)) = decide _
      rw [← hy]
      rfl
    point_sideFlip := fun φ => hpoint φ.edge _ _ _ φ.index φ.index_lt_edgeCount
    point_sheetFlip := fun φ => by
      show marked _ φ.index = marked _ φ.index
      simp only [marked, g.edgeClass_sheetFlip hx, g.edgeCount_eq_of_edgeClass_eq hx
        (g.edgeClass_sheetFlip hx φ), g.edgeCount_eq_of_edgeClass_eq hy
        (g.edgeClass_sheetFlip hx φ)]
    balance_corner := fun t a b e hab hae hbe =>
      (count_cornerStack_pieceName hc hle t hab hae hbe).trans (hcorner t a b e hab hae hbe).symm
    balance_edge := fun o c hca hcb => ?_ }, rfl⟩
  rw [count_edgeStack, hcorner, hcorner, ← edgeCount_eq y o hca hcb,
    count_congr (u := edgeStack point o c hca hcb) (v := marked o) fun i hi => by
      rw [edgeStack, dif_pos hi]
      exact hpoint o c hca hcb i hi]
  by_cases hPo : P (g.edgeClass o) = true
  · simp only [marked, hPo, if_true]
    exact (count_decide_lt (edgeCount_mono hle o)).symm
  · simp only [marked, hPo, if_false, Bool.false_eq_true]
    have h := count_reverseStack (u := fun i => decide (i < edgeCount y o))
      (le_refl (edgeCount x o))
    rw [Nat.sub_self, Nat.count_zero, add_zero, count_decide_lt (edgeCount_mono hle o)] at h
    exact h.symm

end NormalSurfaces.Haken
