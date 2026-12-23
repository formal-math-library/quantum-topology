/-
The axis drawing of a two-cut.
-/
import Canon.Lemmas.StandardForms.TuraevGenusZero.AxisDrawing
import Canon.Lemmas.StandardForms.TuraevGenusZero.Drawing.Pieces

/-!
# The axis drawing of a two-cut

The paths glued from the two swept sides of a two-cut, read in the real plane, draw the code with
one side in a rectangle and the two boundary arcs on the axis.

* `StandardForms.TuraevGenusZero.CutPieces.isDrawing`: the glued paths are a drawing.
* `StandardForms.TuraevGenusZero.IsTwoCut.exists_isAxisDrawing`: every two-cut has such a drawing.
-/

open Diagram Diagram.Realization
open Diagram.PD (segPoint)

namespace StandardForms.TuraevGenusZero

namespace CutPieces

variable {D : PD} {S : D.Crossing → Bool} {p q : D.Dart} (g : CutPieces D S p q)

/-- The glued path of a dart, in the real plane. -/
def realPath (d : D.Dart) : List (ℝ × ℝ) := (g.full d).map realPoint

/-- The end of a dart in the glued drawing: the placed end in the drawing of its side. -/
theorem headI_realPath {d : D.Dart} {B : ℤ × ℤ} (h : (g.full d).head? = some B) :
    (g.realPath d).headI = realPoint B :=
  headI_map_realPoint h

/-- The diagonal of a crossing of `S`. -/
theorem diagonal_true {e : D.Dart} (h : S e.1 = true) :
    ∃ B T, (g.pathS e).head? = some B ∧ (g.pathS (D.opp e)).head? = some T ∧
      (g.realPath e).headI = realPoint (place 1 (-1, -(g.HS + 1)) B) ∧
      (g.realPath (D.opp e)).headI = realPoint (place 1 (-1, -(g.HS + 1)) T) := by
  obtain ⟨B, hB, hB'⟩ := g.head_full_true h
  obtain ⟨T, hT, hT'⟩ := g.head_full_true (d := D.opp e) h
  exact ⟨B, T, hB, hT, g.headI_realPath hB', g.headI_realPath hT'⟩

/-- The diagonal of another crossing. -/
theorem diagonal_false {e : D.Dart} (h : S e.1 = false) :
    ∃ B T, (g.pathT e).head? = some B ∧ (g.pathT (D.opp e)).head? = some T ∧
      (g.realPath e).headI = realPoint (place (-1) (1, g.top + g.HT) B) ∧
      (g.realPath (D.opp e)).headI = realPoint (place (-1) (1, g.top + g.HT) T) := by
  obtain ⟨B, hB, hB'⟩ := g.head_full_false h
  obtain ⟨T, hT, hT'⟩ := g.head_full_false (d := D.opp e) h
  exact ⟨B, T, hB, hT, g.headI_realPath hB', g.headI_realPath hT'⟩

/-- The levels of a diagonal of `S`. -/
theorem snd_diagonal_true {e : D.Dart} (h : S e.1 = true) {B T : ℤ × ℤ}
    (hB : (g.pathS e).head? = some B) (hT : (g.pathS (D.opp e)).head? = some T) :
    (place 1 (-1, -(g.HS + 1)) B).2 ≤ -1 ∧ (place 1 (-1, -(g.HS + 1)) T).2 ≤ -1 ∧
      ((place 1 (-1, -(g.HS + 1)) B).2 ≠ -1 ∨ (place 1 (-1, -(g.HS + 1)) T).2 ≠ -1) := by
  have h1 := g.drawS.level_le _ _ (List.mem_of_mem_head? hB)
  have h2 := g.drawS.level_le _ _ (List.mem_of_mem_head? hT)
  have h3 := snd_heads g.drawS (c := e.1) (by simp [h]) (j := e.2) hB hT
  simp only [place]
  omega

/-- The levels of a diagonal of the other side. -/
theorem snd_diagonal_false {e : D.Dart} (h : S e.1 = false) {B T : ℤ × ℤ}
    (hB : (g.pathT e).head? = some B) (hT : (g.pathT (D.opp e)).head? = some T) :
    g.top ≤ (place (-1) (1, g.top + g.HT) B).2 ∧ g.top ≤ (place (-1) (1, g.top + g.HT) T).2 ∧
      ((place (-1) (1, g.top + g.HT) B).2 ≠ g.top ∨
        (place (-1) (1, g.top + g.HT) T).2 ≠ g.top) := by
  have h1 := g.drawT.level_le _ _ (List.mem_of_mem_head? hB)
  have h2 := g.drawT.level_le _ _ (List.mem_of_mem_head? hT)
  have h3 := snd_heads g.drawT (c := e.1) (by simp [h]) (j := e.2) hB hT
  simp only [place]
  omega

/-- **The glued paths draw the code.** -/
theorem isDrawing : D.IsDrawing g.realPath := by
  have hlen : ∀ d : D.Dart, (g.realPath d).length = (g.full d).length := fun d => List.length_map _
  have hget : ∀ (d : D.Dart) (r : ℕ) (hr : r < (g.realPath d).length),
      (g.realPath d)[r] = realPoint ((g.full d)[r]'(by rwa [hlen] at hr)) :=
    fun d r hr => List.getElem_map _
  have hlen' : ∀ d : D.Dart, (g.full (D.edge d)).length = (g.full d).length := fun d => by
    rw [g.full_edge, List.length_reverse]
  have hrev : ∀ (d : D.Dart) (r : ℕ) (hr : r < (g.full (D.edge d)).length),
      (g.full (D.edge d))[r] = (g.full d)[(g.full d).length - 1 - r]'(by
        rw [hlen'] at hr; omega) := by
    intro d r hr
    rw [List.getElem_of_eq (g.full_edge d), List.getElem_reverse]
  have h1 := g.six_le_top
  refine ⟨fun d => ?_, fun d => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]
    exact g.two_le_length_full d
  · exact (congrArg (List.map realPoint) (g.full_edge d)).trans List.map_reverse
  · cases hc : S c
    · refine (parallelogram_place g.drawT (a := (1, g.top + g.HT)) (c := c) (Or.inr rfl)
        (by simp [hc])
        (fun j => (g.realPath (c, j)).headI) fun j P hP => ?_).1
      obtain ⟨B, hB, hB'⟩ := g.head_full_false (d := ((c, j) : D.Dart)) hc
      obtain rfl := Option.some.inj (hP.symm.trans hB)
      exact g.headI_realPath hB'
    · refine (parallelogram_place g.drawS (a := (-1, -(g.HS + 1))) (c := c) (Or.inl rfl)
        (by simp [hc])
        (fun j => (g.realPath (c, j)).headI) fun j P hP => ?_).1
      obtain ⟨B, hB, hB'⟩ := g.head_full_true (d := ((c, j) : D.Dart)) hc
      obtain rfl := Option.some.inj (hP.symm.trans hB)
      exact g.headI_realPath hB'
  · cases hc : S c
    · refine (parallelogram_place g.drawT (a := (1, g.top + g.HT)) (c := c) (Or.inr rfl)
        (by simp [hc])
        (fun j => (g.realPath (c, j)).headI) fun j P hP => ?_).2
      obtain ⟨B, hB, hB'⟩ := g.head_full_false (d := ((c, j) : D.Dart)) hc
      obtain rfl := Option.some.inj (hP.symm.trans hB)
      exact g.headI_realPath hB'
    · refine (parallelogram_place g.drawS (a := (-1, -(g.HS + 1))) (c := c) (Or.inl rfl)
        (by simp [hc])
        (fun j => (g.realPath (c, j)).headI) fun j P hP => ?_).2
      obtain ⟨B, hB, hB'⟩ := g.head_full_true (d := ((c, j) : D.Dart)) hc
      obtain rfl := Option.some.inj (hP.symm.trans hB)
      exact g.headI_realPath hB'
  · intro d d' r r' hr hr' heq
    rw [hget, hget] at heq
    have hPP := realPoint_injective heq
    rw [hlen] at hr hr' ⊢
    rcases g.mem_inj_full (d := d) (d' := d') (List.getElem_mem _)
        (by rw [hPP]; exact List.getElem_mem _) with rfl | rfl
    · exact Or.inl ⟨rfl, ((g.nodup_full d').getElem_inj_iff.1 hPP).symm⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [hrev] at hPP
      have := (g.nodup_full d).getElem_inj_iff.1 hPP
      rw [hlen'] at hr'
      omega
  · intro d d' r r' hr hr' t t' ht ht' heq
    rw [hget, hget, hget, hget] at heq
    rw [hlen] at hr hr' ⊢
    rcases g.meet_full (pair_infix_getElem _ r hr) (pair_infix_getElem _ r' hr') ht ht' heq with
      ⟨e1, e2⟩ | ⟨e1, e2⟩ | e
    · rcases g.mem_inj_full (d := d) (d' := d') (List.getElem_mem _)
          (by rw [e1]; exact List.getElem_mem _) with rfl | rfl
      · exact Or.inl ⟨rfl, ((g.nodup_full d').getElem_inj_iff.1 e1).symm⟩
      · exfalso
        rw [hrev] at e1 e2
        have a := (g.nodup_full d).getElem_inj_iff.1 e1
        have b := (g.nodup_full d).getElem_inj_iff.1 e2
        rw [hlen'] at hr'
        omega
    · rcases g.mem_inj_full (d := d) (d' := d') (List.getElem_mem _)
          (by rw [e1]; exact List.getElem_mem _) with rfl | rfl
      · exfalso
        have a := (g.nodup_full d').getElem_inj_iff.1 e1
        have b := (g.nodup_full d').getElem_inj_iff.1 e2
        omega
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        rw [hrev] at e1
        have a := (g.nodup_full d).getElem_inj_iff.1 e1
        rw [hlen'] at hr'
        omega
    · exact Or.inr (Or.inr e)
  · intro d r hr e t t' ht ht' heq
    rw [hget, hget] at heq
    rw [hlen] at hr
    have hi := pair_infix_getElem (g.full d) r hr
    cases he : S e.1
    · obtain ⟨B, T, hB, hT, eB, eT⟩ := g.diagonal_false he
      obtain ⟨b1, b2, b3⟩ := g.snd_diagonal_false he hB hT
      rw [eB, eT] at heq
      rcases g.classify hi with ⟨x, a⟩ | ⟨x, a⟩ | a
      · obtain ⟨a1, a2, a3⟩ := g.inS_segment a
        exact ends_of_snd_le a1 a2 (by omega) (by omega) a3 (by omega) ht ht' heq
      · exact meet_seg_diagonal_place g.drawT (by norm_num) a (c := e.1) (by simp [he]) (j := e.2)
          hB hT ht ht' heq
      · obtain ⟨-, -, -, a1, a2, a3⟩ := g.inChain_segment a
        exact ends_of_snd_le a1 a2 b1 b2 a3 b3 ht ht' heq
    · obtain ⟨B, T, hB, hT, eB, eT⟩ := g.diagonal_true he
      obtain ⟨b1, b2, b3⟩ := g.snd_diagonal_true he hB hT
      rw [eB, eT] at heq
      rcases g.classify hi with ⟨x, a⟩ | ⟨x, a⟩ | a
      · exact meet_seg_diagonal_place g.drawS one_ne_zero a (c := e.1) (by simp [he]) (j := e.2)
          hB hT ht ht' heq
      · obtain ⟨a1, a2, a3⟩ := g.inT_segment a
        exact (ends_of_snd_le b1 b2 (by omega) (by omega) b3 (by omega) ht' ht heq.symm).symm
      · obtain ⟨a1, a2, a3, -⟩ := g.inChain_segment a
        exact (ends_of_snd_le b1 b2 a1 a2 b3 a3 ht' ht heq.symm).symm
  · intro e e' t t' ht ht' heq
    by_cases hcc : e'.1 = e.1
    · exact Or.inl hcc
    refine Or.inr ?_
    cases he : S e.1 <;> cases he' : S e'.1
    · obtain ⟨B, T, hB, hT, eB, eT⟩ := g.diagonal_false he
      obtain ⟨B', T', hB', hT', eB', eT'⟩ := g.diagonal_false he'
      rw [eB, eT, eB', eT'] at heq
      exact meet_diagonals_place g.drawT (by norm_num) (c := e.1) (c' := e'.1) (by simp [he])
        (by simp [he']) (Ne.symm hcc) (j := e.2) (j' := e'.2) hB hT hB' hT' ht ht' heq
    · obtain ⟨B, T, hB, hT, eB, eT⟩ := g.diagonal_false he
      obtain ⟨B', T', hB', hT', eB', eT'⟩ := g.diagonal_true he'
      obtain ⟨a1, a2, a3⟩ := g.snd_diagonal_false he hB hT
      obtain ⟨b1, b2, b3⟩ := g.snd_diagonal_true he' hB' hT'
      rw [eB, eT, eB', eT'] at heq
      exact (ends_of_snd_le b1 b2 (by omega) (by omega) b3 (by omega) ht' ht heq.symm).symm
    · obtain ⟨B, T, hB, hT, eB, eT⟩ := g.diagonal_true he
      obtain ⟨B', T', hB', hT', eB', eT'⟩ := g.diagonal_false he'
      obtain ⟨a1, a2, a3⟩ := g.snd_diagonal_true he hB hT
      obtain ⟨b1, b2, b3⟩ := g.snd_diagonal_false he' hB' hT'
      rw [eB, eT, eB', eT'] at heq
      exact ends_of_snd_le a1 a2 (by omega) (by omega) a3 (by omega) ht ht' heq
    · obtain ⟨B, T, hB, hT, eB, eT⟩ := g.diagonal_true he
      obtain ⟨B', T', hB', hT', eB', eT'⟩ := g.diagonal_true he'
      rw [eB, eT, eB', eT'] at heq
      exact meet_diagonals_place g.drawS one_ne_zero (c := e.1) (c' := e'.1) (by simp [he])
        (by simp [he']) (Ne.symm hcc) (j := e.2) (j' := e'.2) hB hT hB' hT' ht ht' heq

/-- The placed side `S` is in the rectangle. -/
theorem inRect_of_mem {d : D.Dart} {P : ℤ × ℤ} (h : P ∈ g.inS d) :
    InRect g.K g.R (realPoint P) := by
  obtain ⟨-, h1, h2⟩ := g.mem_inS h
  simp only [InRect, realPoint]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A segment above twice the height of the rectangle is far from it. -/
theorem outRect_of_le {P Q : ℤ × ℤ} (hP : g.top - 1 ≤ P.2) (hQ : g.top - 1 ≤ Q.2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    OutRect g.K g.R (segPoint (realPoint P) (realPoint Q) t) := by
  have hP' : (2 * g.R : ℝ) + 1 ≤ (realPoint P).2 := by
    have : 2 * g.R + 1 ≤ P.2 := by unfold top at hP; omega
    simp only [realPoint]
    exact_mod_cast this
  have hQ' : (2 * g.R : ℝ) + 1 ≤ (realPoint Q).2 := by
    have : 2 * g.R + 1 ≤ Q.2 := by unfold top at hQ; omega
    simp only [realPoint]
    exact_mod_cast this
  right
  have h := le_segPoint_snd ht hP' hQ'
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The segments of the glued paths run inside, far outside, or on the axis. -/
theorem segment_kind {P Q : ℤ × ℤ}
    (h : (∃ x, [P, Q] <:+: g.inS x) ∨ (∃ x, [P, Q] <:+: g.inT x) ∨ g.InChain P Q) :
    (InRect g.K g.R (realPoint P) ∧ InRect g.K g.R (realPoint Q)) ∨
      (∀ t ∈ Set.Icc (0 : ℝ) 1, OutRect g.K g.R (segPoint (realPoint P) (realPoint Q) t)) ∨
      (P.2 = 0 ∧ Q.2 = 0) := by
  have hY := g.six_le_top
  have hK := g.two_le_K
  rcases h with ⟨x, h⟩ | ⟨x, h⟩ | ⟨σ, hσ, h⟩
  · obtain ⟨hP, hQ⟩ := pair_infix_mem h
    exact Or.inl ⟨g.inRect_of_mem hP, g.inRect_of_mem hQ⟩
  · obtain ⟨hP, hQ⟩ := pair_infix_mem h
    have := g.mem_inT hP
    have := g.mem_inT hQ
    exact Or.inr (Or.inl fun t ht => g.outRect_of_le (by omega) (by omega) ht)
  have hσ' : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  have key : ∀ P Q : ℤ × ℤ, [P, Q] <:+: g.chain σ →
      (InRect g.K g.R (realPoint P) ∧ InRect g.K g.R (realPoint Q)) ∨
        (∀ t ∈ Set.Icc (0 : ℝ) 1, OutRect g.K g.R (segPoint (realPoint P) (realPoint Q) t)) ∨
        (P.2 = 0 ∧ Q.2 = 0) := by
    intro P Q h
    rcases g.infix_chain h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl fun t ht =>
        g.outRect_of_le (by simp only; omega) (by simp only; omega) ht)
    · exact Or.inr (Or.inl fun t ht =>
        g.outRect_of_le (by simp only; omega) (by simp only; omega) ht)
    · refine Or.inr (Or.inl fun t _ => Or.inl ?_)
      simp only [segPoint, realPoint, sub_self, mul_zero, add_zero, Int.cast_mul, abs_mul, hσ',
        Int.cast_add, Int.cast_ofNat, one_mul]
      have : (0 : ℝ) ≤ (g.K : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ g.K)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · left
      have h1 : (1 : ℝ) < g.K := by exact_mod_cast (by omega : (1 : ℤ) < g.K)
      have h2 : (1 : ℝ) < g.R := by
        exact_mod_cast (by have := g.two_le_R; omega : (1 : ℤ) < g.R)
      simp only [InRect, realPoint, hσ', Int.cast_zero, abs_zero, Int.cast_neg, Int.cast_one,
        abs_neg, abs_one]
      exact ⟨⟨h1, by linarith⟩, h1, h2⟩
  rcases h with h | h
  · exact key P Q h
  · rcases key Q P h with ⟨a, b⟩ | a | ⟨a, b⟩
    · exact Or.inl ⟨b, a⟩
    · refine Or.inr (Or.inl fun t ht => ?_)
      rw [segPoint_comm]
      exact a (1 - t) (flip_mem_Icc ht)
    · exact Or.inr (Or.inr ⟨b, a⟩)

/-- A point on the axis is neither end of a glued path. -/
theorem head_snd_ne_zero {d : D.Dart} {P : ℤ × ℤ} (h : (g.full d).head? = some P) :
    P.2 ≠ 0 := by
  have hY := g.six_le_top
  cases hd : S d.1
  · obtain ⟨B, hB, hB'⟩ := g.head_full_false hd
    obtain rfl := Option.some.inj (h.symm.trans hB')
    have := g.drawT.level_le d B (List.mem_of_mem_head? hB)
    simp only [place]
    omega
  · obtain ⟨B, hB, hB'⟩ := g.head_full_true hd
    obtain rfl := Option.some.inj (h.symm.trans hB')
    have := g.drawS.level_le d B (List.mem_of_mem_head? hB)
    simp only [place]
    omega

/-- **The glued paths form an axis drawing.** -/
theorem isAxisDrawing : IsAxisDrawing D S g.realPath g.K g.R := by
  have hlen : ∀ d : D.Dart, (g.realPath d).length = (g.full d).length := fun d => List.length_map _
  have hget : ∀ (d : D.Dart) (r : ℕ) (hr : r < (g.realPath d).length),
      (g.realPath d)[r] = realPoint ((g.full d)[r]'(by rwa [hlen] at hr)) :=
    fun d r hr => List.getElem_map _
  have hK := g.two_le_K
  have hY := g.six_le_top
  refine ⟨g.isDrawing, by exact_mod_cast (by omega : (0 : ℤ) < g.K),
    by exact_mod_cast (by have := g.two_le_R; omega : (1 : ℤ) < g.R),
    fun d hd => ?_, fun d hd => ?_, fun d r hr => ?_, fun d r hr => ?_⟩
  · obtain ⟨B, hB, hB'⟩ := g.head_full_true hd
    rw [g.headI_realPath hB']
    exact g.inRect_of_mem (d := d) (List.mem_map_of_mem (List.mem_of_mem_head? hB))
  · obtain ⟨B, hB, hB'⟩ := g.head_full_false hd
    rw [g.headI_realPath hB']
    have := g.drawT.level_le d B (List.mem_of_mem_head? hB)
    have hint : 2 * g.R < (place (-1) (1, g.top + g.HT) B).2 := by
      simp only [place, top]
      omega
    simp only [realPoint]
    exact_mod_cast hint
  · rw [hget]
    rw [hlen] at hr
    obtain ⟨P, hP⟩ : ∃ P, P = (g.full d)[r] := ⟨_, rfl⟩
    have hm : P ∈ g.full d := hP ▸ List.getElem_mem _
    rw [← hP]
    rcases g.mem_full hm with a | a | a | a
    · exact Or.inl (g.inRect_of_mem a)
    · have := g.mem_inT a
      refine Or.inr ?_
      simpa [segPoint] using g.outRect_of_le (P := P) (Q := P) (by omega) (by omega)
        (t := 0) ⟨le_rfl, zero_le_one⟩
    all_goals
      have key : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ P ∈ g.middle σ,
          InRect g.K g.R (realPoint P) ∨ OutRect g.K g.R (realPoint P) := by
        intro σ hσ P hP
        have hσ' : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
        have h1 : (1 : ℝ) < g.K := by exact_mod_cast (by omega : (1 : ℤ) < g.K)
        have h2 : (2 : ℝ) ≤ g.R := by exact_mod_cast g.two_le_R
        simp only [middle, List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl
        · refine Or.inr (Or.inr ?_)
          simp only [realPoint, top, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
            Int.cast_one]
          rw [abs_of_nonneg (by linarith)]
          linarith
        · refine Or.inr (Or.inl ?_)
          simp only [realPoint, Int.cast_mul, abs_mul, hσ', Int.cast_add, Int.cast_ofNat, one_mul]
          rw [abs_of_nonneg (by linarith)]
          linarith
        · refine Or.inr (Or.inl ?_)
          simp only [realPoint, Int.cast_mul, abs_mul, hσ', Int.cast_add, Int.cast_ofNat, one_mul]
          rw [abs_of_nonneg (by linarith)]
          linarith
        · refine Or.inl ?_
          simp only [InRect, realPoint, hσ', Int.cast_zero, abs_zero]
          exact ⟨h1, by linarith⟩
      rcases (g.mem_connect a).1 with ⟨-, m⟩ | ⟨-, m⟩
      · exact key (-1) (Or.inr rfl) P m
      · exact key 1 (Or.inl rfl) P m
  · rw [hget, hget]
    have hl' := hlen d
    rw [hlen] at hr
    rcases g.segment_kind (g.classify (pair_infix_getElem (g.full d) r hr)) with a | a | ⟨a, b⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
      · refine Nat.pos_of_ne_zero fun h0 => ?_
        subst h0
        exact g.head_snd_ne_zero (List.head?_eq_getElem?.trans (List.getElem?_eq_getElem _)) a
      · by_contra hcon
        rw [hl'] at hcon
        have hl : (g.full (D.edge d)).head? = some ((g.full d)[r + 1]) := by
          rw [g.full_edge, List.head?_reverse, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega)]
          congr 2
          omega
        exact g.head_snd_ne_zero hl b
      · simp [realPoint, a]
      · simp [realPoint, b]

end CutPieces

/-- **Every two-cut has an axis drawing.** -/
theorem IsTwoCut.exists_isAxisDrawing {D : PD} {S : D.Crossing → Bool} {p q : D.Dart}
    (h : IsTwoCut D S p q) : ∃ path K R, IsAxisDrawing D S path K R := by
  obtain ⟨HS, pathS, cornerS, turnS, hS⟩ :=
    h.sweepable.exists_isStateDrawing D.edge_edge D.edge_ne h.isState
  obtain ⟨HT, pathT, cornerT, turnT, hT⟩ :=
    h.compl.sweepable.exists_isStateDrawing D.edge_edge D.edge_ne h.compl.isState
  obtain ⟨B, hB⟩ : ∃ B, B = (Finset.univ.biUnion fun d : D.Dart =>
      ((pathS d).map (place 1 (-1, -(HS + 1)))).toFinset).sup
      fun P => max P.1.natAbs P.2.natAbs := ⟨_, rfl⟩
  have hbound : ∀ d, ∀ P ∈ (pathS d).map (place 1 (-1, -(HS + 1))),
      |P.1| < (B : ℤ) + 2 ∧ |P.2| < (B : ℤ) + 2 := by
    intro d P hP
    have h1 : max P.1.natAbs P.2.natAbs ≤ B := by
      rw [hB]
      exact Finset.le_sup (f := fun P : ℤ × ℤ => max P.1.natAbs P.2.natAbs)
        (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ d, List.mem_toFinset.2 hP⟩)
    constructor <;> rw [abs_lt] <;> constructor <;> omega
  exact ⟨_, _, _, (CutPieces.mk h HS pathS cornerS turnS hS HT pathT cornerT turnT hT
    ((B : ℤ) + 2) ((B : ℤ) + 2) (by omega) (by omega) hbound).isAxisDrawing⟩

end StandardForms.TuraevGenusZero
