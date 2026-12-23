/-
Moves on clockwise edges keep the chord diagram of marked points of a polygonal knot.
-/
import Canon.Lemmas.Braid.PolyAngle
import Canon.Lemmas.PLAlexander.MapVertices
import Canon.Lemmas.Vassiliev.ParamDiagram

/-!
# Marked points of a polygonal knot under moves

A polygonal knot is run through by the path `Braid.polyPath` of period `2π`.  When a new vertex is
put in between the end points of an edge, the points of the knot off the open edge keep their
cyclic order along the path.  Hence the chord diagram of marked points on counterclockwise edges,
read from their parameters, does not change under moves on clockwise edges.

## Main results

* `Braid.exists_polyPath_update`: one new vertex keeps the cyclic order of the parameters of the
  points off the open edge.
* `PolyLink.exists_param_of_negMoves`: a chain of moves on clockwise edges keeps the chord diagram
  of marked points on counterclockwise edges.
-/

open PolyLink Real Set

namespace Braid

variable {n : ℕ}

/-- Shifting the indices of the sequence of points shifts the parameter of the polygon. -/
theorem polyCurve_comp_add (p : ℤ → R3) (k : ℤ) (t : ℝ) :
    polyCurve (fun j => p (j + k)) t = polyCurve p (t + k) := by
  rw [polyCurve, polyCurve, Int.floor_add_intCast, Int.fract_add_intCast,
    show ⌊t⌋ + k + 1 = ⌊t⌋ + 1 + k by ring]

/-- The periodic sequence of the vertices of a rotated list is the shifted sequence. -/
theorem vertexSeq_rotate (l : List R3) (m : ℕ) (j : ℤ) :
    vertexSeq (l.rotate m) j = vertexSeq l (j + m) := by
  by_cases hl : l = []
  · subst hl
    simp [vertexSeq]
  have hl' : l.rotate m ≠ [] := by simpa using hl
  have h0 : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  rw [vertexSeq_eq_getElem hl', vertexSeq_eq_getElem hl, List.getElem_rotate]
  congr 1
  simp only [List.length_rotate]
  have h1 := Int.emod_nonneg j h0.ne'
  have h3 : ((j % (l.length : ℤ)).toNat : ℤ) = j % (l.length : ℤ) := Int.toNat_of_nonneg h1
  have h4 : (((j % (l.length : ℤ)).toNat + m) % l.length : ℕ) =
      ((j + m) % (l.length : ℤ)).toNat := by
    apply Int.ofNat.inj
    have h5 := Int.emod_nonneg (j + m) h0.ne'
    have : (((((j % (l.length : ℤ)).toNat + m) % l.length : ℕ) : ℤ)) =
        (((j + m) % (l.length : ℤ)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg h5, Int.natCast_mod, Int.natCast_add, h3, Int.emod_add_emod]
    exact this
  exact h4

/-- The path of a component of a polygonal link has the period `2π`. -/
theorem polyPath_add_two_pi (P : PolyLink n) (i : Fin n) (t : ℝ) :
    polyPath P i (t + 2 * π) = polyPath P i t := by
  rw [polyPath, polyPath]
  have h : ((P i).length : ℝ) / (2 * π) * (t + 2 * π) =
      (P i).length / (2 * π) * t + (((P i).length : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [h]
  exact polyCurve_add_intCast (fun j => vertexSeq_add_length (P i) j) _

/-- The path of a component of a polygonal link at a representative of the parameter modulo
`2π`. -/
theorem polyPath_toIcoMod (P : PolyLink n) (i : Fin n) (σ t : ℝ) :
    polyPath P i (toIcoMod two_pi_pos σ t) = polyPath P i t := by
  have hper : Function.Periodic (polyPath P i) (2 * π) := polyPath_add_two_pi P i
  rw [← self_sub_toIcoDiv_zsmul]
  exact hper.sub_zsmul_eq _

/-! ### A new vertex between two consecutive vertices -/

/-- After a new vertex is put in behind the first vertex of a list, the vertices at the positions
`1`, …, `N` of the old list are at the positions `2`, …, `N + 1` of the new one. -/
theorem vertexSeq_cons_cons_cons (A C B : R3) (l : List R3) {j : ℤ} (h1 : 1 ≤ j)
    (h2 : j ≤ (l.length + 2 : ℕ)) :
    vertexSeq (A :: C :: B :: l) (j + 1) = vertexSeq (A :: B :: l) j := by
  rcases h2.lt_or_eq with h2 | rfl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, j = ((a + 1 : ℕ) : ℤ) := ⟨(j - 1).toNat, by omega⟩
    have ha : a + 1 < (A :: B :: l).length := by
      simp only [List.length_cons]
      omega
    have ha' : a + 2 < (A :: C :: B :: l).length := by
      simp only [List.length_cons]
      omega
    have hcast : (((a + 1 : ℕ) : ℤ) + 1) = ((a + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [vertexSeq_natCast ha, hcast, vertexSeq_natCast ha']
    simp
  · have e1 : vertexSeq (A :: B :: l) ((l.length + 2 : ℕ) : ℤ) = A := by
      have h := vertexSeq_add_length (A :: B :: l) 0
      simp only [List.length_cons, zero_add] at h
      rw [show ((l.length + 2 : ℕ) : ℤ) = ((l.length + 1 + 1 : ℕ) : ℤ) by rfl, h]
      exact vertexSeq_natCast (l := A :: B :: l) (i := 0) (by simp)
    have e2 : vertexSeq (A :: C :: B :: l) (((l.length + 2 : ℕ) : ℤ) + 1) = A := by
      have h := vertexSeq_add_length (A :: C :: B :: l) 0
      simp only [List.length_cons, zero_add] at h
      rw [show (((l.length + 2 : ℕ) : ℤ) + 1) = ((l.length + 1 + 1 + 1 : ℕ) : ℤ) by
        push_cast; ring, h]
      exact vertexSeq_natCast (l := A :: C :: B :: l) (i := 0) (by simp)
    rw [e1, e2]

/-- After a new vertex is put in behind the first vertex of a list, the part of the polygon from
the second vertex of the old list to its first vertex is run through one unit of the parameter
later. -/
theorem polyCurve_vertexSeq_cons_cons_cons (A C B : R3) (l : List R3) {w : ℝ} (h1 : 1 ≤ w)
    (h2 : w ≤ (l.length + 2 : ℕ)) :
    polyCurve (vertexSeq (A :: C :: B :: l)) (w + 1) = polyCurve (vertexSeq (A :: B :: l)) w := by
  set j : ℤ := min ⌊w⌋ ((l.length + 1 : ℕ) : ℤ) with hj
  have hfl1 : (1 : ℤ) ≤ ⌊w⌋ := Int.le_floor.2 (by simpa using h1)
  have hj1 : 1 ≤ j := le_min hfl1 (by push_cast; omega)
  have hj2 : j ≤ ((l.length + 1 : ℕ) : ℤ) := min_le_right _ _
  have hjw : (j : ℝ) ≤ w := le_trans (Int.cast_le.2 (min_le_left _ _)) (Int.floor_le w)
  have hwj : w ≤ j + 1 := by
    rcases le_total ⌊w⌋ ((l.length + 1 : ℕ) : ℤ) with h | h
    · rw [hj, min_eq_left h]
      exact (Int.lt_floor_add_one w).le
    · rw [hj, min_eq_right h]
      push_cast at h2 ⊢
      linarith
  rw [polyCurve_of_mem _ (j := j) hjw hwj,
    polyCurve_of_mem _ (j := j + 1) (by push_cast; linarith) (by push_cast; linarith),
    vertexSeq_cons_cons_cons A C B l hj1 (by push_cast at hj2 ⊢; omega),
    vertexSeq_cons_cons_cons A C B l (j := j + 1) (by omega) (by push_cast at hj2 ⊢; omega)]
  congr 1
  push_cast
  ring

/-- **One new vertex keeps the cyclic order of the parameters.**  Let a new vertex `C` be put in
between the end points of the edge `A B` of the component `i` of a polygonal link, and let
`u r` be parameters of points of the path of this component that are not interior points of the
edge `A B`. Then the same points have parameters `u' r` on the path of the new component that
come in the same cyclic order: there are cut points `σ`, `σ'` of the circle `ℝ / 2πℤ` such
that the representatives of the `u r` in `[σ, σ + 2π)` are in the order of the representatives
of the `u' r` in `[σ', σ' + 2π)`. -/
theorem exists_polyPath_update {P : PolyLink n} {i : Fin n} {A B : R3} {l : List R3}
    (h : (P i).IsRotated (A :: B :: l)) (C : R3) {ι : Type*} (u : ι → ℝ)
    (hu : ∀ r, polyPath P i (u r) ∉ openSegment ℝ A B) :
    ∃ (u' : ι → ℝ) (σ σ' : ℝ),
      (∀ r, polyPath (Function.update P i (A :: C :: B :: l)) i (u' r) = polyPath P i (u r)) ∧
      ∀ r r', toIcoMod two_pi_pos σ (u r) ≤ toIcoMod two_pi_pos σ (u r') ↔
        toIcoMod two_pi_pos σ' (u' r) ≤ toIcoMod two_pi_pos σ' (u' r') := by
  obtain ⟨m, hm⟩ := h
  set N : ℕ := l.length + 2 with hN
  have hlen : (P i).length = N := by
    have := congrArg List.length hm
    simpa using this
  have hNpos : (0 : ℝ) < N := by
    rw [hN]
    positivity
  have hπ := pi_pos
  -- the path in terms of the rotated list
  have hpath : ∀ t, polyPath P i t =
      polyCurve (vertexSeq (A :: B :: l)) (N / (2 * π) * t - m) := by
    intro t
    have hseq : vertexSeq ((P i).rotate m) = fun j => vertexSeq (P i) (j + m) :=
      funext fun j => vertexSeq_rotate _ _ _
    rw [polyPath, hlen, ← hm, hseq, polyCurve_comp_add]
    congr 1
    push_cast
    ring
  have hpath' : ∀ t, polyPath (Function.update P i (A :: C :: B :: l)) i t =
      polyCurve (vertexSeq (A :: C :: B :: l)) ((N + 1) / (2 * π) * t) := by
    intro t
    rw [polyPath, Function.update_self]
    congr 3
    simp only [List.length_cons, hN]
    push_cast
    ring
  have hvN : vertexSeq (A :: B :: l) (N : ℤ) = A := by
    have h := vertexSeq_add_length (A :: B :: l) 0
    simp only [List.length_cons, zero_add] at h
    rw [hN, show ((l.length + 2 : ℕ) : ℤ) = ((l.length + 1 + 1 : ℕ) : ℤ) by rfl, h]
    exact vertexSeq_natCast (l := A :: B :: l) (i := 0) (by simp)
  have hvN1 : vertexSeq (A :: B :: l) ((N : ℤ) + 1) = B := by
    have h := vertexSeq_add_length (A :: B :: l) 1
    simp only [List.length_cons] at h
    rw [hN, show (((l.length + 2 : ℕ) : ℤ) + 1) = 1 + ((l.length + 1 + 1 : ℕ) : ℤ) by
      push_cast; ring, h]
    exact vertexSeq_natCast (l := A :: B :: l) (i := 1) (by simp)
  -- the cut at the vertex `B` and the positions of the points
  set σ : ℝ := 2 * π * (1 + m) / N with hσ
  set y : ι → ℝ := fun r => toIcoMod two_pi_pos σ (u r) with hy
  have hy1 : ∀ r, σ ≤ y r := fun r => (toIcoMod_mem_Ico two_pi_pos σ (u r)).1
  have hy2 : ∀ r, y r < σ + 2 * π := fun r => (toIcoMod_mem_Ico two_pi_pos σ (u r)).2
  have hc : (0 : ℝ) < N / (2 * π) := by positivity
  have hσ1 : N / (2 * π) * σ = 1 + m := by
    rw [hσ]
    field_simp
  have hW1 : ∀ r, 1 ≤ N / (2 * π) * y r - m := by
    intro r
    have := mul_le_mul_of_nonneg_left (hy1 r) hc.le
    linarith
  have hW2 : ∀ r, N / (2 * π) * y r - m ≤ N := by
    intro r
    by_contra hcon
    rw [not_le] at hcon
    have hlt : N / (2 * π) * y r - m < N + 1 := by
      have h3 : N / (2 * π) * (σ + 2 * π) = 1 + m + N := by
        rw [mul_add, hσ1]
        field_simp
      have := mul_lt_mul_of_pos_left (hy2 r) hc
      linarith
    apply hu r
    rw [← polyPath_toIcoMod P i σ (u r), hpath,
      polyCurve_of_mem _ (j := (N : ℤ)) (by push_cast; linarith) (by push_cast; linarith),
      hvN, hvN1, openSegment_eq_image_lineMap]
    exact ⟨_, ⟨by push_cast; linarith, by push_cast; linarith⟩, rfl⟩
  -- the new parameters
  set a : ℝ := N / (N + 1) with ha
  set b : ℝ := 2 * π * (1 - m) / (N + 1) with hb
  have hapos : 0 < a := by positivity
  have hab : ∀ t, (N + 1) / (2 * π) * (a * t + b) = N / (2 * π) * t - m + 1 := by
    intro t
    rw [ha, hb]
    field_simp
    ring
  have hmem : ∀ r, a * y r + b ∈ Ico (2 * π / (N + 1)) (2 * π / (N + 1) + 2 * π) := by
    intro r
    have h3 := hab (y r)
    have h4 := hW1 r
    have h5 := hW2 r
    have h6 : a * y r + b = 2 * π / (N + 1) * (N / (2 * π) * y r - m + 1) := by
      rw [← h3]
      field_simp
    have h7 : (0 : ℝ) < 2 * π / (N + 1) := by positivity
    rw [h6]
    constructor
    · have := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ N / (2 * π) * y r - m + 1 by linarith) h7.le
      linarith
    · have h8 := mul_le_mul_of_nonneg_left
        (show N / (2 * π) * y r - m + 1 ≤ (N : ℝ) + 1 by linarith) h7.le
      have h9 : 2 * π / (N + 1) * ((N : ℝ) + 1) = 2 * π := by field_simp
      linarith
  refine ⟨fun r => a * y r + b, σ, 2 * π / (N + 1), fun r => ?_, fun r r' => ?_⟩
  · rw [hpath', hab,
      polyCurve_vertexSeq_cons_cons_cons A C B l (hW1 r) (by simpa [hN] using hW2 r), ← hpath,
      polyPath_toIcoMod]
  · rw [(toIcoMod_eq_self two_pi_pos).2 (hmem r), (toIcoMod_eq_self two_pi_pos).2 (hmem r')]
    show y r ≤ y r' ↔ _
    constructor
    · intro h3
      have := mul_le_mul_of_nonneg_left h3 hapos.le
      linarith
    · intro h3
      by_contra hcon
      rw [not_le] at hcon
      have := mul_lt_mul_of_pos_left hcon hapos
      linarith

end Braid

namespace PolyLink

open Braid Vassiliev

variable {k : ℕ}

/-- **One move on a clockwise edge keeps the chord diagram of marked points on counterclockwise
edges.**  The marked points have parameters on the path of the new knot that give the same chord
diagram, and they lie on counterclockwise edges of the new knot. -/
theorem NegMove.exists_param {Q : Set R3} {P P' : PolyLink 1} (h : NegMove Q P P')
    (hP : P.Embedded) (p : Fin k → Bool → ℝ)
    (hp : ∀ l b, ∃ e ∈ P.edges, 0 < cross2 e.1 e.2 ∧
      polyPath P 0 (p l b) ∈ segment ℝ e.1 e.2) :
    ∃ p' : Fin k → Bool → ℝ,
      (∀ l b, ∃ e ∈ P'.edges, 0 < cross2 e.1 e.2 ∧
        polyPath P' 0 (p' l b) ∈ segment ℝ e.1 e.2) ∧
      (∀ l b, polyPath P' 0 (p' l b) = polyPath P 0 (p l b)) ∧
      paramDiagram p' = paramDiagram p := by
  obtain ⟨i, A, B, C, l, hrot, rfl, hneg, -⟩ := h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hABe : (A, B) ∈ P.edges := mem_edges_of_isRotated hrot
  have hAB : A ≠ B := hP.fst_ne_snd (e := (A, B)) hABe
  have hne : ∀ e : R3 × R3, 0 < cross2 e.1 e.2 → e ≠ (A, B) := by
    rintro e hpos rfl
    exact lt_asymm hpos hneg
  have hu : ∀ r : Fin k × Bool, polyPath P 0 (p r.1 r.2) ∉ openSegment ℝ A B := by
    rintro ⟨l', b⟩ hx
    obtain ⟨e, he, hpos, hxe⟩ := hp l' b
    rcases (hP.inter e he (A, B) hABe (hne e hpos) _ hxe
      (openSegment_subset_segment ℝ A B hx)).2 with h1 | h1
    · simp only at h1
      rw [h1] at hx
      exact hAB (left_mem_openSegment_iff.1 hx)
    · simp only at h1
      rw [h1] at hx
      exact hAB (right_mem_openSegment_iff.1 hx)
  obtain ⟨u', σ, σ', hpt, hord⟩ :=
    exists_polyPath_update hrot C (fun r : Fin k × Bool => p r.1 r.2) hu
  refine ⟨fun l' b => u' (l', b), fun l' b => ?_, fun l' b => hpt (l', b), ?_⟩
  · obtain ⟨e, he, hpos, hxe⟩ := hp l' b
    refine ⟨e, (mem_edges_insert hP hrot C).2 (Or.inr (Or.inr ⟨he, hne e hpos⟩)), hpos, ?_⟩
    rw [hpt (l', b)]
    exact hxe
  · exact (paramDiagram_eq_of_window σ σ' fun l' b l'' b' => hord (l', b) (l'', b')).symm

/-- **Moves on clockwise edges keep the chord diagram of marked points on counterclockwise
edges.**  Let the polygonal knot `P'` arise from the embedded polygonal knot `P` by finitely many
moves on clockwise edges, and let `p l b` be parameters of points of `P` on counterclockwise
edges. Then the same points have parameters on the path of `P'` that give the same chord
diagram. -/
theorem exists_param_of_negMoves {Q : Set R3} {P P' : PolyLink 1}
    (h : Relation.ReflTransGen (NegMove Q) P P') (hP : P.Embedded) (p : Fin k → Bool → ℝ)
    (hp : ∀ l b, ∃ e ∈ P.edges, 0 < cross2 e.1 e.2 ∧
      polyPath P 0 (p l b) ∈ segment ℝ e.1 e.2) :
    ∃ p' : Fin k → Bool → ℝ,
      (∀ l b, polyPath P' 0 (p' l b) = polyPath P 0 (p l b)) ∧
      paramDiagram p' = paramDiagram p := by
  have key : P'.Embedded ∧ ∃ p' : Fin k → Bool → ℝ,
      (∀ l b, ∃ e ∈ P'.edges, 0 < cross2 e.1 e.2 ∧
        polyPath P' 0 (p' l b) ∈ segment ℝ e.1 e.2) ∧
      (∀ l b, polyPath P' 0 (p' l b) = polyPath P 0 (p l b)) ∧
      paramDiagram p' = paramDiagram p := by
    induction h with
    | refl => exact ⟨hP, p, hp, fun _ _ => rfl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨hE, p₁, hp₁, hpt₁, hd₁⟩ := ih
      obtain ⟨p₂, hp₂, hpt₂, hd₂⟩ := hstep.exists_param hE p₁ hp₁
      exact ⟨hstep.move.embedded hE, p₂, hp₂, fun l b => (hpt₂ l b).trans (hpt₁ l b),
        hd₂.trans hd₁⟩
  obtain ⟨-, p', -, h1, h2⟩ := key
  exact ⟨p', h1, h2⟩

end PolyLink
