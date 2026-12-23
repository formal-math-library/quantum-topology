import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.FiveAngles

/-!
# Gauge transformations of five tetrahedra on five points

A function of the edges of five tetrahedra on five points changes the angles of each of them by the
differences of its sums over the pairs of opposite edges.  The signed sum of these changes at an
edge is zero.

## Main results

* `QuantumTeichmuller.sum_fiveAngle_cyclic`
-/

open QuantumTeichmuller.OrderedTriangulation TuraevViro

noncomputable section

namespace QuantumTeichmuller

/-- The sums of a function of the edges over the pairs of opposite edges of the tetrahedron that
omits `r`. -/
def fivePairSum (G : Finset (Fin 5) → ℝ) (r : Fin 5) (k : Fin 3) : ℝ :=
  ∑ s : TetEdge, if s.parameterIndex = k then G (s.1.image r.succAbove) else 0

theorem fiveAngle_fivePairSum (G : Finset (Fin 5) → ℝ) {r i j k l : Fin 5}
    (h : [r, i, j, k, l].Nodup) : fiveAngle r i j (fivePairSum G r) = G {i, j} + G {k, l} := by
  have key : ∀ r i j k l : Fin 5, [r, i, j, k, l].Nodup → ∃ s s' : TetEdge,
      (s ≠ s' ∧ Finset.univ.filter (fun t : TetEdge => t.parameterIndex = s.parameterIndex) =
        {s, s'}) ∧ (s.1.image r.succAbove = {i, j} ∧ s'.1.image r.succAbove = {k, l}) ∧
        oppositeIndex r i j = some s.parameterIndex := by
    decide +kernel
  obtain ⟨s, s', ⟨hne, ht⟩, ⟨hs, hs'⟩, he⟩ := key r i j k l h
  have hij : i ≠ j := by rintro rfl; simp at h
  rw [fiveAngle_eq_oppositeIndex r i j hij, he, Option.elim_some, fivePairSum,
    ← Finset.sum_filter, ht, Finset.sum_pair hne, hs, hs']

/-- The change at one edge. -/
theorem exists_fiveAngle_cyclic {r i j k l : Fin 5} (h : [r, i, j, k, l].Nodup) : ∃ e : ℝ,
    (∀ w, (-1) ^ (r : ℕ) * fiveAngle r i j (fun x => w (x + 1) - w (x - 1)) =
      e * (fiveAngle r i k w - fiveAngle r i l w)) ∧
    (∀ w, (-1) ^ (k : ℕ) * fiveAngle k i j (fun x => w (x + 1) - w (x - 1)) =
      e * (fiveAngle k i l w - fiveAngle k i r w)) ∧
    ∀ w, (-1) ^ (l : ℕ) * fiveAngle l i j (fun x => w (x + 1) - w (x - 1)) =
      e * (fiveAngle l i r w - fiveAngle l i k w) := by
  have key : ∀ r i j k l : Fin 5, [r, i, j, k, l].Nodup → ∃ e : Bool,
      ∀ z ∈ [(r, k, l), (k, l, r), (l, r, k)], (oppositeIndex z.1 i j).isSome ∧
        oppositeIndex z.1 i z.2.1 = (oppositeIndex z.1 i j).map
          (fun a => if (z.1.val % 2 == 0) = e then a + 1 else a - 1) ∧
        oppositeIndex z.1 i z.2.2 = (oppositeIndex z.1 i j).map
          fun a => if (z.1.val % 2 == 0) = e then a - 1 else a + 1 := by
    decide +kernel
  obtain ⟨e, he⟩ := key r i j k l h
  have hn : ∀ z ∈ [(r, k, l), (k, l, r), (l, r, k)], ∀ w : Fin 3 → ℝ,
      (-1) ^ (z.1 : ℕ) * fiveAngle z.1 i j (fun x => w (x + 1) - w (x - 1)) =
        (if e then 1 else -1) * (fiveAngle z.1 i z.2.1 w - fiveAngle z.1 i z.2.2 w) :=
    fun z hz w => by
      obtain ⟨h0, h2, h3⟩ := he z hz
      obtain ⟨a, h1⟩ := Option.isSome_iff_exists.1 h0
      have hij : i ≠ j ∧ i ≠ z.2.1 ∧ i ≠ z.2.2 := by
        clear * - h hz
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h hz
        rcases hz with rfl | rfl | rfl <;> simp only <;> tauto
      have hp : (-1 : ℝ) ^ (z.1 : ℕ) = if z.1.val % 2 == 0 then 1 else -1 := by
        rcases Nat.even_or_odd z.1.val with h | h
        · simp [h.neg_one_pow, Nat.even_iff.1 h]
        · simp [h.neg_one_pow, Nat.odd_iff.1 h]
      rw [fiveAngle_eq_oppositeIndex _ _ _ hij.1, fiveAngle_eq_oppositeIndex _ _ _ hij.2.1,
        fiveAngle_eq_oppositeIndex _ _ _ hij.2.2, h2, h3, h1, hp]
      rcases e with _ | _ <;> rcases z.1.val % 2 == 0 with _ | _ <;> simp
  exact ⟨_, hn (r, k, l) (by simp), hn (k, l, r) (by simp), hn (l, r, k) (by simp)⟩

/-- A gauge transformation does not change the signed sum of the angles of the five tetrahedra at an
edge. -/
theorem sum_fiveAngle_cyclic (G : Finset (Fin 5) → ℝ) {i j : Fin 5} (hij : i ≠ j) :
    ∑ r : Fin 5, (-1) ^ (r : ℕ) *
      fiveAngle r i j (fun x => fivePairSum G r (x + 1) - fivePairSum G r (x - 1)) = 0 := by
  have key : ∀ i j : Fin 5, i ≠ j → ∃ r k l : Fin 5, [r, i, j, k, l].Nodup := by
    decide +kernel
  obtain ⟨r, k, l, h⟩ := key i j hij
  obtain ⟨e, h1, h2, h3⟩ := exists_fiveAngle_cyclic h
  rw [sum_univ_of_nodup (r := r) (s := k) (t := l) (p := i) (q := j) (by grind), h1, h2, h3,
    fiveAngle_left _ _ hij, fiveAngle_comm j i j, fiveAngle_left _ _ hij.symm,
    fiveAngle_fivePairSum G (r := r) (i := i) (j := k) (k := j) (l := l) (by grind),
    fiveAngle_fivePairSum G (r := r) (i := i) (j := l) (k := j) (l := k) (by grind),
    fiveAngle_fivePairSum G (r := k) (i := i) (j := l) (k := j) (l := r) (by grind),
    fiveAngle_fivePairSum G (r := k) (i := i) (j := r) (k := j) (l := l) (by grind),
    fiveAngle_fivePairSum G (r := l) (i := i) (j := r) (k := j) (l := k) (by grind),
    fiveAngle_fivePairSum G (r := l) (i := i) (j := k) (k := j) (l := r) (by grind)]
  ring

end QuantumTeichmuller
