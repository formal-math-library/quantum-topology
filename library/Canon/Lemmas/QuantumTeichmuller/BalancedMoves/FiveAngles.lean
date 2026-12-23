import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Edges

/-!
# The angles of five tetrahedra on five points

The tetrahedra of a 3-2 move omit one of five points each.  Angles of the two tetrahedra that omit
`p` and `q` determine those of the three others up to a gauge transformation, and are determined by
them.

## Main results

* `QuantumTeichmuller.liftAngles_edge`: angles of the three tetrahedra from those of the two.
* `QuantumTeichmuller.dropAngles_edge`: angles of the two tetrahedra from those of the three.
-/

open QuantumTeichmuller.OrderedTriangulation

noncomputable section

namespace QuantumTeichmuller

theorem fiveAngle_comm (r i j : Fin 5) (w : Fin 3 → ℝ) : fiveAngle r i j w = fiveAngle r j i w := by
  simp only [fiveAngle, Finset.pair_comm i j]

theorem fiveAngle_left (i j : Fin 5) (h : i ≠ j) (w : Fin 3 → ℝ) : fiveAngle i i j w = 0 := by
  rw [fiveAngle_eq_oppositeIndex i i j h, oppositeIndex, if_pos (Or.inl rfl), Option.elim_none]

/-- Opposite edges have the same angle. -/
theorem fiveAngle_opposite {r i j k l : Fin 5} (h : [r, i, j, k, l].Nodup) (w : Fin 3 → ℝ) :
    fiveAngle r i j w = fiveAngle r k l w := by
  have key : ∀ r i j k l : Fin 5, [r, i, j, k, l].Nodup →
      oppositeIndex r i j = oppositeIndex r k l := by
    decide +kernel
  have h1 : i ≠ j := by rintro rfl; simp at h
  have h2 : k ≠ l := by rintro rfl; simp at h
  rw [fiveAngle_eq_oppositeIndex r i j h1, fiveAngle_eq_oppositeIndex r k l h2, key r i j k l h]

/-- The angles at a vertex sum to those of the tetrahedron. -/
theorem fiveAngle_add_add {r i j k l : Fin 5} (h : [r, i, j, k, l].Nodup) (w : Fin 3 → ℝ) :
    fiveAngle r i j w + fiveAngle r i k w + fiveAngle r i l w = ∑ m, w m := by
  have key : ∀ r i j k l : Fin 5, [r, i, j, k, l].Nodup →
      ∃ σ : Equiv.Perm (Fin 3), oppositeIndex r i j = some (σ 0) ∧
        oppositeIndex r i k = some (σ 1) ∧ oppositeIndex r i l = some (σ 2) := by
    decide +kernel
  have h1 : i ≠ j := by rintro rfl; simp at h
  have h2 : i ≠ k := by rintro rfl; simp at h
  have h3 : i ≠ l := by rintro rfl; simp at h
  obtain ⟨σ, e1, e2, e3⟩ := key r i j k l h
  rw [fiveAngle_eq_oppositeIndex r i j h1, fiveAngle_eq_oppositeIndex r i k h2,
    fiveAngle_eq_oppositeIndex r i l h3, e1, e2, e3, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  rfl

/-- The angles of the tetrahedron omitting `r` that are `θ s` at the edges `ps`. -/
def edgeAngles (r p : Fin 5) (θ : Fin 5 → ℝ) (m : Fin 3) : ℝ :=
  ∑ s, if oppositeIndex r p s = some m then θ s else 0

theorem fiveAngle_edgeAngles {r p s : Fin 5} (h1 : r ≠ p) (h2 : r ≠ s) (h3 : p ≠ s)
    (θ : Fin 5 → ℝ) : fiveAngle r p s (edgeAngles r p θ) = θ s := by
  have key : ∀ r p s : Fin 5, r ≠ p ∧ r ≠ s ∧ p ≠ s → (oppositeIndex r p s).isSome ∧
      ∀ s', oppositeIndex r p s' = oppositeIndex r p s → s' = s := by
    decide +kernel
  obtain ⟨e, hm⟩ := key r p s ⟨h1, h2, h3⟩
  obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 e
  rw [fiveAngle_eq_oppositeIndex r p s h3, e, Option.elim_some, edgeAngles,
    Finset.sum_eq_single s (fun s' _ hs' => if_neg fun h => hs' (hm s' (h.trans e.symm)))
      (by simp), if_pos e]

/-- Their sum. -/
theorem sum_edgeAngles {r i j k l : Fin 5} (h : [r, i, j, k, l].Nodup) (θ : Fin 5 → ℝ) :
    ∑ m, edgeAngles r i θ m = θ j + θ k + θ l := by
  have h0 := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, -⟩ := h
  rw [← fiveAngle_add_add h0, fiveAngle_edgeAngles h1 h2 h5, fiveAngle_edgeAngles h1 h3 h6,
    fiveAngle_edgeAngles h1 h4 h7]

/-- Angles of the three tetrahedra that belong to the angles `x` and `y` of the tetrahedra omitting
`q` and `p`. -/
def liftAngles (p q : Fin 5) (x y : Fin 3 → ℝ) (r : Fin 5) : Fin 3 → ℝ :=
  edgeAngles r p fun s => if s = q then fiveAngle q p r x + fiveAngle p q r y
    else (fiveAngle q p s x - fiveAngle p q s y - fiveAngle q p r x - 2 * fiveAngle p q r y +
      ∑ m, y m) / 3 + ((∑ m, x m) + ∑ m, y m) / 12

theorem exists_nodup {p q r : Fin 5} (hpq : p ≠ q) (hr : r ≠ p ∧ r ≠ q) :
    ∃ s t : Fin 5, [r, p, q, s, t].Nodup := by
  revert p q r
  decide +kernel

theorem sum_liftAngles {p q r : Fin 5} (hpq : p ≠ q) (hr : r ≠ p ∧ r ≠ q) {x y : Fin 3 → ℝ} {m : ℝ}
    (hx : ∑ j, x j = m) (hy : ∑ j, y j = m) : ∑ j, liftAngles p q x y r j = m := by
  obtain ⟨s, t, h⟩ := exists_nodup hpq hr
  have h1 : [q, p, r, s, t].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    tauto
  have h2 : [p, q, r, s, t].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    tauto
  have e1 := fiveAngle_add_add h1 x
  have e2 := fiveAngle_add_add h2 y
  have hs : s ≠ q := by rintro rfl; simp at h
  have ht : t ≠ q := by rintro rfl; simp at h
  rw [liftAngles, sum_edgeAngles h, if_pos rfl, if_neg hs, if_neg ht]
  linarith

section

variable {p q r s t : Fin 5} (h : [r, s, t, p, q].Nodup) {x y : Fin 3 → ℝ} {m : ℝ}
  (hx : ∑ j, x j = m) (hy : ∑ j, y j = m)
include h

theorem liftAngles_pivot : fiveAngle r p q (liftAngles p q x y r) =
    fiveAngle q p r x + fiveAngle p q r y := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [liftAngles, fiveAngle_edgeAngles (by tauto) (by tauto) (by tauto), if_pos rfl]

theorem liftAngles_first : fiveAngle r p s (liftAngles p q x y r) =
    (fiveAngle q p s x - fiveAngle p q s y - fiveAngle q p r x - 2 * fiveAngle p q r y +
      ∑ m, y m) / 3 + ((∑ m, x m) + ∑ m, y m) / 12 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [liftAngles, fiveAngle_edgeAngles (by tauto) (by tauto) (by tauto), if_neg (by tauto)]

include hx hy

theorem liftAngles_edge : fiveAngle r p s (liftAngles p q x y r) +
      fiveAngle t p s (liftAngles p q x y t) = fiveAngle q p s x ∧
    fiveAngle r q s (liftAngles p q x y r) +
      fiveAngle t q s (liftAngles p q x y t) = fiveAngle p q s y ∧
    fiveAngle s r t (liftAngles p q x y s) = fiveAngle p r t y + fiveAngle q r t x := by
  have e1 := fiveAngle_add_add (r := q) (i := p) (j := r) (k := s) (l := t) (by grind) x
  have e2 := fiveAngle_add_add (r := p) (i := q) (j := r) (k := s) (l := t) (by grind) y
  have h' : [t, s, r, p, q].Nodup := by grind
  have h'' : [r, t, s, p, q].Nodup := by grind
  have h''' : [t, r, s, p, q].Nodup := by grind
  have hs : [s, r, t, p, q].Nodup := by grind
  rw [fiveAngle_opposite (r := r) (i := q) (j := s) (k := p) (l := t) (by grind),
    fiveAngle_opposite (r := t) (i := q) (j := s) (k := p) (l := r) (by grind),
    fiveAngle_opposite (r := s) (i := r) (j := t) (k := p) (l := q) (by grind),
    fiveAngle_opposite (r := p) (i := r) (j := t) (k := q) (l := s) (by grind),
    fiveAngle_opposite (r := q) (i := r) (j := t) (k := p) (l := s) (by grind),
    liftAngles_first h, liftAngles_first h', liftAngles_first h'', liftAngles_first h''',
    liftAngles_pivot hs]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end

/-- Every angle of a tetrahedron is at an edge from a given vertex. -/
theorem exists_edgeAngles_eq {r p : Fin 5} (h : r ≠ p) (θ : Fin 5 → ℝ) (m : Fin 3) :
    ∃ s, s ≠ r ∧ s ≠ p ∧ edgeAngles r p θ m = θ s := by
  have key : ∀ (r p : Fin 5) (m : Fin 3), r ≠ p → ∃ s, s ≠ r ∧ s ≠ p ∧
      oppositeIndex r p s = some m := by
    decide +kernel
  obtain ⟨s, h1, h2, e⟩ := key r p m h
  have e' := fiveAngle_edgeAngles h h1.symm h2.symm θ
  rw [fiveAngle_eq_oppositeIndex r p s h2.symm, e, Option.elim_some] at e'
  exact ⟨s, h1, h2, e'⟩

theorem fiveAngle_pos {r i j : Fin 5} (h1 : r ≠ i) (h2 : r ≠ j) (h3 : i ≠ j) {w : Fin 3 → ℝ}
    (hw : ∀ m, 0 < w m) : 0 < fiveAngle r i j w := by
  have key : ∀ r i j : Fin 5, r ≠ i ∧ r ≠ j ∧ i ≠ j → (oppositeIndex r i j).isSome := by
    decide +kernel
  obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 (key r i j ⟨h1, h2, h3⟩)
  rw [fiveAngle_eq_oppositeIndex r i j h3, e]
  exact hw m

/-- The angles of the tetrahedron omitting `q` that belong to angles of the three tetrahedra round
the edge `pq`. -/
def dropAngles (p q : Fin 5) (A : Fin 5 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  edgeAngles q p fun s => ∑ r, if r = p ∨ r = q ∨ r = s then 0 else fiveAngle r p s (A r)

section

variable {p q r s t : Fin 5} (h : [r, s, t, p, q].Nodup) {A : Fin 5 → Fin 3 → ℝ} {m : ℝ}
include h

theorem sum_univ_of_nodup (g : Fin 5 → ℝ) : ∑ i, g i = g r + g s + g t + g p + g q := by
  have hu : (Finset.univ : Finset (Fin 5)) = [r, s, t, p, q].toFinset :=
    (Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h]; rfl)).symm
  rw [hu, List.sum_toFinset _ h]
  simp [add_assoc]

theorem fiveAngle_dropAngles : fiveAngle q p s (dropAngles p q A) =
    fiveAngle r p s (A r) + fiveAngle t p s (A t) := by
  have h1 := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  rw [dropAngles, fiveAngle_edgeAngles (by tauto) (by tauto) (by tauto), sum_univ_of_nodup h,
    if_neg (by tauto), if_pos (by tauto), if_neg (by tauto), if_pos (by tauto), if_pos (by tauto)]
  ring

theorem dropAngles_edge (hr : ∑ j, A r j = m) (hs : ∑ j, A s j = m) (ht : ∑ j, A t j = m)
    (hpq : fiveAngle r p q (A r) + fiveAngle s p q (A s) + fiveAngle t p q (A t) = 2 * m) :
    ∑ j, dropAngles p q A j = m ∧ fiveAngle s r t (A s) =
      fiveAngle p r t (dropAngles q p A) + fiveAngle q r t (dropAngles p q A) := by
  have h1 : [r, t, s, p, q].Nodup := by grind
  have h2 : [s, r, t, p, q].Nodup := by grind
  have h3 : [r, s, t, q, p].Nodup := by grind
  have a1 := fiveAngle_add_add (r := r) (i := s) (j := p) (k := q) (l := t) (by grind) (A r)
  have a2 := fiveAngle_add_add (r := t) (i := s) (j := p) (k := q) (l := r) (by grind) (A t)
  have a3 := fiveAngle_add_add (r := r) (i := p) (j := s) (k := t) (l := q) (by grind) (A r)
  have a4 := fiveAngle_add_add (r := s) (i := p) (j := r) (k := t) (l := q) (by grind) (A s)
  have a5 := fiveAngle_add_add (r := t) (i := p) (j := r) (k := s) (l := q) (by grind) (A t)
  have o1 := fiveAngle_opposite (r := r) (i := s) (j := t) (k := p) (l := q) (by grind) (A r)
  have o2 := fiveAngle_opposite (r := t) (i := s) (j := r) (k := p) (l := q) (by grind) (A t)
  rw [fiveAngle_comm r s p, fiveAngle_comm r s q] at a1
  rw [fiveAngle_comm t s p, fiveAngle_comm t s q] at a2
  rw [fiveAngle_opposite (r := s) (i := r) (j := t) (k := p) (l := q) (by grind),
    fiveAngle_opposite (r := p) (i := r) (j := t) (k := q) (l := s) (by grind),
    fiveAngle_opposite (r := q) (i := r) (j := t) (k := p) (l := s) (by grind),
    ← fiveAngle_add_add (r := q) (i := p) (j := r) (k := s) (l := t) (by grind),
    fiveAngle_dropAngles h, fiveAngle_dropAngles h1, fiveAngle_dropAngles h2,
    fiveAngle_dropAngles h3]
  constructor <;> linarith

end

theorem fiveAngle_add (r i j : Fin 5) (w w' : Fin 3 → ℝ) :
    fiveAngle r i j (w + w') = fiveAngle r i j w + fiveAngle r i j w' := by
  simp only [fiveAngle, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by split <;> simp

theorem fiveAngle_smul (r i j : Fin 5) (c : ℝ) (w : Fin 3 → ℝ) :
    fiveAngle r i j (c • w) = c * fiveAngle r i j w := by
  simp only [fiveAngle, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by split <;> simp

theorem edgeAngles_add (r p : Fin 5) (θ θ' : Fin 5 → ℝ) :
    edgeAngles r p (θ + θ') = edgeAngles r p θ + edgeAngles r p θ' := by
  funext m
  simp only [edgeAngles, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by split <;> simp

theorem edgeAngles_smul (r p : Fin 5) (c : ℝ) (θ : Fin 5 → ℝ) :
    edgeAngles r p (c • θ) = c • edgeAngles r p θ := by
  funext m
  simp only [edgeAngles, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by split <;> simp

theorem liftAngles_add (p q r : Fin 5) (x y x' y' : Fin 3 → ℝ) :
    liftAngles p q (x + x') (y + y') r = liftAngles p q x y r + liftAngles p q x' y' r := by
  rw [liftAngles, liftAngles, liftAngles, ← edgeAngles_add]
  congr 1
  funext s
  simp only [fiveAngle_add, Pi.add_apply, Finset.sum_add_distrib]
  split <;> ring

theorem liftAngles_smul (p q r : Fin 5) (c : ℝ) (x y : Fin 3 → ℝ) :
    liftAngles p q (c • x) (c • y) r = c • liftAngles p q x y r := by
  rw [liftAngles, liftAngles, ← edgeAngles_smul]
  congr 1
  funext s
  simp only [fiveAngle_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  split <;> ring

theorem dropAngles_add (p q : Fin 5) (A A' : Fin 5 → Fin 3 → ℝ) :
    dropAngles p q (A + A') = dropAngles p q A + dropAngles p q A' := by
  rw [dropAngles, dropAngles, dropAngles, ← edgeAngles_add]
  congr 1
  funext s
  simp only [fiveAngle_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by split <;> simp

theorem dropAngles_smul (p q : Fin 5) (c : ℝ) (A : Fin 5 → Fin 3 → ℝ) :
    dropAngles p q (c • A) = c • dropAngles p q A := by
  rw [dropAngles, dropAngles, ← edgeAngles_smul]
  congr 1
  funext s
  simp only [fiveAngle_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by split <;> simp

end QuantumTeichmuller
