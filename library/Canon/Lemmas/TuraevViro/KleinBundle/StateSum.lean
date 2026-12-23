/-
The state sum of the interval bundle over the Klein bottle at every odd level.
-/
import Canon.Lemmas.ThreeDIndex.Models
import Canon.Lemmas.TuraevViro.KleinBundle.ColourSum
import Canon.Lemmas.TuraevViro.KleinBundle.Triangulation
import Canon.Lemmas.TuraevViro.StateSum

/-!
# The state sum of the interval bundle over the Klein bottle

The triangulation by four tetrahedra has five edges, three in the Klein bottle and two that leave
it, and one vertex that is not ideal.

## Main results

* `TuraevViro.KleinBundle.turaevViroSO3_eq`: the `SO(3)` state sum is `(r - 1) / 2`.
-/

noncomputable section

namespace TuraevViro.KleinBundle

open QuantumGroup Finset Checks.TuraevViroMoves

/-- The position of an edge of a tetrahedron in the lexicographic list of the six. -/
@[reducible] def position (s : TetEdge) : Fin 6 :=
  if (0 : Fin 4) ∈ s.1 then (if (1 : Fin 4) ∈ s.1 then 0 else if (2 : Fin 4) ∈ s.1 then 1 else 2)
  else if (3 : Fin 4) ∉ s.1 then 3 else if (2 : Fin 4) ∉ s.1 then 4 else 5

/-- The edge of the triangulation carried by an edge of a tetrahedron: the bottom of the square, the
diagonal, the right side or one of the two edges that leave the square. -/
@[reducible] def label (x : (Bool × Bool) × TetEdge) : Fin 5 :=
  (if x.1.1 then (if x.1.2 then ![2, 1, 4, 0, 4, 3] else ![2, 1, 3, 0, 3, 4]) else
    if x.1.2 then ![0, 1, 4, 2, 3, 3] else ![0, 1, 3, 2, 4, 4] : Fin 6 → Fin 5) (position x.2)

/-- The triangulation has five edges. -/
def edgeEquiv : triangulation.Edge ≃ Fin 5 :=
  GluedTetrahedra.IndexExamples.quotEquiv label
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![((false, false), ⟨{0, 1}, rfl⟩), ((false, false), ⟨{0, 2}, rfl⟩),
      ((false, false), ⟨{1, 2}, rfl⟩), ((false, false), ⟨{0, 3}, rfl⟩),
      ((false, false), ⟨{1, 3}, rfl⟩)]
    (fun x => (if x.1.1 then (if x.1.2 then ![1, 2, 3, 2, 1, 3] else ![2, 1, 1, 1, 1, 1]) else
      if x.1.2 then ![1, 1, 2, 1, 2, 2] else ![0, 0, 0, 0, 0, 2] : Fin 6 → ℕ) (position x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- One vertex is not ideal. -/
def vertexEquiv : triangulation.Vertex ≃ Unit :=
  GluedTetrahedra.IndexExamples.quotEquiv (fun _ => ()) (fun _ _ _ => rfl)
    (fun _ => ⟨((false, false), 0), by decide⟩)
    (fun x => (if x.1.1.1 then (if x.1.1.2 then ![2, 2, 3, 0] else ![1, 1, 4, 0]) else
      if x.1.1.2 then ![1, 2, 2, 0] else ![0, 3, 3, 0] : Fin 4 → ℕ) x.1.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The edges of the sides of the tetrahedra. -/
@[reducible] def sideLabels (x : (Bool × Bool) × Fin 4) : Multiset (Fin 5) :=
  if x.2 = 3 then {0, 1, 2} else if x.2 = 1 then {1, 3, 4} else
    if x.2 = (if x.1.1 then 0 else 2) then {0, 3, 4} else
      if x.1.1 = x.1.2 then {2, 4, 4} else {2, 3, 3}

/-- The colours of the sides of the tetrahedra. -/
theorem sideColours_eq (v : Fin 5 → ℕ) (x : (Bool × Bool) × Fin 4) :
    ({(triangulation.sideColours (v ∘ edgeEquiv) x).1,
      (triangulation.sideColours (v ∘ edgeEquiv) x).2.1,
      (triangulation.sideColours (v ∘ edgeEquiv) x).2.2} : Multiset ℕ) = (sideLabels x).map v := by
  have key : ∀ x : (Bool × Bool) × Fin 4,
      ({label (x.1, TetEdge.mk' (x.2.succAbove 0) (x.2.succAbove 1) (succAbove_ne _ (by decide))),
        label (x.1, TetEdge.mk' (x.2.succAbove 0) (x.2.succAbove 2) (succAbove_ne _ (by decide))),
        label (x.1, TetEdge.mk' (x.2.succAbove 1) (x.2.succAbove 2) (succAbove_ne _ (by decide)))} :
        Multiset (Fin 5)) = sideLabels x := by
    decide +kernel
  rw [← key]
  rfl

/-- The admissible colourings. -/
theorem admissible_iff {r : ℕ} (v : Fin 5 → ℕ) :
    (∀ x : (Bool × Bool) × Fin 4, Admissible r (triangulation.sideColours (v ∘ edgeEquiv) x).1
      (triangulation.sideColours (v ∘ edgeEquiv) x).2.1
      (triangulation.sideColours (v ∘ edgeEquiv) x).2.2) ↔
    Admissible r (v 0) (v 1) (v 2) ∧ Admissible r (v 3) (v 4) (v 0) ∧
      Admissible r (v 3) (v 4) (v 1) ∧ Admissible r (v 4) (v 4) (v 2) ∧
        Admissible r (v 3) (v 3) (v 2) := by
  have e {i j k : Fin 5} (x : (Bool × Bool) × Fin 4) (h : sideLabels x = {i, j, k}) :
      Admissible r (triangulation.sideColours (v ∘ edgeEquiv) x).1
        (triangulation.sideColours (v ∘ edgeEquiv) x).2.1
        (triangulation.sideColours (v ∘ edgeEquiv) x).2.2 ↔ Admissible r (v i) (v j) (v k) :=
    admissible_congr ((sideColours_eq v x).trans (by rw [h]; rfl))
  constructor
  · intro h
    exact ⟨(e ((false, false), 3) (by decide)).1 (h _), (e ((false, false), 2) (by decide)).1 (h _),
      (e ((false, false), 1) (by decide)).1 (h _), (e ((false, false), 0) (by decide)).1 (h _),
      (e ((false, true), 0) (by decide)).1 (h _)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ x
    have : ∀ x, sideLabels x = {0, 1, 2} ∨ sideLabels x = {3, 4, 0} ∨ sideLabels x = {3, 4, 1} ∨
        sideLabels x = {4, 4, 2} ∨ sideLabels x = {3, 3, 2} := by decide +kernel
    rcases this x with h | h | h | h | h
    exacts [(e x h).2 h0, (e x h).2 h1, (e x h).2 h2, (e x h).2 h3, (e x h).2 h4]

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

/-- The weight of an admissible colouring. -/
theorem kauffmanLinsWeight_eq (hq : QIntNeZero (K := K) (A ^ 2) r) {v : Fin 5 → ℕ}
    (hv : ∀ x : (Bool × Bool) × Fin 4,
      Admissible r (triangulation.sideColours (v ∘ edgeEquiv) x).1
        (triangulation.sideColours (v ∘ edgeEquiv) x).2.1
        (triangulation.sideColours (v ∘ edgeEquiv) x).2.2) :
    triangulation.kauffmanLinsWeight A (v ∘ edgeEquiv) =
      loop A (v 3) * loop A (v 4) * (loop A (v 0) * loop A (v 1) * loop A (v 2) *
        (tetra A r (v 0) (v 1) (v 2) (v 4) (v 4) (v 3) *
          tetra A r (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) * tri A r (v 0) (v 1) (v 2)) ^ 2 *
        (tri A r (v 3) (v 4) (v 0) ^ 2 * tri A r (v 3) (v 4) (v 1) ^ 2 *
          (tri A r (v 4) (v 4) (v 2) * tri A r (v 3) (v 3) (v 2)))) := by
  rw [triangulation.kauffmanLinsWeight_eq hq hv]
  obtain ⟨h0, h1, h2, h3, h4⟩ := (admissible_iff v).1 hv
  have hedge : ∏ e : triangulation.Edge, (-1) ^ (v ∘ edgeEquiv) e *
      qInt (A ^ 2) (((v ∘ edgeEquiv) e : ℕ) + 1) = ∏ i : Fin 5, loop A (v i) :=
    Fintype.prod_equiv edgeEquiv _ _ fun e => rfl
  have hface (g : Fin 4 × Bool → K) : ∏ f : triangulation.Face, g f =
      ∏ k : Fin 4, g (k, true) * g (k, false) :=
    (Fintype.prod_prod_type g).trans (Fintype.prod_congr _ _ fun k => Fintype.prod_bool _)
  have htet (g : Bool × Bool → K) : ∏ t : triangulation.Tet, g t =
      g (true, true) * g (true, false) * (g (false, true) * g (false, false)) :=
    (Fintype.prod_prod_type g).trans (by simp only [Fintype.prod_bool])
  have side_eq (f : Fin 4 × Bool) {i j k : Fin 5} (h : sideLabels (side (f, false)) = {i, j, k})
      (ha : Admissible r (v i) (v j) (v k)) :
      triangulation.faceWeight A (v ∘ edgeEquiv) f = tri A r (v i) (v j) (v k) := by
    rw [tri, if_pos ha]
    exact faceSymbol_congr A ((sideColours_eq v _).trans (by rw [h]; rfl))
  have h1' := h1.rotate.rotate
  have h2' := h2.rotate.rotate
  have h3' := h3.rotate.rotate
  have h4' := h4.rotate.rotate
  have t0 : triangulation.tetWeight A (v ∘ edgeEquiv) (false, false) =
      tetra A r (v 0) (v 1) (v 2) (v 4) (v 4) (v 3) :=
    (if_pos ⟨h0, h1'.swap_right, h2'.swap_right, h3'⟩).symm
  have t1 : triangulation.tetWeight A (v ∘ edgeEquiv) (false, true) =
      tetra A r (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) :=
    (if_pos ⟨h0, h1', h2', h4'⟩).symm
  have t2 : triangulation.tetWeight A (v ∘ edgeEquiv) (true, false) =
      tetra A r (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) := by
    rw [(by rw [tetra_swap01, tetra_swap12, tetra_swap01] :
      tetra A r (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) =
        tetra A r (v 2) (v 1) (v 0) (v 4) (v 3) (v 3))]
    exact (if_pos ⟨h0.rotate.rotate.swap_right, h4', h2'.swap_right, h1'.swap_right⟩).symm
  have t3 : triangulation.tetWeight A (v ∘ edgeEquiv) (true, true) =
      tetra A r (v 0) (v 1) (v 2) (v 4) (v 4) (v 3) := by
    rw [(by rw [tetra_swap01, tetra_swap12, tetra_swap01] :
      tetra A r (v 0) (v 1) (v 2) (v 4) (v 4) (v 3) =
        tetra A r (v 2) (v 1) (v 0) (v 3) (v 4) (v 4))]
    exact (if_pos ⟨h0.rotate.rotate.swap_right, h3', h2', h1'⟩).symm
  rw [hedge, hface, htet, Fin.prod_univ_five, Fin.prod_univ_four,
    side_eq (0, true) (by decide) h0, side_eq (0, false) (by decide) h0,
    side_eq (1, true) (by decide) h2, side_eq (1, false) (by decide) h2,
    side_eq (2, true) (by decide) h1, side_eq (2, false) (by decide) h1,
    side_eq (3, true) (by decide) h4, side_eq (3, false) (by decide) h3, t0, t1, t2, t3]
  ring

/-- The colouring with given colours of the edges. -/
def colouring (p : (ℕ × ℕ) × ℕ × ℕ × ℕ) : triangulation.Edge → ℕ :=
  ![p.2.1, p.2.2.1, p.2.2.2, p.1.1, p.1.2] ∘ edgeEquiv

/-- The sum over the admissible colourings with even colours. -/
theorem sum_kauffmanLinsWeight (hq : QIntNeZero (K := K) (A ^ 2) r) :
    ∑ c ∈ (triangulation.admissibleColourings r).filter fun c => ∀ e, Even (c e),
      triangulation.kauffmanLinsWeight A c =
    ∑ a ∈ range (r - 1), ∑ b ∈ range (r - 1), if Even a ∧ Even b then loop A a * loop A b *
      ∑ p ∈ range (r - 1) ×ˢ range (r - 1) ×ˢ range (r - 1),
        loop A p.1 * loop A p.2.1 * loop A p.2.2 *
          (tetra A r p.1 p.2.1 p.2.2 b b a * tetra A r p.1 p.2.1 p.2.2 a a b *
            tri A r p.1 p.2.1 p.2.2) ^ 2 *
          (tri A r a b p.1 ^ 2 * tri A r a b p.2.1 ^ 2 *
            (tri A r b b p.2.2 * tri A r a a p.2.2)) else 0 := by
  classical
  let G (q : (ℕ × ℕ) × ℕ × ℕ × ℕ) : K := if Even q.1.1 ∧ Even q.1.2 then
    loop A q.1.1 * loop A q.1.2 * (loop A q.2.1 * loop A q.2.2.1 * loop A q.2.2.2 *
      (tetra A r q.2.1 q.2.2.1 q.2.2.2 q.1.2 q.1.2 q.1.1 *
        tetra A r q.2.1 q.2.2.1 q.2.2.2 q.1.1 q.1.1 q.1.2 * tri A r q.2.1 q.2.2.1 q.2.2.2) ^ 2 *
      (tri A r q.1.1 q.1.2 q.2.1 ^ 2 * tri A r q.1.1 q.1.2 q.2.2.1 ^ 2 *
        (tri A r q.1.2 q.1.2 q.2.2.2 * tri A r q.1.1 q.1.1 q.2.2.2))) else 0
  set D := (triangulation.admissibleColourings r).filter fun c => ∀ e, Even (c e) with hD
  let B := (range (r - 1) ×ˢ range (r - 1)) ×ˢ range (r - 1) ×ˢ range (r - 1) ×ˢ range (r - 1)
  have hmem (v : Fin 5 → ℕ) : v ∘ edgeEquiv ∈ D ↔ (∀ i, v i < r - 1 ∧ Even (v i)) ∧
      ∀ x : (Bool × Bool) × Fin 4,
        Admissible r (triangulation.sideColours (v ∘ edgeEquiv) x).1
          (triangulation.sideColours (v ∘ edgeEquiv) x).2.1
          (triangulation.sideColours (v ∘ edgeEquiv) x).2.2 := by
    have h1 (P : ℕ → Prop) : (∀ e, P ((v ∘ edgeEquiv) e)) ↔ ∀ i, P (v i) :=
      edgeEquiv.forall_congr fun e => Iff.rfl
    rw [hD, mem_filter, GluedTetrahedra.admissibleColourings, mem_filter, Fintype.mem_piFinset,
      h1 (· ∈ range (r - 1)), h1 Even]
    simp only [mem_range, forall_and]
    exact and_right_comm
  have hinv (c : triangulation.Edge → ℕ) : colouring ((c (edgeEquiv.symm 3), c (edgeEquiv.symm 4)),
      c (edgeEquiv.symm 0), c (edgeEquiv.symm 1), c (edgeEquiv.symm 2)) = c := funext fun e => by
    obtain ⟨i, rfl⟩ := edgeEquiv.symm.surjective e
    rw [colouring, Function.comp_apply, Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  trans ∑ q ∈ B, G q
  · rw [← sum_filter_of_ne (p := fun q => colouring q ∈ D) (s := B) (f := G)]
    · symm
      refine sum_nbij' colouring (fun c => ((c (edgeEquiv.symm 3), c (edgeEquiv.symm 4)),
        c (edgeEquiv.symm 0), c (edgeEquiv.symm 1), c (edgeEquiv.symm 2)))
        (fun q hq => (mem_filter.1 hq).2) (fun c hc => mem_filter.2 ⟨?_, ?_⟩) (fun q _ => ?_)
        (fun c _ => hinv c) fun q hq' => ?_
      · have h e : c e ∈ range (r - 1) :=
          Fintype.mem_piFinset.1 (mem_filter.1 (mem_filter.1 hc).1).1 e
        exact mem_product.2 ⟨mem_product.2 ⟨h _, h _⟩,
          mem_product.2 ⟨h _, mem_product.2 ⟨h _, h _⟩⟩⟩
      · rwa [hinv]
      · simp [colouring]
      · obtain ⟨h1, h2⟩ := (hmem _).1 (mem_filter.1 hq').2
        exact (if_pos ⟨(h1 3).2, (h1 4).2⟩).trans (kauffmanLinsWeight_eq hq h2).symm
    · intro q hB h
      have hE : Even q.1.1 ∧ Even q.1.2 := by_contra fun h' => h (if_neg h')
      rw [show G q = _ from if_pos hE] at h
      simp only [ne_eq, pow_eq_zero_iff two_ne_zero, mul_eq_zero, not_or] at h
      obtain ⟨-, ⟨-, -, h0⟩, ⟨h1, h2⟩, h3, h4⟩ := h
      have a1 := admissible_of_tri_ne_zero h1
      have a2 := admissible_of_tri_ne_zero h2
      have a3 := admissible_of_tri_ne_zero h3
      have even_of {i j k : ℕ} (hk : Admissible r i j k) (hi : Even i) (hj : Even j) : Even k :=
        (Nat.even_add.1 hk.2.2.2.2.2.2.1).1 (hi.add hj)
      simp only [B, mem_product, mem_range] at hB
      refine (hmem _).2 ⟨fun i => ?_, (admissible_iff _).2
        ⟨admissible_of_tri_ne_zero h0, a1, a2, a3, admissible_of_tri_ne_zero h4⟩⟩
      fin_cases i
      exacts [⟨hB.2.1, even_of a1 hE.1 hE.2⟩, ⟨hB.2.2.1, even_of a2 hE.1 hE.2⟩,
        ⟨hB.2.2.2, even_of a3 hE.2 hE.2⟩, ⟨hB.1.1, hE.1⟩, ⟨hB.1.2, hE.2⟩]
  · rw [sum_product, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    dsimp only [G]
    split_ifs
    · rw [mul_sum]
    · rw [sum_const_zero]

/-- At a root of unity of odd order only the multiples of the order have quantum integer zero. -/
theorem qInt_eq_zero_iff {v : Kˣ} {n : ℕ} (hn : 1 ≤ n) (hv : IsPrimitiveRoot v (2 * n + 1))
    (m : ℕ) : qInt v (m : ℤ) = (0 : K) ↔ 2 * n + 1 ∣ m := by
  have h (k : ℕ) : ((v ^ k : Kˣ) : K) - ((v ^ (-(k : ℤ)) : Kˣ) : K) = 0 ↔ 2 * n + 1 ∣ k := by
    rw [sub_eq_zero, Units.val_inj, zpow_neg, zpow_natCast, eq_inv_iff_mul_eq_one, ← pow_add,
      hv.pow_eq_one_iff_dvd, ← two_mul]
    exact (Nat.coprime_two_right.2 (odd_two_mul_add_one n)).dvd_mul_left
  have h1 : (v : K) - (v⁻¹ : Kˣ) ≠ 0 := fun e => by
    have := Nat.le_of_dvd one_pos ((h 1).1 (by simpa using e))
    omega
  rw [← h m, ← zpow_natCast, ← sub_inv_mul_qInt, mul_eq_zero, or_iff_right h1]

/-- **The `SO(3)` state sum of the interval bundle over the Klein bottle** at the odd level
`r = 2 n + 1` is the number `n = (r - 1) / 2` of the even colours. -/
theorem turaevViroSO3_eq {n : ℕ} (hn : 1 ≤ n) (hA : IsPrimitiveRoot (A ^ 2) (2 * n + 1)) :
    triangulation.turaevViroSO3 (2 * n + 1) A = n := by
  have hq : QIntNeZero (K := K) (A ^ 2) (2 * n + 1) := fun m h0 h1 h =>
    (Nat.le_of_dvd h0 ((qInt_eq_zero_iff hn hA m).1 h)).not_gt h1
  have hr0 := (qInt_eq_zero_iff hn hA (2 * n + 1)).2 dvd_rfl
  rw [GluedTetrahedra.turaevViroSO3, sum_kauffmanLinsWeight hq, Nat.card_congr vertexEquiv,
    Nat.card_unique, pow_one]
  have := (hA.map_of_injective (f := Units.coeHom K) Units.val_injective).neZero'
  simp only [sum_square hq hr0]
  rw [sum_cone hq hr0 rfl, mul_left_comm, div_mul_eq_mul_div, sum_even_loop_sq hn hA,
    div_self (neg_ne_zero.2 (NeZero.ne _)), mul_one]

end TuraevViro.KleinBundle

end
