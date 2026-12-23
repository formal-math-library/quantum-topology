import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwoSelfPair.Square
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwoSelfPair.Walks
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching
import Canon.Lemmas.LambdaLattice.Shift

/-!
# No standard lattice has the smaller graph of `2D2` as both graphs

Let frames of the rows `0` and `1` of a standard λ-lattice run along the square with the smaller
graph of `2D2` on all sides. At the level six the two walks to the vertex of depth six give a
corner of matrices of size two, and `x ↦ shift x` makes a representation of `A 0 4` in it. The
shift of `A 0 3` commutes with the first two levels, so by the exchange identity of the cells it
is diagonal there, and so is the shift of `A 1 4`, which commutes with `A 0 3`. But these two
generate the matrices at the vertex of depth four, and such a representation is not commutative.

## Main results

* `FarTopology.Subfactor.not_twoDTwoSelfFrames`: there are no such frames.
* `FarTopology.Subfactor.not_isShapeMatching_twoDTwoSelf`: no graphs are matched with the square.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The two vertices of depth three. -/
private def pair : Fin 2 → Fin 4 := ![1, 2]

/-- An even vertex of the row `0`. -/
private abbrev xv (i : Fin 4) : Fin 4 ⊕ Fin 4 := .inl i

/-- An odd vertex of the row `0`. -/
private abbrev yv (i : Fin 4) : Fin 4 ⊕ Fin 4 := .inr i

/-- An even vertex of the row `1`. -/
private abbrev uv (i : Fin 4) : Fin 4 ⊕ Fin 4 := .inl i

/-- An odd vertex of the row `1`. -/
private abbrev zv (i : Fin 4) : Fin 4 ⊕ Fin 4 := .inr i

/-- The edges at the two vertices of depth three. -/
private theorem pair_edges (a : Fin 2) :
    twoDTwoSelfGraded.topShape.adj (xv 1) (yv (pair a)) ∧
      twoDTwoSelfGraded.topShape.adj (yv (pair a)) (xv 1) ∧
      twoDTwoSelfGraded.topShape.adj (yv (pair a)) (xv 2) ∧
      twoDTwoSelfGraded.bottomShape.adj (uv 1) (zv (pair a)) ∧
      twoDTwoSelfGraded.bottomShape.adj (zv (pair a)) (uv 1) ∧
      twoDTwoSelfGraded.bottomShape.adj (zv (pair a)) (uv 2) ∧ (pair a = 1 ∨ pair a = 2) := by
  fin_cases a <;> decide

variable {F : RowFrame L 0 twoDTwoSelfGraded.topShape}
  {E : RowFrame L 1 twoDTwoSelfGraded.bottomShape}
  (V : VertFrame F E twoDTwoSelfGraded.sideShape)

/-- The start of the walks of the row `0`. -/
private def start : 𝔄 := V.vert (yv 0) (uv 0) 0

/-- Back to the base. -/
private def back : 𝔄 := start V * F.hop (yv 0) (xv 0) 1

/-- Up to the depth two. -/
private def up : 𝔄 := start V * F.hop (yv 0) (xv 1) 1

/-- Up to a vertex of depth three. -/
private def three (a : Fin 2) : 𝔄 := up V * F.hop (xv 1) (yv (pair a)) 2

/-- Up to the vertex of depth four. -/
private def four (a : Fin 2) : 𝔄 := three V a * F.hop (yv (pair a)) (xv 2) 3

/-- Up to the vertex of depth five. -/
private def five (a : Fin 2) : 𝔄 := four V a * F.hop (xv 2) (yv 3) 4

/-- Up to the vertex of depth six. -/
private def six (a : Fin 2) : 𝔄 := five V a * F.hop (yv 3) (xv 3) 5

/-- Back to the base and up to a vertex of depth three. -/
private def late (a : Fin 2) : 𝔄 :=
  back V * F.hop (xv 0) (yv 0) 2 * F.hop (yv 0) (xv 1) 3 * F.hop (xv 1) (yv (pair a)) 4

/-- The walk of the row `1` to a vertex of depth three. -/
private def low (E : RowFrame L 1 twoDTwoSelfGraded.bottomShape) (b : Fin 2) : 𝔄 :=
  1 * E.hop (uv 0) (zv 0) 0 * E.hop (zv 0) (uv 1) 1 * E.hop (uv 1) (zv (pair b)) 2

/-- The walk of the row `1` to the vertex of depth four. -/
private def lowFour (E : RowFrame L 1 twoDTwoSelfGraded.bottomShape) (b : Fin 2) : 𝔄 :=
  low E b * E.hop (zv (pair b)) (uv 2) 3

/-- The start ends at the vertex of depth one and is unitary. -/
private theorem start_spec :
    EndsAt F (start V) (yv 0) 1 ∧ start V * star (start V) = 1 ∧
      star (1 : 𝔄) * start V = (1 : ℂ) • V.vert (yv 0) (uv 0) 0 := by
  have hc : twoDTwoSelfGraded.bottomShape.At (uv 0) 0 := GradedShape.at_base
  have ha : twoDTwoSelfGraded.sideShape.vadj (yv 0) (uv 0) := by decide
  refine ⟨⟨by decide, V.vert_mem _ _ _ ha hc, V.vert_mul_proj ha hc⟩, ?_,
    by rw [star_one, one_mul, one_smul]; rfl⟩
  have h := V.sum_vert (uv 0) 0 hc
  rw [show E.proj (uv 0) 0 = 1 from E.proj_base, Finset.sum_eq_single (yv 0)] at h
  · rwa [if_pos ha] at h
  · intro a _ hne
    rw [if_neg]
    revert a
    decide
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The walks of the row `0`. -/
private theorem ends (a : Fin 2) :
    EndsAt F (back V) (xv 0) 2 ∧ EndsAt F (up V) (xv 1) 2 ∧
      EndsAt F (three V a) (yv (pair a)) 3 ∧ EndsAt F (four V a) (xv 2) 4 ∧
      EndsAt F (five V a) (yv 3) 5 ∧ EndsAt F (six V a) (xv 3) 6 ∧
      EndsAt F (late V a) (yv (pair a)) 5 := by
  obtain ⟨e1, -, e2, -⟩ := pair_edges a
  obtain ⟨h1, -, -⟩ := start_spec V
  have hb : EndsAt F (back V) (xv 0) 2 := h1.step (by decide)
  have hu : EndsAt F (up V) (xv 1) 2 := h1.step (by decide)
  have h3 : EndsAt F (three V a) (yv (pair a)) 3 := hu.step e1
  have h4 : EndsAt F (four V a) (xv 2) 4 := h3.step e2
  have h5 : EndsAt F (five V a) (yv 3) 5 := h4.step (by decide)
  have l4 := hb.step (b := yv 0) (by decide)
  have l5 := l4.step (b := xv 1) (by decide)
  exact ⟨hb, hu, h3, h4, h5, h5.step (by decide), l5.step e1⟩

/-- The walks of the row `1`. -/
private theorem low_ends (b : Fin 2) :
    EndsAt E (low E b) (zv (pair b)) 3 ∧ EndsAt E (lowFour E b) (uv 2) 4 := by
  obtain ⟨-, -, -, e1, -, e2, -⟩ := pair_edges b
  have l0 : EndsAt E (1 : 𝔄) (uv 0) 0 := endsAt_one
  have l1 := l0.step (b := zv 0) (by decide)
  have l2 := l1.step (b := uv 1) (by decide)
  have h : EndsAt E (low E b) (zv (pair b)) 3 := l2.step e1
  exact ⟨h, h.step e2⟩

/-- The walks to the depths three, five and six are orthonormal. -/
private theorem orthonormal (a b : Fin 2) :
    (star (three V a) * three V b = if a = b then F.proj (yv (pair a)) 3 else 0) ∧
      (star (five V a) * five V b = if a = b then F.proj (yv 3) 5 else 0) ∧
      (star (six V a) * six V b = if a = b then F.proj (xv 3) 6 else 0) := by
  obtain ⟨h1, h1', -⟩ := start_spec V
  have hs : star (start V) * start V = F.proj (yv 0) 1 :=
    V.star_vert_mul_vert _ _ _ (by decide) GradedShape.at_base
  have hu : star (up V) * up V = F.proj (xv 1) 2 := by
    rw [up, star_mul, mul_assoc, ← mul_assoc (star (start V)), hs,
      F.proj_mul_hop _ _ _ (by decide) h1.isAt, F.star_hop_mul_hop _ _ _ (by decide) h1.isAt]
  have h2 := (ends V a).2.1.isAt
  have h3 : star (three V a) * three V b = if a = b then F.proj (yv (pair a)) 3 else 0 := by
    rw [three, three, star_mul, mul_assoc, ← mul_assoc (star (up V)), hu,
      F.proj_mul_hop _ _ _ (pair_edges b).1 h2]
    split_ifs with hab
    · subst hab
      exact F.star_hop_mul_hop _ _ _ (pair_edges a).1 h2
    · refine F.star_hop_mul_hop_ne (pair_edges a).1 (pair_edges b).1 ?_ h2
      revert hab a b
      decide
  have h4 : star (four V a) * four V b = if a = b then F.proj (xv 2) 4 else 0 := by
    rw [four, four, star_mul, mul_assoc, ← mul_assoc (star (three V a)), h3]
    split_ifs with hab
    · subst hab
      rw [F.proj_mul_hop _ _ _ (pair_edges a).2.2.1 (ends V a).2.2.1.isAt,
        F.star_hop_mul_hop _ _ _ (pair_edges a).2.2.1 (ends V a).2.2.1.isAt]
    · rw [zero_mul, mul_zero]
  have h5 : star (five V a) * five V b = if a = b then F.proj (yv 3) 5 else 0 := by
    rw [five, five, star_mul, mul_assoc, ← mul_assoc (star (four V a)), h4]
    split_ifs
    · rw [F.proj_mul_hop _ _ _ (by decide) (by decide),
        F.star_hop_mul_hop _ _ _ (by decide) (by decide)]
    · rw [zero_mul, mul_zero]
  refine ⟨h3, h5, ?_⟩
  rw [six, six, star_mul, mul_assoc, ← mul_assoc (star (five V a)), h5]
  split_ifs
  · rw [F.proj_mul_hop _ _ _ (by decide) (by decide),
      F.star_hop_mul_hop _ _ _ (by decide) (by decide)]
  · rw [zero_mul, mul_zero]

/-- The walks of the row `0` of four edges with an end below the depth four. -/
private def others : Fin 6 → 𝔄 × Fin 4 :=
  ![(back V * F.hop (xv 0) (yv 0) 2 * F.hop (yv 0) (xv 0) 3, 0),
    (back V * F.hop (xv 0) (yv 0) 2 * F.hop (yv 0) (xv 1) 3, 1),
    (up V * F.hop (xv 1) (yv 0) 2 * F.hop (yv 0) (xv 0) 3, 0),
    (up V * F.hop (xv 1) (yv 0) 2 * F.hop (yv 0) (xv 1) 3, 1),
    (three V 0 * F.hop (yv (pair 0)) (xv 1) 3, 1), (three V 1 * F.hop (yv (pair 1)) (xv 1) 3, 1)]

/-- They end where they say. -/
private theorem others_ends (k : Fin 6) :
    EndsAt F (others V k).1 (xv (others V k).2) 4 ∧ ((others V k).2 = 0 ∨ (others V k).2 = 1) := by
  obtain ⟨hb, hu, -⟩ := ends V 0
  have hb' := hb.step (b := yv 0) (by decide)
  have hu' := hu.step (b := yv 0) (by decide)
  have b0 := hb'.step (b := xv 0) (by decide)
  have b1 := hb'.step (b := xv 1) (by decide)
  have u0 := hu'.step (b := xv 0) (by decide)
  have u1 := hu'.step (b := xv 1) (by decide)
  fin_cases k
  · exact ⟨b0, .inl rfl⟩
  · exact ⟨b1, .inr rfl⟩
  · exact ⟨u0, .inl rfl⟩
  · exact ⟨u1, .inr rfl⟩
  · exact ⟨(ends V 0).2.2.1.step (pair_edges 0).2.1, .inr rfl⟩
  · exact ⟨(ends V 1).2.2.1.step (pair_edges 1).2.1, .inr rfl⟩

/-- The unit at the levels two and four. -/
private theorem one_eq :
    (1 : 𝔄) = back V * star (back V) + up V * star (up V) ∧
      (1 : 𝔄) = four V 0 * star (four V 0) + four V 1 * star (four V 1) +
        ∑ k, (others V k).1 * star (others V k).1 := by
  obtain ⟨h1, h1', -⟩ := start_spec V
  have e2 : (1 : 𝔄) = back V * star (back V) + up V * star (up V) := by
    rw [← h1', h1.mul_star_eq_sum]
    simp (disch := decide) [Fintype.sum_sum_type, Fin.sum_univ_four, twoDTwoBottom,
      GradedSquare.crossRel, back, up]
  refine ⟨e2, ?_⟩
  obtain ⟨hb, hu, h30, -⟩ := ends V 0
  obtain ⟨-, -, h31, -⟩ := ends V 1
  have hb' := hb.step (b := yv 0) (by decide)
  have hu' := hu.step (b := yv 0) (by decide)
  have eb := hb.mul_star_eq_sum
  have eu := hu.mul_star_eq_sum
  have eb' := hb'.mul_star_eq_sum
  have eu' := hu'.mul_star_eq_sum
  have e0 := h30.mul_star_eq_sum
  have e1 := h31.mul_star_eq_sum
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, GradedSquare.crossRel, twoDTwoBottom, three, pair]
    at eb eu eb' eu' e0 e1
  simp [Fin.sum_univ_six, others, four, three, pair]
  grind

/-- The walks of the row `1` of four edges with an end below the depth four. -/
private def lowOthers (E : RowFrame L 1 twoDTwoSelfGraded.bottomShape) : Fin 6 → 𝔄 × Fin 4 :=
  let C := 1 * E.hop (uv 0) (zv 0) 0
  ![(C * E.hop (zv 0) (uv 0) 1 * E.hop (uv 0) (zv 0) 2 * E.hop (zv 0) (uv 0) 3, 0),
    (C * E.hop (zv 0) (uv 0) 1 * E.hop (uv 0) (zv 0) 2 * E.hop (zv 0) (uv 1) 3, 1),
    (C * E.hop (zv 0) (uv 1) 1 * E.hop (uv 1) (zv 0) 2 * E.hop (zv 0) (uv 0) 3, 0),
    (C * E.hop (zv 0) (uv 1) 1 * E.hop (uv 1) (zv 0) 2 * E.hop (zv 0) (uv 1) 3, 1),
    (low E 0 * E.hop (zv (pair 0)) (uv 1) 3, 1), (low E 1 * E.hop (zv (pair 1)) (uv 1) 3, 1)]

/-- They end where they say. -/
private theorem lowOthers_ends (k : Fin 6) :
    EndsAt E (lowOthers E k).1 (uv (lowOthers E k).2) 4 ∧
      ((lowOthers E k).2 = 0 ∨ (lowOthers E k).2 = 1) := by
  have h1 : EndsAt E (1 * E.hop (uv 0) (zv 0) 0) (zv 0) 1 :=
    endsAt_one.step (show twoDTwoSelfGraded.bottomShape.adj (uv 0) (zv 0) by decide)
  have h0' := (h1.step (b := uv 0) (by decide)).step (b := zv 0) (by decide)
  have h1' := (h1.step (b := uv 1) (by decide)).step (b := zv 0) (by decide)
  have b0 := h0'.step (b := uv 0) (by decide)
  have b1 := h0'.step (b := uv 1) (by decide)
  have u0 := h1'.step (b := uv 0) (by decide)
  have u1 := h1'.step (b := uv 1) (by decide)
  fin_cases k
  · exact ⟨b0, .inl rfl⟩
  · exact ⟨b1, .inr rfl⟩
  · exact ⟨u0, .inl rfl⟩
  · exact ⟨u1, .inr rfl⟩
  · exact ⟨(low_ends 0).1.step (pair_edges 0).2.2.2.2.1, .inr rfl⟩
  · exact ⟨(low_ends 1).1.step (pair_edges 1).2.2.2.2.1, .inr rfl⟩

/-- The unit of the row `1` at the level four. -/
private theorem low_one_eq :
    (1 : 𝔄) = lowFour E 0 * star (lowFour E 0) + lowFour E 1 * star (lowFour E 1) +
      ∑ k, (lowOthers E k).1 * star (lowOthers E k).1 := by
  have h0 : EndsAt E (1 : 𝔄) (uv 0) 0 := endsAt_one
  have h1 := h0.step (b := zv 0) (by decide)
  have h20 := h1.step (b := uv 0) (by decide)
  have h21 := h1.step (b := uv 1) (by decide)
  have h30 := h20.step (b := zv 0) (by decide)
  have h31 := h21.step (b := zv 0) (by decide)
  have h32 := (low_ends (E := E) 0).1
  have h33 := (low_ends (E := E) 1).1
  have e0 := h0.mul_star_eq_sum
  have e1 := h1.mul_star_eq_sum
  have e20 := h20.mul_star_eq_sum
  have e21 := h21.mul_star_eq_sum
  have e30 := h30.mul_star_eq_sum
  have e31 := h31.mul_star_eq_sum
  have e32 := h32.mul_star_eq_sum
  have e33 := h33.mul_star_eq_sum
  simp [Fintype.sum_sum_type, Fin.sum_univ_four, GradedSquare.crossRel, twoDTwoBottom, low, pair]
    at e0 e1 e20 e21 e30 e31 e32 e33
  simp [Fin.sum_univ_six, lowOthers, lowFour, low, pair]
  grind

include V in
/-- An element that ends above the depth four is carried by the two walks to it. -/
private theorem low_expand {R : 𝔄} (hR : EndsAt F R (yv 3) 5) :
    R = ∑ b, lowFour E b * (star (lowFour E b) * R) := by
  conv_lhs => rw [← one_mul R, low_one_eq (E := E), add_mul, Finset.sum_mul]
  rw [Finset.sum_eq_zero (fun k _ => ?_), add_zero, Fin.sum_univ_two, add_mul, mul_assoc,
    mul_assoc]
  obtain ⟨hk, hu⟩ := lowOthers_ends (E := E) k
  rw [mul_assoc, star_mul_eq_zero V hk hR, mul_zero]
  rcases hu with hu | hu <;> rw [hu] <;> decide

/-- A corner of the row `1` at the vertex of depth four is read off the two walks to it. -/
private theorem low_corner {X : 𝔄} (hX : X ∈ L.alg 1 5) (b : Fin 2) :
    star (lowFour E b) * X =
      ∑ c, star (lowFour E b) * X * lowFour E c * star (lowFour E c) := by
  conv_lhs => rw [← mul_one (star (lowFour E b) * X), low_one_eq (E := E), mul_add, Finset.mul_sum]
  rw [Finset.sum_eq_zero (fun k _ => ?_), add_zero, Fin.sum_univ_two, mul_add, ← mul_assoc,
    ← mul_assoc]
  obtain ⟨hk, hu⟩ := lowOthers_ends (E := E) k
  rw [← mul_assoc, (low_ends b).2.corner_ne hk ?_ hX, zero_mul]
  rcases hu with hu | hu <;> rw [hu] <;> decide

/-- The factor of the walk through the base. -/
private def lateCoeff (b a : Fin 2) : ℂ :=
  conj (V.cell (yv 0) (xv 0) (uv 0) (zv 0)) * conj (V.cell (xv 0) (yv 0) (zv 0) (uv 1)) *
    conj (V.cell (yv 0) (xv 1) (uv 1) (zv (pair b))) *
    conj (V.cell (xv 1) (yv (pair a)) (zv (pair b)) (uv 2))

/-- The factor of the walk up to the depth four. -/
private def fourCoeff (b a : Fin 2) : ℂ :=
  conj (V.cell (yv 0) (xv 1) (uv 0) (zv 0)) * conj (V.cell (xv 1) (yv (pair a)) (zv 0) (uv 1)) *
    conj (V.cell (yv (pair a)) (xv 2) (uv 1) (zv (pair b)))

/-- The factor of the walk up to the depth five. -/
private def fiveCoeff (b a : Fin 2) : ℂ :=
  fourCoeff V b a * conj (V.cell (xv 2) (yv 3) (zv (pair b)) (uv 2))

/-- The collapses. -/
private theorem collapse (b a : Fin 2) :
    star (low E b) * four V a = fourCoeff V b a • V.vert (xv 2) (zv (pair b)) 3 ∧
      star (lowFour E b) * five V a = fiveCoeff V b a • V.vert (yv 3) (uv 2) 4 ∧
      star (lowFour E b) * late V a = lateCoeff V b a • V.vert (yv (pair a)) (uv 2) 4 := by
  obtain ⟨-, -, h⟩ := start_spec V
  have s1 := collapse_step V (b := xv 1) (d := zv 0) h (by decide) (by decide)
  have s2 := collapse_step V (b := yv (pair a)) (d := uv 1) s1 (by fin_cases a <;> decide)
    (by decide)
  have s3 := collapse_step V (b := xv 2) (d := zv (pair b)) s2
    (by fin_cases a <;> fin_cases b <;> decide) (by decide)
  have s4 := collapse_step V (b := yv 3) (d := uv 2) s3
    (by fin_cases b <;> decide) (by fin_cases b <;> decide)
  have t1 := collapse_step V (b := xv 0) (d := zv 0) h (by decide) (by decide)
  have t2 := collapse_step V (b := yv 0) (d := uv 1) t1 (by decide) (by decide)
  have t3 := collapse_step V (b := xv 1) (d := zv (pair b)) t2 (by fin_cases b <;> decide)
    (by decide)
  have t4 := collapse_step V (b := yv (pair a)) (d := uv 2) t3
    (by fin_cases a <;> fin_cases b <;> decide) (by fin_cases b <;> decide)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul, four, three, up, low, fourCoeff] using s3
  · simpa only [one_mul, five, four, three, up, low, lowFour, fourCoeff, fiveCoeff] using s4
  · simpa only [one_mul, late, back, low, lowFour, lateCoeff] using t4

/-- The reflected cells. -/
private theorem conj_cell {x : Fin 4} {u : Fin 4} {z : Fin 4} {y : Fin 4}
    (h : twoDTwoSelfGraded.IsCell x u z y) :
    conj (V.cell (xv x) (yv y) (zv z) (uv u)) =
      twoDTwoSelfGraded.topShape.foldRatio L.modulus (xv x) (yv y) /
        twoDTwoSelfGraded.bottomShape.foldRatio L.modulus (zv z) (uv u) *
      twoDTwoSelfGraded.values V x u z y := by
  have h1 : twoDTwoSelfGraded.topShape.foldRatio L.modulus (xv x) (yv y) ≠ 0 :=
    GradedShape.foldRatio_ne_zero L.modulus_pos _ _
  have h2 : twoDTwoSelfGraded.bottomShape.foldRatio L.modulus (zv z) (uv u) ≠ 0 :=
    GradedShape.foldRatio_ne_zero L.modulus_pos _ _
  rw [twoDTwoSelfGraded.values_eq V h]
  field_simp

/-- The factors are proportional over the two vertices of depth three, and not zero. -/
private theorem coeff_spec (b a : Fin 2) :
    fourCoeff V b a ≠ 0 ∧ fiveCoeff V b a ≠ 0 ∧ lateCoeff V b a ≠ 0 ∧
      lateCoeff V 0 a * fiveCoeff V 1 a = lateCoeff V 1 a * fiveCoeff V 0 a := by
  have hW := twoDTwoSelfGraded.isBiunitary_values V
  have hpa : pair a = 1 ∨ pair a = 2 := (pair_edges a).2.2.2.2.2.2
  have hpb : pair b = 1 ∨ pair b = 2 := (pair_edges b).2.2.2.2.2.2
  obtain ⟨n12, n21, n10, n01, n23⟩ := twoDTwoSelf_ne_zero hW hpa hpb
  have hone : ∀ {x u : Fin 4}, (x, u) = (0, 0) ∨ (x, u) = (0, 1) ∨ (x, u) = (1, 0) →
      twoDTwoSelfGraded.values V x u 0 0 ≠ 0 := fun {x u} h h0 => by
    have h1 : ‖twoDTwoSelfGraded.values V x u 0 0‖ = 1 := by
      rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
        exact hW.norm_eq_one (by decide) (by decide) (by decide)
    rw [h0, norm_zero] at h1
    exact one_ne_zero h1.symm
  have ratio : ∀ (x y z u : Fin 4), twoDTwoSelfGraded.topShape.foldRatio L.modulus (xv x) (yv y) /
      twoDTwoSelfGraded.bottomShape.foldRatio L.modulus (zv z) (uv u) ≠ 0 := fun x y z u =>
    div_ne_zero (GradedShape.foldRatio_ne_zero L.modulus_pos _ _)
      (GradedShape.foldRatio_ne_zero L.modulus_pos _ _)
  have c1 := fun {x u z y} => conj_cell V (x := x) (u := u) (z := z) (y := y)
  have k1 : ∀ a : Fin 2, twoDTwoSelfGraded.IsCell 1 1 0 (pair a) := by decide
  have k2 : ∀ b a : Fin 2, twoDTwoSelfGraded.IsCell 1 2 (pair b) (pair a) := by decide
  have k3 : ∀ b : Fin 2, twoDTwoSelfGraded.IsCell 2 2 (pair b) 3 := by decide
  have four0 : fourCoeff V b a ≠ 0 := by
    rw [fourCoeff, c1 (k1 a)]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (hone (.inr (.inr rfl))))
      (mul_ne_zero (ratio _ _ _ _) n10)) ((map_ne_zero _).2 n21)
  refine ⟨four0, ?_, ?_, ?_⟩
  · rw [fiveCoeff, c1 (k3 b)]
    exact mul_ne_zero four0 (mul_ne_zero (ratio _ _ _ _) n23)
  · rw [lateCoeff, c1 (x := 0) (u := 1) (z := 0) (y := 0) (by decide), c1 (k2 b a)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (hone (.inl rfl)))
      (mul_ne_zero (ratio _ _ _ _) (hone (.inr (.inl rfl))))) ((map_ne_zero _).2 n01))
      (mul_ne_zero (ratio _ _ _ _) n12)
  · have hex := congrArg conj (twoDTwoSelf_exchange hW hpa)
    simp only [map_mul, Complex.conj_conj] at hex
    have hf : twoDTwoSelfGraded.bottomShape.foldRatio L.modulus (zv 1) (uv 2) =
        twoDTwoSelfGraded.bottomShape.foldRatio L.modulus (zv 2) (uv 2) := rfl
    simp only [lateCoeff, fiveCoeff, fourCoeff, c1 (k2 0 a), c1 (k2 1 a), c1 (k3 0), c1 (k3 1)]
    simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one] at hex ⊢
    simp only [GradedSquare.values] at hex ⊢
    rw [hf]
    grind

/-- Behind the base only the two walks through it end at their vertices at the level five. -/
private theorem back_split (a : Fin 2) {X : 𝔄} (hX : X ∈ L.alg 0 5) :
    back V * star (back V) * X * late V a = late V a * (star (late V a) * X * late V a) := by
  obtain ⟨hb, -, -, -, -, -, hla⟩ := ends V a
  obtain ⟨-, -, -, -, -, -, hl0⟩ := ends V 0
  obtain ⟨-, -, -, -, -, -, hl1⟩ := ends V 1
  have h3 := hb.step (b := yv 0) (by decide)
  have h40 := h3.step (b := xv 0) (by decide)
  have h41 := h3.step (b := xv 1) (by decide)
  have r0 := h40.step (b := yv 0) (by decide)
  have r1 := h41.step (b := yv 0) (by decide)
  have eb := hb.mul_star_eq_sum
  have e3 := h3.mul_star_eq_sum
  have e40 := h40.mul_star_eq_sum
  have e41 := h41.mul_star_eq_sum
  set R₀ := back V * F.hop (xv 0) (yv 0) 2 * F.hop (yv 0) (xv 0) 3 * F.hop (xv 0) (yv 0) 4
    with hR₀
  set R₁ := back V * F.hop (xv 0) (yv 0) 2 * F.hop (yv 0) (xv 1) 3 * F.hop (xv 1) (yv 0) 4
    with hR₁
  have key : back V * star (back V) = R₀ * star R₀ + R₁ * star R₁ +
      late V 0 * star (late V 0) + late V 1 * star (late V 1) := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_four, GradedSquare.crossRel, twoDTwoBottom]
      at eb e3 e40 e41
    simp [hR₀, hR₁, late, pair]
    grind
  have hy : ∀ c : Fin 2, (yv 0 : Fin 4 ⊕ Fin 4) ≠ yv (pair c) := by decide
  have hcut : ∀ {T : 𝔄} {v}, EndsAt F T v 5 → v ≠ yv (pair a) →
      T * star T * X * late V a = 0 := fun {T v} hT hv => by
    rw [mul_assoc T, mul_assoc T, hT.corner_ne hla hv hX, mul_zero]
  have z0 : R₀ * star R₀ * X * late V a = 0 := hcut r0 (hy a)
  have z1 : R₁ * star R₁ * X * late V a = 0 := hcut r1 (hy a)
  have hp : ∀ c : Fin 2, c ≠ a → (yv (pair c) : Fin 4 ⊕ Fin 4) ≠ yv (pair a) := fun c =>
    (show ∀ c a : Fin 2, c ≠ a → (yv (pair c) : Fin 4 ⊕ Fin 4) ≠ yv (pair a) by decide) c a
  rw [key, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul, z0, z1, zero_add, zero_add]
  fin_cases a
  · rw [hcut hl1 (hp 1 (by decide)), add_zero]
    simp only [mul_assoc]
    rfl
  · rw [hcut hl0 (hp 0 (by decide)), zero_add]
    simp only [mul_assoc]
    rfl

/-- The corner at the vertex of depth five of what commutes with the first two levels is diagonal.
-/
private theorem five_corner {X : 𝔄} (hX : X ∈ L.alg 1 5)
    (hcomm : ∀ y ∈ L.alg 0 2, y * X = X * y) {a a' : Fin 2} (hne : a ≠ a') :
    star (five V a) * X * five V a' = 0 := by
  have hX0 : X ∈ L.alg 0 5 := L.mem_alg_zero_of_le le_rfl (L.alg_mono _ _ _ _ (Nat.zero_le _)
    le_rfl hX)
  have hat : twoDTwoSelfGraded.bottomShape.At (uv 2) 4 := by decide
  -- the walk through the base is an eigenvector
  obtain ⟨hb, -, -, -, h5, -, hl⟩ := ends V a'
  have hbs : back V * star (back V) * late V a' = late V a' := by
    have h1 : star (start V) * start V = F.proj (yv 0) 1 :=
      V.star_vert_mul_vert _ _ _ (by decide) GradedShape.at_base
    have h2 : star (back V) * back V = F.proj (xv 0) 2 := by
      rw [back, star_mul, mul_assoc, ← mul_assoc (star (start V)), h1,
        F.proj_mul_hop _ _ _ (by decide) (by decide),
        F.star_hop_mul_hop _ _ _ (by decide) (by decide)]
    simp only [late, ← mul_assoc]
    rw [mul_assoc (back V) (star (back V)), h2, hb.mul_proj]
  obtain ⟨μ, hμ⟩ := hl.exists_smul hl hX0
  have heig : X * late V a' = μ • late V a' := by
    calc X * late V a' = back V * star (back V) * X * late V a' := by
          rw [hcomm _ (mul_mem hb.mem (star_mem hb.mem)), mul_assoc, hbs]
      _ = μ • late V a' := by rw [back_split V a' hX0, hμ, mul_smul_comm, hl.mul_proj]
  -- read in the two walks of the row `1`
  choose M hM using fun b c => (low_ends (E := E) b).2.exists_smul (low_ends c).2
    (z := X) (by exact hX)
  have hrow : ∀ (b : Fin 2) {R : 𝔄} {w : 𝔄} {κ : Fin 2 → ℂ},
      (∀ c, star (lowFour E c) * R = κ c • w) → E.proj (uv 2) 4 * w = w →
      star (lowFour E b) * X * R = (∑ c, M b c * κ c) • w := fun b R w κ hκ hw => by
    rw [low_corner hX b, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, hκ c, hM b c, smul_mul_assoc, mul_smul_comm, hw, smul_smul]
  have hw : ∀ y, twoDTwoSelfGraded.sideShape.vadj y (uv 2) →
      E.proj (uv 2) 4 * V.vert y (uv 2) 4 = V.vert y (uv 2) 4 :=
    fun y hy => V.proj_mul_vert y _ _ hy hat
  have hadj : ∀ c : Fin 2, twoDTwoSelfGraded.sideShape.vadj (yv (pair c)) (uv 2) := by decide
  have hM' : ∀ b, ∑ c, M b c * lateCoeff V c a' = μ * lateCoeff V b a' := fun b => by
    have h := hrow b (fun c => (collapse V c a').2.2) (hw _ (hadj a'))
    rw [mul_assoc, heig, mul_smul_comm, (collapse V b a').2.2, smul_smul] at h
    refine smul_left_injective ℂ (fun h0 => ?_) h.symm
    have h1 := V.star_vert_mul_vert _ _ _ (hadj a') hat
    rw [h0, mul_zero] at h1
    exact F.tr_proj_ne_zero (twoDTwoSelfGraded.sideShape.at_succ (hadj a') hat)
      (by rw [← h1, map_zero])
  -- the walks to the depth five are proportional
  obtain ⟨-, -, hl0, hcross⟩ := coeff_spec V 0 a'
  obtain ⟨-, h50, -⟩ := coeff_spec V 0 a'
  have hfive : ∀ b, ∑ c, M b c * fiveCoeff V c a' = μ * fiveCoeff V b a' := fun b => by
    have h := hM' b
    rw [Fin.sum_univ_two] at h ⊢
    refine mul_left_cancel₀ hl0 ?_
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> grind
  have hq : ∀ b, star (lowFour E b) * X * five V a' =
      μ • (star (lowFour E b) * five V a') := fun b => by
    rw [hrow b (fun c => (collapse V c a').2.1) (hw _ (by decide)), hfive b,
      (collapse V b a').2.1, smul_smul]
  obtain ⟨-, -, -, -, h5a, -⟩ := ends V a
  conv_lhs => rw [low_expand V h5a]
  simp only [star_sum, Finset.sum_mul, star_mul, star_star, mul_assoc] at hq ⊢
  rw [Finset.sum_congr rfl fun b _ => by rw [hq b]]
  rw [show (∑ b, star (five V a) * (lowFour E b * (μ • (star (lowFour E b) * five V a')))) =
    μ • (star (five V a) * five V a') by
      conv_rhs => arg 2; arg 2; rw [low_expand V h5]
      simp [Fin.sum_univ_two, mul_add, smul_add]]
  rw [(orthonormal V a a').2.1, if_neg hne, smul_zero]

/-- The representation at the vertex of depth six. -/
private def corner (x : 𝔄) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a a' =>
    L.tr (star (six V a) * L.shift x * six V a') / L.tr (F.proj (xv 3) 6)

/-- Its defining property. -/
private theorem corner_spec {x : 𝔄} (hx : x ∈ L.alg 0 4) (a a' : Fin 2) :
    star (six V a) * L.shift x * six V a' = corner V x a a' • F.proj (xv 3) 6 := by
  have hs : L.shift x ∈ L.alg 0 6 :=
    L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (shift_mem hx)
  obtain ⟨c, hc⟩ := (ends V a).2.2.2.2.2.1.exists_smul (ends V a').2.2.2.2.2.1 (z := L.shift x) hs
  rw [corner, Matrix.of_apply, hc, map_smul, smul_eq_mul, mul_div_assoc,
    div_self (F.tr_proj_ne_zero (ends V a).2.2.2.2.2.1.isAt), mul_one]

/-- The Jones projection at the depth five kills the walks to the depth six. -/
private theorem e_mul_six (a : Fin 2) : L.e 5 * six V a = 0 := by
  have h4 := (ends V a).2.2.2.1
  have hd := F.hop_down (xv 2) (yv 3) 4 (by decide) h4.isAt
  have h0 := F.star_hop_mul_hop_ne (a := yv 3) (b := xv 2) (b' := xv 3) (j := 5)
    (by decide) (by decide) (by decide) (by decide)
  rw [hd, star_smul, star_mul, star_star,
    (L.e_isStarProjection 5 (by omega)).isSelfAdjoint.star_eq, smul_mul_assoc,
    smul_eq_zero] at h0
  rw [six, five, ← mul_assoc, ← mul_assoc,
    show L.e 5 * four V a = four V a * L.e 5 from L.e_mul_comm_of_mem le_rfl h4.mem]
  rcases h0 with h0 | h0
  · exact absurd h0 (by rw [GradedShape.star_foldRatio]
                        exact GradedShape.foldRatio_ne_zero L.modulus_pos _ _)
  · simp only [mul_assoc] at h0 ⊢
    rw [h0, mul_zero]

/-- The walks to a vertex below the depth four are killed. -/
private theorem corner_others {T : 𝔄} {v : Fin 4} (hv : v = 0 ∨ v = 1)
    (hT : EndsAt F T (xv v) 4) : corner V T = 0 := by
  have hat : twoDTwoSelfGraded.topShape.At (xv v) 2 := by rcases hv with rfl | rfl <;> decide
  have hp : F.proj (xv v) 2 ∈ L.alg 0 2 := F.proj_mem _ _ hat
  have he : L.shift T = L.shift T * L.shift (F.proj (xv v) 2) * L.e 5 := by
    conv_lhs => rw [← hT.mul_proj, F.proj_succ_succ _ 2 hat, ← mul_assoc]
    rw [shift_mul, shift_mul, shift_e (by omega)]
  ext a a'
  rw [corner, Matrix.of_apply, he, mul_assoc _ _ (six V a'), mul_assoc _ (L.e 5),
    e_mul_six, mul_zero, mul_zero, map_zero, zero_div, Matrix.zero_apply]

/-- The walks to a vertex below the depth four end below the depth six. -/
private theorem six_mul_others (a : Fin 2) {z T : 𝔄} (hz : z ∈ L.alg 0 6) {v : Fin 4}
    (hv : v = 0 ∨ v = 1) (hT : EndsAt F T (xv v) 4) :
    star (six V a) * z * (T * star T) = 0 := by
  rw [hT.corner_two_steps (R := six V a) (b := xv 3) (ends V a).2.2.2.2.2.1 hz]
  refine Finset.sum_eq_zero fun d _ => if_neg ?_
  rcases hv with rfl | rfl <;> revert d <;> decide

/-- Against the walks to the depth six only they remain. -/
private theorem six_mul_four (a c : Fin 2) {z : 𝔄} (hz : z ∈ L.alg 0 6) :
    star (six V a) * z * (four V c * star (four V c)) =
      star (six V a) * z * six V c * star (six V c) := by
  rw [(ends V c).2.2.2.1.corner_two_steps (R := six V a) (b := xv 3) (ends V a).2.2.2.2.2.1 hz,
    Finset.sum_eq_single (yv 3)]
  · rw [if_pos (by decide)]
    rfl
  · intro d _ hd
    rw [if_neg]
    revert d
    decide
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The representation is multiplicative. -/
private theorem corner_mul {x y : 𝔄} (hx : x ∈ L.alg 0 4) (hy : y ∈ L.alg 0 4) :
    corner V (x * y) = corner V x * corner V y := by
  have hs : L.shift x ∈ L.alg 0 6 :=
    L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (shift_mem hx)
  ext a a'
  have h : star (six V a) * L.shift x =
      ∑ c, star (six V a) * L.shift x * six V c * star (six V c) := by
    conv_lhs => rw [← mul_one (star (six V a) * L.shift x), (one_eq V).2, mul_add, Finset.mul_sum]
    rw [Finset.sum_eq_zero (fun k _ => ?_), add_zero, Fin.sum_univ_two, mul_add,
      six_mul_four V a 0 hs, six_mul_four V a 1 hs]
    exact six_mul_others V a hs (others_ends V k).2 (others_ends V k).1
  have h6 := (ends V a).2.2.2.2.2.1.isAt
  have hm : ∀ c, star (six V a) * L.shift x * six V c * star (six V c) * L.shift y * six V a' =
      (corner V x a c * corner V y c a') • F.proj (xv 3) 6 := fun c => by
    rw [corner_spec V hx, mul_assoc, mul_assoc, ← mul_assoc (star (six V c)), corner_spec V hy,
      smul_mul_assoc, mul_smul_comm, F.proj_mul_proj h6, smul_smul]
  refine smul_left_injective ℂ (fun h0 => F.tr_proj_ne_zero h6 (by rw [h0, map_zero]))
    ((corner_spec V (mul_mem hx hy) a a').symm.trans ?_)
  rw [shift_mul, ← mul_assoc, h, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_congr rfl fun c _ => hm c, ← Finset.sum_smul, Matrix.mul_apply]

/-- What the representation sends to diagonal matrices: the third level of either row. -/
private theorem corner_diagonal (hst : L.IsStandard) {x : 𝔄}
    (hx : x ∈ L.alg 0 3 ∨ x ∈ L.alg 1 4) (a a' : Fin 2) (hne : a ≠ a') :
    corner V x a a' = 0 := by
  have hx4 : x ∈ L.alg 0 4 := hx.elim (L.alg_mono _ _ _ _ le_rfl (by omega) ·)
    (L.alg_mono _ _ _ _ (by omega) le_rfl ·)
  suffices h : star (six V a) * L.shift x * six V a' = 0 by
    rw [corner, Matrix.of_apply, h, map_zero, zero_div]
  rcases hx with hx | hx
  · have hs := shift_mem hx
    have h := five_corner V (L.alg_mono _ _ _ _ (by omega) le_rfl hs)
      (fun y hy => hst 0 2 2 5 le_rfl (by omega) (by omega) y hy _ hs) hne
    simp only [mul_assoc] at h ⊢
    rw [six, six, star_mul]
    simp only [mul_assoc]
    rw [show star (five V a) * (L.shift x * (five V a' * F.hop (yv 3) (xv 3) 5)) =
      star (five V a) * (L.shift x * five V a') * F.hop (yv 3) (xv 3) 5 by simp only [mul_assoc],
      h, zero_mul, mul_zero]
  · have hs := shift_mem hx
    have h3 := (ends V a).2.2.1
    have h3m : three V a * star (three V a) ∈ L.alg 0 3 := mul_mem h3.mem (star_mem h3.mem)
    have hl : ∀ c, star (three V a) * six V c =
        if a = c then F.hop (yv (pair a)) (xv 2) 3 * F.hop (xv 2) (yv 3) 4 *
          F.hop (yv 3) (xv 3) 5 else 0 := fun c => by
      rw [six, five, four, ← mul_assoc, ← mul_assoc, ← mul_assoc, (orthonormal V a c).1]
      split_ifs with hac
      · subst hac
        rw [F.proj_mul_hop _ _ _ (pair_edges a).2.2.1 h3.isAt]
      · simp
    have hleft : star (six V a) * (three V a * star (three V a)) = star (six V a) := by
      have h1 : three V a * star (three V a) * six V a = six V a := by
        rw [mul_assoc, hl a, if_pos rfl, six, five, four]
        simp only [mul_assoc]
      have h2 := congrArg star h1
      rwa [star_mul, star_mul, star_star] at h2
    calc star (six V a) * L.shift x * six V a'
        = star (six V a) * L.shift x * (three V a * star (three V a) * six V a') := by
          conv_lhs => rw [← hleft, mul_assoc (star (six V a)),
            hst 0 3 3 6 le_rfl (by omega) (by omega) _ h3m _ hs]
          simp only [mul_assoc]
      _ = 0 := by rw [mul_assoc (three V a), hl a', if_neg hne, mul_zero, mul_zero]

/-- **There are no frames along the square with the smaller graph of `2D2` on all sides.** -/
theorem not_twoDTwoSelfFrames (hst : L.IsStandard)
    (V : VertFrame F E twoDTwoSelfGraded.sideShape) : False := by
  have hm : ∀ a, four V a ∈ L.alg 0 4 := fun a => (ends V a).2.2.2.1.mem
  have hu : ∀ a b, four V a * star (four V b) ∈ L.alg 0 4 :=
    fun a b => mul_mem (hm a) (star_mem (hm b))
  have hp : ∀ a, four V a * F.proj (xv 2) 4 = four V a := fun a => (ends V a).2.2.2.1.mul_proj
  have h6 := (ends V 0).2.2.2.2.2.1.isAt
  have hone : corner V (1 : 𝔄) = 1 := by
    ext a a'
    rw [corner, Matrix.of_apply, shift_one, mul_one, (orthonormal V a a').2.2, Matrix.one_apply]
    split_ifs
    · exact div_self (F.tr_proj_ne_zero h6)
    · rw [map_zero, zero_div]
  have hadd : ∀ x y : 𝔄, corner V (x + y) = corner V x + corner V y := fun x y => by
    ext a a'
    simp [corner, shift_add, mul_add, add_mul, add_div]
  have hsum : corner V (four V 0 * star (four V 0)) + corner V (four V 1 * star (four V 1)) =
      1 := by
    have hk : ∀ k, corner V ((others V k).1 * star (others V k).1) = 0 := fun k => by
      obtain ⟨he, hv⟩ := others_ends V k
      rw [corner_mul V he.mem (star_mem he.mem), corner_others V hv he, zero_mul]
    rw [← hadd, ← hone]
    conv_rhs => rw [(one_eq V).2, Fin.sum_univ_six]
    simp only [hadd, hk, add_zero]
  have hsplit : ∀ a, corner V (four V a * star (four V a)) =
      corner V (three V a * star (three V a)) := fun a => by
    obtain ⟨-, -, h3, -⟩ := ends V a
    have ht := h3.step (pair_edges a).2.1
    have h := h3.mul_star_eq_sum
    have e : three V a * star (three V a) = three V a * F.hop (yv (pair a)) (xv 1) 3 *
        star (three V a * F.hop (yv (pair a)) (xv 1) 3) + four V a * star (four V a) := by
      fin_cases a <;>
      · simp [Fintype.sum_sum_type, Fin.sum_univ_four, GradedSquare.crossRel, twoDTwoBottom,
          pair, four] at h ⊢
        exact h
    rw [e, hadd, corner_mul V ht.mem (star_mem ht.mem), corner_others V (.inr rfl) ht, zero_mul,
      zero_add]
  have hdiag : ∀ {x : 𝔄}, x ∈ L.alg 0 3 ∨ x ∈ L.alg 1 4 →
      corner V x 0 1 = 0 ∧ corner V x 1 0 = 0 := fun h =>
    ⟨corner_diagonal V hst h 0 1 (by decide), corner_diagonal V hst h 1 0 (by decide)⟩
  have hd3 : ∀ a, corner V (four V a * star (four V a)) 0 1 = 0 ∧
      corner V (four V a * star (four V a)) 1 0 = 0 := fun a => by
    rw [hsplit a]
    have h3 := (ends V a).2.2.1.mem
    exact hdiag (.inl (mul_mem h3 (star_mem h3)))
  -- the units off the diagonal are diagonal
  set Q := low E 0 * star (low E 0) with hQ
  have hQ1 : Q ∈ L.alg 1 4 := mul_mem (low_ends (E := E) 0).1.mem
    (star_mem (low_ends (E := E) 0).1.mem)
  have hQ0 : Q ∈ L.alg 0 4 := L.alg_mono _ _ _ _ (by omega) le_rfl hQ1
  have hoff : ∀ a b, corner V (four V a * star (four V b)) 0 1 = 0 ∧
      corner V (four V a * star (four V b)) 1 0 = 0 := fun a b => by
    have hc : star (four V a) * Q * four V b =
        (conj (fourCoeff V 0 a) * fourCoeff V 0 b) • F.proj (xv 2) 4 := by
      have hl := (collapse V 0 a).1
      rw [hQ, mul_assoc (star (four V a)), mul_assoc (low E 0), (collapse V 0 b).1,
        ← mul_assoc, show star (four V a) * low E 0 = star (star (low E 0) * four V a) by
          rw [star_mul, star_star], hl, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        V.star_vert_mul_vert _ _ _ (by decide) (by decide)]
      rfl
    have e : four V a * star (four V a) * Q * (four V b * star (four V b)) =
        (conj (fourCoeff V 0 a) * fourCoeff V 0 b) • (four V a * star (four V b)) := by
      rw [show four V a * star (four V a) * Q * (four V b * star (four V b)) =
        four V a * (star (four V a) * Q * four V b) * star (four V b) by simp only [mul_assoc],
        hc, mul_smul_comm, hp a, smul_mul_assoc]
    have hne : conj (fourCoeff V 0 a) * fourCoeff V 0 b ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (coeff_spec V 0 a).1) (coeff_spec V 0 b).1
    have hs : corner V (four V a * star (four V a) * Q * (four V b * star (four V b))) =
        (conj (fourCoeff V 0 a) * fourCoeff V 0 b) • corner V (four V a * star (four V b)) := by
      rw [e]
      ext i j
      simp [corner, shift_smul, mul_div_assoc]
    rw [corner_mul V (mul_mem (hu a a) hQ0) (hu b b), corner_mul V (hu a a) hQ0] at hs
    obtain ⟨q1, q2⟩ := hdiag (.inr hQ1)
    obtain ⟨a1, a2⟩ := hd3 a
    obtain ⟨b1, b2⟩ := hd3 b
    have s1 := congrFun₂ hs 0 1
    have s2 := congrFun₂ hs 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, q1, q2, a1, a2, b1, b2, hne] at s1 s2
    exact ⟨s1, s2⟩
  -- so the representation is not unital
  have hmul : ∀ a b, corner V (four V a * star (four V b)) * corner V (four V b * star (four V a))
      = corner V (four V a * star (four V a)) := fun a b => by
    rw [← corner_mul V (hu a b) (hu b a)]
    congr 1
    have hbb : star (four V b) * four V b = F.proj (xv 2) 4 := by
      rw [four, star_mul, mul_assoc, ← mul_assoc (star (three V b)), (orthonormal V b b).1,
        if_pos rfl, F.proj_mul_hop _ _ _ (pair_edges b).2.2.1 (ends V b).2.2.1.isAt,
        F.star_hop_mul_hop _ _ _ (pair_edges b).2.2.1 (ends V b).2.2.1.isAt]
    rw [mul_assoc, ← mul_assoc (star (four V b)), hbb, ← mul_assoc, hp a]
  have horth : corner V (four V 0 * star (four V 0)) * corner V (four V 1 * star (four V 1)) =
      0 := by
    have h01 : star (four V 0) * four V 1 = 0 := by
      rw [four, four, star_mul, mul_assoc, ← mul_assoc (star (three V 0)), (orthonormal V 0 1).1,
        if_neg (by decide), zero_mul, mul_zero]
    rw [← corner_mul V (hu 0 0) (hu 1 1), show four V 0 * star (four V 0) *
      (four V 1 * star (four V 1)) = four V 0 * (star (four V 0) * four V 1) * star (four V 1) by
        simp only [mul_assoc], h01, mul_zero, zero_mul]
    ext i j
    simp [corner, shift_zero]
  obtain ⟨o1, o2⟩ := hoff 0 1
  obtain ⟨o3, o4⟩ := hoff 1 0
  obtain ⟨p1, -⟩ := hd3 0
  obtain ⟨-, p4⟩ := hd3 1
  have m0 := congrFun₂ (hmul 0 1) 0 0
  have m1 := congrFun₂ (hmul 1 0) 0 0
  have s0 := congrFun₂ hsum 0 0
  have z0 := congrFun₂ horth 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, o1, o2, o3, o4, p1, p4] at m0 m1 s0 z0
  grind

/-- **No standard λ-lattice has graphs matched with the square with the smaller graph of `2D2` on
all sides.** -/
theorem not_isShapeMatching_twoDTwoSelf (hst : L.IsStandard)
    {f : twoDTwoSelfGraded.topShape.V ≃ L.PrincipalVertex}
    {g : twoDTwoSelfGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    (h : IsShapeMatching L twoDTwoSelfGraded.topShape twoDTwoSelfGraded.bottomShape
      twoDTwoSelfGraded.sideShape f g) : False := by
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := h.exists_frames
  exact not_twoDTwoSelfFrames hst V

end FarTopology.Subfactor
