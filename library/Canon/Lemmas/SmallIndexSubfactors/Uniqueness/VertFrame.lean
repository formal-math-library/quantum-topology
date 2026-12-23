import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.RowFrameExists
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Strands
import Canon.Lemmas.LambdaLattice.JonesProjections

/-!
# Frames between the first two rows, and their cells

A vertical frame chooses, for frames of the rows `0` and `1`, partial isometries of `A 0 (j + 1)`
between the projections of a vertex of the first graph at the level `j + 1` and of a vertex of the
second at the level `j`, reflected along the levels. The two ways around a square of edges differ
by a unitary change of coordinates, whose entries are the cells.

## Main definitions

* `SmallIndexSubfactors.VertShape`, `SmallIndexSubfactors.VertFrame`.
* `SmallIndexSubfactors.VertFrame.cellAt`, `SmallIndexSubfactors.VertFrame.cell`.

## Main results

* `SmallIndexSubfactors.VertFrame.hop_mul_vert_eq_sum`: the change of coordinates.
* `SmallIndexSubfactors.VertFrame.cellAt_eq_cell`: the cells do not depend on the level.
* `SmallIndexSubfactors.VertFrame.sum_cell_mul_conj`,
  `SmallIndexSubfactors.VertFrame.sum_conj_cell_mul`, `SmallIndexSubfactors.VertFrame.cell_flip`:
  unitarity, and the rule for a reflected square.
-/

noncomputable section

open scoped ComplexConjugate

namespace SmallIndexSubfactors

open LambdaLattice

/-- A relation between the vertices of the graphs of two rows, compatible with the levels. -/
structure VertShape (G H : GradedShape) where
  /-- The relation. -/
  vadj : G.V → H.V → Prop
  /-- The relation is decidable. -/
  [decVadj : DecidableRel vadj]
  at_succ : ∀ {a c j}, vadj a c → H.At c j → G.At a (j + 1)

namespace VertShape

variable {G H : GradedShape} (V : VertShape G H)

/-- The relation is decidable. -/
instance : DecidableRel V.vadj := V.decVadj

/-- The four vertices span a square of edges. -/
abbrev IsSquare (a b : G.V) (c d : H.V) : Prop :=
  G.adj a b ∧ H.adj c d ∧ V.vadj a c ∧ V.vadj b d

/-- A square of edges can be read from the other side. -/
theorem IsSquare.flip {a b : G.V} {c d : H.V} (h : V.IsSquare a b c d) :
    V.IsSquare b a d c :=
  ⟨G.adj_symm h.1, H.adj_symm h.2.1, h.2.2.2, h.2.2.1⟩

end VertShape

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {G H : GradedShape}

/-- A frame between the rows `0` and `1`: partial isometries along the vertical edges. -/
structure VertFrame (F : RowFrame L 0 G) (F' : RowFrame L 1 H) (V : VertShape G H) where
  /-- The partial isometry of a vertical edge at a level. -/
  vert : G.V → H.V → ℕ → 𝔄
  vert_mem : ∀ a c j, V.vadj a c → H.At c j → vert a c j ∈ L.alg 0 (0 + (j + 1))
  star_vert_mul_vert : ∀ a c j, V.vadj a c → H.At c j →
    star (vert a c j) * vert a c j = F.proj a (j + 1)
  proj_mul_vert : ∀ a c j, V.vadj a c → H.At c j → F'.proj c j * vert a c j = vert a c j
  sum_vert : ∀ c j, H.At c j →
    ∑ a, (if V.vadj a c then vert a c j * star (vert a c j) else 0) = F'.proj c j
  vert_succ_succ : ∀ a c j, V.vadj a c → H.At c j →
    vert a c (j + 2) = vert a c j * L.e (j + 2)

/-- A level of the row `1` lies in the next level of the row `0`. -/
theorem mem_zero_of_mem_one {j : ℕ} {x : 𝔄} (hx : x ∈ L.alg 1 (1 + j)) :
    x ∈ L.alg 0 (0 + (j + 1)) :=
  L.alg_mono _ _ _ _ (Nat.zero_le 1) (by omega) hx

namespace VertFrame

variable {F : RowFrame L 0 G} {F' : RowFrame L 1 H} {V : VertShape G H} (U : VertFrame F F' V)

/-- A vertical edge absorbs the projection at its end in the row `0`. -/
theorem vert_mul_proj {a : G.V} {c : H.V} {j : ℕ} (hac : V.vadj a c) (hc : H.At c j) :
    U.vert a c j * F.proj a (j + 1) = U.vert a c j :=
  L.mul_eq_self_of_star_mul_self (F.isStarProjection_proj a (j + 1) (V.at_succ hac hc))
    (U.star_vert_mul_vert a c j hac hc)

/-- The adjoint of a vertical edge absorbs the projection at its end. -/
theorem proj_mul_star_vert {a : G.V} {c : H.V} {j : ℕ} (hac : V.vadj a c) (hc : H.At c j) :
    F.proj a (j + 1) * star (U.vert a c j) = star (U.vert a c j) := by
  conv_rhs => rw [← U.vert_mul_proj hac hc, star_mul, F.star_proj (V.at_succ hac hc)]

/-- A corner between vertices of the two rows is a multiple of the vertical edge between them, and
vanishes if there is none. -/
theorem corner_eq {a : G.V} {c : H.V} {j : ℕ} (hc : H.At c j) (ha : G.At a (j + 1)) {z : 𝔄}
    (hz : z ∈ L.alg 0 (0 + (j + 1))) (hl : F'.proj c j * z = z)
    (hr : z * F.proj a (j + 1) = z) :
    z = if V.vadj a c then
        (L.tr (star (U.vert a c j) * z) / L.tr (F.proj a (j + 1))) • U.vert a c j
      else 0 := by
  have key : z = ∑ b, (if V.vadj b c then U.vert b c j * star (U.vert b c j) * z else 0) := by
    conv_lhs => rw [← hl, ← U.sum_vert c j hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  conv_lhs => rw [key]
  rw [Finset.sum_eq_single a]
  · split_ifs with hac
    · have hs := F.eq_smul_proj ha (mul_mem (star_mem (U.vert_mem a c j hac hc)) hz)
        (by rw [← mul_assoc, U.proj_mul_star_vert hac hc]) (by rw [mul_assoc, hr])
      rw [mul_assoc]
      conv_lhs => rw [hs, mul_smul_comm, U.vert_mul_proj hac hc]
    · rfl
  · intro b _ hb
    split_ifs with hbc
    · rw [mul_assoc, F.eq_zero_of_ne hb (V.at_succ hbc hc) ha
        (mul_mem (star_mem (U.vert_mem b c j hbc hc)) hz)
        (by rw [← mul_assoc, U.proj_mul_star_vert hbc hc]) (by rw [mul_assoc, hr]), mul_zero]
    · rfl
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The paths that turn down first are orthonormal. -/
theorem star_vertHop_mul_vertHop {a a' b : G.V} {c : H.V} {j : ℕ} (hc : H.At c j)
    (hab : G.adj a b) (hab' : G.adj a' b) (hac : V.vadj a c) (hac' : V.vadj a' c) :
    star (U.vert a c j * F.hop a b (j + 1)) * (U.vert a' c j * F.hop a' b (j + 1)) =
      if a = a' then F.proj b (j + 1 + 1) else 0 := by
  have ha := V.at_succ hac hc
  have ha' := V.at_succ hac' hc
  rw [star_mul, mul_assoc, ← mul_assoc (star (U.vert a c j))]
  split_ifs with h
  · subst h
    rw [U.star_vert_mul_vert a c j hac hc, F.proj_mul_hop a b (j + 1) hab ha,
      F.star_hop_mul_hop a b (j + 1) hab ha]
  · rw [F.eq_zero_of_ne h ha ha'
      (mul_mem (star_mem (U.vert_mem a c j hac hc)) (U.vert_mem a' c j hac' hc))
      (by rw [← mul_assoc, U.proj_mul_star_vert hac hc])
      (by rw [mul_assoc, U.vert_mul_proj hac' hc]), zero_mul, mul_zero]

/-- The paths that turn down last are orthonormal. -/
theorem star_hopVert_mul_hopVert {b : G.V} {c d d' : H.V} {j : ℕ} (hc : H.At c j)
    (hcd : H.adj c d) (hcd' : H.adj c d') (hbd : V.vadj b d) (hbd' : V.vadj b d') :
    star (F'.hop c d j * U.vert b d (j + 1)) * (F'.hop c d' j * U.vert b d' (j + 1)) =
      if d = d' then F.proj b (j + 1 + 1) else 0 := by
  rw [star_mul, mul_assoc, ← mul_assoc (star (F'.hop c d j))]
  split_ifs with h
  · subst h
    rw [F'.star_hop_mul_hop c d j hcd hc, U.proj_mul_vert b d (j + 1) hbd (hc.succ hcd),
      U.star_vert_mul_vert b d (j + 1) hbd (hc.succ hcd)]
  · rw [F'.star_hop_mul_hop_ne hcd hcd' h hc, zero_mul, mul_zero]

/-- The cell of a square at a level: the coefficient of one path in the other. -/
def cellAt (a b : G.V) (c d : H.V) (j : ℕ) : ℂ :=
  L.tr (star (U.vert a c j * F.hop a b (j + 1)) * (F'.hop c d j * U.vert b d (j + 1))) /
    L.tr (F.proj b (j + 1 + 1))

/-- The corner of a square is the cell times the edge of the row `0`. -/
theorem star_vert_mul_hop_mul_vert {a b : G.V} {c d : H.V} {j : ℕ} (hc : H.At c j)
    (hcd : H.adj c d) (hac : V.vadj a c) (hbd : V.vadj b d) :
    star (U.vert a c j) * (F'.hop c d j * U.vert b d (j + 1)) =
      if G.adj a b then U.cellAt a b c d j • F.hop a b (j + 1) else 0 := by
  have hb := V.at_succ hbd (hc.succ hcd)
  have h := F.corner_eq (V.at_succ hac hc) hb
    (z := star (U.vert a c j) * (F'.hop c d j * U.vert b d (j + 1)))
    (mul_mem (star_mem (mem_row_of_le (Nat.le_succ _) (U.vert_mem a c j hac hc)))
      (mul_mem (mem_zero_of_mem_one (F'.hop_mem c d j hcd hc))
        (U.vert_mem b d (j + 1) hbd (hc.succ hcd))))
    (by rw [← mul_assoc, U.proj_mul_star_vert hac hc])
    (by rw [mul_assoc, mul_assoc, U.vert_mul_proj hbd (hc.succ hcd)])
  rw [h, cellAt, star_mul, mul_assoc]

/-- **The change of coordinates of a square.** -/
theorem hop_mul_vert_eq_sum {b : G.V} {c d : H.V} {j : ℕ} (hc : H.At c j) (hcd : H.adj c d)
    (hbd : V.vadj b d) :
    F'.hop c d j * U.vert b d (j + 1) = ∑ a, (if V.vadj a c ∧ G.adj a b then
      U.cellAt a b c d j • (U.vert a c j * F.hop a b (j + 1)) else 0) := by
  conv_lhs => rw [← F'.proj_mul_hop c d j hcd hc, mul_assoc, ← U.sum_vert c j hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hac : V.vadj a c
  · rw [if_pos hac, mul_assoc, U.star_vert_mul_hop_mul_vert hc hcd hac hbd]
    by_cases hab : G.adj a b
    · rw [if_pos hab, if_pos ⟨hac, hab⟩, mul_smul_comm]
    · rw [if_neg hab, if_neg fun h => hab h.2, mul_zero]
  · rw [if_neg hac, if_neg fun h => hac h.1, zero_mul]

/-- The change of coordinates read backwards. -/
theorem vert_mul_hop_eq_sum {a b : G.V} {c : H.V} {j : ℕ} (hc : H.At c j) (hac : V.vadj a c)
    (hab : G.adj a b) :
    U.vert a c j * F.hop a b (j + 1) = ∑ d, (if H.adj c d ∧ V.vadj b d then
      conj (U.cellAt a b c d j) • (F'.hop c d j * U.vert b d (j + 1)) else 0) := by
  have ha := V.at_succ hac hc
  conv_lhs => rw [← U.proj_mul_vert a c j hac hc, mul_assoc, ← F'.sum_hop c j hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hcd : H.adj c d
  · rw [if_pos hcd, mul_assoc]
    have hz : star (F'.hop c d j) * (U.vert a c j * F.hop a b (j + 1)) ∈
        L.alg 0 (0 + (j + 1 + 1)) :=
      mul_mem (star_mem (mem_zero_of_mem_one (F'.hop_mem c d j hcd hc)))
        (mul_mem (mem_row_of_le (Nat.le_succ _) (U.vert_mem a c j hac hc))
          (F.hop_mem a b (j + 1) hab ha))
    have h := U.corner_eq (hc.succ hcd) (ha.succ hab) hz
      (by rw [← mul_assoc, F'.proj_mul_star_hop hcd hc])
      (by rw [mul_assoc, mul_assoc, F.hop_mul_proj hab ha])
    rw [h]
    by_cases hbd : V.vadj b d
    · rw [if_pos hbd, if_pos ⟨hcd, hbd⟩, mul_smul_comm, cellAt]
      congr 1
      obtain ⟨r, hr⟩ := L.exists_tr_eq_of_isStarProjection
        (F.isStarProjection_proj b (j + 1 + 1) (ha.succ hab))
      rw [map_div₀, ← L.tr_star, F.tr_proj b (j + 1 + 1) (ha.succ hab), Complex.conj_ofReal,
        star_mul, star_star, star_mul, mul_assoc]
    · rw [if_neg hbd, if_neg fun h => hbd h.2, mul_zero]
  · rw [if_neg hcd, if_neg fun h => hcd h.1, zero_mul]

/-- Unitarity in the rows. -/
theorem sum_cellAt_mul_conj {a a' b : G.V} {c : H.V} {j : ℕ} (hc : H.At c j)
    (hab : G.adj a b) (hab' : G.adj a' b) (hac : V.vadj a c) (hac' : V.vadj a' c) :
    ∑ d, (if H.adj c d ∧ V.vadj b d then
      U.cellAt a b c d j * conj (U.cellAt a' b c d j) else 0) = if a = a' then 1 else 0 := by
  have hp : L.tr (F.proj b (j + 1 + 1)) ≠ 0 :=
    F.tr_proj_ne_zero ((V.at_succ hac hc).succ hab)
  have h : L.tr (star (U.vert a c j * F.hop a b (j + 1)) *
      (U.vert a' c j * F.hop a' b (j + 1))) / L.tr (F.proj b (j + 1 + 1)) =
      if a = a' then 1 else 0 := by
    rw [U.star_vertHop_mul_vertHop hc hab hab' hac hac']
    split_ifs <;> simp [hp]
  rw [← h, U.vert_mul_hop_eq_sum hc hac' hab', Finset.mul_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · rw [mul_smul_comm, map_smul, smul_eq_mul, mul_div_assoc, mul_comm]
    simp only [cellAt]
  · simp

/-- Unitarity in the columns. -/
theorem sum_conj_cellAt_mul {b : G.V} {c d d' : H.V} {j : ℕ} (hc : H.At c j)
    (hcd : H.adj c d) (hcd' : H.adj c d') (hbd : V.vadj b d) (hbd' : V.vadj b d') :
    ∑ a, (if V.vadj a c ∧ G.adj a b then
      conj (U.cellAt a b c d j) * U.cellAt a b c d' j else 0) = if d = d' then 1 else 0 := by
  have hb := V.at_succ hbd (hc.succ hcd)
  have h : L.tr (star (F'.hop c d j * U.vert b d (j + 1)) *
      (F'.hop c d' j * U.vert b d' (j + 1))) / L.tr (F.proj b (j + 1 + 1)) =
      if d = d' then 1 else 0 := by
    rw [U.star_hopVert_mul_hopVert hc hcd hcd' hbd hbd']
    split_ifs <;> simp [F.tr_proj_ne_zero hb]
  rw [← h, U.hop_mul_vert_eq_sum hc hcd' hbd', Finset.mul_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [mul_smul_comm, map_smul, smul_eq_mul, mul_div_assoc, mul_comm]
    simp only [cellAt]
    rw [map_div₀, F.tr_proj b (j + 1 + 1) hb, Complex.conj_ofReal, ← L.tr_star]
    simp only [star_mul, star_star, mul_assoc]
  · simp

/-- A vertical edge commutes with the Jones projection that reflects it. -/
theorem e_mul_vert {a : G.V} {c : H.V} {j : ℕ} (hac : V.vadj a c) (hc : H.At c j) :
    L.e (j + 2) * U.vert a c j = U.vert a c j * L.e (j + 2) :=
  L.e_mul_comm_of_mem (by omega) (U.vert_mem a c j hac hc)

/-- The cells do not change two levels up. -/
theorem cellAt_succ_succ {a b : G.V} {c d : H.V} {j : ℕ} (hs : V.IsSquare a b c d)
    (hc : H.At c j) : U.cellAt a b c d (j + 2) = U.cellAt a b c d j := by
  obtain ⟨hab, hcd, hac, hbd⟩ := hs
  have hexp : F'.hop c d (j + 2) * U.vert b d (j + 2 + 1) =
      ∑ a, (if V.vadj a c ∧ G.adj a b then
        U.cellAt a b c d j • (U.vert a c (j + 2) * F.hop a b (j + 2 + 1)) else 0) := by
    have e1 : F'.hop c d (j + 2) * U.vert b d (j + 2 + 1) =
        (L.modulus : ℂ) • (L.e (j + 2) * (F'.hop c d j * U.vert b d (j + 1)) * L.e (j + 3)) := by
      rw [F'.hop_succ_succ hcd hc, show j + 2 + 1 = j + 1 + 2 by omega,
        U.vert_succ_succ b d (j + 1) hbd (hc.succ hcd), show 1 + j + 1 = j + 2 by omega,
        show 1 + j + 2 = j + 3 by omega, show j + 1 + 2 = j + 3 by omega, smul_mul_assoc]
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc (L.e (j + 3)) (U.vert b d (j + 1)),
        show L.e (j + 3) = L.e (j + 1 + 2) from rfl, U.e_mul_vert hbd (hc.succ hcd), mul_assoc,
        (L.e_isStarProjection (j + 1 + 2) (by omega)).isIdempotentElem.eq]
    rw [e1, U.hop_mul_vert_eq_sum hc hcd hbd, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    split_ifs with h
    · have ha' := V.at_succ h.1 hc
      rw [U.vert_succ_succ a' c j h.1 hc, show j + 2 + 1 = j + 1 + 2 by omega,
        F.hop_succ_succ h.2 ha', show 0 + (j + 1) + 1 = j + 2 by omega,
        show 0 + (j + 1) + 2 = j + 3 by omega, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_comm (L.modulus : ℂ)]
      congr 2
      simp only [mul_assoc]
      rw [← mul_assoc (L.e (j + 2)) (L.e (j + 2)),
        (L.e_isStarProjection (j + 2) (by omega)).isIdempotentElem.eq, ← mul_assoc _ (L.e (j + 2)),
        ← mul_assoc (L.e (j + 2)), U.e_mul_vert h.1 hc]
    · simp
  rw [cellAt, hexp, Finset.mul_sum, map_sum, Finset.sum_eq_single a]
  · rw [if_pos ⟨hac, hab⟩, mul_smul_comm, U.star_vertHop_mul_vertHop hc.add_two hab hab hac hac,
      if_pos rfl, map_smul, smul_eq_mul, mul_div_assoc,
      div_self (F.tr_proj_ne_zero ((V.at_succ hac hc.add_two).succ hab)), mul_one]
  · intro a' _ hne
    split_ifs with h
    · rw [mul_smul_comm, U.star_vertHop_mul_vertHop hc.add_two hab h.2 hac h.1,
        if_neg (Ne.symm hne), smul_zero, map_zero]
    · simp
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The cell of a square, zero off the squares of edges. -/
def cell (a b : G.V) (c d : H.V) : ℂ :=
  if V.IsSquare a b c d then U.cellAt a b c d (H.depth c) else 0

/-- The cells do not depend on the level. -/
theorem cellAt_eq_cell {a b : G.V} {c d : H.V} {j : ℕ} (hs : V.IsSquare a b c d)
    (hc : H.At c j) : U.cellAt a b c d j = U.cell a b c d := by
  rw [cell, if_pos hs]
  exact GradedShape.At.induction
    (P := fun j => U.cellAt a b c d j = U.cellAt a b c d (H.depth c)) rfl
    (fun k hk ih => (U.cellAt_succ_succ hs hk).trans ih) hc

/-- The cells are unitary in the rows. -/
theorem sum_cell_mul_conj {a a' b : G.V} {c : H.V} (hab : G.adj a b) (hab' : G.adj a' b)
    (hac : V.vadj a c) (hac' : V.vadj a' c) :
    ∑ d, U.cell a b c d * conj (U.cell a' b c d) = if a = a' then 1 else 0 := by
  rw [← U.sum_cellAt_mul_conj (GradedShape.at_depth c) hab hab' hac hac']
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : H.adj c d ∧ V.vadj b d
  · rw [if_pos h, cell, cell, if_pos ⟨hab, h.1, hac, h.2⟩, if_pos ⟨hab', h.1, hac', h.2⟩]
  · rw [if_neg h, cell, if_neg fun hs => h ⟨hs.2.1, hs.2.2.2⟩, zero_mul]

/-- The cells are unitary in the columns. -/
theorem sum_conj_cell_mul {b : G.V} {c d d' : H.V} (hcd : H.adj c d) (hcd' : H.adj c d')
    (hbd : V.vadj b d) (hbd' : V.vadj b d') :
    ∑ a, conj (U.cell a b c d) * U.cell a b c d' = if d = d' then 1 else 0 := by
  rw [← U.sum_conj_cellAt_mul (GradedShape.at_depth c) hcd hcd' hbd hbd']
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : V.vadj a c ∧ G.adj a b
  · rw [if_pos h, cell, cell, if_pos ⟨h.2, hcd, h.1, hbd⟩, if_pos ⟨h.2, hcd', h.1, hbd'⟩]
  · rw [if_neg h, cell, if_neg fun hs => h ⟨hs.2.2.1, hs.1⟩, map_zero, zero_mul]

/-- **The reflected square.** The cell read from the other side is the conjugate, renormalised
by the weights. -/
theorem cell_flip {a b : G.V} {c d : H.V} (hs : V.IsSquare a b c d) :
    U.cell b a d c = H.foldRatio L.modulus c d / G.foldRatio L.modulus a b *
      conj (U.cell a b c d) := by
  obtain ⟨hab, hcd, hac, hbd⟩ := id hs
  have hc : H.At c (H.depth c) := GradedShape.at_depth c
  rw [← U.cellAt_eq_cell hs.flip (hc.succ hcd), ← U.cellAt_eq_cell hs hc]
  set j := H.depth c with hj
  clear_value j
  have ha := V.at_succ hac hc
  have hb := V.at_succ hbd (hc.succ hcd)
  set w := U.cellAt a b c d j with hw
  have hz : star (U.vert b d (j + 1)) * (star (F'.hop c d j) * U.vert a c j) =
      conj w • star (F.hop a b (j + 1)) := by
    have h := congrArg star (U.star_vert_mul_hop_mul_vert hc hcd hac hbd)
    rw [if_pos hab, star_smul, star_mul, star_star, star_mul, mul_assoc, ← hw] at h
    exact h
  have hf := GradedShape.foldRatio_ne_zero L.modulus_pos a b
  have hee : L.e (j + 2) * L.e (j + 2) = L.e (j + 2) :=
    (L.e_isStarProjection (j + 2) (by omega)).isIdempotentElem.eq
  have hse : star (L.e (j + 2)) = L.e (j + 2) :=
    (L.e_isStarProjection (j + 2) (by omega)).isSelfAdjoint.star_eq
  have h1 : star (U.vert b d (j + 1) * F.hop b a (j + 1 + 1)) *
      (F'.hop d c (j + 1) * U.vert a c (j + 1 + 1)) =
      (H.foldRatio L.modulus c d / G.foldRatio L.modulus a b * conj w) •
        F.proj a (j + 1 + 1 + 1) := by
    rw [← F.star_hop_mul_hop b a (j + 1 + 1) (G.adj_symm hab) hb,
      F.hop_down a b (j + 1) hab ha, F'.hop_down c d j hcd hc, U.vert_succ_succ a c j hac hc,
      show 0 + (j + 1) + 1 = j + 2 by omega, show 1 + j + 1 = j + 2 by omega]
    have hmid : star (U.vert b d (j + 1)) *
        (star (F'.hop c d j) * L.e (j + 2) * (U.vert a c j * L.e (j + 2))) =
        conj w • (star (F.hop a b (j + 1)) * L.e (j + 2)) := by
      rw [mul_assoc (star (F'.hop c d j)), ← mul_assoc (L.e (j + 2)), U.e_mul_vert hac hc,
        mul_assoc, hee, ← mul_assoc (star (F'.hop c d j)), ← mul_assoc, hz, smul_mul_assoc]
    simp only [star_mul, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      GradedShape.star_foldRatio, star_star, hse, mul_assoc] at hmid ⊢
    rw [hmid]
    simp only [mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    field_simp
  rw [cellAt, h1, map_smul, smul_eq_mul, mul_div_assoc,
    div_self (F.tr_proj_ne_zero (hb.succ (G.adj_symm hab))), mul_one]

end VertFrame

end SmallIndexSubfactors

end
