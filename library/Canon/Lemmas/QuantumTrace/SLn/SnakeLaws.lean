/-
Laws of the snake matrices of a triangulated surface: reversed crossings, backtracking and the
composition of two turns.
-/
import Canon.Lemmas.QuantumTrace.SLn.SnakeMonodromy
import Canon.Lemmas.QuantumTrace.SLn.SnakeTurns

/-!
# Laws of the snake matrices

At an interior edge the two crossings read the same coordinates in opposite orders, so that
reversing a crossing replaces `Z j` by `Z (n - j)`.  The transpose of a U-turn is the U-turn up to
the sign `(-1) ^ (n - 1)`, a curve that crosses an edge and returns over it contributes only its
U-turn, and inside one face two turns joined by a U-turn are the third turn up to that sign.

## Main results

* `Skein.SnakePaths.coordinateAt_glued`, `Skein.SnakePaths.crossingMatrix_reverse`: the edge
  coordinates seen from the other face are numbered backwards.
* `Skein.SnakePaths.transpose_uTurn`: the two U-turn matrices differ by `(-1) ^ (n - 1)`.
* `Skein.SnakePaths.crossingMatrix_mul_uTurn_mul_crossingMatrix`: crossing an edge, turning back
  and crossing again is a U-turn.
* `Skein.SnakePaths.turnMatrix_mul_uTurn_mul_turnMatrix`: two turns in a face give the third one.
* `Skein.SnakePaths.monodromy_mul_uTurn_mul_back`: backtracking cancels in the monodromy.
* `Skein.SnakePaths.monodromy_left_uTurn_left`: two left turns joined by a clockwise U-turn are
  the right turn.
* `Skein.SnakePaths.det_crossingMatrix`, `Skein.SnakePaths.det_turnMatrix`: the matrices of crossings
  and turns have determinant `1`.
-/

open Finset Surface Surface.IdealTriangulation

noncomputable section

namespace Skein.SnakePaths

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {A : Type*} [CommRing A] {n : ℕ}

/-- The transpose of a U-turn is the U-turn times `(-1) ^ (n - 1)`. -/
theorem transpose_uTurn :
    (uTurn n : Matrix (Fin n) (Fin n) A).transpose = (-1 : A) ^ (n - 1) • uTurn n := by
  ext r c
  simp only [Matrix.transpose_apply, Matrix.smul_apply, uTurn, Matrix.of_apply, smul_eq_mul]
  by_cases h : c = r.rev
  · subst h
    rw [if_pos (Fin.rev_rev r).symm, if_pos rfl, neg_one_pow_rev]
  · rw [if_neg h, if_neg fun h' => h (by rw [h', Fin.rev_rev]), mul_zero]

/-- Inverse roots give inverse strip weights. -/
theorem stripWeight_inv (z : ℕ → Aˣ) (m : ℕ) (c : Fin n) :
    stripWeight (fun j => (z j)⁻¹) m c = (stripWeight z m c)⁻¹ := by
  rw [stripWeight, stripWeight, ← prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp only [pathFactor, inv_zpow, inv_one]

section Glued

variable [Fintype F]

open Classical in
/-- **An edge seen from its other face**: the coordinate `j` from one end of a glued side is the
coordinate `n - j` from the corresponding end of the other side. -/
theorem coordinateAt_glued (x : lam.smallVertices n → Aˣ) {f g : F} {e a : Fin 3}
    (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) {j : ℕ} (h0 : 0 < j)
    (hj : j < n) :
    lam.coordinateAt x f (fun k => if k = e then n - j else if k = e + 1 then j else 0) =
      lam.coordinateAt x g (fun k => if k = a then j else if k = a + 1 then n - j else 0) := by
  have hmem : (f, sideVertex e (n - j) (by omega) (by omega)) ∈
      univ.filter fun p : F × SmallVertex n =>
        lam.smallVertex p.1 p.2 = lam.smallVertex g (sideVertex a j h0 hj) := by
    rw [filter_smallVertex_eq hside hne h0 hj]
    simp
  rw [coordinateAt_eq, coordinateAt_eq,
    coord_apply _ (sideVertex e (n - j) (by omega) (by omega)) (fun k => ?_),
    coord_apply _ (sideVertex a j h0 hj) fun k => (sideVertex_apply a j h0 hj k).symm]
  · exact congrArg x (mem_filter.1 hmem).2
  · rw [sideVertex_apply, Nat.sub_sub_self hj.le]

/-- **Reversing a crossing** replaces `Z j` by `Z (n - j)`: the edge matrix of crossing into `f`
is the product of the elementary edge matrices at the coordinates of the reversed crossing, taken
backwards. -/
theorem crossingMatrix_reverse (x : lam.smallVertices n → Aˣ) {f g : F} {e a : Fin 3}
    (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) :
    lam.crossingMatrix x f e = ((List.range (n - 1)).map fun j =>
      edgeSnake (j + 1) (lam.coordinateAt x g fun k =>
        if k = a then n - (j + 1) else if k = a + 1 then j + 1 else 0)).prod := by
  refine congrArg List.prod (List.map_congr_left fun j hj => congrArg _ ?_)
  rw [List.mem_range] at hj
  have h := coordinateAt_glued x hside hne (j := n - (j + 1)) (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega : j + 1 ≤ n)] at h
  rw [← h, Nat.sub_sub, add_comm 1 j]

/-- **The 2-gon**: crossing an edge, turning back and crossing it again is a U-turn. -/
theorem crossingMatrix_mul_uTurn_mul_crossingMatrix (x : lam.smallVertices n → Aˣ) {f g : F}
    {e a : Fin 3} (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) :
    lam.crossingMatrix x g a * uTurn n * lam.crossingMatrix x f e = uTurn n := by
  set z : ℕ → Aˣ := fun j => lam.coordinateAt x g fun k =>
    if k = a then j else if k = a + 1 then n - j else 0 with hz
  have hg : lam.crossingMatrix x g a =
      Matrix.diagonal fun r : Fin n => (stripWeight z n r : A) :=
    enterMatrix_eq (fun b => x (lam.smallVertex g b)) a
  set w : ℕ → Aˣ := fun j => lam.coordinateAt x f fun k =>
    if k = e then j else if k = e + 1 then n - j else 0 with hw
  have hf : lam.crossingMatrix x f e =
      Matrix.diagonal fun r : Fin n => (stripWeight w n r : A) :=
    enterMatrix_eq (fun b => x (lam.smallVertex f b)) e
  have hwz : ∀ r : Fin n, stripWeight w n r = (stripWeight z n r.rev)⁻¹ := fun r => by
    rw [← stripWeight_rev (fun j => (w j)⁻¹) z (fun j h1 h2 => ?_) r, stripWeight_inv, inv_inv]
    have h := coordinateAt_glued x hside hne (j := n - j) (by omega) (by omega)
    rw [Nat.sub_sub_self h2.le] at h
    simp only [hw, hz]
    rw [h, Nat.sub_sub_self h2.le]
  ext i j
  rw [hg, hf, mul_uTurn_mul_apply, sum_eq_single i]
  · simp only [Matrix.diagonal_apply, if_pos, uTurn, Matrix.of_apply]
    by_cases h : i.rev = j
    · subst h
      rw [if_pos rfl, if_pos rfl, hwz, Fin.rev_rev, Units.mul_inv, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero, mul_zero]
  · intro r _ hr
    rw [Matrix.diagonal_apply_ne' _ hr, zero_mul, mul_zero]
  · simp

end Glued

open Classical in
/-- The roots of a face with those on its sides replaced by `1`. -/
def innerRoots (x : lam.smallVertices n → Aˣ) (f : F) (b : SmallVertex n) : Aˣ :=
  if ∀ k, 0 < (b.1 k : ℕ) then x (lam.smallVertex f b) else 1

/-- Coordinates with a zero do not see the inner roots. -/
theorem coord_innerRoots_eq_one (x : lam.smallVertices n → Aˣ) (f : F) {c : Fin 3 → ℕ}
    {k : Fin 3} (hk : c k = 0) : coord (innerRoots x f) c = 1 := by
  rw [coord]
  split_ifs with h
  · rw [innerRoots, if_neg fun h' => absurd (h' k) (by simp [hk])]
  · rfl

/-- A step at the inner roots is the turn matrix of the face. -/
theorem stepMatrix_innerRoots (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (left : Bool) :
    stepMatrix (innerRoots x f) a left = lam.turnMatrix x f a left := by
  have h2 : ∀ k : Fin 3, k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
  have hen : enterMatrix (innerRoots x f) a = (1 : Matrix (Fin n) (Fin n) A) := by
    rw [enterMatrix]
    refine List.prod_eq_one fun M hM => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    rw [coord_innerRoots_eq_one x f (k := a + 2) (by simp [(h2 a).1, (h2 a).2])]
    simp [edgeSnake]
  have hle : leaveMatrix (innerRoots x f) (exitSide a left) =
      (1 : Matrix (Fin n) (Fin n) A) := by
    generalize exitSide a left = e
    rw [leaveMatrix]
    refine List.prod_eq_one fun M hM => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    rw [coord_innerRoots_eq_one x f (k := e + 2) (by simp [(h2 e).1, (h2 e).2])]
    simp [edgeSnake]
  rw [stepMatrix, hen, hle, one_mul, mul_one, insideMatrix, turnMatrix]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  rw [List.mem_reverse, List.mem_range] at hi
  rw [List.mem_range] at hj
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · cases left <;> ext r c <;> simp [leftSnake, rightSnake, not_le.2 r.isLt]
  · rw [coordinateAt_eq]
    refine congrArg _ ?_
    set c : Fin 3 → ℕ := fun k => if k = a + 2 then n - 1 - i
      else if k = (bif left then a else a + 1) then j else i + 1 - j with hc
    have hpos : ∀ k, 0 < c k := fun k => by
      simp only [hc]
      split_ifs <;> omega
    rw [coord, coord]
    by_cases h : (∀ k, c k < n) ∧ c 0 + c 1 + c 2 = n
    · rw [dif_pos h, dif_pos h, innerRoots, if_pos hpos]
    · rw [dif_neg h, dif_neg h]

/-- **Two turns give the third**: in one face, two left turns joined by a U-turn are the right
turn up to the sign `(-1) ^ (n - 1)`. -/
theorem turnMatrix_mul_uTurn_mul_turnMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) :
    lam.turnMatrix x f a true * uTurn n * lam.turnMatrix x f (a + 2) true =
      (-1 : A) ^ (n - 1) • lam.turnMatrix x f a false := by
  simp only [← stepMatrix_innerRoots]
  exact left_mul_uTurn_mul_left _ a

/-- A turn, a U-turn and the turn back are a U-turn. -/
theorem turnMatrix_mul_uTurn_mul_turnMatrix_back (x : lam.smallVertices n → Aˣ) (f : F)
    (a : Fin 3) :
    lam.turnMatrix x f a true * uTurn n * lam.turnMatrix x f (a + 2) false = uTurn n := by
  simp only [← stepMatrix_innerRoots]
  exact left_mul_uTurn_mul_right _ a

/-- The monodromy of one step is the crossing followed by the turn. -/
theorem monodromy_singleton (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (left : Bool) :
    lam.monodromy n x [(f, a, some left, 0)] =
      lam.crossingMatrix x f a * lam.turnMatrix x f a left := by
  simp [monodromy, passageMatrix]

/-- **The monodromy of a reversed crossing** reads the edge coordinates of the other face
backwards. -/
theorem monodromy_singleton_reverse [Fintype F] (x : lam.smallVertices n → Aˣ) {f g : F}
    {e a : Fin 3} (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) (left : Bool) :
    lam.monodromy n x [(f, e, some left, 0)] = ((List.range (n - 1)).map fun j =>
      edgeSnake (j + 1) (lam.coordinateAt x g fun k =>
        if k = a then n - (j + 1) else if k = a + 1 then j + 1 else 0)).prod *
      lam.turnMatrix x f e left := by
  rw [monodromy_singleton, crossingMatrix_reverse x hside hne]

/-- **Backtracking cancels in the monodromy**: a step, a U-turn and the same step backwards are
the U-turn alone. -/
theorem monodromy_mul_uTurn_mul_back [Fintype F] (x : lam.smallVertices n → Aˣ) {f g : F}
    {e a : Fin 3} (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) :
    lam.monodromy n x [(g, a, some true, 0)] * uTurn n *
      (lam.turnMatrix x g (a + 2) false * lam.crossingMatrix x f e) = uTurn n := by
  rw [monodromy_singleton, ← Matrix.mul_assoc, Matrix.mul_assoc (lam.crossingMatrix x g a),
    Matrix.mul_assoc (lam.crossingMatrix x g a), turnMatrix_mul_uTurn_mul_turnMatrix_back,
    crossingMatrix_mul_uTurn_mul_crossingMatrix x hside hne]

/-- **The hexagon relation of the monodromy**: a left step, a U-turn and a left turn are the
right step up to the sign `(-1) ^ (n - 1)`. -/
theorem monodromy_mul_uTurn_mul_turnMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) :
    lam.monodromy n x [(f, a, some true, 0)] * uTurn n * lam.turnMatrix x f (a + 2) true =
      (-1 : A) ^ (n - 1) • lam.monodromy n x [(f, a, some false, 0)] := by
  rw [monodromy_singleton, monodromy_singleton, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (lam.turnMatrix x f a true), turnMatrix_mul_uTurn_mul_turnMatrix,
    Matrix.mul_smul]

/-- The clockwise U-turn is the alternating one up to the sign `(-1) ^ (n - 1)`. -/
theorem uTurnMatrix_eq :
    (uTurnMatrix n : Matrix (Fin n) (Fin n) A) = (-1 : A) ^ (n - 1) • uTurn n := by
  ext r c
  simp only [uTurnMatrix, uTurn, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_zero]
  split_ifs with h
  · rw [h, neg_one_pow_rev]
  · rfl

/-- The transpose of the clockwise U-turn is the counterclockwise one. -/
theorem transpose_uTurnMatrix :
    (uTurnMatrix n : Matrix (Fin n) (Fin n) A).transpose = (-1 : A) ^ (n - 1) • uTurnMatrix n := by
  rw [uTurnMatrix_eq, Matrix.transpose_smul, transpose_uTurn]

/-- The sign of a turning integer has the `n`-th power `1`. -/
theorem neg_one_zpow_pow (t : ℤ) :
    (((-1 : Aˣ) ^ (((n - 1 : ℕ) : ℤ) * t) : Aˣ) : A) ^ n = 1 := by
  have h : Even (((n - 1 : ℕ) : ℤ) * t * (n : ℤ)) := by
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · exact Even.mul_left (by simp) _
    · exact Even.mul_right (Even.mul_right (by simp) _) _
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, h.neg_one_zpow, Units.val_one]

/-- The clockwise U-turn has determinant `1`. -/
theorem det_uTurnMatrix : (uTurnMatrix n : Matrix (Fin n) (Fin n) A).det = 1 := by
  have h : (uTurnMatrix n : Matrix (Fin n) (Fin n) A) =
      (Matrix.diagonal fun r : Fin n => (-1 : A) ^ (r.rev : ℕ)).submatrix id Fin.revPerm := by
    ext r c
    simp only [uTurnMatrix, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      Matrix.diagonal_apply]
    by_cases h : c = r.rev
    · subst h
      rw [if_pos rfl, Fin.rev_rev, if_pos rfl]
    · rw [if_neg h, if_neg fun e => h (by rw [e, Fin.rev_rev])]
  have hs : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) =
      (-1) ^ ∑ r : Fin n, (r : ℕ) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_eq_pow_card (b := -1) fun i hi => if_neg ?_, Fin.card_Iio]
    simpa [Fin.rev_lt_rev] using (Finset.mem_Iio.1 hi).le
  rw [h, Matrix.det_permute', Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
    ← Equiv.sum_comp Fin.revPerm (fun r : Fin n => (r.rev : ℕ)), hs]
  simp [← pow_add, ← two_mul, pow_mul]

/-- A diagonal with `j` entries `c` and the others `1` has determinant `c ^ j`. -/
theorem prod_ite_lt (j : ℕ) (hj : j ≤ n) (c : A) :
    ∏ i : Fin n, (if (i : ℕ) < j then c else 1) = c ^ j := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.univ.filter fun i : Fin n => (i : ℕ) < j) =
      (Finset.univ : Finset (Fin j)).map (Fin.castLEEmb hj) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The elementary edge matrix has determinant `1`. -/
theorem det_edgeSnake (j : ℕ) (hj : j ≤ n) (z : Aˣ) : (edgeSnake (n := n) j z).det = 1 := by
  rw [edgeSnake, Matrix.det_smul, Matrix.det_diagonal, prod_ite_lt j hj, Fintype.card_fin,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_mul, ← pow_mul,
    inv_pow, mul_comm n j, inv_mul_cancel, Units.val_one]

/-- The left elementary matrix has determinant `1`. -/
theorem det_leftSnake (j : ℕ) (hj : j ≤ n) (z : Aˣ) : (leftSnake (n := n) j z).det = 1 := by
  have hT : (Matrix.of fun r c : Fin n =>
      if r = c then (if (r : ℕ) < j then ((z ^ n : Aˣ) : A) else 1)
      else if (r : ℕ) = j ∧ (c : ℕ) = j + 1 then 1 else 0).BlockTriangular id := by
    intro r c h
    have h' : (c : ℕ) < r := h
    rw [Matrix.of_apply, if_neg (Fin.ne_of_val_ne (by omega)), if_neg (by omega)]
  rw [leftSnake, Matrix.det_smul, Matrix.det_of_isUpperTriangular hT]
  simp only [Matrix.of_apply, if_true]
  rw [prod_ite_lt j hj, Fintype.card_fin, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← pow_mul, ← pow_mul, inv_pow, mul_comm n j, inv_mul_cancel, Units.val_one]

/-- The right elementary matrix has determinant `1`. -/
theorem det_rightSnake (j : ℕ) (hj : j ≤ n) (z : Aˣ) : (rightSnake (n := n) j z).det = 1 := by
  have hT : (Matrix.of fun r c : Fin n =>
      if r = c then (if n ≤ (r : ℕ) + j then (((z ^ n)⁻¹ : Aˣ) : A) else 1)
      else if (r : ℕ) + j + 1 = n ∧ (c : ℕ) + j + 2 = n then 1 else 0).BlockTriangular
        OrderDual.toDual := by
    intro r c h
    have h' : (r : ℕ) < c := h
    rw [Matrix.of_apply, if_neg (Fin.ne_of_val_ne (by omega)), if_neg (by omega)]
  rw [rightSnake, Matrix.det_smul, Matrix.det_of_isLowerTriangular _ hT]
  simp only [Matrix.of_apply, if_true]
  have hp : ∏ r : Fin n, (if n ≤ (r : ℕ) + j then (((z ^ n)⁻¹ : Aˣ) : A) else 1) =
      (((z ^ n)⁻¹ : Aˣ) : A) ^ j := by
    rw [← prod_ite_lt j hj]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun r => ?_
    have := r.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    exact if_congr (by omega) rfl rfl
  rw [hp, Fintype.card_fin, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← pow_mul, inv_pow, ← pow_mul, mul_comm n j, mul_inv_cancel, Units.val_one]

/-- Crossing matrices have determinant `1`. -/
theorem det_crossingMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) :
    (lam.crossingMatrix x f a).det = 1 := by
  rw [crossingMatrix, ← Matrix.coe_detMonoidHom, map_list_prod]
  refine List.prod_eq_one fun y hy => ?_
  simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  exact det_edgeSnake _ (by omega) _

/-- Turn matrices have determinant `1`. -/
theorem det_turnMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (left : Bool) :
    (lam.turnMatrix x f a left).det = 1 := by
  rw [turnMatrix, ← Matrix.coe_detMonoidHom, map_list_prod]
  refine List.prod_eq_one fun y hy => ?_
  simp only [List.map_map, List.mem_map, List.mem_reverse, List.mem_range, Function.comp] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  rw [Matrix.coe_detMonoidHom, ← Matrix.coe_detMonoidHom, map_list_prod]
  refine List.prod_eq_one fun y hy => ?_
  simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  cases left
  · exact det_rightSnake _ (by omega) _
  · exact det_leftSnake _ (by omega) _

/-- **The hexagon relation in a route**: a left turn, a clockwise U-turn and a left turn back are
the right turn. -/
theorem monodromy_left_uTurn_left [Fintype F] (x : lam.smallVertices n → Aˣ) {f g : F}
    {a b : Fin 3} (hside : lam.side f (a + 2) = lam.side g b) (hne : (f, a + 2) ≠ (g, b)) :
    lam.monodromy n x [(f, a, some true, 0), (g, b, none, 0), (f, a + 2, some true, 0)] =
      lam.monodromy n x [(f, a, some false, 0)] := by
  simp only [monodromy, passageMatrix, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_zero, zpow_zero, Units.val_one, one_smul, Option.elim_some, Option.elim_none]
  rw [uTurnMatrix_eq]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.mul_assoc (lam.crossingMatrix x g b),
    ← Matrix.mul_assoc (lam.crossingMatrix x g b * uTurn n),
    crossingMatrix_mul_uTurn_mul_crossingMatrix x hside hne,
    ← Matrix.mul_assoc (lam.turnMatrix x f a true), turnMatrix_mul_uTurn_mul_turnMatrix,
    Matrix.mul_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Skein.SnakePaths
