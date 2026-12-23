/-
The values of the triangle map at q = 1 are the snake matrices of the turns.
-/
import Canon.Lemmas.QuantumTrace.SLn.SnakePaths
import Canon.QuantumTrace.SLn.TriangleMap

/-!
# The corner values at `q = 1` and the snake matrices

In one face, the edge matrix of the entering side, the turn matrix and the edge matrix of the
leaving side multiply to the matrix of the values at `q = 1` of the triangle map on the corner
arcs of the turn, the states being numbered backwards.

## Main results

* `Skein.SnakePaths.leftStep_apply`, `rightStep_apply`: the product is a sum over climbing paths.
* `Skein.FockGoncharovTorus.eval_slnCornerValue`, `eval_slnReverseCornerValue`: the values of the
  triangle map at `q = 1` are these matrices.
-/

open Finset Surface Surface.IdealTriangulation

noncomputable section

namespace Skein.SnakePaths

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The root at the small vertex with barycentric coordinates `c`, and `1` if these are not the
coordinates of a small vertex. -/
def coord (y : SmallVertex n → Aˣ) (c : Fin 3 → ℕ) : Aˣ :=
  if h : (∀ k, c k < n) ∧ c 0 + c 1 + c 2 = n then y ⟨fun k => ⟨c k, h.1 k⟩, h.2⟩ else 1

/-- At the coordinates of a small vertex `coord` is the root there. -/
theorem coord_apply (y : SmallVertex n → Aˣ) (b : SmallVertex n) {c : Fin 3 → ℕ}
    (hc : ∀ k, c k = b.1 k) : coord y c = y b := by
  have h : (∀ k, c k < n) ∧ c 0 + c 1 + c 2 = n :=
    ⟨fun k => hc k ▸ (b.1 k).isLt, by rw [hc, hc, hc]; exact b.2⟩
  rw [coord, dif_pos h]
  exact congrArg y (Subtype.ext (funext fun k => Fin.ext (hc k)))

/-- The edge matrix of entering a face through the side `a`. -/
def enterMatrix (y : SmallVertex n → Aˣ) (a : Fin 3) : Matrix (Fin n) (Fin n) A :=
  ((List.range (n - 1)).map fun j => edgeSnake (j + 1) (coord y fun k =>
    if k = a then j + 1 else if k = a + 1 then n - 1 - j else 0)).prod

/-- The edge matrix of leaving a face through the side `e`, numbered from the face beyond it. -/
def leaveMatrix (y : SmallVertex n → Aˣ) (e : Fin 3) : Matrix (Fin n) (Fin n) A :=
  ((List.range (n - 1)).map fun j => edgeSnake (j + 1) (coord y fun k =>
    if k = e + 1 then j + 1 else if k = e then n - 1 - j else 0)).prod

/-- The matrix of a turn inside a face. -/
def insideMatrix (y : SmallVertex n → Aˣ) (a : Fin 3) (left : Bool) :
    Matrix (Fin n) (Fin n) A :=
  ((List.range (n - 1)).reverse.map fun i => ((List.range (i + 1)).map fun j =>
    (bif left then leftSnake else rightSnake) j (coord y fun k =>
      if k = a + 2 then n - 1 - i
      else if k = (bif left then a else a + 1) then j else i + 1 - j)).prod).prod

/-- The matrix of a step through a face: enter it, turn, and leave it. -/
def stepMatrix (y : SmallVertex n → Aˣ) (a : Fin 3) (left : Bool) :
    Matrix (Fin n) (Fin n) A :=
  enterMatrix y a * insideMatrix y a left * leaveMatrix y (Surface.exitSide a left)

/-- The roots in the coordinates `(i, j)`: `j` at the corner `a`, `n - 1 - i` at `u`. -/
def cornerRoots (y : SmallVertex n → Aˣ) (a u : Fin 3) (i j : ℕ) : Aˣ :=
  coord y fun k => if k = u then n - 1 - i else if k = a then j else i + 1 - j

/-- Three different elements exhaust `Fin 3`. -/
theorem fin3_eq {a u v : Fin 3} (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v) (k : Fin 3) :
    k = a ∨ k = u ∨ k = v := by
  revert a u v k
  decide

/-- The three coordinates of a small vertex add up to `n`. -/
theorem add_coord_eq {a u v : Fin 3} (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v)
    (b : SmallVertex n) : (b.1 a : ℕ) + b.1 u + b.1 v = n := by
  obtain ⟨f, hb⟩ := b
  fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all <;> omega

/-- A product over the small vertices in the coordinates `(i, j)` of the corner. -/
theorem cornerWeight_eq_prod {a u v : Fin 3} (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v)
    (z : ℕ → ℕ → Aˣ) (y : SmallVertex n → Aˣ)
    (hz : ∀ b : SmallVertex n, z (n - 1 - b.1 u) (b.1 a) = y b)
    (r : Fin n) (θ : Fin n → Fin n) :
    cornerWeight z r θ = ∏ b : SmallVertex n,
      pathFactor n (y b) (b.1 a) (r < b.1 a ∧ (θ (b.1 a) : ℕ) ≤ n - 1 - b.1 u) := by
  rw [cornerWeight, ← prod_product']
  symm
  refine Finset.prod_of_injOn (fun b : SmallVertex n => (n - 1 - (b.1 u : ℕ), b.1 a)) ?_ ?_ ?_ ?_
  · intro b _ b' _ h
    simp only [Prod.mk.injEq] at h
    have h1 := add_coord_eq hau hav huv b
    have h2 := add_coord_eq hau hav huv b'
    have := (b.1 u).isLt
    have := (b'.1 u).isLt
    have ha := congrArg Fin.val h.2
    refine Subtype.ext (funext fun k => Fin.ext ?_)
    rcases fin3_eq hau hav huv k with rfl | rfl | rfl <;> omega
  · intro b _
    have := (b.1 u).isLt
    simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
    omega
  · rintro ⟨i, j⟩ hij hnot
    simp only [mem_product, mem_range, mem_univ, and_true] at hij
    simp only
    split_ifs with hji
    · by_cases h0 : (j : ℕ) = 0
      · have : ¬ (r < j ∧ (θ j : ℕ) ≤ i) := fun e => by
          have := Fin.lt_def.1 e.1
          omega
        rw [pathFactor, if_neg this]
        simp [h0]
      · exfalso
        have hj := j.isLt
        have hv : i + 1 - (j : ℕ) < n := by omega
        let g : Fin 3 → Fin n := fun k =>
          if k = u then ⟨n - 1 - i, by omega⟩ else if k = a then j else ⟨i + 1 - j, hv⟩
        have hg : (g 0 : ℕ) + g 1 + g 2 = n := by
          simp only [g]
          fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all <;> omega
        refine hnot ⟨⟨g, hg⟩, by simp, Prod.ext ?_ ?_⟩
        · simp [g]
          omega
        · simp [g, hau]
    · rfl
  · intro b _
    have h1 := add_coord_eq hau hav huv b
    have := (b.1 u).isLt
    simp only
    rw [if_pos (by omega), hz b]

/-- The roots of a corner are the roots at the small vertices. -/
theorem cornerRoots_apply {a u v : Fin 3} (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v)
    (y : SmallVertex n → Aˣ) (b : SmallVertex n) :
    cornerRoots y a u (n - 1 - b.1 u) (b.1 a) = y b := by
  refine coord_apply y b fun k => ?_
  have h1 := add_coord_eq hau hav huv b
  have := (b.1 u).isLt
  rcases fin3_eq hau hav huv k with rfl | rfl | rfl
  · rw [if_neg hau, if_pos rfl]
  · rw [if_pos rfl]
    omega
  · rw [if_neg huv.symm, if_neg hav.symm]
    omega

/-- The weight of a strip depends only on the roots strictly inside. -/
theorem stripWeight_congr {z z' : ℕ → Aˣ} (h : ∀ j, 1 ≤ j → j < n → z j = z' j) (r : Fin n) :
    stripWeight z n r = stripWeight z' n r := by
  refine prod_congr rfl fun j _ => ?_
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · simp [pathFactor, h0]
  · rw [h j h0 j.isLt]

/-- The matrix of the entering side is diagonal in strip weights. -/
theorem enterMatrix_eq (y : SmallVertex n → Aˣ) (a : Fin 3) :
    enterMatrix y a = Matrix.diagonal fun r : Fin n => (stripWeight (fun j => coord y fun k =>
      if k = a then j else if k = a + 1 then n - j else 0) n r : A) := by
  rw [enterMatrix, ← crossing_eq]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  rw [Nat.sub_sub n 1 j, add_comm 1 j]

/-- The matrix of the leaving side is diagonal in strip weights. -/
theorem leaveMatrix_eq (y : SmallVertex n → Aˣ) (e : Fin 3) :
    leaveMatrix y e = Matrix.diagonal fun r : Fin n => (stripWeight (fun j => coord y fun k =>
      if k = e + 1 then j else if k = e then n - j else 0) n r : A) := by
  rw [leaveMatrix, ← crossing_eq]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  rw [Nat.sub_sub n 1 j, add_comm 1 j]

/-- The left step is the corner matrix of the corner `a`. -/
theorem stepMatrix_left (y : SmallVertex n → Aˣ) (a : Fin 3) :
    stepMatrix y a true = corner (cornerRoots y a (a + 2)) := by
  have hne : a + 2 ≠ a ∧ a + 1 ≠ a + 2 ∧ a + 1 ≠ a := by revert a; decide
  have hk : ∀ k : Fin 3, k = a ∨ k = a + 1 ∨ k = a + 2 := by revert a; decide
  rw [stepMatrix, corner, enterMatrix_eq, leaveMatrix_eq]
  congr 1
  · congr 1
    refine congrArg _ (funext fun r => congrArg Units.val (stripWeight_congr (fun j h1 h2 => ?_) r))
    refine congrArg (coord y) (funext fun k => ?_)
    rcases hk k with rfl | rfl | rfl <;> simp [hne]
    omega
  · refine congrArg _ (funext fun r => congrArg Units.val (stripWeight_congr (fun j h1 h2 => ?_) r))
    have h21 : a + 2 + 1 = a := by revert a; decide
    refine congrArg (coord y) (funext fun k => ?_)
    rcases hk k with rfl | rfl | rfl <;> simp [Surface.exitSide, h21, hne, hne.1.symm] <;> omega

/-- The right step is a corner matrix of the corner `a + 1` with the states numbered backwards. -/
theorem stepMatrix_right (y : SmallVertex n → Aˣ) (a : Fin 3) :
    stepMatrix y a false =
      (corner fun i j => (cornerRoots y (a + 1) (a + 2) i j)⁻¹).submatrix Fin.rev Fin.rev := by
  have hne : a + 2 ≠ a ∧ a + 1 ≠ a + 2 ∧ a + 1 ≠ a := by revert a; decide
  have hk : ∀ k : Fin 3, k = a ∨ k = a + 1 ∨ k = a + 2 := by revert a; decide
  rw [stepMatrix, enterMatrix_eq, leaveMatrix_eq]
  refine rightCorner_eq (cornerRoots y (a + 1) (a + 2)) _ _ (fun j h1 h2 => ?_) fun j h1 h2 => ?_
  · refine congrArg (coord y) (funext fun k => ?_)
    rcases hk k with rfl | rfl | rfl <;> simp [hne, hne.1.symm, hne.2.1.symm, hne.2.2.symm]
    omega
  · have h12 : a + 1 + 1 = a + 2 := by revert a; decide
    refine congrArg (coord y) (funext fun k => ?_)
    rcases hk k with rfl | rfl | rfl <;>
      simp [Surface.exitSide, h12, hne, hne.1.symm, hne.2.2.symm] <;> omega

/-- The monomial in the roots `y` with exponents `E`. -/
def monomialAt (y : SmallVertex n → Aˣ) (E : SmallVertex n → ℤ) : Aˣ :=
  ∏ b, y b ^ E b

/-- The negative of a non-zero `j : Fin n` has value `n - j`. -/
theorem neg_val (j : Fin n) (h : 0 < (j : ℕ)) :
    haveI : NeZero n := ⟨j.pos.ne'⟩
    ((-j : Fin n) : ℕ) = n - j := by
  rw [Fin.neg_def]
  exact Nat.mod_eq_of_lt (by omega)

open Classical in
/-- **The left step as a sum over climbing paths.** -/
theorem leftStep_apply (y : SmallVertex n → Aˣ) (a : Fin 3) (s t : Fin n) :
    stepMatrix y a true s.rev t.rev =
      if t ≤ s then ∑ p ∈ climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true,
        (monomialAt y (fun b => (if n ≤ (t : ℕ) + b.1 a ∨
          IsWestOfPath ((t : ℕ) + 1) ((s : ℕ) + 1) p a b then (n : ℤ) else 0) - (b.1 a : ℤ)) : A)
      else 0 := by
  have : NeZero n := ⟨s.pos.ne'⟩
  have hne : a ≠ a + 2 ∧ a ≠ a + 1 ∧ a + 2 ≠ a + 1 := by revert a; decide
  rw [stepMatrix_left, corner_apply]
  simp only [Fin.rev_le_rev]
  split_ifs with hts
  swap
  · rfl
  have hrange : ∀ j : Fin n, (s.rev < j ∧ j ≤ t.rev) ↔
      ((t : ℕ) + 1 ≤ ((-j : Fin n) : ℕ) ∧ ((-j : Fin n) : ℕ) < (s : ℕ) + 1) := fun j => by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_rev]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · have hj : j = 0 := Fin.ext h
      subst hj
      simp
    · rw [neg_val j h]
      omega
  refine Finset.sum_nbij' (fun θ d => -θ (-d)) (fun p j => -p (-j)) ?_ ?_ ?_ ?_ ?_
  · intro θ hθ
    have hθ' := mem_thresholds.1 hθ
    simp only [climbingPaths, mem_filter, mem_univ, true_and, cond_true]
    intro d
    have hd := hθ' (-d)
    have hr := hrange (-d)
    rw [neg_neg] at hr
    by_cases hD : (t : ℕ) + 1 ≤ d ∧ (d : ℕ) < (s : ℕ) + 1
    · have hnd : ((-d : Fin n) : ℕ) = n - d := neg_val d (by omega)
      rw [if_pos (hr.2 hD)] at hd
      rw [if_pos hD]
      have hnθ : ((-θ (-d) : Fin n) : ℕ) = n - θ (-d) := neg_val _ (by omega)
      refine ⟨by omega, by omega, fun d' hdd' hd' => ?_⟩
      have hlt := Fin.lt_def.1 hdd'
      have hnd' : ((-d' : Fin n) : ℕ) = n - d' := neg_val d' (by omega)
      have hd2 := hθ' (-d')
      rw [if_pos ((hrange (-d')).2 (by rw [neg_neg]; omega))] at hd2
      have h3 := Fin.le_def.1 (hd2.2.2 (-d) (by rw [Fin.lt_def]; omega) (hr.2 hD).2)
      rw [Fin.le_def, hnθ, neg_val _ (by omega)]
      omega
    · rw [if_neg (fun e => hD (hr.1 e))] at hd
      rw [if_neg hD, show θ (-d) = 0 from Fin.ext hd]
      simp
  · intro p hp
    simp only [climbingPaths, mem_filter, mem_univ, true_and, cond_true] at hp
    refine mem_thresholds.2 fun j => ?_
    have hj := hp (-j)
    by_cases hJ : s.rev < j ∧ j ≤ t.rev
    · have hr := (hrange j).1 hJ
      rw [if_pos hr] at hj
      rw [if_pos hJ]
      have hj0 : 0 < (j : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hJ.1)
      have hnj := neg_val j hj0
      have hnp : ((-p (-j) : Fin n) : ℕ) = n - p (-j) := neg_val _ (by omega)
      refine ⟨by omega, by omega, fun j' hjj' hj't => ?_⟩
      have hr' := (hrange j').1 ⟨hJ.1.trans hjj', hj't⟩
      have hlt := Fin.lt_def.1 hjj'
      have hnj' := neg_val j' (by omega)
      have hj2 := hp (-j')
      rw [if_pos hr'] at hj2
      have h3 := Fin.le_def.1 (hj2.2.2 (-j) (by rw [Fin.lt_def]; omega) (by omega))
      rw [Fin.le_def, hnp, neg_val _ (by omega)]
      omega
    · rw [if_neg fun e => hJ ((hrange j).2 e)] at hj
      rw [if_neg hJ, show p (-j) = 0 from Fin.ext hj]
      simp
  · intro θ _
    simp
  · intro p _
    simp
  · intro θ hθ
    have hθ' := mem_thresholds.1 hθ
    refine congrArg Units.val ?_
    rw [cornerWeight_eq_prod hne.1 hne.2.1 hne.2.2 _ y
      (fun b => cornerRoots_apply hne.1 hne.2.1 hne.2.2 y b), monomialAt]
    refine prod_congr rfl fun b _ => ?_
    rw [pathFactor]
    congr 2
    refine if_congr ?_ rfl rfl
    have hsum := add_coord_eq hne.1 hne.2.1 hne.2.2 b
    have hb := (b.1 a).isLt
    have hu := (b.1 (a + 2)).isLt
    have hs := s.isLt
    have ht := t.isLt
    have hj := hθ' (b.1 a)
    by_cases hJ : s.rev < b.1 a ∧ b.1 a ≤ t.rev
    · rw [if_pos hJ] at hj
      have hr := (hrange _).1 hJ
      have hj0 : 0 < (b.1 a : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hJ.1)
      have hnj := neg_val (b.1 a) hj0
      have hnθ : ((-θ (b.1 a) : Fin n) : ℕ) = n - θ (b.1 a) := neg_val _ (by omega)
      have h1 := Fin.le_def.1 hJ.2
      rw [Fin.val_rev] at h1
      constructor
      · refine fun e => Or.inr ⟨-(b.1 a), by omega, hr.1, hr.2, ?_⟩
        have := e.2
        simp only [neg_neg]
        omega
      · rintro (e | ⟨d, hd, hd1, hd2, he⟩)
        · omega
        · have hd' : d = -(b.1 a) := Fin.ext (by omega)
          subst hd'
          simp only [neg_neg] at he
          exact ⟨hJ.1, by omega⟩
    · rw [if_neg hJ] at hj
      simp only [Fin.lt_def, Fin.le_def, Fin.val_rev] at hJ ⊢
      constructor
      · exact fun e => Or.inl (by omega)
      · rintro (e | ⟨d, hd, hd1, hd2, -⟩)
        · exact ⟨by omega, by omega⟩
        · omega

open Classical in
/-- **The right step as a sum over climbing paths.**  Here `a` is the corner of the turn. -/
theorem rightStep_apply (y : SmallVertex n → Aˣ) (a : Fin 3) (s t : Fin n) :
    stepMatrix y (a + 2) false t.rev s.rev =
      if t ≤ s then ∑ p ∈ climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false,
        (monomialAt y (fun b => (if (b.1 a : ℕ) ≤ t ∨
          IsWestOfPath (n - (s : ℕ)) (n - (t : ℕ)) p a b then (n : ℤ) else 0) -
            ((n : ℤ) - b.1 a)) : A)
      else 0 := by
  have : NeZero n := ⟨s.pos.ne'⟩
  have hne : a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by revert a; decide
  have h21 : a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 := by revert a; decide
  rw [stepMatrix_right, h21.1, h21.2, Matrix.submatrix_apply, Fin.rev_rev, Fin.rev_rev,
    corner_apply]
  split_ifs with hts
  swap
  · rfl
  have hrange : ∀ j : Fin n, (t < j ∧ j ≤ s) ↔
      (n - (s : ℕ) ≤ ((-j : Fin n) : ℕ) ∧ ((-j : Fin n) : ℕ) < n - (t : ℕ)) := fun j => by
    have := s.isLt
    simp only [Fin.lt_def, Fin.le_def]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · have hj : j = 0 := Fin.ext h
      subst hj
      simp
      omega
    · rw [neg_val j h]
      omega
  refine Finset.sum_nbij'
    (fun θ d => if n - (s : ℕ) ≤ d ∧ (d : ℕ) < n - (t : ℕ) then
      Fin.ofNat n ((θ (-d) : ℕ) + d + 1 - n) else 0)
    (fun p j => if t < j ∧ j ≤ s then Fin.ofNat n ((p (-j) : ℕ) + j - 1) else 0) ?_ ?_ ?_ ?_ ?_
  · intro θ hθ
    have hθ' := mem_thresholds.1 hθ
    simp only [climbingPaths, mem_filter, mem_univ, true_and, cond_false]
    intro d
    by_cases hD : n - (s : ℕ) ≤ d ∧ (d : ℕ) < n - (t : ℕ)
    · rw [if_pos hD]
      have hs := s.isLt
      have hnd : ((-d : Fin n) : ℕ) = n - d := neg_val d (by omega)
      have hd := hθ' (-d)
      rw [if_pos ((hrange (-d)).2 (by rwa [neg_neg]))] at hd
      have h1 := (θ (-d)).isLt
      simp only [if_pos hD, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (show (θ (-d) : ℕ) + d + 1 - n < n by omega)]
      refine ⟨by omega, by omega, fun d' hdd' hd' => ?_⟩
      have hlt := Fin.lt_def.1 hdd'
      have hnd' : ((-d' : Fin n) : ℕ) = n - d' := neg_val d' (by omega)
      have hd2 := hθ' (-d')
      rw [if_pos ((hrange (-d')).2 (by rw [neg_neg]; omega))] at hd2
      have h2 := (θ (-d')).isLt
      have h3 := Fin.le_def.1 (hd2.2.2 (-d) (by rw [Fin.lt_def]; omega)
        ((hrange (-d)).2 (by rwa [neg_neg])).2)
      rw [if_pos ⟨by omega, hd'⟩, Fin.lt_def, Fin.val_ofNat, Fin.val_ofNat,
        Nat.mod_eq_of_lt (show (θ (-d) : ℕ) + d + 1 - n < n by omega),
        Nat.mod_eq_of_lt (show (θ (-d') : ℕ) + d' + 1 - n < n by omega)]
      omega
    · rw [if_neg hD]
      simp only [if_neg hD]
      rfl
  · intro p hp
    simp only [climbingPaths, mem_filter, mem_univ, true_and, cond_false] at hp
    refine mem_thresholds.2 fun j => ?_
    by_cases hJ : t < j ∧ j ≤ s
    · have hr := (hrange j).1 hJ
      have hj := hp (-j)
      rw [if_pos hr] at hj
      rw [if_pos hJ]
      have hj0 : 0 < (j : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hJ.1)
      have hnj := neg_val j hj0
      simp only [if_pos hJ, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (show (p (-j) : ℕ) + j - 1 < n by omega)]
      refine ⟨by omega, by omega, fun j' hjj' hj's => ?_⟩
      have hr' := (hrange j').1 ⟨hJ.1.trans hjj', hj's⟩
      have hlt := Fin.lt_def.1 hjj'
      have hnj' := neg_val j' (by omega)
      have hj2 := hp (-j')
      rw [if_pos hr'] at hj2
      -- strict monotonicity along the lines between the two
      have key : ∀ k : ℕ, ∀ d d' : Fin n, (d' : ℕ) = d + k → n - (s : ℕ) ≤ d →
          (d' : ℕ) < n - (t : ℕ) → (p d : ℕ) + k ≤ p d' := by
        intro k
        induction k with
        | zero =>
          intro d d' h _ _
          obtain rfl : d' = d := Fin.ext (by omega)
          omega
        | succ k ih =>
          intro d d' h h1 h2
          let e : Fin n := ⟨d + k, by omega⟩
          have he : (e : ℕ) = d + k := rfl
          have h3 := ih d e rfl h1 (by omega)
          have h4 := hp e
          rw [if_pos ⟨by omega, by omega⟩] at h4
          have h5 := Fin.lt_def.1 (h4.2.2 d' (by rw [Fin.lt_def]; omega) h2)
          omega
      have h3 := key ((j' : ℕ) - j) (-j') (-j) (by omega) hr'.1 hr.2
      rw [if_pos ⟨hJ.1.trans hjj', hj's⟩, Fin.le_def, Fin.val_ofNat, Fin.val_ofNat,
        Nat.mod_eq_of_lt (show (p (-j) : ℕ) + j - 1 < n by omega),
        Nat.mod_eq_of_lt (show (p (-j') : ℕ) + j' - 1 < n by omega)]
      omega
    · rw [if_neg hJ]
      simp only [if_neg hJ]
      rfl
  · intro θ hθ
    funext j
    have hj := mem_thresholds.1 hθ j
    by_cases hJ : t < j ∧ j ≤ s
    · rw [if_pos hJ] at hj
      have hr := (hrange j).1 hJ
      have hj0 : 0 < (j : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hJ.1)
      have hnj := neg_val j hj0
      have h1 := (θ j).isLt
      refine Fin.ext ?_
      simp only [if_pos hJ, if_pos hr, neg_neg, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (show (θ j : ℕ) + ((-j : Fin n) : ℕ) + 1 - n < n by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_neg hJ] at hj
      simp only [if_neg hJ]
      exact Fin.ext hj.symm
  · intro p hp
    simp only [climbingPaths, mem_filter, mem_univ, true_and, cond_false] at hp
    funext d
    have hd := hp d
    by_cases hD : n - (s : ℕ) ≤ d ∧ (d : ℕ) < n - (t : ℕ)
    · rw [if_pos hD] at hd
      have hJ : t < -d ∧ -d ≤ s := (hrange (-d)).2 (by rwa [neg_neg])
      have hs := s.isLt
      have hnd : ((-d : Fin n) : ℕ) = n - d := neg_val d (by omega)
      refine Fin.ext ?_
      simp only [if_pos hJ, if_pos hD, neg_neg, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (show (p d : ℕ) + ((-d : Fin n) : ℕ) - 1 < n by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_neg hD] at hd
      simp only [if_neg hD]
      exact Fin.ext hd.symm
  · intro θ hθ
    refine congrArg Units.val ?_
    rw [cornerWeight_eq_prod hne.1 hne.2.1 hne.2.2 _ (fun b => (y b)⁻¹)
      (fun b => by rw [cornerRoots_apply hne.1 hne.2.1 hne.2.2 y b]), monomialAt]
    refine prod_congr rfl fun b _ => ?_
    rw [pathFactor, inv_zpow']
    congr 1
    have hj := mem_thresholds.1 hθ (b.1 a)
    have hsum := add_coord_eq hne.1 hne.2.1 hne.2.2 b
    have hs := s.isLt
    have hu := (b.1 (a + 1)).isLt
    by_cases hJ : t < b.1 a ∧ b.1 a ≤ s
    · rw [if_pos hJ] at hj
      have hr := (hrange _).1 hJ
      have hj0 : 0 < (b.1 a : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hJ.1)
      have hnj := neg_val (b.1 a) hj0
      have hlt := Fin.lt_def.1 hJ.1
      have hθlt := (θ (b.1 a)).isLt
      have hiff : ((b.1 a : ℕ) ≤ t ∨ IsWestOfPath (n - (s : ℕ)) (n - (t : ℕ))
          (fun d => if n - (s : ℕ) ≤ d ∧ (d : ℕ) < n - (t : ℕ) then
            Fin.ofNat n ((θ (-d) : ℕ) + d + 1 - n) else 0) a b) ↔
          n - 1 - (b.1 (a + 1) : ℕ) < θ (b.1 a) := by
        constructor
        · rintro (e | ⟨d, hd, hd1, hd2, he⟩)
          · omega
          · have hd' : d = -(b.1 a) := Fin.ext (by omega)
            subst hd'
            simp only [if_pos hr, neg_neg, Fin.val_ofNat] at he
            rw [Nat.mod_eq_of_lt (by omega)] at he
            omega
        · refine fun e => Or.inr ⟨-(b.1 a), by omega, hr.1, hr.2, ?_⟩
          simp only [if_pos hr, neg_neg, Fin.val_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [hiff]
      by_cases hg : (θ (b.1 a) : ℕ) ≤ n - 1 - b.1 (a + 1)
      · rw [if_pos ⟨hJ.1, hg⟩, if_neg (by omega)]
        ring
      · rw [if_neg fun e => hg e.2, if_pos (by omega)]
        ring
    · rw [if_neg hJ] at hj
      simp only [Fin.lt_def, Fin.le_def] at hJ ⊢
      by_cases hg : (t : ℕ) < b.1 a
      · rw [if_pos ⟨hg, by omega⟩, if_neg]
        · ring
        · rintro (e | ⟨d, hd, hd1, hd2, -⟩) <;> omega
      · rw [if_neg fun e => hg e.1, if_pos (Or.inl (by omega))]
        ring

end Skein.SnakePaths

namespace Skein.FockGoncharovTorus

open SnakePaths

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] {R : Type*} [CommRing R]
  {A : Type*} [CommRing A] [Algebra R A] {n : ℕ} {lam : IdealTriangulation S F E}

/-- Evaluation sends a monomial to the product of powers of the values. -/
theorem eval_e (x : lam.smallVertices n → Aˣ) (k : lam.smallVertices n → ℤ) :
    eval x (QuantumTorus.e (1 : Rˣ) (lam.nForm n) k) = ((∏ v, x v ^ k v : Aˣ) : A) :=
  QuantumTorus.lift_e _ _ _ k

/-- The value of a monomial of one face. -/
theorem eval_e_triangleExponent (x : lam.smallVertices n → Aˣ) (f : F)
    (k : SmallVertex n → ℤ) :
    eval x (QuantumTorus.e (1 : Rˣ) (lam.nForm n) (triangleExponent lam f k)) =
      (monomialAt (fun b => x (lam.smallVertex f b)) k : A) := by
  classical
  rw [eval_e, monomialAt]
  refine congrArg Units.val ?_
  have h : ∀ v, x v ^ triangleExponent lam f k v =
      ∏ b, if lam.smallVertex f b = v then x v ^ k b else 1 := fun v => by
    rw [triangleExponent]
    induction (univ : Finset (SmallVertex n)) using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [sum_insert hb, prod_insert hb, zpow_add, ih]
      split_ifs <;> simp
  rw [prod_congr rfl fun v _ => h v, prod_comm]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_ite_eq]
  simp

/-- **The value at `q = 1` of a corner arc with the corner on its left** is an entry of the step
that turns left at that corner, with the states numbered backwards. -/
theorem eval_slnCornerValue (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (s t : Fin n) :
    eval x (slnCornerValue (1 : Rˣ) lam f a s t) =
      stepMatrix (fun b => x (lam.smallVertex f b)) a true s.rev t.rev := by
  rw [slnCornerValue, leftStep_apply]
  split_ifs
  · rw [map_sum]
    exact sum_congr rfl fun p _ => eval_e_triangleExponent x f _
  · exact map_zero _

/-- **The value at `q = 1` of a corner arc with the corner on its right** is an entry of the step
that turns right at that corner, with the states numbered backwards. -/
theorem eval_slnReverseCornerValue (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3)
    (s t : Fin n) :
    eval x (slnReverseCornerValue (1 : Rˣ) lam f a s t) =
      stepMatrix (fun b => x (lam.smallVertex f b)) (a + 2) false t.rev s.rev := by
  rw [slnReverseCornerValue, rightStep_apply]
  split_ifs
  · rw [map_sum]
    exact sum_congr rfl fun p _ => eval_e_triangleExponent x f _
  · exact map_zero _

end Skein.FockGoncharovTorus
