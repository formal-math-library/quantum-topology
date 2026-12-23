/-
The identities between the transport matrices of the corners of the triangle.
-/
import Canon.Lemmas.QuantumTrace.SLn.ChainRegion
import Canon.Lemmas.QuantumMatrix.Basic
import Canon.Lemmas.SLnSkein.RTensor

/-!
# The transport matrices of the corners of a triangle

For a family `y` that multiplies like the monomials of the quantum torus of the triangle
(`SLnTriangle.IsMonomialFamily`), `SLnTriangle.topMatrix n y` and `SLnTriangle.bottomMatrix n y`
are the matrices of the arcs from the two sides next to the right side.  Rotating `y` gives those
of the other corners.

## Main results

* `SLnTriangle.isQMatrix_topMatrix`, `SLnTriangle.isQMatrix_bottomMatrix`,
  `SLnTriangle.topMatrix_bottomMatrix_relations`: the commutation relations.
* `SLnTriangle.qdet_topMatrix`: the top matrix is lower triangular of quantum determinant `1`.
* `SLnTriangle.sum_bottom_mul_top`, `SLnTriangle.sum_top_mul_bottom`: the bottom matrix of the
  rotated triangle, bent by the wall constants, is the inverse of the top matrix.
* `SLnTriangle.bottomMatrix_eq_sum`: the turn at the third corner.
-/

open Finset

namespace SLnTriangle

open Skein.QuantumTorus SLnSkein

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ} {ω : Rˣ}
  {y : (Point n → ℤ) → B}

/-- The sum of the values at the exponents of the paths from `I` to `J`. -/
def transportSum (n : ℕ) (y : (Point n → ℤ) → B) (I J : ℕ) : B :=
  ((pathExponents n I J).map y).sum

/-- The matrix of the arcs from the left side to the right side. -/
def topMatrix (n : ℕ) (y : (Point n → ℤ) → B) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun I J => transportSum n y I J

/-- The matrix of the arcs from the bottom side to the right side. -/
def bottomMatrix (n : ℕ) (y : (Point n → ℤ) → B) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun I J => transportSum n y (n + I) J

/-- The parameter `q` of the root `ω ^ n`. -/
theorem qParam_eq_pow (n : ℕ) (ω : Rˣ) : qParam n (ω ^ n) = ω ^ (2 * n ^ 2) := by
  rw [qParam, ← pow_mul]
  ring_nf

/-- The relations of the auxiliary form, read in the triangle. -/
theorem IsMonomialFamily.map_mul_onPoints (hy : IsMonomialFamily n ω y) (a b : ℕ → ℕ → ℤ)
    (ha : VanishesAtCorners n a) (hb : VanishesAtCorners n b) :
    y (onPoints n a) * y (onPoints n b) =
      ((ω ^ form n a b : Rˣ) : R) • y (onPoints n (a + b)) := by
  rw [hy.map_mul _ _ (vanishesAtCorners_onPoints ha) (vanishesAtCorners_onPoints hb),
    latticeForm_onPoints, map_add]

/-- The sum over paths is the transport read in the triangle. -/
theorem transportSum_eq_transport (n : ℕ) (y : (Point n → ℤ) → B) (I J : ℕ) :
    transportSum n y I J = transport n (fun a => y (onPoints n a)) I J :=
  (transport_eq_sum n y I J).symm

/-- The rows of one side form a quantum matrix. -/
theorem isQMatrix_of_sideOf_eq (hy : IsMonomialFamily n ω y) (hn : 0 < n) (o : ℕ)
    (ho : o + n ≤ 2 * n) (hside : ∀ I K : Fin n, sideOf n (o + I) = sideOf n (o + K)) :
    QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹
      fun I J : Fin n => transportSum n y (o + I) J := by
  have hq := qParam_eq_pow n ω
  have key := fun {I K j l : ℕ} => transport_relations (I := I) (K := K) (j := j) (l := l) hn ω
    (fun a => y (onPoints n a)) hy.map_mul_onPoints
  have inv : ∀ {a b : B}, a = ((ω ^ (2 * n ^ 2) : Rˣ) : R) • b →
      b = (((ω ^ (2 * n ^ 2))⁻¹ : Rˣ) : R) • a := by
    intro a b h
    rw [h, smul_smul, Units.inv_mul, one_smul]
  simp only [transportSum_eq_transport, hq]
  refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩
  · refine inv ?_
    have hi := i.2
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have h1 : n ≠ 1 := by have := hkl; have := l.2; have : (k : ℕ) < l := hkl; omega
      exact (key (I := o + i) (K := o + i + 1) (by omega) (by omega) hkl l.2).1
    · exact (key (I := o + i - 1) (K := o + i) (by omega) (by omega) hkl l.2).2.1
  · refine inv ?_
    have hj := j.2
    have hij' : (i : ℕ) < j := hij
    rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
    · have h := (key (I := o + i) (K := o + j) (j := k) (l := k + 1) (by omega) (by omega)
        (by omega) (by omega)).2.2.1
      rwa [hside i j, sub_self, mul_zero, add_zero, zpow_natCast] at h
    · have h := (key (I := o + i) (K := o + j) (j := k - 1) (l := k) (by omega) (by omega)
        (by omega) k.2).2.2.2.1
      rwa [hside i j, sub_self, mul_zero, add_zero, zpow_natCast] at h
  · have hij' : (i : ℕ) < j := hij
    have h := (key (I := o + i) (K := o + j) (by omega) (by omega) hkl l.2).2.2.2.2.1
    rwa [hside i j, sub_self, mul_zero, zpow_zero, Units.val_one, one_smul] at h
  · have hij' : (i : ℕ) < j := hij
    have h := (key (I := o + i) (K := o + j) (by omega) (by omega) hkl l.2).2.2.2.2.2
    rw [hside i j, sub_self, mul_zero, zpow_zero, Units.val_one, one_smul] at h
    rw [inv_inv]
    exact h

/-- **The top matrix is a quantum matrix.** -/
theorem isQMatrix_topMatrix (hy : IsMonomialFamily n ω y) (hn : 0 < n) :
    QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (topMatrix n y) := by
  have := isQMatrix_of_sideOf_eq hy hn 0 (by omega) fun I K => by
    simp [sideOf, I.2.not_ge, K.2.not_ge]
  simp only [Nat.zero_add] at this
  exact this

/-- **The bottom matrix is a quantum matrix.** -/
theorem isQMatrix_bottomMatrix (hy : IsMonomialFamily n ω y) (hn : 0 < n) :
    QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (bottomMatrix n y) :=
  isQMatrix_of_sideOf_eq hy hn n (by omega) fun I K => by simp [sideOf]

/-- **The relations between the top and the bottom matrix.** -/
theorem topMatrix_bottomMatrix_relations (hy : IsMonomialFamily n ω y) (hn : 0 < n)
    (i k : Fin n) {j l : Fin n} (hjl : j < l) :
    topMatrix n y i j * bottomMatrix n y k j =
        ((ω ^ ((2 * n ^ 2 : ℤ) - 2 * n) : Rˣ) : R) •
          (bottomMatrix n y k j * topMatrix n y i j) ∧
      topMatrix n y i l * bottomMatrix n y k l =
        ((ω ^ ((2 * n ^ 2 : ℤ) - 2 * n) : Rˣ) : R) •
          (bottomMatrix n y k l * topMatrix n y i l) ∧
      topMatrix n y i l * bottomMatrix n y k j =
        ((ω ^ (-(2 * n : ℤ)) : Rˣ) : R) • (bottomMatrix n y k j * topMatrix n y i l) ∧
      topMatrix n y i j * bottomMatrix n y k l =
        ((ω ^ (-(2 * n : ℤ)) : Rˣ) : R) • (bottomMatrix n y k l * topMatrix n y i j) +
          ((qParam n (ω ^ n) : R) - ↑(qParam n (ω ^ n))⁻¹) •
            (topMatrix n y i l * bottomMatrix n y k j) := by
  have hq := qParam_eq_pow n ω
  have hi := i.2
  have hk := k.2
  obtain ⟨-, -, h1, h2, h3, h4⟩ := transport_relations hn ω (fun a => y (onPoints n a))
    hy.map_mul_onPoints (I := (i : ℕ)) (K := n + k) (by omega) (by omega) hjl l.2
  have hs : sideOf n (i : ℕ) - sideOf n (n + k) = -1 := by simp [sideOf, hi.not_ge]
  rw [hs] at h1 h2 h3 h4
  simp only [topMatrix, bottomMatrix, Matrix.of_apply, transportSum_eq_transport, hq]
  push_cast at h1 h2 h3 h4
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The top matrix is lower triangular. -/
theorem topMatrix_eq_zero_of_lt (y : (Point n → ℤ) → B) {I J : Fin n} (h : I < J) :
    topMatrix n y I J = 0 := by
  have hnil : paths n n (I : ℕ) J = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
    have h1 := (position_le_of_mem_paths n hp n le_rfl).1
    have h2 := (eq_and_isStep_of_mem_paths n n (I : ℕ) J p hp).2.1
    have : (I : ℕ) < J := h
    omega
  simp [topMatrix, transportSum, pathExponents, hnil]

/-- The only path from `c` to itself is straight. -/
theorem paths_self {M c : ℕ} : ∀ p ∈ paths n M c c, ∀ N, N ≤ M → p N = c := by
  intro p hp N hN
  obtain ⟨h0, hM, hs⟩ := eq_and_isStep_of_mem_paths n M c c p hp
  have hmono : ∀ d, N + d ≤ M → p (N + d) ≤ p N := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc]
      have := ih (by omega)
      have := hs (N + d) (by omega)
      unfold IsStep at this
      omega
  have := hmono (M - N) (by omega)
  have := (position_le_of_mem_paths n hp N hN).1
  rw [show N + (M - N) = M by omega, hM] at *
  omega

/-- A diagonal entry of the top matrix is the monomial of the straight path. -/
theorem topMatrix_diag (y : (Point n → ℤ) → B) (c : Fin n) :
    topMatrix n y c c = monomialOf y (straightWeight n n c) := by
  obtain ⟨p, hp, heq⟩ := exists_mem_paths n n (fun _ => (c : ℕ)) fun m _ => Or.inl ⟨rfl, c.2⟩
  have : paths n n (c : ℕ) c = [p] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup_paths n n _ _)
      (List.nodup_singleton _)).2 fun q => ⟨fun hq => ?_, fun hq => ?_⟩)
    · refine List.mem_singleton.2 (funext fun N => ?_)
      by_cases hN : N ≤ n
      · rw [paths_self q hq N hN, heq N hN]
      · rw [eq_source_of_mem_paths n n _ _ q hq N (by omega),
          eq_source_of_mem_paths n n _ _ p hp N (by omega)]
    · rw [List.mem_singleton.1 hq]
      exact hp
  simp [topMatrix, transportSum, pathExponents, this, monomialOf, straightWeight,
    pathWeight_congr n n p (fun _ => (c : ℕ)) heq]

/-- The straight paths pair to zero. -/
theorem chipForm_straightWeight {c d : ℕ} (hc : c < n) (hd : d < n) :
    chipForm n (straightWeight n n c) (straightWeight n n d) = 0 := by
  rw [straightWeight, straightWeight, chipForm_pathWeight]
  refine sum_eq_zero fun m hm => ?_
  rw [mem_range] at hm
  simp only [crossing, lineState]
  split_ifs <;> omega

/-- The sum of straight paths lies in the lattice of the weights. -/
theorem sum_straightWeight_mem (L : List (Fin n)) :
    (L.map fun c : Fin n => straightWeight n n c).sum ∈ weightLattice n :=
  list_sum_mem fun _ hv => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hv
    exact straightWeight_mem c.2

/-- A straight path has bottom count zero. -/
theorem bottomCount_straightWeight {c : ℕ} (hc : c < n) :
    bottomCount (straightWeight n n c) = 0 := by
  simp only [bottomCount, straightWeight, rows_pathWeight, lineState]
  split_ifs <;> omega

/-- The bottom count is additive. -/
theorem bottomCount_add (v w : Exponent) : bottomCount (v + w) = bottomCount v + bottomCount w :=
  rfl

/-- The product of straight paths is the monomial of their sum. -/
theorem prod_monomialOf_straight (hy : IsMonomialFamily n ω y) (hn : 0 < n) :
    ∀ L : List (Fin n), (L.map fun c : Fin n => monomialOf y (straightWeight n n c)).prod =
      monomialOf y (L.map fun c : Fin n => straightWeight n n c).sum
  | [] => by
    simp only [List.map_nil, List.prod_nil, List.sum_nil, monomialOf, map_zero]
    exact hy.map_zero.symm
  | c :: L => by
    have h0 : ∀ L : List (Fin n),
        bottomCount (L.map fun d : Fin n => straightWeight n n d).sum = 0 ∧
        chipForm n (straightWeight n n c)
          (L.map fun d : Fin n => straightWeight n n d).sum = 0 := by
      intro L
      induction L with
      | nil => exact ⟨rfl, map_zero _⟩
      | cons d L ih =>
        rw [List.map_cons, List.sum_cons, bottomCount_add, map_add, ih.1, ih.2,
          bottomCount_straightWeight d.2, chipForm_straightWeight c.2 d.2]
        simp
    rw [List.map_cons, List.prod_cons, prod_monomialOf_straight hy hn L, List.map_cons,
      List.sum_cons, monomialOf_mul hy hn (straightWeight_mem c.2) (sum_straightWeight_mem L),
      e_mul_e, (h0 L).1, (h0 L).2, bottomCount_straightWeight c.2, zpow_zero, Units.val_one,
      one_smul, evalWeight_e]
    simp

/-- The number of straight paths left of a point is its distance from the right end of its line. -/
theorem card_straight_left {M j : ℕ} (hj : j ≤ M) (hM : M ≤ n) :
    ∀ k, k ≤ n → ∑ c ∈ range k, (if j < lineState n M c then (1 : ℤ) else 0) =
      ((k - (n + j - M) : ℕ) : ℤ)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [sum_range_succ, card_straight_left hj hM k (by omega)]
    simp only [lineState]
    split_ifs <;> omega

/-- **The diagonal of the top matrix has product `1`.** -/
theorem prod_topMatrix_diag (hy : IsMonomialFamily n ω y) (hn : 0 < n) :
    (List.ofFn fun c => topMatrix n y c c).prod = 1 := by
  simp only [topMatrix_diag, List.ofFn_eq_map]
  rw [prod_monomialOf_straight hy hn, monomialOf]
  suffices h : onPoints n (pathExponent n
      ((List.finRange n).map fun c : Fin n => straightWeight n n c).sum) = 0 by
    rw [h, hy.map_zero]
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  funext ⟨⟨M, j⟩, h1, h2⟩
  simp only [Finset.sum_apply, Function.comp_apply, onPoints_apply, pathExponent,
    AddMonoidHom.mk'_apply, straightWeight, rows_pathWeight, degree_pathWeight, h2, Nat.zero_le,
    true_and, Pi.zero_apply]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul,
    Fin.sum_univ_eq_sum_range (fun c => if j < lineState n M c then (1 : ℤ) else 0),
    Fin.sum_univ_eq_sum_range (fun c => if 0 < lineState n 0 c then (1 : ℤ) else 0),
    card_straight_left h1 h2 n le_rfl, card_straight_left le_rfl (Nat.zero_le n) n le_rfl]
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show n - (n + 0 - 0) = 0 by omega, show n - (n + j - M) = M - j by omega, Nat.cast_sub h1]
  push_cast
  ring

/-- **The quantum determinant of the top matrix is `1`.** -/
theorem qdet_topMatrix (hy : IsMonomialFamily n ω y) (hn : 0 < n) (q : Rˣ) :
    QuantumGroup.qdet q (topMatrix n y) = 1 := by
  unfold QuantumGroup.qdet
  rw [Fintype.sum_eq_single 1]
  · have h0 : QuantumGroup.inversions (1 : Equiv.Perm (Fin n)) = 0 := by
      simp only [QuantumGroup.inversions, card_eq_zero, filter_eq_empty_iff]
      rintro p - ⟨h1, h2⟩
      exact lt_asymm h1 h2
    rw [h0, pow_zero, one_smul]
    exact prod_topMatrix_diag hy hn
  · intro σ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i < i := by
      by_contra h
      push Not at h
      refine hσ (Equiv.ext fun i => ?_)
      have hs : ∑ i, ((σ i : ℕ)) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp σ fun i => (i : ℕ)
      exact Fin.ext ((sum_eq_sum_iff_of_le fun i _ => Fin.val_le_of_le (h i)).1 hs.symm i
        (mem_univ i)).symm
    rw [List.prod_eq_zero, smul_zero]
    exact List.mem_ofFn.2 ⟨i, topMatrix_eq_zero_of_lt y hi⟩

/-! ### The inverse and the turn -/

/-- Products of sums of weights, read in the triangle. -/
theorem monomial_sum_mul_sum (hy : IsMonomialFamily n ω y) (hn : 0 < n) {L L' : List Exponent}
    (hL : ∀ v ∈ L, v ∈ weightLattice n) (hL' : ∀ v ∈ L', v ∈ weightLattice n) (k : ℤ)
    (hk : ∀ v ∈ L, ∀ w ∈ L', bottomCount v * w.2.2 - v.2.2 * bottomCount w = k) :
    (L.map (monomialOf y)).sum * (L'.map (monomialOf y)).sum =
      ((ω ^ ((n : ℤ) * k) : Rˣ) : R) • evalWeight ω y
        ((L.map (e (ω ^ n ^ 2) (chipForm n))).sum * (L'.map (e (ω ^ n ^ 2) (chipForm n))).sum) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, map_add, smul_add]
    rw [ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
      fun u hu => hk u (List.mem_cons_of_mem _ hu)]
    congr 1
    clear ih
    induction L' with
    | nil => simp
    | cons w L' ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, map_add, smul_add]
      rw [ih (fun u hu => hL' u (List.mem_cons_of_mem _ hu))
        (fun a ha b hb => hk a ha b (List.mem_cons_of_mem _ hb)),
        monomialOf_mul hy hn (hL v List.mem_cons_self) (hL' w List.mem_cons_self),
        hk v List.mem_cons_self w List.mem_cons_self]

/-- An entry of the auxiliary matrix reads as an entry of the transport matrix. -/
theorem evalWeight_partialTransport (y : (Point n → ℤ) → B) (I c : Fin (2 * n)) :
    evalWeight ω y (partialTransport (ω ^ n ^ 2) n n I c) = transportSum n y I c := by
  rw [partialTransport_eq_sum _ n n le_rfl, map_list_sum, List.map_map, transportSum,
    pathExponents, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp [evalWeight_e, monomialOf]

/-- The weights of the paths of an entry of the top block. -/
theorem top_weights {I J : ℕ} (hI : I < n) (hJ : J < n) :
    ∀ v ∈ (paths n n I J).map (pathWeight n n),
      v ∈ weightLattice n ∧ bottomCount v = 0 ∧ v.2.2 = 1 := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  obtain ⟨h0, h1, hs⟩ := eq_and_isStep_of_mem_paths n n I J p hp
  refine ⟨pathWeight_mem (by omega) hs, ?_, degree_pathWeight n p n⟩
  simp only [bottomCount, rows_pathWeight, h0, lineState]
  split_ifs <;> omega

/-- The weights of the chains of an entry of the inverse of the top block. -/
theorem inverse_weights {I r : ℕ} (hI : I < n) (hr : r < n) :
    ∀ v ∈ (chains n n I r).map (chainWeight n n),
      v ∈ weightLattice n ∧ bottomCount v = 0 ∧ v.2.2 = -1 := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
  refine ⟨?_, ?_, degree_chainWeight n q n⟩
  · simpa using sub_mem (chainWeight_mem hq hr le_rfl) (straightWeight_mem hI)
  · have := (lineState_chain hq hr 0 (Nat.zero_le n)).1
    simp [bottomCount, rows_chainWeight, Nat.le_zero.1 this]

/-- A bottom entry of the rotated triangle through the chains. -/
theorem bottomMatrix_rot (y : (Point n → ℤ) → B) (I r : Fin n) :
    bottomMatrix n (fun a => y (a ∘ rotate n)) I.rev r.rev =
      (((chains n n (I : ℕ) r).map (chainWeight n n)).map (monomialOf y)).sum := by
  have hI := I.2
  have h := ((inverse_exponents_perm I.2 r.2).map y).sum_eq
  rw [List.map_map, List.map_map] at h
  rw [List.map_map, bottomMatrix, Matrix.of_apply, transportSum, Fin.val_rev, Fin.val_rev,
    show n + (n - ((I : ℕ) + 1)) = 2 * n - 1 - I by omega,
    show n - ((r : ℕ) + 1) = n - 1 - r by omega]
  exact h.symm

/-- The chains end left of their source. -/
theorem chains_eq_nil {M s r : ℕ} (h : s < r) : chains n M s r = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun q hq => by
    obtain ⟨h0, hM, hs⟩ := eq_and_isSegment_of_mem_chains n M s r q hq
    have hmono : ∀ N, N ≤ M → r ≤ q N := by
      intro N
      induction N with
      | zero => intro _; omega
      | succ N ih =>
        intro hN
        have := ih (by omega)
        have := (hs N (by omega)).1
        omega
    have := hmono M le_rfl
    omega

/-- The sign of an entry of the inverse. -/
theorem wallConst_div_smul (v : Rˣ) {I r : Fin n} (h : (r : ℕ) ≤ I) :
    ((wallConst v r * (wallConst v I)⁻¹ : Rˣ) : R) = (-(qParam n v : R)) ^ ((I : ℕ) - r) := by
  rw [wallConst_div, show ((I : ℕ) : ℤ) - (r : ℕ) = (((I : ℕ) - r : ℕ) : ℤ) by omega,
    zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg]

/-- The square of `ω ^ (n ^ 2)` is the quantum parameter, both negated. -/
theorem neg_sq_eq_qParam (n : ℕ) (ω : Rˣ) :
    -((ω ^ n ^ 2 : Rˣ) : R) ^ 2 = -(qParam n (ω ^ n) : R) := by
  rw [qParam_eq_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (n ^ 2)]

/-- The evaluation sends `1` to `1`. -/
theorem evalWeight_one (hy : IsMonomialFamily n ω y) :
    evalWeight ω y (1 : Skein.QuantumTorus R (ω ^ n ^ 2) (chipForm n)) = 1 := by
  rw [← e_zero, evalWeight_e, monomialOf, map_zero, map_zero]
  exact hy.map_zero

/-- **The bottom matrix of the rotated triangle, bent, times the top matrix is the identity.** -/
theorem sum_bottom_mul_top (hy : IsMonomialFamily n ω y) (hn : 0 < n) (I J : Fin n) :
    ∑ r : Fin n, ((wallConst (ω ^ n) r * (wallConst (ω ^ n) I)⁻¹ : Rˣ) : R) •
      (bottomMatrix n (fun a => y (a ∘ rotate n)) I.rev r.rev * topMatrix n y r J) =
        if I = J then 1 else 0 := by
  have h := congrFun (congrFun (topInverse_mul_topBlock (R := R) (ω ^ n ^ 2) n n le_rfl) I) J
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  apply_fun evalWeight ω y at h
  rw [map_sum, apply_ite (evalWeight ω y), evalWeight_one hy, map_zero] at h
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  rw [bottomMatrix_rot]
  by_cases hle : (r : ℕ) ≤ I
  · have := monomial_sum_mul_sum hy hn (L := (chains n n (I : ℕ) r).map (chainWeight n n))
      (L' := (paths n n (r : ℕ) J).map (pathWeight n n))
      (fun v hv => (inverse_weights I.2 r.2 v hv).1) (fun v hv => (top_weights r.2 J.2 v hv).1) 0
      fun v hv w hw => by
        rw [(inverse_weights I.2 r.2 v hv).2.1, (top_weights r.2 J.2 w hw).2.1]
        simp
    have ht : topMatrix n y r J =
        (((paths n n (r : ℕ) J).map (pathWeight n n)).map (monomialOf y)).sum := by
      simp [topMatrix, transportSum, pathExponents, List.map_map, monomialOf, Function.comp_def]
    rw [ht, this, mul_zero, zpow_zero, Units.val_one, one_smul, topInverse_eq_sum _ n n le_rfl,
      topBlock, Matrix.of_apply, partialTransport_eq_sum _ n n le_rfl, smul_mul_assoc, map_smul,
      wallConst_div_smul _ hle, neg_sq_eq_qParam, List.map_map, List.map_map]
    rfl
  · rw [topInverse_eq_sum _ n n le_rfl, chains_eq_nil (by omega)]
    simp

/-- **The top matrix times the bottom matrix of the rotated triangle, bent, is the identity.** -/
theorem sum_top_mul_bottom (hy : IsMonomialFamily n ω y) (hn : 0 < n) (I J : Fin n) :
    ∑ r : Fin n, ((wallConst (ω ^ n) J * (wallConst (ω ^ n) r)⁻¹ : Rˣ) : R) •
      (topMatrix n y I r * bottomMatrix n (fun a => y (a ∘ rotate n)) r.rev J.rev) =
        if I = J then 1 else 0 := by
  have h := congrFun (congrFun (topBlock_mul_topInverse (R := R) (ω ^ n ^ 2) n n le_rfl) I) J
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  apply_fun evalWeight ω y at h
  rw [map_sum, apply_ite (evalWeight ω y), evalWeight_one hy, map_zero] at h
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  rw [bottomMatrix_rot]
  by_cases hle : (J : ℕ) ≤ r
  · have := monomial_sum_mul_sum hy hn (L' := (chains n n (r : ℕ) J).map (chainWeight n n))
      (L := (paths n n (I : ℕ) r).map (pathWeight n n))
      (fun v hv => (top_weights I.2 r.2 v hv).1) (fun v hv => (inverse_weights r.2 J.2 v hv).1) 0
      fun v hv w hw => by
        rw [(top_weights I.2 r.2 v hv).2.1, (inverse_weights r.2 J.2 w hw).2.1]
        simp
    have ht : topMatrix n y I r =
        (((paths n n (I : ℕ) r).map (pathWeight n n)).map (monomialOf y)).sum := by
      simp [topMatrix, transportSum, pathExponents, List.map_map, monomialOf, Function.comp_def]
    rw [ht, this, mul_zero, zpow_zero, Units.val_one, one_smul, topInverse_eq_sum _ n n le_rfl,
      topBlock, Matrix.of_apply, partialTransport_eq_sum _ n n le_rfl, mul_smul_comm, map_smul,
      wallConst_div_smul _ hle, neg_sq_eq_qParam, List.map_map, List.map_map]
    rfl
  · rw [topInverse_eq_sum _ n n le_rfl, chains_eq_nil (by omega)]
    simp

/-- The weights of the chains after the entering steps. -/
theorem turn_weights {m I : ℕ} (hm : m < n) (hI : I < n) :
    ∀ q ∈ chains n (m + 1) (n - 1) I,
      pathWeight n (m + 1) (entryPath (n + m)) + chainWeight n (m + 1) q ∈ weightLattice n ∧
        bottomCount (pathWeight n (m + 1) (entryPath (n + m)) + chainWeight n (m + 1) q) = 1 ∧
        (pathWeight n (m + 1) (entryPath (n + m)) + chainWeight n (m + 1) q).2.2 = 0 := by
  intro q hq
  refine ⟨?_, ?_, by simp [degree_pathWeight, degree_chainWeight]⟩
  · let p : ℕ → ℕ := fun N => if N ≤ m then n + m - N else n - 1
    have hp : pathWeight n n p ∈ weightLattice n :=
      pathWeight_mem (p := p) (by simp [p, Nat.not_le.mpr hm]; omega) fun N hN => by
        simp only [p, IsStep]
        split_ifs <;> omega
    obtain ⟨d, hd⟩ : ∃ d, m + 1 + d = n := ⟨n - (m + 1), by omega⟩
    have ht := pathWeight_tail n (m + 1) p (fun _ => n - 1) d fun N h1 _ => by simp [p]; omega
    rw [hd, pathWeight_congr n (m + 1) p (entryPath (n + m)) fun N hN => by
      simp only [p, entryPath]; split_ifs <;> omega] at ht
    have h1 := chainWeight_mem hq hI (show m + 1 ≤ n by omega)
    have h2 := sub_mem hp (straightWeight_mem (show n - 1 < n by omega))
    simp only [straightWeight] at h1 h2
    rw [sub_eq_sub_iff_sub_eq_sub.mp ht] at h2
    convert add_mem h2 h1 using 1
    abel
  · have := (lineState_chain hq hI 0 (Nat.zero_le _)).1
    simp only [bottomCount, Prod.snd_add, Prod.fst_add, Pi.add_apply, rows_chainWeight,
      rows_pathWeight, entryPath, lineState, Nat.zero_le, true_and] at *
    split_ifs <;> omega

/-- The pairing of the last chip of a strip with the chip before it. -/
theorem chipPairing_last (m : ℕ) (b : ℕ → ℤ) (hb : b (2 * m) = -1) :
    chipPairing m (fun t => if t = 2 * m + 1 then 1 else 0) b = 1 := by
  rw [chipPairing, sum_eq_single (2 * m)]
  · simp [hb]
  · intro t ht hne
    rw [mem_range] at ht
    simp [show t ≠ 2 * m + 1 by omega, hne]
  · simp

/-- The entering steps pair to `1` with a chain. -/
theorem chipForm_entry_chain {m I : ℕ} (hm : m < n) (hI : I < n) {q : ℕ → ℕ}
    (hq : q ∈ chains n (m + 1) (n - 1) I) :
    chipForm n (pathWeight n (m + 1) (entryPath (n + m))) (chainWeight n (m + 1) q) = 1 := by
  obtain ⟨-, hqm, hs⟩ := eq_and_isSegment_of_mem_chains n (m + 1) (n - 1) I q hq
  have hpos := position_of_mem_chains hq hI (m + 1) le_rfl
  have hpos' := position_of_mem_chains hq hI m (by omega)
  have hseg := hs m (by omega)
  rw [hqm] at hseg hpos
  rw [chipForm_apply, sum_eq_single m]
  · have hw : (pathWeight n (m + 1) (entryPath (n + m))).1 m =
        fun t => if t = 2 * m + 1 then 1 else 0 := by
      funext t
      rw [fst_pathWeight, if_pos (by omega)]
      simp only [chipVec, entryPath, lineState, true_and]
      split_ifs <;> omega
    have hc : (chainWeight n (m + 1) q).1 m (2 * m) = -1 := by
      simp only [chainWeight, Prod.fst_add, Pi.add_apply, fst_chainWeight_eq_zero n m q m le_rfl,
        Pi.zero_apply, zero_add, segmentVec, segmentChips, hqm]
      unfold IsSegment at hseg
      simp only [true_and]
      split_ifs <;> omega
    rw [hw, chipPairing_last _ _ hc]
  · intro k _ hk
    rcases Nat.lt_or_gt_of_ne hk with hkm | hkm
    · have hw : (pathWeight n (m + 1) (entryPath (n + m))).1 k = 0 := by
        funext t
        rw [fst_pathWeight, if_pos (by omega)]
        simp only [chipVec, entryPath, lineState, true_and, Pi.zero_apply]
        split_ifs <;> omega
      simp [chipPairing, hw]
    · simp [chipPairing, fst_chainWeight_eq_zero n (m + 1) q k (by omega)]
  · intro h
    exact absurd (mem_range.2 hm) h

/-- **The turn at the third corner.** -/
theorem bottomMatrix_eq_sum (hy : IsMonomialFamily n ω y) (hn : 0 < n) (K J : Fin n) :
    bottomMatrix n y K J = ∑ I : Fin n, (wallConst (ω ^ n) I : R) •
      (topMatrix n (fun a => y (a ∘ rotate n)) K I.rev * topMatrix n y I J) := by
  have hK := K.2
  let K' : Fin (2 * n) := ⟨n + K, by omega⟩
  have h := congrArg (evalWeight ω y)
    (bottom_row_eq (R := R) (ω ^ n ^ 2) n (K := K') (show n ≤ n + (K : ℕ) by omega) J)
  rw [evalWeight_partialTransport, map_sum] at h
  refine h.trans (sum_congr rfl fun I _ => ?_)
  simp only [K', show n + (K : ℕ) - n + 1 = K + 1 by omega]
  let L := (chains n ((K : ℕ) + 1) (n - 1) I).map fun q =>
    pathWeight n ((K : ℕ) + 1) (entryPath (n + K)) + chainWeight n ((K : ℕ) + 1) q
  have hperm := ((turn_exponents_perm K.2 I.2).map y).sum_eq
  rw [List.map_map, List.map_map] at hperm
  have hleft : topMatrix n (fun a => y (a ∘ rotate n)) K I.rev = (L.map (monomialOf y)).sum := by
    rw [topMatrix, Matrix.of_apply, transportSum, Fin.val_rev,
      show n - ((I : ℕ) + 1) = n - 1 - I by omega, List.map_map]
    exact hperm.symm
  have hright : topMatrix n y I J =
      (((paths n n (I : ℕ) J).map (pathWeight n n)).map (monomialOf y)).sum := by
    simp [topMatrix, transportSum, pathExponents, List.map_map, monomialOf, Function.comp_def]
  have hL : ∀ v ∈ L, v ∈ weightLattice n ∧ bottomCount v = 1 ∧ v.2.2 = 0 := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
    exact turn_weights K.2 I.2 q hq
  have hprod := monomial_sum_mul_sum hy hn (L := L)
    (L' := (paths n n (I : ℕ) J).map (pathWeight n n))
    (fun v hv => (hL v hv).1) (fun v hv => (top_weights I.2 J.2 v hv).1) 1
    fun v hv w hw => by
      obtain ⟨-, hv1, hv2⟩ := hL v hv
      obtain ⟨-, -, hw2⟩ := top_weights I.2 J.2 w hw
      simp [hv1, hv2, hw2]
  rw [hleft, hright, hprod, smul_smul, topInverse_eq_sum _ n _ (by omega), topBlock,
    Matrix.of_apply, partialTransport_eq_sum _ n n le_rfl, mul_smul_comm, smul_mul_assoc,
    map_smul]
  have hentry : e (R := R) (ω ^ n ^ 2) (chipForm n) (pathWeight n
        ((K : ℕ) + 1) (entryPath (n + K))) *
      ((chains n ((K : ℕ) + 1) (n - 1) I).map fun q =>
        e (ω ^ n ^ 2) (chipForm n) (chainWeight n ((K : ℕ) + 1) q)).sum =
      ((ω ^ n ^ 2 : Rˣ) : R) • (L.map (e (ω ^ n ^ 2) (chipForm n))).sum := by
    rw [← List.sum_map_mul_left, List.smul_sum]
    simp only [L, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    simp only [Function.comp_apply]
    rw [e_mul_e, chipForm_entry_chain K.2 I.2 hq, zpow_one]
  rw [hentry, smul_mul_assoc, map_smul, smul_smul, List.map_map, List.map_map]
  congr 1
  rw [neg_sq_eq_qParam, wallConst, Units.val_mul, Units.val_pow_eq_pow_val (-_), Units.val_neg,
    show ω ^ n ^ 2 = (ω ^ n) ^ (n - 1) * ω ^ ((n : ℤ) * 1) by
      rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 1
      push_cast [Nat.cast_sub hn]
      ring, Units.val_mul]
  ring

end SLnTriangle
