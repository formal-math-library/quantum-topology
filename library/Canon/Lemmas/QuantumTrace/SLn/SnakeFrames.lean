/-
The snake matrices as changes between the frames of the sides of triangles of flags.
-/
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Canon.Lemmas.QuantumTrace.SLn.SnakePaths

/-!
# Snake matrices and frames of sides

The forms of a generic triple of flags stand in a triangular array in which neighbours add up to
the next row, and the frames of the three sides are its edges.  Each strip of left snake matrices
undoes one step from row to row, if its roots are those of the inverse vertex ratios.  So the matrix
of a left turn changes the frame of one side into that of the side before, and the edge matrix in
roots of the inverse edge ratios undoes the crossing of an edge, both up to a scalar, a reversal of
the rows and alternating signs.

## Main results

* `FockGoncharov.turn_mul_frameMatrix`: the left turn.
* `FockGoncharov.crossMatrix_mul_diagonal`: the crossing of an edge.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein.SnakePaths

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The weights of a strip in neighbouring columns. -/
theorem stripWeight_step (z : ℕ → Aˣ) {m : ℕ} {c d : Fin n} (h : (d : ℕ) = c + 1)
    (hd : (d : ℕ) < m) : stripWeight z m c = stripWeight z m d * z d ^ n := by
  have e : z d ^ n = ∏ j : Fin n, if j = d then z j ^ n else 1 := by
    rw [Finset.prod_ite_eq' Finset.univ d]
    simp
  rw [stripWeight, stripWeight, e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = d
  · subst hj
    rw [if_pos hd, if_pos hd, if_pos rfl, pathFactor, pathFactor, if_pos (by omega),
      if_neg (lt_irrefl _), ← zpow_natCast (z j) n, ← _root_.zpow_add]
    congr 1
    omega
  · have hj' : (j : ℕ) ≠ d := fun e => hj (Fin.ext e)
    rw [if_neg hj, mul_one]
    split_ifs
    · exact pathFactor_congr _ _ (by omega)
    · rfl

/-- The weights of a strip from its last column on. -/
theorem stripWeight_eq (z : ℕ → Aˣ) {m : ℕ} {c d : Fin n} (hc : m ≤ c + 1) (hd : m ≤ d + 1) :
    stripWeight z m c = stripWeight z m d := by
  rw [stripWeight, stripWeight]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact pathFactor_congr _ _ (by omega)
  · rfl

/-- A strip undoes a weighted difference of neighbouring rows. -/
theorem strip_mul_eq (z : ℕ → Aˣ) {i : ℕ} (hi : i + 1 < n) {M N : Matrix (Fin n) (Fin n) A}
    {κ : A} (h : ∀ r s : Fin n, (r : ℕ) ≤ i → (s : ℕ) = r + 1 →
      (stripWeight z (i + 1) r : A) • N r = κ • (M r - M s))
    (h' : ∀ r : Fin n, i < (r : ℕ) → (stripWeight z (i + 1) r : A) • N r = κ • M r) :
    strip z (i + 1) * N = κ • M := by
  set Z : Matrix (Fin n) (Fin n) A := strip z (i + 1) with hZ
  have hrow : ∀ r : Fin n, i < (r : ℕ) → (Z * N) r = κ • M r := by
    intro r hr
    have e : Z r = Pi.single r (stripWeight z (i + 1) r : A) := by
      funext c
      rw [hZ, strip_apply z (i + 1) hi]
      by_cases hc : c = r
      · subst hc
        rw [if_pos ⟨le_rfl, Or.inr rfl⟩, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hc, if_neg]
        rintro ⟨h1, h2 | h2⟩
        · exact hc (Fin.ext (by have := Fin.le_def.1 h1; omega))
        · exact hc h2.symm
    rw [Matrix.mul_apply_eq_vecMul, e]
    exact (Matrix.single_vecMul _ _ _).trans (h' r hr)
  have key : ∀ (d : ℕ) (r : Fin n), (r : ℕ) + d + 1 = n → (Z * N) r = κ • M r := by
    intro d
    induction d with
    | zero => exact fun r hr => hrow r (by omega)
    | succ d ih =>
      intro r hr
      rcases lt_or_ge i (r : ℕ) with hir | hir
      · exact hrow r hir
      let s : Fin n := ⟨r + 1, by omega⟩
      have e : Z r = Pi.single r (stripWeight z (i + 1) r : A) + Z s := by
        funext c
        rw [Pi.add_apply, hZ, strip_apply z (i + 1) hi, strip_apply z (i + 1) hi]
        by_cases hc : c = r
        · subst hc
          rw [if_pos ⟨le_rfl, Or.inr rfl⟩, Pi.single_eq_same, if_neg, add_zero]
          exact fun h1 => absurd (Fin.le_def.1 h1.1) (by simp [s])
        · have hc' : (c : ℕ) ≠ r := fun h1 => hc (Fin.ext h1)
          rw [Pi.single_eq_of_ne hc, zero_add]
          refine if_congr ?_ rfl rfl
          simp only [Fin.le_def, Fin.ext_iff, s]
          omega
      rw [Matrix.mul_apply_eq_vecMul, e, Matrix.add_vecMul]
      refine (congrArg₂ (· + ·) ((Matrix.single_vecMul _ _ _).trans (h r s hir rfl))
        (ih s (by simp only [s]; omega))).trans ?_
      rw [← smul_add, sub_add_cancel]
  exact funext fun r => key (n - 1 - r) r (by omega)

end Skein.SnakePaths

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ} {g : Fin 3 → Matrix (Fin m) (Fin m) K}

/-- The forms of the side before, without their normalisation. -/
theorem frameRow_zero_eq (hg : IsGenericFrames g) {a c : ℕ} (h : a + c + 1 = m) :
    frameRow g a 0 c ⬝ᵥ colVec (g 1) 0 ≠ 0 ∧
      frameRow g a 0 c = ((-1) ^ c * (frameRow g a 0 c ⬝ᵥ colVec (g 1) 0)) •
        frameRow (rotateFrames (rotateFrames g)) c a 0 := by
  have hswap : ∀ x : Fin m → K, rowsDet (prefixCols (g 2) c ++ (prefixCols (g 0) a ++ [x])) =
      (-1) ^ (c * a) * rowsDet (prefixCols (g 0) a ++ (prefixCols (g 2) c ++ [x])) := fun x => by
    have h1 := rowsDet_append_comm [] (prefixCols (g 2) c) (prefixCols (g 0) a) [x]
      (by simp; omega)
    simpa using h1
  have h0 := hg.rotate.rotate c a 1 (by omega)
  have h1 : frameRow g a 0 c ⬝ᵥ colVec (g 1) 0 = (-1) ^ a / frameMinor g a 0 (c + 1) *
      rowsDet (prefixCols (g 0) a ++ (prefixCols (g 2) c ++ [colVec (g 1) 0])) := by
    rw [frameRow_dotProduct g (by omega)]
    simp
  have hs : ∀ n : ℕ, ((-1 : K) ^ n) ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  have hne := hg a 0 (c + 1) (by omega)
  simp only [frameMinor, rotateFrames, prefixCols_succ, prefixCols_zero, List.nil_append,
    Fin.isValue, show (0 : Fin 3) + 1 + 1 = 2 from rfl, show (1 : Fin 3) + 1 + 1 = 0 from rfl,
    show (2 : Fin 3) + 1 + 1 = 1 from rfl, hswap] at h0
  have hR := right_ne_zero_of_mul h0
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact mul_ne_zero (div_ne_zero (hs _) hne) hR
  · rw [h1]
    ext j
    simp only [frameRow, frameCovector, Pi.smul_apply, smul_eq_mul]
    simp only [frameMinor, rotateFrames, prefixCols_succ, prefixCols_zero, List.nil_append,
      Fin.isValue, show (0 : Fin 3) + 1 + 1 = 2 from rfl, show (1 : Fin 3) + 1 + 1 = 0 from rfl,
      show (2 : Fin 3) + 1 + 1 = 1 from rfl, hswap] at hne ⊢
    have sq : ((-1 : K) ^ c) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h2 := hs (c * a)
    field_simp
    rw [sq, mul_one]

open Skein.SnakePaths

/-- The values of the forms at the first vector of the second flag. -/
theorem frameRow_succ_dotProduct (hg : IsGenericFrames g) {a c : ℕ} (h : a + c + 2 = m) :
    frameRow g a 0 (c + 1) ⬝ᵥ colVec (g 1) 0 =
      rowFactor g a 0 c * (frameRow g (a + 1) 0 c ⬝ᵥ colVec (g 1) 0) := by
  rw [frameRow_succ hg (by omega), smul_dotProduct, add_dotProduct,
    frameRow_dotProduct_eq_zero (by omega) 1 (by simp), zero_add, smul_eq_mul]

/-- The weights of a strip balance the factors of the forms. -/
theorem stripWeight_mul_rowFactor (hg : IsGenericFrames g) {z : ℕ → Kˣ} {i c : ℕ}
    (hic : i + c + 2 = m)
    (hz : ∀ a b, a + b + 1 = i →
      (z (a + 1) : K) ^ m * frameVertexRatio g (a + 1) (b + 1) (c + 1) = 1) :
    ∀ (r s : Fin m), (r : ℕ) ≤ i → (s : ℕ) = i →
      (stripWeight z (i + 1) r : K) * rowFactor g r (i - r) c =
        stripWeight z (i + 1) s * rowFactor g i 0 c := by
  have key : ∀ (d : ℕ) (r s : Fin m), (r : ℕ) + d = i → (s : ℕ) = i →
      (stripWeight z (i + 1) r : K) * rowFactor g r d c =
        stripWeight z (i + 1) s * rowFactor g i 0 c := by
    intro d
    induction d with
    | zero =>
      intro r s hr hs
      obtain rfl : r = s := Fin.ext (by omega)
      rw [show (r : ℕ) = i by omega]
    | succ d ih =>
      intro r s hr hs
      let t : Fin m := ⟨r + 1, by omega⟩
      rw [← ih t s (by simp only [t]; omega) hs, stripWeight_step z (c := r) (d := t) rfl
        (by simp only [t]; omega), Units.val_mul, Units.val_pow_eq_pow_val,
        ← rowFactor_succ hg (show (r : ℕ) + d + c + 3 = m by omega)]
      have h1 := hz r d (by omega)
      linear_combination (stripWeight z (i + 1) t : K) * rowFactor g (r + 1) d c * h1
  exact fun r s hr hs => key (i - r) r s (by omega) hs

/-- **The left turn**: in roots of the inverse vertex ratios, the turn takes the frame of the side
before, with its rows reversed, to a multiple of the frame of the side with alternating signs. -/
theorem turn_mul_frameMatrix (hg : IsGenericFrames g) {z : ℕ → ℕ → Kˣ} (hm : 0 < m)
    (hz : ∀ a b c, a + b + c + 3 = m →
      (z (a + b + 1) (a + 1) : K) ^ m * frameVertexRatio g (a + 1) (b + 1) (c + 1) = 1) :
    ∃ κ : K, κ ≠ 0 ∧ turn z (m - 1) * (((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      frameMatrix (rotateFrames (rotateFrames g))) =
        κ • (Matrix.diagonal (fun i : Fin m => (-1 : K) ^ (i : ℕ)) * frameMatrix g) := by
  let e : ℕ → K := fun c => frameRow g (m - 1 - c) 0 c ⬝ᵥ colVec (g 1) 0
  let R : ℕ → ℕ → Fin m → K := fun c a =>
    if a + c < m then frameRow g a (m - 1 - a - c) c
    else ((-1) ^ (m - 1 - a) * e c) • frameRow (rotateFrames (rotateFrames g)) (m - 1 - a) a 0
  let X : ℕ → Matrix (Fin m) (Fin m) K := fun c => Matrix.of fun a => (-1 : K) ^ (a : ℕ) • R c a
  have hR : ∀ {c a : ℕ}, a < m → c < m → m ≤ a + c + 1 → R c a =
      ((-1) ^ (m - 1 - a) * e c) • frameRow (rotateFrames (rotateFrames g)) (m - 1 - a) a 0 := by
    intro c a ha hc h
    by_cases h' : a + c < m
    · have h1 := (frameRow_zero_eq hg (show a + c + 1 = m by omega)).2
      simp only [R, if_pos h', e]
      rw [show m - 1 - a - c = 0 by omega, show m - 1 - a = c by omega,
        show m - 1 - c = a by omega]
      exact h1
    · exact if_neg h'
  have hstep : ∀ i : ℕ, i < m → ∃ κ : K, κ ≠ 0 ∧ turn z i * X (m - 1) = κ • X (m - 1 - i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul, Nat.sub_zero, turn, List.range_zero, List.reverse_nil, List.map_nil,
        List.prod_nil, one_mul]
    | succ i ih =>
      intro hi
      obtain ⟨κ, hκ, h⟩ := ih (by omega)
      obtain ⟨c, hc⟩ : ∃ c, i + c + 2 = m := ⟨m - 2 - i, by omega⟩
      let s : Fin m := ⟨i, by omega⟩
      set w : K := stripWeight (z i) (i + 1) s * rowFactor g i 0 c with hw
      have hbal := stripWeight_mul_rowFactor hg (z := z i) hc fun a b hab => by
        have := hz a b c (by omega)
        rwa [hab] at this
      have hw0 : w ≠ 0 := mul_ne_zero (Units.ne_zero _)
        (div_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
          (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega))))
      refine ⟨κ * w, mul_ne_zero hκ hw0, ?_⟩
      rw [turn_succ, Matrix.mul_assoc, h, Matrix.mul_smul, mul_smul,
        show m - 1 - i = c + 1 by omega, show m - 1 - (i + 1) = c by omega]
      congr 1
      refine strip_mul_eq (z i) (by omega) (fun r t hr ht => ?_) fun r hr => ?_
      · have h1 : X (c + 1) r = (-1 : K) ^ (r : ℕ) • frameRow g r (i - r) (c + 1) := by
          show (-1 : K) ^ (r : ℕ) • R (c + 1) r = _
          simp only [R]
          rw [if_pos (by omega), show m - 1 - (r : ℕ) - (c + 1) = i - r by omega]
        have h2 : X c r = (-1 : K) ^ (r : ℕ) • frameRow g r (i - r + 1) c := by
          show (-1 : K) ^ (r : ℕ) • R c r = _
          simp only [R]
          rw [if_pos (by omega), show m - 1 - (r : ℕ) - c = i - r + 1 by omega]
        have h3 : X c t = (-1 : K) ^ ((r : ℕ) + 1) • frameRow g (r + 1) (i - r) c := by
          show (-1 : K) ^ (t : ℕ) • R c t = _
          simp only [R]
          rw [ht, if_pos (by omega), show m - 1 - ((r : ℕ) + 1) - c = i - r by omega]
        rw [h1, h2, h3, frameRow_succ hg (by omega), hw, ← hbal r s hr rfl, pow_succ]
        module
      · have h1 : X (c + 1) r = (-1 : K) ^ (r : ℕ) • R (c + 1) r := rfl
        have h2 : X c r = (-1 : K) ^ (r : ℕ) • R c r := rfl
        have h3 : e (c + 1) = rowFactor g i 0 c * e c := by
          have := frameRow_succ_dotProduct hg hc
          simp only [e]
          rwa [show m - 1 - (c + 1) = i by omega, show m - 1 - c = i + 1 by omega]
        rw [h1, h2, hR r.2 (by omega) (by omega), hR r.2 (by omega) (by omega), h3, hw,
          stripWeight_eq (z i) (c := r) (d := s) (by omega) (by simp [s])]
        module
  obtain ⟨κ, hκ, h⟩ := hstep (m - 1) (by omega)
  have he : e (m - 1) ≠ 0 := by
    have h1 := (frameRow_zero_eq hg (show 0 + (m - 1) + 1 = m by omega)).1
    simp only [e]
    rwa [Nat.sub_self]
  set w : K := (-1) ^ (m - 1) * e (m - 1) with hw
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) he
  have h1 : X (m - 1) = w • (((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      frameMatrix (rotateFrames (rotateFrames g))) := by
    ext a j
    have h2 : X (m - 1) a j = (-1 : K) ^ (a : ℕ) * R (m - 1) a j := rfl
    rw [h2, hR a.2 (by omega) (by omega), Matrix.smul_apply, Matrix.mul_apply,
      Finset.sum_eq_single a.rev (fun k _ hk => by simp [revFrame, hk]) (by simp)]
    have h3 : frameMatrix (rotateFrames (rotateFrames g)) a.rev j =
        frameRow (rotateFrames (rotateFrames g)) (m - 1 - a) a 0 j := by
      show frameRow _ (a.rev : ℕ) (m - 1 - (a.rev : ℕ)) 0 j = _
      rw [show (a.rev : ℕ) = m - 1 - a by simp [Fin.val_rev]; omega,
        show m - 1 - (m - 1 - (a : ℕ)) = a by omega]
    have h4 : (-1 : K) ^ (m - 1) = (-1) ^ (a : ℕ) * (-1) ^ (m - 1 - (a : ℕ)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h3, hw, h4]
    simp [revFrame]
    ring
  have h2 : X 0 = Matrix.diagonal (fun i : Fin m => (-1 : K) ^ (i : ℕ)) * frameMatrix g := by
    ext a j
    rw [Matrix.diagonal_mul]
    show (-1 : K) ^ (a : ℕ) * R 0 a j = _
    simp only [R]
    rw [if_pos (by omega)]
    rfl
  refine ⟨w⁻¹ * κ, mul_ne_zero (inv_ne_zero hw0) hκ, ?_⟩
  rw [h1, Matrix.mul_smul, Nat.sub_self, h2] at h
  rw [mul_smul, ← h, inv_smul_smul₀ hw0]

/-- **The crossing of an edge**: the matrix of the crossing with edge ratios `y`, a reversal and the
edge matrix in roots of their inverses, read backwards, are a multiple of the alternating signs. -/
theorem crossMatrix_mul_diagonal {z : ℕ → Kˣ} {y : ℕ → K} (hm : 0 < m)
    (h : ∀ j, 0 < j → j < m → (z j : K) ^ m * y (m - j) = 1) :
    ∃ κ : K, κ ≠ 0 ∧ crossMatrix y * (((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      Matrix.diagonal fun r : Fin m => (stripWeight z m r : K)) =
        κ • Matrix.diagonal fun i : Fin m => (-1 : K) ^ (i : ℕ) := by
  let s : Fin m := ⟨m - 1, by omega⟩
  have key : ∀ (d : ℕ) (r : Fin m), (r : ℕ) + d + 1 = m →
      (∏ k ∈ Finset.range d, y (k + 1)) * (stripWeight z m r : K) = stripWeight z m s := by
    intro d
    induction d with
    | zero =>
      intro r hr
      obtain rfl : r = s := Fin.ext (by simp only [s]; omega)
      simp
    | succ d ih =>
      intro r hr
      let t : Fin m := ⟨r + 1, by omega⟩
      have h1 := h t (by simp [t]) t.2
      rw [show m - (t : ℕ) = d + 1 by simp only [t]; omega] at h1
      rw [← ih t (by simp only [t]; omega), Finset.prod_range_succ,
        stripWeight_step z (c := r) (d := t) rfl t.2, Units.val_mul, Units.val_pow_eq_pow_val]
      linear_combination (∏ k ∈ Finset.range d, y (k + 1)) * (stripWeight z m t : K) * h1
  refine ⟨stripWeight z m s, Units.ne_zero _, ?_⟩
  ext i j
  rw [← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_eq_single i.rev (fun k _ hk => by simp [crossMatrix, hk]) (by simp),
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  simp only [crossMatrix, revFrame, Matrix.of_apply, if_pos, Fin.rev_rev]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, ← key (i.rev : ℕ) i (by simp [Fin.val_rev]; omega)]
    ring
  · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero, zero_mul, mul_zero]

end FockGoncharov
