/-
A matrix that exchanges colours, divided by a scalar on the pairs of equal colours.
-/
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.QuantumInvariant.ColouredMarkovTrace

/-!
# The deframed braiding of a sum of modules

Let the basis `ι` of a space be coloured by `col`, let `c` be a matrix on the tensor square that
exchanges the colours of the two factors, as the braiding of a sum of modules does, and let `a`
attach an invertible scalar to every colour, as the twist does.  The deframed matrix
`QuantumInvariant.deframe col a c` is `c` divided by `a μ` on the pairs of basis vectors that
both have the colour `μ`.  It is again invertible, exchanges the colours and satisfies the
Yang–Baxter equation when `c` does, and if the partial traces of `c` and `c⁻¹` twisted by `G`
are the scalars `a μ` and `(a μ)⁻¹` on the block of colour `μ`, those of the deframed matrix
are the identity: the deframed matrix satisfies the hypotheses of the Markov trace with colours
(`QuantumInvariant.trace_colourProj_eq_of_lMarkovEquiv`).

The operator of a braid word for the deframed matrix is the operator for `c` followed by a
diagonal matrix (`QuantumInvariant.wordOp_deframe`): a state whose colours are `P` is multiplied
by `QuantumInvariant.deframeFactor a w P`, the product over the colours `μ` of `a μ` to the
power of minus the signed number of the crossings between two strands of colour `μ`, a weighted
exponent sum of the word (`Braid.weightedExponent`, `QuantumInvariant.deframeFactor_eq_prod`).
When the strands are coloured along the components of the closure, this number is the sum of
the entries of the linking matrix at the components of colour `μ`
(`ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix`).

## Main definitions

* `QuantumInvariant.deframe col a c`: the deframed matrix.
* `QuantumInvariant.deframeFactor a w P`: the scalar of the braid word `w` at the states whose
  slot `j` has the colour `P j`.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W : Type*} [DecidableEq W] (col : ι → W)

section Twist

/-- The diagonal matrix on the tensor square that multiplies the pairs of basis vectors that
both have the colour `μ` by `t μ`, and fixes the pairs of basis vectors of different colours. -/
def twistDiag (t : W → Kˣ) : Matrix (ι × ι) (ι × ι) K :=
  Matrix.diagonal fun p => if col p.1 = col p.2 then (t (col p.1) : K) else 1

/-- The matrix `c` divided by `a μ` on the pairs of basis vectors that both have the colour
`μ`: the matrix `c` after the diagonal matrix of the inverses of the scalars `a`. -/
def deframe (a : W → Kˣ) (c : Matrix (ι × ι) (ι × ι) K) : Matrix (ι × ι) (ι × ι) K :=
  c * twistDiag col a⁻¹

variable (a : W → Kˣ)

/-- The diagonal matrices of a family of scalars and of their inverses are inverse to each
other. -/
theorem twistDiag_inv_mul_twistDiag : twistDiag col a⁻¹ * twistDiag col a = (1 : Matrix _ _ K) := by
  rw [twistDiag, twistDiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext p
  split_ifs
  · rw [Pi.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · rw [one_mul]

/-- The deframed matrix of an invertible matrix is invertible. -/
theorem isUnit_det_deframe {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det) :
    IsUnit (deframe col a c).det := by
  rw [deframe, Matrix.det_mul, twistDiag, Matrix.det_diagonal]
  refine hc.mul (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => ?_))
  split_ifs
  · exact Units.ne_zero _
  · exact one_ne_zero

/-- The inverse of the deframed matrix: the diagonal matrix of the scalars `a` after the inverse
of the matrix. -/
theorem inv_deframe {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det) :
    (deframe col a c)⁻¹ = twistDiag col a * c⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [deframe, Matrix.mul_assoc, ← Matrix.mul_assoc (twistDiag col a⁻¹),
    twistDiag_inv_mul_twistDiag, Matrix.one_mul, Matrix.mul_nonsing_inv c hc]

/-- The deframed matrix exchanges the colours when the matrix does. -/
theorem deframe_exchange {c : Matrix (ι × ι) (ι × ι) K}
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (p q : ι × ι)
    (h : deframe col a c p q ≠ 0) : col p.1 = col q.2 ∧ col p.2 = col q.1 := by
  classical
  rw [deframe, twistDiag, Matrix.mul_diagonal] at h
  exact hcol p q (left_ne_zero_of_mul h)

/-- The deframed matrix commutes with `G ⊗ G` when the matrix does and `G` preserves the
colours. -/
theorem deframe_mul_kronecker_comm {c : Matrix (ι × ι) (ι × ι) K} {G : Matrix ι ι K}
    (hGcol : ∀ x y, G x y ≠ 0 → col x = col y) (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c) :
    deframe col a c * (G ⊗ₖ G) = (G ⊗ₖ G) * deframe col a c := by
  have h1 : twistDiag col a⁻¹ * (G ⊗ₖ G) = (G ⊗ₖ G) * twistDiag col a⁻¹ := by
    ext p q
    rw [twistDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : (G ⊗ₖ G) p q = 0
    · rw [h, mul_zero, zero_mul]
    · rw [Matrix.kronecker_apply] at h
      rw [hGcol _ _ (left_ne_zero_of_mul h), hGcol _ _ (right_ne_zero_of_mul h), mul_comm]
  rw [deframe, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hG, Matrix.mul_assoc]

/-- The partial trace of the deframed matrix twisted by `G` is the identity, if the partial
trace of the matrix is the scalar `a μ` on the block of colour `μ`. -/
theorem partialTrace_deframe {c : Matrix (ι × ι) (ι × ι) K} {G : Matrix ι ι K}
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hGcol : ∀ x y, G x y ≠ 0 → col x = col y)
    (hpos : ∀ x y, ∑ u, ∑ v, G v u * c (x, u) (y, v) = (a (col x) : K) * (1 : Matrix ι ι K) x y)
    (x y : ι) :
    ∑ u, ∑ v, G v u * deframe col a c (x, u) (y, v) = (1 : Matrix ι ι K) x y := by
  have h1 : ∀ u v, G v u * deframe col a c (x, u) (y, v) =
      ((a (col x))⁻¹ : Kˣ) * (G v u * c (x, u) (y, v)) := by
    intro u v
    rw [deframe, twistDiag, Matrix.mul_diagonal]
    by_cases h : G v u * c (x, u) (y, v) = 0
    · rw [← mul_assoc, h, zero_mul, mul_zero]
    · have h2 := hGcol _ _ (left_ne_zero_of_mul h)
      obtain ⟨h3, h4⟩ := hcol _ _ (right_ne_zero_of_mul h)
      simp only at h3 h4
      have h5 : col y = col v := by rw [← h4, h2]
      rw [if_pos h5, Pi.inv_apply, ← h4, ← h2, ← h3]
      ring
  simp only [h1]
  simp only [← Finset.mul_sum]
  rw [hpos, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- The partial trace of the inverse of the deframed matrix twisted by `G` is the identity, if
the partial trace of the inverse of the matrix is the scalar `(a μ)⁻¹` on the block of colour
`μ`. -/
theorem partialTrace_inv_deframe {c : Matrix (ι × ι) (ι × ι) K} {G : Matrix ι ι K}
    (hc : IsUnit c.det) (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hGcol : ∀ x y, G x y ≠ 0 → col x = col y)
    (hneg : ∀ x y, ∑ u, ∑ v, G v u * c⁻¹ (x, u) (y, v) =
      (((a (col x))⁻¹ : Kˣ) : K) * (1 : Matrix ι ι K) x y) (x y : ι) :
    ∑ u, ∑ v, G v u * (deframe col a c)⁻¹ (x, u) (y, v) = (1 : Matrix ι ι K) x y := by
  have h1 : ∀ u v, G v u * (deframe col a c)⁻¹ (x, u) (y, v) =
      (a (col x) : K) * (G v u * c⁻¹ (x, u) (y, v)) := by
    intro u v
    rw [inv_deframe col a hc, twistDiag, Matrix.diagonal_mul]
    by_cases h : G v u * c⁻¹ (x, u) (y, v) = 0
    · rw [mul_left_comm, h, mul_zero, mul_zero]
    · have h2 := hGcol _ _ (left_ne_zero_of_mul h)
      obtain ⟨h3, -⟩ := col_eq_of_inv_ne_zero col hcol _ _ (right_ne_zero_of_mul h)
      simp only at h3
      have h5 : col x = col u := by rw [h3, h2]
      rw [if_pos h5]
      ring
  simp only [h1]
  simp only [← Finset.mul_sum]
  rw [hneg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- The diagonal matrix of a family of scalars commutes with a matrix that exchanges the
colours. -/
theorem twistDiag_mul_comm {X : Matrix (ι × ι) (ι × ι) K}
    (hX : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (t : W → Kˣ) :
    twistDiag col t * X = X * twistDiag col t := by
  ext p q
  rw [twistDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : X p q = 0
  · rw [h, mul_zero, zero_mul]
  · obtain ⟨h1, h2⟩ := hX p q h
    rw [h1, h2, mul_comm]
    by_cases h3 : col q.1 = col q.2
    · rw [if_pos h3, if_pos h3.symm, h3]
    · rw [if_neg h3, if_neg fun h4 => h3 h4.symm]

/-- The matrix of a letter for the deframed matrix: the matrix of the letter for `c` after the
diagonal matrix of the inverses of the scalars `a` at a letter, of the scalars `a` at the
inverse of a letter. -/
theorem ite_deframe {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det)
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (b : Bool) :
    (if b then deframe col a c else (deframe col a c)⁻¹) =
      (if b then c else c⁻¹) * twistDiag col (if b then a⁻¹ else a) := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [inv_deframe col a hc, twistDiag_mul_comm col (col_eq_of_inv_ne_zero col hcol)]
  · simp only [if_true]
    rfl

end Twist

section Word

variable {n : ℕ}

/-- The operator on the slots of a letter of a matrix followed by a diagonal matrix is the
operator of the matrix followed by a diagonal matrix. -/
theorem siteOp_mul_diagonal (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) (δ : ι × ι → K) :
    siteOp i (X * Matrix.diagonal δ) =
      siteOp i X * Matrix.diagonal fun g : Fin n → ι => δ (g (fstSlot i), g (sndSlot i)) := by
  ext f g
  rw [Matrix.mul_diagonal]
  unfold siteOp
  simp only [Matrix.of_apply]
  split_ifs
  · rw [Matrix.mul_diagonal]
    rfl
  · rw [zero_mul]

omit [DecidableEq W] in
/-- A diagonal matrix whose entry at a state is a function of the colours of the state passes
through the operator on the slots of a letter of a matrix that exchanges the colours, the
colours of the two slots being exchanged. -/
theorem diagonal_col_mul_siteOp {X : Matrix (ι × ι) (ι × ι) K}
    (hX : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (i : Fin (n - 1))
    (ψ : (Fin n → W) → K) :
    Matrix.diagonal (fun f : Fin n → ι => ψ (col ∘ f)) * siteOp i X =
      siteOp i X *
        Matrix.diagonal fun g : Fin n → ι => ψ ((col ∘ g) ∘ Braid.BraidGroup.adjSwap n i) := by
  ext f g
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : siteOp i X f g = 0
  · rw [h, mul_zero, zero_mul]
  · have h1 := col_comp_eq_of_siteOp_ne_zero col hX i f g h
    have h2 : (col ∘ g) ∘ Braid.BraidGroup.adjSwap n i = col ∘ f := by
      rw [h1]
      funext j
      simp only [Function.comp_apply]
      rw [show Braid.BraidGroup.adjSwap n i (Braid.BraidGroup.adjSwap n i j) = j from
        Equiv.swap_apply_self _ _ j]
    rw [h2, mul_comm]

/-- The scalar by which the operator of a braid word for the deframed matrix differs from the
operator for the matrix itself, at a state whose slot `j` has the colour `P j`: the product
over the letters of the word whose two strands have the same colour `μ` of `(a μ)⁻¹`, and of
`a μ` for the inverse of a letter. -/
def deframeFactor (a : W → Kˣ) : List (Fin (n - 1) × Bool) → (Fin n → W) → Kˣ
  | [], _ => 1
  | l :: w, P => deframeFactor a w (P ∘ Braid.BraidGroup.adjSwap n l.1) *
      if P (fstSlot l.1) = P (sndSlot l.1) then
        (if l.2 then (a (P (fstSlot l.1)))⁻¹ else a (P (fstSlot l.1))) else 1

variable (a : W → Kˣ)

/-- **The operator of a braid word for the deframed matrix** is the operator for the matrix
followed by the diagonal matrix of the scalars `QuantumInvariant.deframeFactor`. -/
theorem wordOp_deframe {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det)
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (w : List (Fin (n - 1) × Bool)) :
    wordOp (deframe col a c) w =
      wordOp c w * Matrix.diagonal fun g : Fin n → ι => (deframeFactor a w (col ∘ g) : K) := by
  induction w with
  | nil =>
    change (1 : Matrix (Fin n → ι) (Fin n → ι) K) =
      1 * Matrix.diagonal fun g : Fin n → ι => ((1 : Kˣ) : K)
    rw [Matrix.one_mul]
    simp only [Units.val_one]
    exact Matrix.diagonal_one.symm
  | cons l w ih =>
    have hX : ∀ p q, (if l.2 then c else c⁻¹ : Matrix (ι × ι) (ι × ι) K) p q ≠ 0 →
        col p.1 = col q.2 ∧ col p.2 = col q.1 := by
      split_ifs
      · exact hcol
      · exact col_eq_of_inv_ne_zero col hcol
    change wordOp (deframe col a c) w *
        siteOp l.1 (if l.2 then deframe col a c else (deframe col a c)⁻¹) =
      wordOp c w * siteOp l.1 (if l.2 then c else c⁻¹) * _
    rw [ih, ite_deframe col a hc hcol, twistDiag, siteOp_mul_diagonal, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _),
      diagonal_col_mul_siteOp col hX l.1 fun P => (deframeFactor a w P : K), Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    congr 2
    funext g
    change _ = ((deframeFactor a w ((col ∘ g) ∘ Braid.BraidGroup.adjSwap n l.1) *
      if (col ∘ g) (fstSlot l.1) = (col ∘ g) (sndSlot l.1) then
        (if l.2 then (a ((col ∘ g) (fstSlot l.1)))⁻¹ else a ((col ∘ g) (fstSlot l.1)))
      else 1 : Kˣ) : K)
    rw [Units.val_mul]
    congr 1
    simp only [Function.comp_apply]
    split_ifs <;> rfl

/-- The scalars of the two sides of the braid relation agree. -/
theorem deframeFactor_braid (P : Fin 3 → W) :
    deframeFactor a [((0 : Fin (3 - 1)), true), (1, true), (0, true)] P =
      deframeFactor a [((1 : Fin (3 - 1)), true), (0, true), (1, true)] P := by
  have e00 : Braid.BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) 0 = 1 := by decide
  have e01 : Braid.BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) 1 = 0 := by decide
  have e02 : Braid.BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) 2 = 2 := by decide
  have e10 : Braid.BraidGroup.adjSwap 3 (1 : Fin (3 - 1)) 0 = 0 := by decide
  have e11 : Braid.BraidGroup.adjSwap 3 (1 : Fin (3 - 1)) 1 = 2 := by decide
  have e12 : Braid.BraidGroup.adjSwap 3 (1 : Fin (3 - 1)) 2 = 1 := by decide
  have f0 : fstSlot (n := 3) (0 : Fin (3 - 1)) = 0 := rfl
  have f1 : fstSlot (n := 3) (1 : Fin (3 - 1)) = 1 := rfl
  have s0 : sndSlot (n := 3) (0 : Fin (3 - 1)) = 1 := rfl
  have s1 : sndSlot (n := 3) (1 : Fin (3 - 1)) = 2 := rfl
  simp only [deframeFactor, Function.comp_apply, if_true, one_mul, f0, f1, s0, s1, e00, e01, e02,
    e10, e11, e12]
  rw [mul_comm, ← mul_assoc, mul_right_comm]

/-- The deframed matrix satisfies the Yang–Baxter equation when the matrix does. -/
theorem deframe_yangBaxter {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det)
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c) :
    siteOp (n := 3) 0 (deframe col a c) * siteOp (n := 3) 1 (deframe col a c) *
        siteOp (n := 3) 0 (deframe col a c) =
      siteOp (n := 3) 1 (deframe col a c) * siteOp (n := 3) 0 (deframe col a c) *
        siteOp (n := 3) 1 (deframe col a c) := by
  have hw : ∀ (X : Matrix (ι × ι) (ι × ι) K) (i j k : Fin (3 - 1)),
      wordOp X [(i, true), (j, true), (k, true)] = siteOp k X * siteOp j X * siteOp i X := by
    intro X i j k
    change 1 * siteOp k X * siteOp j X * siteOp i X = _
    rw [Matrix.one_mul]
  have h1 := wordOp_deframe col a hc hcol [((0 : Fin (3 - 1)), true), (1, true), (0, true)]
  have h2 := wordOp_deframe col a hc hcol [((1 : Fin (3 - 1)), true), (0, true), (1, true)]
  rw [hw, hw] at h1 h2
  rw [h1, h2, hybe]
  congr 2
  funext g
  rw [deframeFactor_braid]

/-- The scalar of a braid word for the deframed matrix is the product over the colours `μ` of
`a μ` to the power of minus the signed number of the crossings between two strands of the
colour `μ`, the weighted exponent sum of the word for the weight that is `1` on the pair
`(μ, μ)` and `0` on the other pairs of colours. -/
theorem deframeFactor_eq_prod (w : List (Fin (n - 1) × Bool)) (P : Fin n → W) (S : Finset W)
    (hS : ∀ j, P j ∈ S) :
    deframeFactor a w P = ∏ μ ∈ S, a μ ^
      (-Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) w P) := by
  induction w generalizing P with
  | nil =>
    change (1 : Kˣ) = ∏ μ ∈ S, a μ ^ (-(0 : ℤ))
    simp
  | cons l w ih =>
    have hS' : ∀ j, (P ∘ Braid.BraidGroup.adjSwap n l.1) j ∈ S := fun j => hS _
    have hstep : ∀ μ : W,
        Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) (l :: w) P =
          (if P (fstSlot l.1) = μ ∧ P (sndSlot l.1) = μ then
            (if l.2 then (1 : ℤ) else -1) else 0) +
          Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) w
            (P ∘ Braid.BraidGroup.adjSwap n l.1) := by
      intro μ
      rw [Braid.weightedExponent_cons]
      congr 1
      obtain ⟨i, b⟩ := l
      by_cases h : P (fstSlot i) = μ ∧ P (sndSlot i) = μ
      · have h' : P ⟨i.val + 1, by omega⟩ = μ ∧ P ⟨i.val, by omega⟩ = μ := ⟨h.2, h.1⟩
        cases b <;> simp [h, h']
      · have h' : ¬ (P ⟨i.val + 1, by omega⟩ = μ ∧ P ⟨i.val, by omega⟩ = μ) :=
          fun h1 => h ⟨h1.2, h1.1⟩
        have h'' : ¬ (P ⟨i.val, by omega⟩ = μ ∧ P ⟨i.val + 1, by omega⟩ = μ) := h
        cases b <;> simp [h, h', h'']
    change deframeFactor a w (P ∘ Braid.BraidGroup.adjSwap n l.1) * _ = _
    rw [ih _ hS']
    simp only [hstep, neg_add, zpow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    by_cases h : P (fstSlot l.1) = P (sndSlot l.1)
    · rw [if_pos h, Finset.prod_eq_single (P (fstSlot l.1))]
      · rw [if_pos (⟨rfl, h.symm⟩ :
          P (fstSlot l.1) = P (fstSlot l.1) ∧ P (sndSlot l.1) = P (fstSlot l.1))]
        obtain ⟨i, b⟩ := l
        cases b <;> simp
      · intro μ _ hμ
        rw [if_neg fun h' => hμ h'.1.symm, neg_zero, zpow_zero]
      · intro h'
        exact absurd (hS _) h'
    · rw [if_neg h]
      symm
      refine Finset.prod_eq_one fun μ _ => ?_
      rw [if_neg fun h' => h (h'.1.trans h'.2.symm), neg_zero, zpow_zero]

end Word

end QuantumInvariant
