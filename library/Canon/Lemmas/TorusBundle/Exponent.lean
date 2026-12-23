/-
The signature of the linking matrix of a necklace, and the exponent of its phase.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.NumberTheory.DedekindInverse
import Canon.Lemmas.TorusBundle.Word

/-!
# The signature of a necklace and Rademacher's function

The linking matrix of the rings of a necklace is cyclic tridiagonal.  A change of signs of the
rings carries it to a chain bordered by one row, and completing that square gives its signature.
With the Dedekind sum of the chain this shows that the sum of the framings less three signatures
is, for a hyperbolic monodromy with entries `a, b, c, d`,
`(a + d) / c - 12 sign c s(d, |c|) - 3 sign (c (a + d))`.

## Main definitions

* `Canon.necklaceLinking`: the linking matrix of the rings.

## Main results

* `Matrix.signature_fromBlocks_of_mulVec_eq`: completing the square in a bordered matrix.
* `Canon.signature_necklaceLinking`: the signature.
* `Canon.necklace_exponent`: the exponent.
-/

noncomputable section

open scoped MatrixGroups

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signature of a single number. -/
theorem signature_const_fin_one (h : ℝ) :
    (Matrix.of fun _ _ : Fin 1 => h).signature =
      if 0 < h then 1 else if h < 0 then -1 else 0 := by
  have : (Matrix.of fun _ _ : Fin 1 => h) = Matrix.diagonal fun _ => h := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [this, signature, posInertia_diagonal, negInertia_diagonal]
  rcases lt_trichotomy h 0 with hs | hs | hs <;> simp [hs, hs.not_gt]

/-- **Completing the square in a bordered matrix:** when `B w = v`, the symmetric matrix with
corner `c`, border `v` and block `B` has the signature of `B` and that of the number `c - v w`. -/
theorem signature_fromBlocks_of_mulVec_eq {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (c : ℝ)
    {v w : ι → ℝ} (hw : B *ᵥ w = v) :
    (fromBlocks (Matrix.of fun _ _ : Fin 1 => c) (Matrix.of fun _ j => v j)
        (Matrix.of fun i (_ : Fin 1) => v i) B).signature =
      (Matrix.of fun _ _ : Fin 1 => c - v ⬝ᵥ w).signature + B.signature := by
  set U : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
    fromBlocks 1 0 (-(Matrix.of fun i (_ : Fin 1) => w i)) 1
  have hU : IsUnit U.det := by simp [U]
  set M := fromBlocks (Matrix.of fun _ _ : Fin 1 => c) (Matrix.of fun _ j => v j)
    (Matrix.of fun i (_ : Fin 1) => v i) B
  have hM : M.IsHermitian := by
    refine IsHermitian.fromBlocks ?_ ?_ hB
    · ext i j; simp
    · ext i j; simp
  have hcol : B * (Matrix.of fun i (_ : Fin 1) => w i) = Matrix.of fun i (_ : Fin 1) => v i := by
    ext i j
    simp [Matrix.mul_apply, ← hw, mulVec, dotProduct]
  have hrow : (Matrix.of fun (_ : Fin 1) i => w i) * B = Matrix.of fun (_ : Fin 1) j => v j := by
    have hs : Bᵀ = B := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB
    have := congrArg Matrix.transpose hcol
    rwa [transpose_mul, hs] at this
  have hkey : Uᵀ * M * U =
      fromBlocks (Matrix.of fun _ _ : Fin 1 => c - v ⬝ᵥ w) 0 0 B := by
    simp only [U, M, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
      fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_neg]
    rw [show (Matrix.of fun i (_ : Fin 1) => w i)ᵀ = Matrix.of fun (_ : Fin 1) i => w i from rfl,
      hrow, hcol]
    simp only [add_neg_cancel, neg_zero, Matrix.zero_mul, add_zero]
    congr 1
    ext i j
    simp [Matrix.mul_apply, dotProduct, mul_comm, sub_eq_add_neg]
  rw [← hM.signature_congr U hU, hkey, signature, posInertia_fromBlocks_zero,
    negInertia_fromBlocks_zero, signature, signature]
  push_cast
  ring

end Matrix

namespace Canon

open Matrix

/-- The edge of a necklace from a ring to the next, the last being followed by the first: the
signs of the clasps alternate, beginning with `ε`. -/
def necklaceEdge (n : ℕ) (ε : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if ((i : ℕ) + 1) % (n + 1) = j then (-1) ^ (i : ℕ) * ε else 0

/-- The linking matrix of the rings of a necklace. -/
def necklaceLinking {n : ℕ} (a : Fin (n + 1) → ℤ) (ε : ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if i = j then a i else necklaceEdge n ε i j + necklaceEdge n ε j i

/-- The linking matrix of the rings is symmetric. -/
theorem isSymm_necklaceLinking {n : ℕ} (a : Fin (n + 1) → ℤ) (ε : ℤ) :
    (necklaceLinking a ε).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; rfl
  · simp [necklaceLinking, h, Ne.symm h, add_comm]

/-- The signs of the rings that make all the clasps between consecutive rings after the first
positive. -/
def necklaceSign (ε : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | i + 2 => necklaceSign ε (i + 1) * ((-1) ^ (i + 1) * ε)

variable {ε : ℤ}

theorem necklaceSign_mul_self (hε : ε * ε = 1) : ∀ i, necklaceSign ε i * necklaceSign ε i = 1
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    rw [necklaceSign, mul_mul_mul_comm, necklaceSign_mul_self hε (i + 1), mul_mul_mul_comm, hε,
      ← mul_pow]
    simp

theorem necklaceSign_odd (hε : ε * ε = 1) : ∀ m, necklaceSign ε (2 * m + 1) = (-1) ^ m
  | 0 => rfl
  | m + 1 => by
    show necklaceSign ε (2 * m + 1) * ((-1) ^ (2 * m + 1) * ε) * ((-1) ^ (2 * m + 1 + 1) * ε) = _
    rw [necklaceSign_odd hε m, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_succ (-1 : ℤ) (2 * m),
      pow_mul, pow_mul, pow_succ (-1 : ℤ) m]
    simp [mul_assoc, hε]

/-- The signs of two consecutive rings after the first, times their clasp, multiply to one. -/
theorem necklaceSign_mul_succ (hε : ε * ε = 1) {i : ℕ} (hi : 0 < i) :
    necklaceSign ε i * necklaceSign ε (i + 1) * ((-1) ^ i * ε) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [necklaceSign, ← mul_assoc (necklaceSign ε (j + 1)) (necklaceSign ε (j + 1)),
    necklaceSign_mul_self hε, one_mul, mul_mul_mul_comm, hε, ← mul_pow]
  simp

/-- **The signature of the linking matrix of the rings,** when the chains after the first ring
have non-zero continuants. -/
theorem signature_necklaceLinking {m : ℕ} (a : Fin (2 * m + 1 + 1) → ℤ)
    (ha : IsChainRegular (Fin.tail a)) (hε : ε * ε = 1) :
    ((necklaceLinking a ε).map (Int.cast : ℤ → ℝ)).signature =
      Int.sign ((shearProd a 0 0 + shearProd a 1 1 - 2 * (-1) ^ (m + 1)) *
          chainState (Fin.tail a) 0 0) +
        ((chain (Fin.tail a)).map (Int.cast : ℤ → ℝ)).signature := by
  set L := (necklaceLinking a ε).map (Int.cast : ℤ → ℝ) with hLdef
  set B := (chain (Fin.tail a)).map (Int.cast : ℤ → ℝ) with hBdef
  have hB : B.IsHermitian := by
    ext i j; simp [B, (chain_isSymm (Fin.tail a)).apply i j]
  have hL : L.IsHermitian := by
    ext i j; simp [L, (isSymm_necklaceLinking a ε).apply i j]
  set u : Fin (2 * m + 1 + 1) → ℝ := fun i => (necklaceSign ε i : ℝ) with hu
  have hu1 : ∀ i, u i * u i = 1 := fun i => by
    simp only [u]; exact_mod_cast necklaceSign_mul_self hε i
  set η : ℤ := (-1) ^ (m + 1) with hη
  have hηη : (η : ℝ) * η = 1 := by
    rw [hη]; push_cast; rw [← mul_pow]; simp
  set v : Fin (2 * m + 1) → ℝ :=
    Pi.single 0 (ε : ℝ) + Pi.single (Fin.last (2 * m)) ((η * ε : ℤ) : ℝ) with hv
  -- the matrix in the new signs is the bordered chain
  let e : Fin 1 ⊕ Fin (2 * m + 1) ≃ Fin (2 * m + 1 + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have e1 : ∀ i, e (Sum.inl i) = 0 := fun i => Fin.ext (by simp [e])
  have e2 : ∀ i : Fin (2 * m + 1), e (Sum.inr i) = i.succ := fun i => Fin.ext (by simp [e])
  have hentry : ∀ i j, ((Matrix.diagonal u)ᵀ * L * Matrix.diagonal u) i j = u i * L i j * u j := by
    intro i j; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hne : ∀ i j : Fin (2 * m + 1 + 1), i ≠ j →
      L i j = ((necklaceEdge _ ε i j + necklaceEdge _ ε j i : ℤ) : ℝ) := fun i j h => by
    simp [L, necklaceLinking, h]
  have hborder : ∀ j : Fin (2 * m + 1), u 0 * L 0 j.succ * u j.succ = v j := by
    intro j
    rw [hne _ _ (Fin.succ_ne_zero j).symm]
    have h0 : u 0 = 1 := by simp [u, necklaceSign]
    have hE1 : necklaceEdge (2 * m + 1) ε 0 j.succ = if j = 0 then ε else 0 := by
      simp only [necklaceEdge, Matrix.of_apply, Fin.val_zero, Fin.val_succ, zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hj : j = 0
      · simp [hj]
      · rw [if_neg hj, if_neg (fun h => hj (Fin.ext (by rw [Fin.val_zero]; omega)))]
    have hE2 : necklaceEdge (2 * m + 1) ε j.succ 0 = if j = Fin.last (2 * m) then -ε else 0 := by
      rw [necklaceEdge, Matrix.of_apply]
      by_cases hj : j = Fin.last (2 * m)
      · subst hj
        rw [if_pos (by simp), if_pos rfl, Fin.val_succ, Fin.val_last, pow_succ, pow_mul]
        simp
      · have : (j : ℕ) < 2 * m := Fin.val_lt_last hj
        rw [if_neg hj, if_neg]
        rw [Fin.val_succ, Fin.val_zero, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [h0, one_mul, hE1, hE2, hv, Pi.add_apply]
    push_cast
    rw [add_mul]
    congr 1
    · by_cases hj : j = 0
      · subst hj; simp [u, necklaceSign]
      · simp [hj]
    · by_cases hj : j = Fin.last (2 * m)
      · subst hj
        simp [u, necklaceSign_odd hε, hη, pow_succ]
        ring
      · simp [hj]
  have hblock : ∀ i j : Fin (2 * m + 1), u i.succ * L i.succ j.succ * u j.succ = B i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have : L i.succ i.succ = B i i := by
        simp [L, B, necklaceLinking, chain, Fin.tail]
      rw [this, mul_right_comm, hu1, one_mul]
    rw [hne _ _ (fun h => hij (Fin.succ_injective _ h))]
    have hE : ∀ i j : Fin (2 * m + 1), necklaceEdge (2 * m + 1) ε i.succ j.succ =
        if (i : ℕ) + 1 = j then (-1) ^ ((i : ℕ) + 1) * ε else 0 := fun i j => by
      simp only [necklaceEdge, Matrix.of_apply, Fin.val_succ]
      by_cases hlast : (i : ℕ) = 2 * m
      · rw [if_neg, if_neg]
        · omega
        · rw [hlast]; simp
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp
    rw [hE, hE]
    simp only [B, chain, Matrix.map_apply, Matrix.of_apply, if_neg hij, u, Fin.val_succ]
    by_cases h1 : (i : ℕ) + 1 = j
    · rw [if_pos h1, if_neg (by omega), if_pos (Or.inl h1), add_zero, ← h1]
      have := necklaceSign_mul_succ hε (i := (i : ℕ) + 1) (by omega)
      rw [mul_right_comm]
      exact_mod_cast this
    · by_cases h2 : (j : ℕ) + 1 = i
      · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add, ← h2]
        have := necklaceSign_mul_succ hε (i := (j : ℕ) + 1) (by omega)
        rw [mul_comm (necklaceSign ε ((j : ℕ) + 1))] at this
        rw [mul_right_comm]
        exact_mod_cast this
      · simp [h1, h2]
  have hshape : ((Matrix.diagonal u)ᵀ * L * Matrix.diagonal u).submatrix e e =
      fromBlocks (Matrix.of fun _ _ : Fin 1 => (a 0 : ℝ)) (Matrix.of fun _ j => v j)
        (Matrix.of fun i (_ : Fin 1) => v i) B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [submatrix_apply, e1, e2, hentry, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, hblock, hborder]
    · rw [mul_right_comm, hu1, one_mul]
      simp [L, necklaceLinking]
    · rw [← hborder i]
      have hs : L i.succ 0 = L 0 i.succ := by
        simp [L, (isSymm_necklaceLinking a ε).apply i.succ 0]
      rw [hs]; ring
  -- the square
  obtain ⟨x, y, hx, hy, hx0, hyl, hxl, hy0⟩ := exists_chain_solutions (Fin.tail a) ha
  set w : Fin (2 * m + 1) → ℝ := (ε : ℝ) • x + ((η * ε : ℤ) : ℝ) • y with hw
  have hBw : B *ᵥ w = v := by
    rw [hw, mulVec_add, mulVec_smul, mulVec_smul, hx, hy, hv]
    ext j
    simp [Pi.single_apply]
  have hsig : L.signature = (Matrix.of fun _ _ : Fin 1 => (a 0 : ℝ) - v ⬝ᵥ w).signature +
      B.signature := by
    rw [← signature_fromBlocks_of_mulVec_eq hB _ hBw, ← hshape, signature_submatrix_equiv,
      hL.signature_congr]
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.2 fun i _ => .of_mul_eq_one _ (hu1 i)
  set P := chainState (Fin.tail a) 0 0 with hP
  have hP0 : (P : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha.1
  set t : ℤ := shearProd a 0 0 + shearProd a 1 1 - 2 * η with ht
  have hval : (a 0 : ℝ) - v ⬝ᵥ w = ((t * P : ℤ) : ℝ) / (P : ℝ) ^ 2 := by
    have hεε : (ε : ℝ) * ε = 1 := by exact_mod_cast hε
    have hdot : v ⬝ᵥ w = (ε : ℝ) * w 0 + ((η * ε : ℤ) : ℝ) * w (Fin.last (2 * m)) := by
      rw [hv, add_dotProduct, single_dotProduct, single_dotProduct]
    rw [ht, (shearProd_apply a).1, (shearProd_apply a).2.2.2, chainState_zero_apply a,
      chainState_one_apply a, hdot, hw]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0, hy0, hxl, hyl]
    rw [pow_mul]
    simp only [even_two, Even.neg_pow, one_pow, ← hP]
    push_cast
    field_simp
    linear_combination (-(chainState (Fin.tail a) 1 0 : ℝ) - 2 * η -
        (η : ℝ) * η * chainState (Fin.tail a) 0 1) * hεε -
      (chainState (Fin.tail a) 0 1 : ℝ) * hηη
  rw [hsig, hval, signature_const_fin_one]
  congr 1
  have hP2 : (0 : ℝ) < (P : ℝ) ^ 2 := by positivity
  rcases lt_trichotomy (t * P) 0 with hs | hs | hs
  · have hs' : ((t * P : ℤ) : ℝ) / (P : ℝ) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (Int.cast_lt_zero.2 hs) hP2
    rw [if_neg hs'.not_gt, if_pos hs', Int.sign_eq_neg_one_of_neg hs]
  · simp [hs]
  · rw [if_pos (div_pos (Int.cast_pos.2 hs) hP2), Int.sign_eq_one_of_pos hs]

/-- **The exponent of a necklace:** for a hyperbolic monodromy, the sum of the framings less
three signatures is Rademacher's invariant. -/
theorem necklace_exponent {m : ℕ} (a : Fin (2 * m + 1 + 1) → ℤ)
    (ha : IsChainRegular (Fin.tail a)) (hε : ε * ε = 1) {g : SL(2, ℤ)}
    (hg : necklaceWord (m := m + 1) a = g) (htr : 2 < |g 0 0 + g 1 1|) :
    g 1 0 ≠ 0 ∧
      (((∑ i, a i) - 3 * ((necklaceLinking a ε).map (Int.cast : ℤ → ℝ)).signature : ℤ) : ℚ) =
        ((g 0 0 + g 1 1 : ℤ) : ℚ) / (g 1 0 : ℚ) -
          12 * (Int.sign (g 1 0) : ℚ) * dedekindSum (g 1 1) (g 1 0).natAbs -
          3 * (Int.sign (g 1 0 * (g 0 0 + g 1 1)) : ℚ) := by
  set η : ℤ := (-1) ^ (m + 1) with hη
  have hη1 : η = 1 ∨ η = -1 := neg_one_pow_eq_or ℤ (m + 1)
  have hgv : ∀ i j, g i j = η * shearProd a i j := fun i j => by
    rw [← hg, necklaceWord_eq]
    rcases Nat.even_or_odd (m + 1) with h | h
    · rw [h.neg_one_pow, hη, h.neg_one_pow]; simp
    · rw [h.neg_one_pow, hη, h.neg_one_pow]; simp
  set P := chainState (Fin.tail a) 0 0 with hP
  set Q := chainState (Fin.tail a) 1 0 with hQ
  set R := chainState (Fin.tail a) 0 1 with hR
  have hW00 : shearProd a 0 0 = a 0 * P - Q := by
    rw [(shearProd_apply a).1, chainState_zero_apply]
  have hW11 : shearProd a 1 1 = -R := by rw [(shearProd_apply a).2.2.2, chainState_one_apply]
  have hP0 : P ≠ 0 := ha.1
  set t : ℤ := a 0 * P - Q - R with ht
  have h10 : g 1 0 = η * P := by rw [hgv, shearProd_one_zero]
  have h11 : g 1 1 = η * -R := by rw [hgv, hW11]
  have hsum : g 0 0 + g 1 1 = η * t := by rw [hgv, hgv 1 1, hW00, hW11, ht]; ring
  refine ⟨by rw [h10]; rcases hη1 with e | e <;> simp [e, hP0], ?_⟩
  have hsign : Int.sign ((t - 2 * η) * P) = Int.sign (P * t) := by
    rw [hsum] at htr
    have h2 : 2 < |t| := by rcases hη1 with e | e <;> simpa [e] using htr
    rw [mul_comm P t, Int.sign_mul, Int.sign_mul]
    congr 1
    rcases lt_abs.1 h2 with h | h
    · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
    · rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
  have hchain := chain_dedekind (Fin.tail a) ha
  have hQR : dedekindSum (Int.sign P * Q) P.natAbs =
      (Int.sign P : ℚ) * dedekindSum R P.natAbs := by
    have hinv : dedekindSum Q P.natAbs = dedekindSum R P.natAbs := by
      refine dedekindSum_eq_of_mul_modEq_one (Int.modEq_iff_dvd.2 ?_)
      refine Int.natAbs_dvd.2 ⟨-chainState (Fin.tail a) 1 1, ?_⟩
      linear_combination chainState_det (Fin.tail a)
    rcases lt_or_gt_of_ne hP0 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul, dedekindSum_neg, hinv]; simp
    · rw [Int.sign_eq_one_of_pos h, one_mul, hinv]; simp
  rw [hQR] at hchain
  rw [signature_necklaceLinking a ha hε, ← hη, hW00, hW11,
    show a 0 * P - Q + -R - 2 * η = t - 2 * η by ring, hsign, hsum, h10, h11, Int.natAbs_mul]
  have hnat : η.natAbs = 1 := by rcases hη1 with e | e <;> simp [e]
  have hPq : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP0
  rw [hnat, one_mul, Fin.sum_univ_succ]
  have htail : (∑ i, ((Fin.tail a i : ℤ) : ℚ)) = ∑ i : Fin (2 * m + 1), (a i.succ : ℚ) := rfl
  rw [htail] at hchain
  have hkey : (t : ℚ) / P = a 0 - ((Q : ℚ) + R) / P := by
    rw [ht]; push_cast; field_simp; ring
  push_cast
  rcases hη1 with e | e <;> rw [e]
  · simp only [one_mul, dedekindSum_neg, Int.cast_one]
    linear_combination hchain - hkey
  · simp only [neg_mul, one_mul, neg_neg, Int.sign_neg, Int.cast_neg, Int.cast_one,
      neg_div_neg_eq, mul_neg]
    linear_combination hchain - hkey

end Canon

end
