/-
The elements of the double affine Hecke algebra along the rays of the lattice.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.EllipticHall.EmptyTriangle

/-!
# The ray elements

For `x = k • p` with `p` primitive the element `R_x` is the image of the power sum `∑ X_j ^ k`
under a word in `τ₊`, `τ₋` whose matrix has first column `p`.  It depends on `x` alone, the words
permute these elements as their matrices permute the vectors, and elements on one line commute.

## Main definitions

* `SkeinStructure.Deformation.powerSumVars K n k`: the Laurent polynomial `∑ X_j ^ k`.
* `SkeinStructure.Deformation.rayElement n r v x`: the element `R_x`.

## Main results

* `SkeinStructure.Deformation.rayElement_eq`: any word and either sign may be used.
* `SkeinStructure.Deformation.scalarTauWord_rayElement`: the covariance.
* `SkeinStructure.Deformation.rayElement_commute`: elements on one line commute.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA EllipticHall

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- The Laurent polynomial `∑ X_j ^ k`. -/
def powerSumVars (k : ℤ) : Laurent K n := ∑ j : Fin (n + 1), mon (k • eps j)

/-- The power sums are symmetric. -/
theorem simpleSwap_powerSumVars (k : ℤ) (i : Fin n) :
    simpleSwap i (powerSumVars K n k) = powerSumVars K n k := by
  rw [powerSumVars, map_sum]
  refine Fintype.sum_equiv (Equiv.swap i.castSucc i.succ) _ _ fun j => ?_
  rw [simpleSwap_mon, map_zsmul, swapExponent_eps]

/-- Inverting the variables negates the index of a power sum. -/
theorem invertVars_powerSumVars (k : ℤ) :
    invertVars (powerSumVars K n k) = powerSumVars K n (-k) := by
  simp only [powerSumVars, map_sum, invertVars_mon, neg_zsmul]

/-- A word in `τ₊`, `τ₋` whose matrix has first column `p`, for `p` primitive. -/
def columnWord (p : ℤ × ℤ) : FreeGroup (Fin 2) :=
  Classical.epsilon fun g => (modularImage g).1 0 0 = p.1 ∧ (modularImage g).1 1 0 = p.2

/-- Every primitive vector is the first column of the matrix of a word. -/
theorem exists_word_column {p : ℤ × ℤ} (hp : deg p = 1) :
    ∃ g : FreeGroup (Fin 2), (modularImage g).1 0 0 = p.1 ∧ (modularImage g).1 1 0 = p.2 := by
  obtain ⟨γ, hγ⟩ := exists_moveVec_eq_one_zero hp
  obtain ⟨g, hg⟩ := modularImage_surjective γ⁻¹
  have h : moveVec γ⁻¹ (1, 0) = p := by rw [← hγ, moveVec_inv_moveVec]
  refine ⟨g, ?_, ?_⟩ <;> rw [hg] <;> rw [← h] <;> simp [moveVec]

/-- A primitive vector is the first column of the matrix of its word. -/
theorem columnWord_column {p : ℤ × ℤ} (hp : deg p = 1) :
    (modularImage (columnWord p)).1 0 0 = p.1 ∧ (modularImage (columnWord p)).1 1 0 = p.2 :=
  Classical.epsilon_spec (exists_word_column hp)

/-- The product `r * r * 1` is `r ^ 2`. -/
theorem sq_scalar (r : Kˣ) : r * r * 1 = r ^ 2 := by rw [mul_one, sq]

variable (n)

/-- The element `R_x`: the image of `∑ X_j ^ k`, `k` the degree of `x`, under a word whose matrix
has the primitive part of `x` as first column. -/
def rayElement (r v : Kˣ) (x : ℤ × ℤ) : ScaledAlgebra n (r ^ 2) 1 v :=
  scalarTauWord n (r ^ 2) 1 v r (columnWord (primitivePart x))
    (scaledOfLaurent (powerSumVars K n (deg x : ℤ)))

variable {n} {r v : Kˣ}

/-- The image of the first axis. -/
theorem moveVec_one_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    moveVec γ (1, 0) = (γ.1 0 0, γ.1 1 0) := by
  simp [moveVec]

/-- The first column of the matrix of a word is primitive. -/
theorem deg_column (g : FreeGroup (Fin 2)) :
    deg ((modularImage g).1 0 0, (modularImage g).1 1 0) = 1 := by
  rw [← moveVec_one_zero, deg_moveVec]
  rfl

/-- The degree of a multiple of a primitive vector. -/
theorem deg_zsmul {p : ℤ × ℤ} (hp : deg p = 1) (k : ℤ) : deg (k • p) = k.natAbs := by
  have h : Int.gcd p.1 p.2 = 1 := hp
  show Int.gcd (k * p.1) (k * p.2) = _
  rw [Int.gcd_mul_left, h, mul_one]

/-- The primitive part of a multiple of a primitive vector. -/
theorem primitivePart_zsmul {p : ℤ × ℤ} (hp : deg p = 1) {k : ℤ} (hk : k ≠ 0) :
    primitivePart (k • p) = k.sign • p := by
  have hd : (k.natAbs : ℤ) ≠ 0 := by simpa using hk
  have h : (k.natAbs : ℤ) • primitivePart (k • p) = (k.natAbs : ℤ) • k.sign • p := by
    rw [← deg_zsmul hp k, deg_zsmul_primitivePart, deg_zsmul hp, smul_smul,
      mul_comm, Int.sign_mul_natAbs]
  exact smul_right_injective _ hd h

/-- **Any word and either sign may be used**: `R_(k p) = ĝ (∑ X_j ^ k)` when the matrix of `g`
has first column `p`. -/
theorem rayElement_eq (g : FreeGroup (Fin 2)) {k : ℤ} (hk : k ≠ 0) {x : ℤ × ℤ}
    (hx : x = k • ((modularImage g).1 0 0, (modularImage g).1 1 0)) :
    rayElement n r v x = scalarTauWord n (r ^ 2) 1 v r g (scaledOfLaurent (powerSumVars K n k)) := by
  have hcol := columnWord_column (p := primitivePart x) (by
    rw [hx, primitivePart_zsmul (deg_column g) hk]
    rcases hk.lt_or_gt with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      show Int.gcd (-1 * _) (-1 * _) = 1
      simpa [Int.gcd_mul_left, deg] using deg_column g
    · rw [Int.sign_eq_one_of_pos h, one_smul]
      exact deg_column g)
  obtain ⟨h0, h1⟩ := hcol
  rw [hx, primitivePart_zsmul (deg_column g) hk] at h0 h1
  rw [rayElement, hx, primitivePart_zsmul (deg_column g) hk, deg_zsmul (deg_column g)]
  rcases hk.lt_or_gt with h | h
  · rw [Int.sign_eq_neg_one_of_neg h] at h0 h1 ⊢
    obtain ⟨e0, e1⟩ := modularImage_mul_column g 0, modularImage_mul_column g 1
    rw [show (k.natAbs : ℤ) = -k by omega,
      scalarTauWord_ofLaurent_eq (sq_scalar r) (simpleSwap_powerSumVars _)
        (h := g * (sigmaWord * sigmaWord)) (by rw [h0, e0.2]; simp) (by rw [h1, e1.2]; simp),
      map_mul, AlgEquiv.mul_apply,
      scalarTauWord_sigma_sq_ofLaurent (sq_scalar r) (simpleSwap_powerSumVars _),
      invertVars_powerSumVars, neg_neg]
  · rw [Int.sign_eq_one_of_pos h] at h0 h1 ⊢
    rw [show (k.natAbs : ℤ) = k by omega]
    exact scalarTauWord_ofLaurent_eq (sq_scalar r) (simpleSwap_powerSumVars _)
      (by simpa using h0) (by simpa using h1)

/-- Every non-zero vector is a multiple of the first column of a word. -/
theorem exists_word_zsmul {x : ℤ × ℤ} (hx : x ≠ 0) :
    ∃ (g : FreeGroup (Fin 2)) (k : ℤ), 0 < k ∧
      x = k • ((modularImage g).1 0 0, (modularImage g).1 1 0) := by
  have hd := deg_pos hx
  obtain ⟨g, h0, h1⟩ := exists_word_column (p := primitivePart x)
    (Int.gcd_ediv_gcd_ediv_gcd (by exact hd))
  refine ⟨g, deg x, by exact_mod_cast hd, ?_⟩
  rw [h0, h1, deg_zsmul_primitivePart]

/-- The words move the ray elements as their matrices move the vectors. -/
theorem scalarTauWord_rayElement (h : FreeGroup (Fin 2)) {x : ℤ × ℤ} (hx : x ≠ 0) :
    scalarTauWord n (r ^ 2) 1 v r h (rayElement n r v x) =
      rayElement n r v (moveVec (modularImage h) x) := by
  obtain ⟨g, k, hk, rfl⟩ := exists_word_zsmul hx
  rw [rayElement_eq g hk.ne' rfl, ← AlgEquiv.mul_apply, ← map_mul]
  refine (rayElement_eq (h * g) hk.ne' ?_).symm
  rw [moveVec_zsmul, map_mul, ← moveVec_one_zero, ← moveVec_one_zero, moveVec_mul]

/-- The element of `(k, 0)` is the power sum of the `X`. -/
theorem rayElement_horizontal {k : ℤ} (hk : k ≠ 0) :
    rayElement n r v (k, 0) = scaledOfLaurent (powerSumVars K n k) := by
  rw [rayElement_eq 1 hk (by simp)]
  simp

/-- The element of `(0, k)` is the power sum of the `Y`. -/
theorem rayElement_vertical {k : ℤ} (hk : k ≠ 0) :
    rayElement n r v (0, k) = yLaurent (powerSumVars K n k) := by
  rw [rayElement_eq sigmaWord (neg_ne_zero.2 hk) (by simp [coe_modularImage_sigmaWord]),
    scalarTauWord_sigma_ofLaurent (sq_scalar r), invertVars_powerSumVars, neg_neg]

/-- The ray elements commute with the generators `T`. -/
theorem commute_tUnit_rayElement (x : ℤ × ℤ) (i : ℕ) :
    Commute ((tUnit i : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v)
      (rayElement n r v x) := by
  have h := (commute_tUnit_ofLaurent (q := r ^ 2) (e := 1) (v := v)
    (simpleSwap_powerSumVars (deg x : ℤ)) i).map
      (scalarTauWord n (r ^ 2) 1 v r (columnWord (primitivePart x)))
  rwa [scalarTauWord_tUnit] at h

/-- Elements on one line commute. -/
theorem rayElement_commute {x y : ℤ × ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h : det x y = 0) :
    Commute (rayElement n r v x) (rayElement n r v y) := by
  obtain ⟨g, k, hk, rfl⟩ := exists_word_zsmul hx
  set p : ℤ × ℤ := ((modularImage g).1 0 0, (modularImage g).1 1 0)
  obtain ⟨l, rfl⟩ : ∃ l : ℤ, y = l • p := by
    have h' : det p y = 0 := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
      exact (mul_eq_zero.1 (show k * (p.1 * y.2 - p.2 * y.1) = 0 by linear_combination h)
        ).resolve_left hk.ne'
    obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.2 (deg_column g)
    refine ⟨a * y.1 + b * y.2, Prod.ext ?_ ?_⟩ <;>
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, p] at h' ⊢
    · linear_combination -y.1 * hab - b * h'
    · linear_combination -y.2 * hab + a * h'
  have hl : l ≠ 0 := fun hl => hy (by rw [hl, zero_smul])
  rw [rayElement_eq g hk.ne' rfl, rayElement_eq g hl rfl]
  exact ((Commute.all _ _).map _).map _

end SkeinStructure.Deformation

end
