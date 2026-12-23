import Canon.KnotContact.DGA
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.NgDGA.Markov

/-!
# The knot differential algebra as the algebra of a twist

The braid action and the matrices `Φ^L`, `Φ^R` of a word are the twist of its braid, and the
differential algebra of the word is that of this twist followed by the scaling by `Λ`.
-/

noncomputable section

namespace KnotContact

variable {R : Type*} [CommRing R]

/-- The cord between different strands is a generator. -/
theorem cord_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    cord R i j = FreeAlgebra.ι R (⟨(i, j), h⟩ : NgDGA.OffDiag ι) := by
  simp [cord, h]

/-- The generators of the knot algebra are those of the algebra of a twist. -/
def genEquiv (ι : Type*) : NgDGA.Gen ι ≃ Generator ι where
  toFun
    | .a p => .a p
    | .b p => .b p
    | .c i j => .c i j
    | .d i j => .d i j
    | .e i j => .e i j
    | .f i j => .f i j
  invFun
    | .a p => .a p
    | .b p => .b p
    | .c i j => .c i j
    | .d i j => .d i j
    | .e i j => .e i j
    | .f i j => .f i j
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

/-- The unit on the first strand. -/
def longitudeUnit (lam μ U V : Rˣ) (n : ℕ) (e : ℤ) : Rˣ :=
  lam * μ ^ e * (U * V⁻¹) ^ (-((e - n + 1) / 2))

/-- The differential algebra of a word is that of its braid. -/
theorem chainEquiv_differentialGen (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    NgDGA.ChainEquiv NgDGA.Gen.deg
      (NgDGA.knotGen 1 (-(V * μ)) U (-μ) (longitudeUnit lam μ U V)
        (Braid.BraidGroup.mk n (FreeGroup.mk w)))
      Generator.degree (differentialGen n lam μ U V w) := by
  refine NgDGA.ChainEquiv.of_equiv (genEquiv _) (fun g => by cases g <;> rfl) fun g => ?_
  rw [NgDGA.knotGen, NgDGA.braidGen, braidTwist_mk]
  have hscale : NgDGA.firstScale (longitudeUnit lam μ U V n (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))))) =
      longitudeDiagonal n lam μ U V w := rfl
  rw [hscale]
  set c := longitudeDiagonal n lam μ U V w with hc
  set G : NgDGA.Alg R (Fin n) →ₐ[R] FreeAlgebra R (Generator (Fin n)) :=
    NgDGA.rename R (genEquiv _) with hG
  set wt := NgDGA.braidWeight ((1 : Rˣ) : R) (-(V * μ) : Rˣ) (U : R) (-μ : Rˣ) n with hwt
  set t : NgDGA.Twist R (Fin n) :=
    ⟨braidAction R n w, leftMatrix R n w, rightMatrix R n w⟩ * NgDGA.scaleTwist c with ht
  have hincl : ∀ x, G (NgDGA.incl x) = ofCord x := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 p => simp [hG, ofCord, genEquiv]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  have hL : (t.L.map NgDGA.incl).map G =
      Matrix.diagonal (fun i => algebraMap R _ (c i : R)) * (leftMatrix R n w).map ofCord := by
    have e : (t.L.map NgDGA.incl).map G = t.L.map ofCord := by
      ext i j; simp [hincl]
    rw [e, ht, NgDGA.Twist.mul_L, Matrix.map_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [NgDGA.scaleTwist, hij]
  have hR : (t.R'.map NgDGA.incl).map G =
      (rightMatrix R n w).map ofCord *
        Matrix.diagonal (fun i => algebraMap R _ ((c i)⁻¹ : Rˣ)) := by
    have e : (t.R'.map NgDGA.incl).map G = t.R'.map ofCord := by
      ext i j; simp [hincl]
    rw [e, ht, NgDGA.Twist.mul_R', Matrix.map_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [NgDGA.scaleTwist, hij]
  have hA : wt.gA.map G = triangleMatrix (1 : R) (-((V : R) * μ)) (1 - (V : R) * μ)
      fun p => FreeAlgebra.ι R (Generator.a p) := by
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hlt <;>
      simp [NgDGA.Weight.gA, NgDGA.Weight.mA, NgDGA.braidWeight, NgDGA.weighted,
        triangleMatrix, genEquiv, sub_eq_add_neg, *,
        ne_of_lt, ne_of_gt, not_lt_of_gt]
  have hH : wt.gH.map G = triangleMatrix (U : R) (-(μ : R)) ((U : R) - μ)
      fun p => FreeAlgebra.ι R (Generator.a p) := by
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hlt <;>
      simp [NgDGA.Weight.gH, NgDGA.Weight.mH, NgDGA.braidWeight, NgDGA.weighted,
        triangleMatrix, genEquiv, sub_eq_add_neg, *,
        ne_of_lt, ne_of_gt, not_lt_of_gt]
  have hB : wt.gB.map G = triangleMatrix (1 : R) (-((V : R) * μ)) 0
      fun p => FreeAlgebra.ι R (Generator.b p) := by
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hlt <;>
      simp [NgDGA.Weight.gB, NgDGA.braidWeight, NgDGA.weighted, triangleMatrix,
        genEquiv, *, ne_of_lt, ne_of_gt, not_lt_of_gt]
  have hBH : wt.gBH.map G = triangleMatrix (U : R) (-(μ : R)) 0
      fun p => FreeAlgebra.ι R (Generator.b p) := by
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hlt <;>
      simp [NgDGA.Weight.gBH, NgDGA.braidWeight, NgDGA.weighted, triangleMatrix,
        genEquiv, *, ne_of_lt, ne_of_gt, not_lt_of_gt]
  have hC : (NgDGA.gC : Matrix (Fin n) (Fin n) (NgDGA.Alg R (Fin n))).map G =
      fun i j => FreeAlgebra.ι R (Generator.c i j) := by
    ext i j; simp [NgDGA.gC, hG, genEquiv]
  have hD : (NgDGA.gD : Matrix (Fin n) (Fin n) (NgDGA.Alg R (Fin n))).map G =
      fun i j => FreeAlgebra.ι R (Generator.d i j) := by
    ext i j; simp [NgDGA.gD, hG, genEquiv]
  cases g with
  | a p => simp [differentialGen, genEquiv, NgDGA.Twist.dGen]
  | b p =>
    simp [differentialGen, genEquiv, NgDGA.Twist.dGen, ht, hc, hincl, NgDGA.scaleTwist, map_sub]
    simp [hG, genEquiv]
  | c i j =>
    change _ = ((wt.gH - t.L.map NgDGA.incl * wt.gA).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hL, hA, hH]
    rfl
  | d i j =>
    change _ = ((wt.gA - wt.gH * t.R'.map NgDGA.incl).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hR, hA, hH]
    rfl
  | e i j =>
    change _ = ((wt.gBH - NgDGA.gC - t.L.map NgDGA.incl * NgDGA.gD).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hL, hBH, hC,
      hD]
    rfl
  | f i j =>
    change _ = ((wt.gB - NgDGA.gD - NgDGA.gC * t.R'.map NgDGA.incl).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hR, hB, hC,
      hD]
    rfl

/-- The factor of a positive stabilisation. -/
theorem longitudeUnit_pos (lam μ U V : Rˣ) (m : ℕ) (e : ℤ) :
    longitudeUnit lam μ U V (m + 2) (e + 1) * (-(1 * (-μ)⁻¹)) =
      longitudeUnit lam μ U V (m + 1) e := by
  have h : e + 1 - ((m + 2 : ℕ) : ℤ) + 1 = e - ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [longitudeUnit, longitudeUnit, h, inv_neg, one_mul, neg_neg, zpow_add, zpow_one]
  generalize μ ^ e = a
  generalize (U * V⁻¹) ^ (-((e - ((m + 1 : ℕ) : ℤ) + 1) / 2)) = b
  rw [mul_assoc, mul_comm b, ← mul_assoc, mul_assoc lam, mul_inv_cancel_right]

/-- The factor of a negative stabilisation. -/
theorem longitudeUnit_neg (lam μ U V : Rˣ) (m : ℕ) (e : ℤ) :
    longitudeUnit lam μ U V (m + 2) (e - 1) * (-(-(V * μ) * U⁻¹)) =
      longitudeUnit lam μ U V (m + 1) e := by
  have h : -((e - 1 - ((m + 2 : ℕ) : ℤ) + 1) / 2) = -((e - ((m + 1 : ℕ) : ℤ) + 1) / 2) + 1 := by
    push_cast
    omega
  rw [longitudeUnit, longitudeUnit, h, neg_mul, neg_neg, zpow_sub, zpow_add, zpow_one, zpow_one]
  generalize μ ^ e = a
  generalize (U * V⁻¹) ^ (-((e - ((m + 1 : ℕ) : ℤ) + 1) / 2)) = b
  ext
  simp only [Units.val_mul]
  have h1 : (μ : R) * (μ⁻¹ : Rˣ) = 1 := Units.mul_inv μ
  have h2 : (U : R) * (U⁻¹ : Rˣ) = 1 := Units.mul_inv U
  have h3 : (V : R) * (V⁻¹ : Rˣ) = 1 := Units.mul_inv V
  linear_combination (lam : R) * a * b * (U * (U⁻¹ : Rˣ) * V * (V⁻¹ : Rˣ)) * h1 +
    (lam : R) * a * b * (V * (V⁻¹ : Rˣ)) * h2 + (lam : R) * a * b * h3

end KnotContact

end
