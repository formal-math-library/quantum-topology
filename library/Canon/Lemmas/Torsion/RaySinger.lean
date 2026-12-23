/-
The Ray-Singer form of the torsion of a finite complex with cohomology.
-/
import Canon.Lemmas.Torsion.ContractionTorsion.Unique
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Ray-Singer form of the torsion of a finite complex with cohomology

Let `D` be the matrix of the differential of a finite cochain complex with the standard inner
products and let the columns of `Z` be harmonic cochains, independent and so many that
`Δ + Z Zᵀ` is invertible, `Δ = D Dᵀ + Dᵀ D`.  With `G = (Δ + Z Zᵀ)⁻¹` the maps `Z`,
`(Zᵀ Z)⁻¹ Zᵀ` and `Dᵀ G` are a special contraction onto the cohomology
(`Matrix.harmonic_contraction`).  The square of the determinant of its torsion matrix, from the
odd to the even degrees of the cone, is the inverse of

`∏ q, det (Δ_q + Z_q Z_qᵀ) ^ ((-1) ^ (q + 1) q) * det (Z_qᵀ Z_q) ^ ((-1) ^ (q + 1) (1 - q))`

(`Matrix.sq_torsion_mul_prod_det`), which is Proposition 1.7 of Ray and Singer for complexes
with cohomology.

The degree `q` part of the determinant of a matrix that respects the degrees is `Matrix.degDet`.
-/

noncomputable section

namespace Matrix

variable {ι μ ν R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

section DegDet

variable (P : ι → Prop) [DecidablePred P]

/-- The determinant of a matrix on the indices with the property `P`, written as a determinant
on all indices. -/
def degDet (M : Matrix ι ι R) : R :=
  (1 + indProj R P * (M - 1)).det

/-- The projection onto a set of indices is idempotent. -/
theorem indProj_mul_self : indProj R P * indProj R P = indProj R P := by
  ext i j
  rw [indProj_mul_apply, indProj_apply]
  grind

variable {P}

/-- On the indices of a property the determinant is multiplicative. -/
theorem degDet_mul {A B : Matrix ι ι R} (hA : indProj R P * A = A * indProj R P) :
    degDet P (A * B) = degDet P A * degDet P B := by
  have h : indProj R P * (A - 1) * (indProj R P * (B - 1)) =
      indProj R P * ((A - 1) * (B - 1)) := by
    have h' : (A - 1) * indProj R P = indProj R P * (A - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hA, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A - 1), h', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, indProj_mul_self, Matrix.mul_assoc]
  rw [degDet, degDet, degDet, ← det_mul]
  congr 1
  simp only [Matrix.add_mul (1 : Matrix ι ι R), Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  abel

/-- The determinant of `1` on any set of indices is one. -/
theorem degDet_one : degDet P (1 : Matrix ι ι R) = 1 := by
  simp [degDet]

/-- If a matrix is invertible, so are its parts. -/
theorem degDet_ne_zero [Nontrivial R] {A B : Matrix ι ι R} (hA : indProj R P * A = A * indProj R P)
    (h : A * B = 1) : degDet P A ≠ 0 := by
  intro h0
  have := degDet_mul (B := B) hA
  rw [h, degDet_one, h0, zero_mul] at this
  exact one_ne_zero this

/-- The Weinstein-Aronszajn identity on parts. -/
theorem degDet_one_add_mul_comm {P' : μ → Prop} [DecidablePred P'] (X : Matrix ι μ R)
    (Y : Matrix μ ι R) (hY : Y * indProj R P = indProj R P' * Y) :
    degDet P (1 + X * Y) = degDet P' (1 + Y * X) := by
  rw [degDet, degDet, add_sub_cancel_left, add_sub_cancel_left, ← Matrix.mul_assoc,
    det_one_add_mul_comm, ← Matrix.mul_assoc, hY, Matrix.mul_assoc]

/-- The determinant on a disjoint union is the product. -/
theorem degDet_or {Q : ι → Prop} [DecidablePred Q] (h : ∀ i, P i → ¬ Q i) {A : Matrix ι ι R}
    (hA : indProj R Q * A = A * indProj R Q) :
    degDet (fun i => P i ∨ Q i) A = degDet P A * degDet Q A := by
  have h0 : indProj R P * indProj R Q = 0 := by
    ext i j
    rw [indProj_mul_apply, indProj_apply, zero_apply]
    grind
  have h' : indProj R P * (A - 1) * (indProj R Q * (A - 1)) = 0 := by
    have hA' : (A - 1) * indProj R Q = indProj R Q * (A - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hA, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A - 1), hA', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h0, Matrix.zero_mul, Matrix.zero_mul]
  rw [degDet, degDet, degDet, ← det_mul, indProj_or h, Matrix.add_mul _ _ (A - 1)]
  congr 1
  simp only [Matrix.add_mul (1 : Matrix ι ι R), Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    h', add_zero]
  abel

variable (P) in
/-- The determinant on a set of indices is the determinant of the block there. -/
theorem degDet_eq_det_toBlock (M : Matrix ι ι R) : degDet P M = (M.toBlock P P).det := by
  rw [degDet, ← det_submatrix_equiv_self (Equiv.sumCompl P)]
  have h : (1 + indProj R P * (M - 1)).submatrix (Equiv.sumCompl P) (Equiv.sumCompl P) =
      fromBlocks (M.toBlock P P) (M.toBlock P fun i => ¬ P i) 0 1 := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) <;>
      simp [indProj_mul_apply, one_apply, hi, toBlock_apply] <;> grind
  rw [h, det_fromBlocks_zero₂₁, det_one, mul_one]

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] [DecidablePred P] in
/-- The blocks of a product, when the first factor maps into the middle set of indices. -/
theorem toBlock_mul_toBlock [Fintype ν] {Q : μ → Prop} [DecidablePred Q] {S : ν → Prop}
    (A : Matrix ι μ R) (B : Matrix μ ν R) (h : ∀ i j, A i j ≠ 0 → P i → Q j) :
    A.toBlock P Q * B.toBlock Q S = (A * B).toBlock P S := by
  ext i k
  simp only [mul_apply, toBlock_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter Q) (fun x => by simp)
    (fun x => A i x * B x k), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · by_cases hA : A i j = 0
    · rw [hA, zero_mul]
    · exact absurd (h i j hA i.2) hj

end DegDet

section Degree

variable (deg : ι → ℕ) (deg' : μ → ℕ) (k : ℕ)

/-- A rectangular matrix with non-zero entries only from indices of degree `n` to indices of
degree `n + k`. -/
def RaisesDeg (A : Matrix ι μ R) : Prop :=
  ∀ i j, A i j ≠ 0 → deg i = deg' j + k

variable {deg deg' k}

/-- A matrix raising degrees intertwines the projections. -/
theorem RaisesDeg.indProj_mul {A : Matrix ι μ R} (hA : RaisesDeg deg deg' k A) (p : ℕ → Prop)
    [DecidablePred p] :
    indProj R (fun i => p (deg i)) * A = A * indProj R (fun j => p (deg' j + k)) := by
  ext i j
  rw [indProj, indProj, diagonal_mul, mul_diagonal]
  by_cases h : A i j = 0
  · simp [h]
  · simp only [hA i j h]
    split_ifs <;> simp

/-- The transpose of a matrix raising degrees intertwines the projections. -/
theorem RaisesDeg.indProj_mul_transpose {A : Matrix ι μ R} (hA : RaisesDeg deg deg' k A)
    (p : ℕ → Prop) [DecidablePred p] :
    indProj R (fun j => p (deg' j + k)) * Aᵀ = Aᵀ * indProj R (fun i => p (deg i)) := by
  have h := congrArg transpose (hA.indProj_mul p)
  simpa [indProj, transpose_mul] using h.symm

variable (deg) in
/-- A square matrix that respects the degrees. -/
def IsGraded (A : Matrix ι ι R) : Prop :=
  ∀ n : ℕ, indProj R (fun i => deg i = n) * A = A * indProj R (fun i => deg i = n)

/-- A graded matrix commutes with the projection for every property of the degree. -/
theorem IsGraded.indProj_mul {A : Matrix ι ι R} (hA : IsGraded deg A) (p : ℕ → Prop)
    [DecidablePred p] :
    indProj R (fun i => p (deg i)) * A = A * indProj R (fun i => p (deg i)) := by
  refine indProj_mul_eq fun i j h => ?_
  have h' := congrFun (congrFun (hA (deg i)) i) j
  rw [indProj_mul_apply, mul_indProj_apply, if_pos rfl] at h'
  split_ifs at h' with h''
  · rw [h'']
  · exact absurd h' h

/-- The identity is graded. -/
theorem IsGraded.one : IsGraded deg (1 : Matrix ι ι R) := fun n => by simp

/-- Sums of graded matrices are graded. -/
theorem IsGraded.add {A B : Matrix ι ι R} (hA : IsGraded deg A) (hB : IsGraded deg B) :
    IsGraded deg (A + B) := fun n => by rw [Matrix.mul_add, Matrix.add_mul, hA n, hB n]

/-- Differences of graded matrices are graded. -/
theorem IsGraded.sub {A B : Matrix ι ι R} (hA : IsGraded deg A) (hB : IsGraded deg B) :
    IsGraded deg (A - B) := fun n => by rw [Matrix.mul_sub, Matrix.sub_mul, hA n, hB n]

/-- Products of graded matrices are graded. -/
theorem IsGraded.mul {A B : Matrix ι ι R} (hA : IsGraded deg A) (hB : IsGraded deg B) :
    IsGraded deg (A * B) := fun n => by
  rw [← Matrix.mul_assoc, hA n, Matrix.mul_assoc, hB n, Matrix.mul_assoc]

/-- The inverse of a graded invertible matrix is graded. -/
theorem IsGraded.inv {A : Matrix ι ι R} (hA : IsGraded deg A) (h : IsUnit A.det) :
    IsGraded deg A⁻¹ := fun n => by
  have := congrArg (fun M => A⁻¹ * M * A⁻¹) (hA n)
  simp only [Matrix.mul_assoc, mul_nonsing_inv A h, Matrix.mul_one] at this
  rw [← Matrix.mul_assoc A⁻¹ A, nonsing_inv_mul A h, Matrix.one_mul] at this
  exact this.symm

/-- A matrix of degree `k` followed by its transpose is graded. -/
theorem RaisesDeg.isGraded_mul_transpose {A : Matrix ι μ R} (hA : RaisesDeg deg deg' k A) :
    IsGraded deg (A * Aᵀ) := fun n => by
  rw [← Matrix.mul_assoc, hA.indProj_mul (· = n), Matrix.mul_assoc,
    hA.indProj_mul_transpose (· = n), Matrix.mul_assoc]

/-- The transpose of a matrix of degree `k` followed by the matrix is graded. -/
theorem RaisesDeg.isGraded_transpose_mul {A : Matrix ι μ R} (hA : RaisesDeg deg deg' k A) :
    IsGraded deg' (Aᵀ * A) := fun n => by
  have h : indProj R (fun j => deg' j = n) = indProj R (fun j => deg' j + k = n + k) :=
    indProj_congr fun j => by simp
  rw [h]
  rw [← Matrix.mul_assoc, hA.indProj_mul_transpose (· = n + k), Matrix.mul_assoc,
    hA.indProj_mul (· = n + k), Matrix.mul_assoc]

/-- The determinant on the indices of degree below `n` with a property of the degree. -/
theorem degDet_eq_prod {A : Matrix ι ι R} (hA : IsGraded deg A) (p : ℕ → Prop) [DecidablePred p]
    (n : ℕ) :
    degDet (fun i => deg i < n ∧ p (deg i)) A =
      ∏ q ∈ Finset.range n, if p q then degDet (fun i => deg i = q) A else 1 := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero, degDet, indProj_of_forall_not fun i => by simp, Matrix.zero_mul,
      add_zero, det_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    split_ifs with hp
    · rw [← degDet_or (fun i hi => by omega) (hA n)]
      unfold degDet
      rw [indProj_congr (P' := fun i => deg i < n ∧ p (deg i) ∨ deg i = n) fun i => by grind]
    · rw [mul_one]
      unfold degDet
      rw [indProj_congr (P' := fun i => deg i < n ∧ p (deg i)) fun i => by grind]

/-- The determinant on the indices with a property of the degree, as a product over degrees. -/
theorem degDet_eq_prod_of_lt {A : Matrix ι ι R} (hA : IsGraded deg A) {n : ℕ}
    (hn : ∀ i, deg i < n) (p : ℕ → Prop) [DecidablePred p] :
    degDet (fun i => p (deg i)) A =
      ∏ q ∈ Finset.range n, if p q then degDet (fun i => deg i = q) A else 1 := by
  rw [← degDet_eq_prod hA p n]
  unfold degDet
  rw [indProj_congr (P' := fun i => deg i < n ∧ p (deg i)) fun i => by simp [hn i]]

/-- The determinant of a graded matrix is the product over the degrees. -/
theorem det_eq_prod_degDet {A : Matrix ι ι R} (hA : IsGraded deg A) {n : ℕ}
    (hn : ∀ i, deg i < n) :
    A.det = ∏ q ∈ Finset.range n, degDet (fun i => deg i = q) A := by
  have h := degDet_eq_prod_of_lt hA hn fun _ => True
  have e : indProj R (fun _ : ι => True) = 1 := by
    ext i j
    rw [indProj_apply, one_apply]
    simp
  simpa [degDet, e] using h

end Degree

section Harmonic

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (D : Matrix ι ι ℝ) (Z : Matrix ι κ ℝ)

/-- The inverse of the Laplacian corrected by the harmonic cochains. -/
def harmonicGreen : Matrix ι ι ℝ :=
  (D * Dᵀ + Dᵀ * D + Z * Zᵀ)⁻¹

variable {D Z} (hDD : D * D = 0) (hDZ : D * Z = 0) (hZD : Zᵀ * D = 0)
  (hdet : (D * Dᵀ + Dᵀ * D + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0)

include hDD hDZ hZD hdet hγ in
/-- The rules for the inverse of the corrected Laplacian. -/
theorem harmonicGreen_spec :
    let G := harmonicGreen D Z
    G * D = D * G ∧ G * Dᵀ = Dᵀ * G ∧ G * Z = Z * (Zᵀ * Z)⁻¹ ∧
      (D * Dᵀ + Dᵀ * D) * G = 1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ := by
  intro G
  set M := D * Dᵀ + Dᵀ * D + Z * Zᵀ with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  have hgu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hγ
  have hMG : M * G = 1 := mul_nonsing_inv M hu
  have hGM : G * M = 1 := nonsing_inv_mul M hu
  have hDtDt : Dᵀ * Dᵀ = 0 := by rw [← transpose_mul, hDD, transpose_zero]
  have hZDt : Zᵀ * Dᵀ = 0 := by rw [← transpose_mul, hDZ, transpose_zero]
  have hDtZ : Dᵀ * Z = 0 := by
    have := congrArg transpose hZD
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have comm : ∀ X : Matrix ι ι ℝ, M * X = X * M → G * X = X * G := fun X hX => by
    calc G * X = G * (X * M) * G := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hMG, Matrix.mul_one]
      _ = X * G := by rw [← hX, ← Matrix.mul_assoc G, hGM, Matrix.one_mul]
  have hD' : M * D = D * M := by
    have e : D * (Dᵀ * D) = D * Dᵀ * D := (Matrix.mul_assoc _ _ _).symm
    simp [hM, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc D D, hDD, hDZ,
      ← Matrix.mul_assoc D Z, Matrix.mul_assoc Z Zᵀ D, hZD, Matrix.mul_assoc Dᵀ D D, e]
  have hDt : M * Dᵀ = Dᵀ * M := by
    have e : Dᵀ * (D * Dᵀ) = Dᵀ * D * Dᵀ := (Matrix.mul_assoc _ _ _).symm
    simp [hM, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc Dᵀ Dᵀ, hDtDt, hZDt,
      ← Matrix.mul_assoc Dᵀ Z, hDtZ, Matrix.mul_assoc Z Zᵀ Dᵀ, Matrix.mul_assoc D Dᵀ Dᵀ, e]
  have hGZ : G * Z = Z * (Zᵀ * Z)⁻¹ := by
    have e : M * (Z * (Zᵀ * Z)⁻¹) = Z := by
      simp [hM, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ Z, hDtZ,
        ← Matrix.mul_assoc D Z, hDZ]
      rw [← Matrix.mul_assoc Zᵀ, mul_nonsing_inv _ hgu, Matrix.mul_one]
    calc G * Z = G * (M * (Z * (Zᵀ * Z)⁻¹)) := by rw [e]
      _ = _ := by rw [← Matrix.mul_assoc, hGM, Matrix.one_mul]
  refine ⟨comm D hD', comm Dᵀ hDt, hGZ, ?_⟩
  have hGt : Gᵀ = G := by
    change M⁻¹ᵀ = M⁻¹
    rw [transpose_nonsing_inv]
    simp [hM]
  have hZG : Zᵀ * G = (Zᵀ * Z)⁻¹ * Zᵀ := by
    have := congrArg transpose hGZ
    rwa [transpose_mul, hGt, transpose_mul, transpose_nonsing_inv, transpose_mul,
      transpose_transpose] at this
  rw [eq_sub_iff_add_eq, Matrix.mul_assoc Z, ← hZG, ← Matrix.mul_assoc, ← Matrix.add_mul]
  exact hMG

include hDD hDZ hZD hdet hγ in
/-- The harmonic cochains, the projection on them and `Dᵀ G` are a special contraction. -/
theorem harmonic_contraction :
    let h := Dᵀ * harmonicGreen D Z
    let p := (Zᵀ * Z)⁻¹ * Zᵀ
    p * Z = 1 ∧ p * D = 0 ∧ D * h + h * D = 1 - Z * p ∧ h * Z = 0 ∧ p * h = 0 ∧ h * h = 0 := by
  intro h p
  obtain ⟨hGD, hGDt, hGZ, hΔG⟩ := harmonicGreen_spec hDD hDZ hZD hdet hγ
  have hDtDt : Dᵀ * Dᵀ = 0 := by rw [← transpose_mul, hDD, transpose_zero]
  have hZDt : Zᵀ * Dᵀ = 0 := by rw [← transpose_mul, hDZ, transpose_zero]
  have hDtZ : Dᵀ * Z = 0 := by
    have := congrArg transpose hZD
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hγ)]
  · rw [Matrix.mul_assoc, hZD, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc Z, ← hΔG, Matrix.add_mul, Matrix.mul_assoc Dᵀ _ D, hGD,
      Matrix.mul_assoc D Dᵀ, Matrix.mul_assoc Dᵀ D]
  · rw [Matrix.mul_assoc, hGZ, ← Matrix.mul_assoc, hDtZ, Matrix.zero_mul]
  · simp only [p, h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Zᵀ, hZDt, Matrix.zero_mul, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ Dᵀ, hGDt, Matrix.mul_assoc, ← Matrix.mul_assoc,
      hDtDt, Matrix.zero_mul]

variable (D Z) in
/-- The matrix of the torsion of the harmonic contraction, from the odd to the even part of the
cone. -/
def harmonicTorsionMatrix (deg : ι → ℕ) (deg' : κ → ℕ) :
    Matrix ({i // Even (deg i)} ⊕ {j // ¬ Even (deg' j)})
      ({i // ¬ Even (deg i)} ⊕ {j // Even (deg' j)}) ℝ :=
  fromBlocks ((D + Dᵀ * harmonicGreen D Z).toBlock _ _) (Z.toBlock _ _)
    (((Zᵀ * Z)⁻¹ * Zᵀ).toBlock _ _) 0

variable {deg : ι → ℕ} {deg' : κ → ℕ}

/-- Reciprocal powers of consecutive terms telescope. -/
theorem prod_div_telescope (s : ℕ → ℝ) (hs : ∀ q, s q ≠ 0) (N : ℕ) :
    ∏ q ∈ Finset.range N,
      (s (q + 1) * s q) ^ ((-1 : ℤ) ^ (q + 1) * q) * (if Even q then 1 else s (q + 1) / s q) =
        s N ^ (if Even N then (N : ℤ) else 1 - N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_zpow]
    have h1 := hs n
    have h2 := hs (n + 1)
    rcases Nat.even_or_odd n with hn | hn
    · have hn' : ¬ Even (n + 1) := by simp [Nat.even_add_one, hn]
      simp only [hn, hn', if_true, if_false, (hn.add_one).neg_one_pow, neg_one_mul, mul_one]
      rw [← mul_assoc, mul_comm _ (s (n + 1) ^ _), mul_assoc, ← zpow_add₀ h1, add_neg_cancel,
        zpow_zero, mul_one]
      congr 1
      push_cast
      ring
    · have hn' : Even (n + 1) := hn.add_one
      simp only [Nat.not_even_iff_odd.2 hn, hn', if_true, if_false, hn'.neg_one_pow, one_mul]
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, zpow_add₀ h2, zpow_one,
        zpow_sub₀ h1, zpow_one]
      have h3 : s n ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ h1
      field_simp

include hDD hDZ hZD hdet hγ in
/-- **The Ray-Singer form of the torsion.**  The square of the torsion of the harmonic
contraction is the inverse of the product of the powers of the determinants of the corrected
Laplacians and of the Gram matrices of the harmonic cochains. -/
theorem sq_torsion_mul_prod_det (hD : RaisesDeg deg deg 1 D) (hZ : RaisesDeg deg deg' 0 Z)
    {N : ℕ} (hN : ∀ i, deg i < N) (hN' : ∀ j, deg' j < N) :
    ((harmonicTorsionMatrix D Z deg deg')ᵀ * harmonicTorsionMatrix D Z deg deg').det *
      ∏ q ∈ Finset.range N,
        degDet (fun i => deg i = q) (D * Dᵀ + Dᵀ * D + Z * Zᵀ) ^ ((-1 : ℤ) ^ (q + 1) * q) *
          degDet (fun j => deg' j = q) (Zᵀ * Z) ^
            ((-1 : ℤ) ^ (q + 1) - (-1 : ℤ) ^ (q + 1) * q) = 1 := by
  obtain ⟨hGD, hGDt, hGZ, hΔG⟩ := harmonicGreen_spec hDD hDZ hZD hdet hγ
  set G := harmonicGreen D Z
  set γ := Zᵀ * Z with hγdef
  set M := D * Dᵀ + Dᵀ * D + Z * Zᵀ with hM
  have hgu : IsUnit γ.det := isUnit_iff_ne_zero.2 hγ
  have hDtDt : Dᵀ * Dᵀ = 0 := by rw [← transpose_mul, hDD, transpose_zero]
  have hZDt : Zᵀ * Dᵀ = 0 := by rw [← transpose_mul, hDZ, transpose_zero]
  have hDtZ : Dᵀ * Z = 0 := by
    have := congrArg transpose hZD
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have gDDt := hD.isGraded_mul_transpose
  have gDtD := hD.isGraded_transpose_mul
  have gZZt := hZ.isGraded_mul_transpose
  have gγ : IsGraded deg' γ := hZ.isGraded_transpose_mul
  have gM : IsGraded deg M := (gDDt.add gDtD).add gZZt
  have gG : IsGraded deg G := gM.inv (isUnit_iff_ne_zero.2 hdet)
  have g1G : IsGraded deg (1 - G) := IsGraded.one.sub gG
  -- the three factors of the corrected Laplacian
  set A := 1 + D * Dᵀ * (1 - G) with hA
  set B := 1 + Dᵀ * D * (1 - G) with hB
  set E := 1 + Z * (1 - γ⁻¹) * Zᵀ with hE
  have gA : IsGraded deg A := IsGraded.one.add (gDDt.mul g1G)
  have gB : IsGraded deg B := IsGraded.one.add (gDtD.mul g1G)
  have gE : IsGraded deg E := by
    refine IsGraded.one.add fun n => ?_
    have h := ((IsGraded.one (deg := deg') (R := ℝ)).sub (gγ.inv hgu)) n
    have h₁ := hZ.indProj_mul (· = n)
    have h₂ := hZ.indProj_mul_transpose (· = n)
    have h₀ : indProj ℝ (fun j => deg' j + 0 = n) = indProj ℝ (fun j => deg' j = n) :=
      indProj_congr fun j => Iff.rfl
    rw [h₀] at h₁ h₂
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc Z, h]
    simp only [Matrix.mul_assoc]
    rw [h₂]
  have h1GD : (1 - G) * D = D * (1 - G) := by simp [Matrix.sub_mul, Matrix.mul_sub, hGD]
  have h1GDt : (1 - G) * Dᵀ = Dᵀ * (1 - G) := by simp [Matrix.sub_mul, Matrix.mul_sub, hGDt]
  have hAB : A * B = D * Dᵀ + Dᵀ * D + Z * γ⁻¹ * Zᵀ := by
    have e : D * Dᵀ * (1 - G) * (Dᵀ * D * (1 - G)) = 0 := by
      calc _ = D * (Dᵀ * ((1 - G) * Dᵀ)) * (D * (1 - G)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1GDt, ← Matrix.mul_assoc Dᵀ, hDtDt]; simp
    rw [hA, hB, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, e, add_zero,
      add_assoc, ← Matrix.add_mul, add_comm (Dᵀ * D), Matrix.mul_sub, Matrix.mul_one, hΔG]
    abel
  have hABE : A * B * E = M := by
    rw [hAB, hE, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_assoc D Dᵀ,
      Matrix.mul_assoc Dᵀ D, hDZ, hDtZ, Matrix.mul_zero, zero_add]
    rw [Matrix.mul_assoc Z γ⁻¹, Matrix.mul_assoc Z (γ⁻¹ * Zᵀ) Z, Matrix.mul_assoc γ⁻¹ Zᵀ Z,
      ← hγdef, nonsing_inv_mul _ hgu, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hM, Matrix.mul_assoc Z γ⁻¹ Zᵀ]
    abel
  set s : ℕ → ℝ := fun q => degDet (fun i => deg i = q) A with hsdef
  have hBs : ∀ q, degDet (fun i => deg i = q) B = s (q + 1) := by
    intro q
    rw [hB, Matrix.mul_assoc Dᵀ,
      degDet_one_add_mul_comm (P' := fun i => deg i = q + 1) Dᵀ (D * (1 - G))]
    · rw [hsdef, hA, Matrix.mul_assoc D (1 - G), h1GDt, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← g1G q, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hD.indProj_mul (· = q + 1)]
      congr 2
      exact indProj_congr fun i => by omega
  have hEγ : ∀ q, degDet (fun i => deg i = q) E = degDet (fun j => deg' j = q) γ := by
    intro q
    rw [hE, degDet_one_add_mul_comm (P' := fun j => deg' j = q) (Z * (1 - γ⁻¹)) Zᵀ]
    · congr 1
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← hγdef, mul_nonsing_inv _ hgu]
      abel
    · exact (hZ.indProj_mul_transpose (· = q)).symm
  have hMq : ∀ q, degDet (fun i => deg i = q) M =
      s q * s (q + 1) * degDet (fun j => deg' j = q) γ := by
    intro q
    rw [← hABE, degDet_mul ((gA.mul gB) q), degDet_mul (gA q), hBs, hEγ]
  have hMne : ∀ q, degDet (fun i => deg i = q) M ≠ 0 := fun q =>
    degDet_ne_zero (gM q) (mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet))
  have hγne : ∀ q, degDet (fun j => deg' j = q) γ ≠ 0 := fun q =>
    degDet_ne_zero (gγ q) (mul_nonsing_inv γ hgu)
  have hsne : ∀ q, s q ≠ 0 := fun q h => hMne q (by rw [hMq, h, zero_mul, zero_mul])
  have hsN : s N = 1 := by
    rw [hsdef]
    simp only [degDet]
    rw [indProj_of_forall_not fun i => (hN i).ne, Matrix.zero_mul, add_zero, det_one]
  -- comparison with the matrix of `D + Dᵀ`
  set T := A * E with hT
  have key₁ : (D + Dᵀ * G) * T = D + Dᵀ := by
    have e1 : D * T = D := by simp [hT, hA, hE, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc, hDD, hDZ]
    have e2 : Dᵀ * G * A = Dᵀ := by
      have e3 : Dᵀ * G * (D * Dᵀ) = Dᵀ := by
        have h5 : D * Dᵀ * G = 1 - Z * γ⁻¹ * Zᵀ - Dᵀ * D * G := by
          rw [eq_sub_iff_add_eq, ← Matrix.add_mul, hΔG]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, hGD, Matrix.mul_assoc D, hGDt,
          ← Matrix.mul_assoc D Dᵀ, h5]
        simp [Matrix.mul_sub, ← Matrix.mul_assoc, hDtZ, hDtDt]
      rw [hA, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, e3, Matrix.mul_sub,
        Matrix.mul_one]
      abel
    rw [Matrix.add_mul, e1, hT, ← Matrix.mul_assoc, e2, hE, Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDtZ]
    simp
  have key₂ : γ⁻¹ * Zᵀ * T = Zᵀ := by
    have e : Zᵀ * A = Zᵀ := by simp [hA, Matrix.mul_add, ← Matrix.mul_assoc, hZD]
    rw [hT, Matrix.mul_assoc, ← Matrix.mul_assoc Zᵀ, e, hE, Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hγdef, Matrix.mul_sub, Matrix.mul_one,
      mul_nonsing_inv _ hgu, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_sub,
      nonsing_inv_mul _ hgu, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    abel
  let Ψ : Matrix ({i // Even (deg i)} ⊕ {j // ¬ Even (deg' j)})
      ({i // ¬ Even (deg i)} ⊕ {j // Even (deg' j)}) ℝ :=
    fromBlocks ((D + Dᵀ).toBlock _ _) (Z.toBlock _ _) (Zᵀ.toBlock _ _) 0
  let S := fromBlocks (T.toBlock (fun i => ¬ Even (deg i)) fun i => ¬ Even (deg i)) 0 0
    (1 : Matrix {j // Even (deg' j)} {j // Even (deg' j)} ℝ)
  have hTpar : ∀ i j, T i j ≠ 0 → (Even (deg i) ↔ Even (deg j)) := by
    intro i j h
    have h' := congrFun (congrFun ((gA.mul gE).indProj_mul Even) i) j
    rw [indProj_mul_apply, mul_indProj_apply, ← hT] at h'
    by_cases hi : Even (deg i) <;> by_cases hj : Even (deg j)
    · exact iff_of_true hi hj
    · rw [if_pos hi, if_neg hj] at h'
      exact absurd h' h
    · rw [if_neg hi, if_pos hj] at h'
      exact absurd h'.symm h
    · exact iff_of_false hi hj
  have hD' : ∀ i j, (D + Dᵀ) i j ≠ 0 → (Even (deg i) ↔ ¬ Even (deg j)) := by
    intro i j h
    by_cases h' : D i j = 0
    · have : D j i ≠ 0 := by simpa [h'] using h
      rw [hD j i this, Nat.even_add_one, not_not]
    · rw [hD i j h', Nat.even_add_one]
  have hZ' : ∀ i j, Z i j ≠ 0 → (Even (deg i) ↔ Even (deg' j)) := fun i j h => by
    rw [hZ i j h, add_zero]
  have hΨ : harmonicTorsionMatrix D Z deg deg' * S = Ψ := by
    rw [harmonicTorsionMatrix, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    congr 1
    · ext i j
      conv_rhs => rw [← key₁]
      rw [mul_apply, toBlock_apply, mul_apply,
        ← Fintype.sum_subtype_add_sum_subtype (fun x : ι => Even (deg x))
          (fun x => (D + Dᵀ * G) i x * T x j)]
      have h0 : ∑ x : {x // Even (deg x)}, (D + Dᵀ * G) i x.1 * T x.1 j = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_contra h
          exact j.2 ((hTpar x.1 j (right_ne_zero_of_mul h)).1 x.2)
      rw [h0, zero_add]
      rfl
    · ext i j
      conv_rhs => rw [← key₂]
      rw [mul_apply, toBlock_apply, mul_apply,
        ← Fintype.sum_subtype_add_sum_subtype (fun x : ι => Even (deg x))
          (fun x => (γ⁻¹ * Zᵀ) i x * T x j)]
      have h0 : ∑ x : {x // Even (deg x)}, (γ⁻¹ * Zᵀ) i x.1 * T x.1 j = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_contra h
          exact j.2 ((hTpar x.1 j (right_ne_zero_of_mul h)).1 x.2)
      rw [h0, zero_add]
      rfl
  have hTb : (Z.toBlock (fun i => Even (deg i)) fun j => Even (deg' j))ᵀ =
      Zᵀ.toBlock (fun j => Even (deg' j)) (fun i => Even (deg i)) := rfl
  have hΨΨ : Ψᵀ * Ψ = fromBlocks (M.toBlock (fun i => ¬ Even (deg i)) fun i => ¬ Even (deg i))
      0 0 (γ.toBlock (fun j => Even (deg' j)) fun j => Even (deg' j)) := by
    simp only [Ψ, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.zero_mul,
      Matrix.mul_zero, add_zero]
    congr 1
    · rw [show ((D + Dᵀ).toBlock (fun i => Even (deg i)) fun i => ¬ Even (deg i))ᵀ =
          (D + Dᵀ)ᵀ.toBlock (fun i => ¬ Even (deg i)) (fun i => Even (deg i)) from rfl,
        show (Zᵀ.toBlock (fun j => ¬ Even (deg' j)) fun i => ¬ Even (deg i))ᵀ =
          Z.toBlock (fun i => ¬ Even (deg i)) (fun j => ¬ Even (deg' j)) from rfl,
        toBlock_mul_toBlock (Q := fun i => Even (deg i)) _ _
          (fun i j h hi => by by_contra hj; exact hj ((hD' j i h).2 hi)),
        toBlock_mul_toBlock (Q := fun j => ¬ Even (deg' j)) _ _
          (fun i j h hi => fun hj => hi ((hZ' i j h).2 hj)),
        hM]
      ext i j
      simp [toBlock_apply, Matrix.add_mul, Matrix.mul_add, hDD, hDtDt]
      ring
    · rw [show ((D + Dᵀ).toBlock (fun i => Even (deg i)) fun i => ¬ Even (deg i))ᵀ =
          (D + Dᵀ)ᵀ.toBlock (fun i => ¬ Even (deg i)) (fun i => Even (deg i)) from rfl,
        toBlock_mul_toBlock (Q := fun i => Even (deg i)) _ _
          (fun i j h hi => by by_contra hj; exact hj ((hD' j i h).2 hi))]
      ext i j
      simp [toBlock_apply, Matrix.add_mul, hDtZ, hDZ]
    · rw [hTb,
        toBlock_mul_toBlock (Q := fun i => Even (deg i)) Zᵀ _
          (fun i j h hi => (hZ' j i h).2 hi)]
      ext i j
      simp [toBlock_apply, Matrix.mul_add, hZD, hZDt]
    · rw [hTb,
        toBlock_mul_toBlock (Q := fun i => Even (deg i)) Zᵀ _
          (fun i j h hi => (hZ' j i h).2 hi)]
  have hsq : (M.toBlock (fun i => ¬ Even (deg i)) fun i => ¬ Even (deg i)).det *
      (γ.toBlock (fun j => Even (deg' j)) fun j => Even (deg' j)).det =
      ((harmonicTorsionMatrix D Z deg deg')ᵀ * harmonicTorsionMatrix D Z deg deg').det *
        (T.toBlock (fun i => ¬ Even (deg i)) fun i => ¬ Even (deg i)).det ^ 2 := by
    have h := congrArg det hΨΨ
    rw [det_fromBlocks_zero₂₁, ← hΨ, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (harmonicTorsionMatrix D Z deg deg') S, det_mul, det_mul,
      det_transpose, det_fromBlocks_zero₂₁, det_one, mul_one] at h
    rw [← h]
    ring
  simp only [← degDet_eq_det_toBlock] at hsq
  rw [degDet_eq_prod_of_lt gM hN (fun q => ¬ Even q), degDet_eq_prod_of_lt gγ hN' Even,
    degDet_eq_prod_of_lt (gA.mul gE) hN (fun q => ¬ Even q)] at hsq
  set x := ((harmonicTorsionMatrix D Z deg deg')ᵀ * harmonicTorsionMatrix D Z deg deg').det
  have hx : x = ∏ q ∈ Finset.range N, if Even q then degDet (fun j => deg' j = q) γ
      else s (q + 1) / (s q * degDet (fun j => deg' j = q) γ) := by
    have hTne : (∏ q ∈ Finset.range N,
        if ¬ Even q then degDet (fun i => deg i = q) T else 1) ^ 2 ≠ 0 := by
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun q _ => ?_)
      by_cases hq : Even q
      · rw [if_neg (not_not_intro hq)]
        exact one_ne_zero
      · rw [if_pos hq, hT, degDet_mul (gA q), hEγ]
        exact mul_ne_zero (hsne q) (hγne q)
    refine mul_right_cancel₀ hTne ?_
    rw [← hsq, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hq : Even q
    · simp [hq]
    · simp only [hq, not_false_eq_true, if_true, if_false, mul_one]
      rw [hMq, hT, degDet_mul (gA q), hEγ, show degDet (fun i => deg i = q) A = s q from rfl]
      have := hsne q
      have := hγne q
      field_simp
  rw [hx, ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ ((prod_div_telescope s hsne N).trans (by rw [hsN, _root_.one_zpow]))
  refine Finset.prod_congr rfl fun q _ => ?_
  have h1 := hsne q
  have h2 := hsne (q + 1)
  have h3 := hγne q
  rw [hMq, mul_zpow (s q * s (q + 1)), mul_assoc, ← zpow_add₀ h3, add_sub_cancel,
    mul_comm (s (q + 1)) (s q)]
  rcases Nat.even_or_odd q with hq | hq
  · simp only [hq, if_true, hq.add_one.neg_one_pow, _root_.zpow_neg_one]
    field_simp
  · simp only [Nat.not_even_iff_odd.2 hq, if_false, hq.add_one.neg_one_pow, zpow_one]
    field_simp

end Harmonic

end Matrix
