/-
Determinants of bordered matrices.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants of bordered matrices

The determinant of a square matrix `M` bordered by rows `W` and their transpose is, when `M`
vanishes on the columns of `A` from both sides and `A` has a left inverse, a constant times the
square of the determinant of `W * A`.

* `Matrix.bordered`: the bordered matrix.
* `Matrix.det_bordered_congr`: changes of coordinates.
* `Matrix.det_bordered_eq`: the formula on the kernel.
* `Matrix.apply_det_bordered`: derivations.
-/

namespace Matrix

variable {R n a : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- A square matrix bordered by rows and their transpose. -/
def bordered (M : Matrix n n R) (W : Matrix a n R) : Matrix (n ⊕ a) (n ⊕ a) R :=
  fromBlocks M Wᵀ W 0

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] in
/-- Bordered matrices go to bordered matrices under maps of rings. -/
theorem bordered_map {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix n n R) (W : Matrix a n R) :
    (bordered M W).map f = bordered (M.map f) (W.map f) := by
  simp [bordered, fromBlocks_map, transpose_map]

/-- The determinant of a bordered matrix after a change of coordinates. -/
theorem det_bordered_congr (U M : Matrix n n R) (W : Matrix a n R) :
    (bordered (U * M * Uᵀ) (W * Uᵀ)).det = U.det ^ 2 * (bordered M W).det := by
  have h : bordered (U * M * Uᵀ) (W * Uᵀ) =
      fromBlocks U 0 0 (1 : Matrix a a R) * bordered M W * fromBlocks Uᵀ 0 0 1 := by
    simp [bordered, fromBlocks_multiply, transpose_mul]
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_transpose]
  simp
  ring

/-- When `M` vanishes on the columns of `A`. -/
theorem det_bordered_mul_det {M : Matrix n n R} {A : Matrix n a R} (hA : M * A = 0)
    (K W : Matrix a n R) :
    (bordered M W).det * ((-1) ^ Fintype.card a * (K * A).det) =
      (M + Wᵀ * K).det * (W * A).det := by
  have h : bordered M W * fromBlocks 1 A K 0 = fromBlocks (M + Wᵀ * K) 0 W (W * A) := by
    simp [bordered, fromBlocks_multiply, hA]
  have h' := congrArg det h
  rwa [det_mul, det_fromBlocks_one₁₁, det_fromBlocks_zero₁₂, zero_sub, det_neg] at h'

/-- When `M` vanishes on the columns of `A` from the other side. -/
theorem det_bordered_mul_det' {M : Matrix n n R} {A : Matrix n a R} (hA : Aᵀ * M = 0)
    (K W : Matrix a n R) :
    (bordered M W).det * ((-1) ^ Fintype.card a * (K * A).det) =
      (M + Kᵀ * W).det * (W * A).det := by
  have h : (bordered M W).det = (bordered Mᵀ W).det := by
    rw [← det_transpose (bordered M W), bordered, fromBlocks_transpose, transpose_transpose,
      transpose_zero, bordered]
  rw [h, det_bordered_mul_det (by rw [← transpose_transpose A, ← transpose_mul, hA,
    transpose_zero]), ← det_transpose (M + Kᵀ * W), transpose_add, transpose_mul,
    transpose_transpose]

/-- **The determinant of a bordered matrix that vanishes on the columns of `A`** is a multiple of
the square of the determinant of the border on these columns. -/
theorem det_bordered_eq {M : Matrix n n R} {A : Matrix n a R} (hA : M * A = 0) (hA' : Aᵀ * M = 0)
    {K : Matrix a n R} (hK : K * A = 1) (W : Matrix a n R) :
    (bordered M W).det = (-1) ^ Fintype.card a * (M + Kᵀ * K).det * (W * A).det ^ 2 := by
  have h₁ := det_bordered_mul_det hA K W
  have h₂ := det_bordered_mul_det' hA' W K
  have h₃ := det_bordered_mul_det hA K K
  rw [hK, det_one, mul_one] at h₁ h₂ h₃
  have hs : ((-1 : R) ^ Fintype.card a) * (-1) ^ Fintype.card a = 1 := by
    rw [← mul_pow]
    simp
  linear_combination (-1) ^ Fintype.card a * h₁ - (-1) ^ Fintype.card a * (W * A).det * h₂ +
    (-1) ^ Fintype.card a * (W * A).det ^ 2 * h₃ - (bordered M W).det * hs

section Derivation

open TrivSqZeroExt

variable {S : Type*} [CommRing S]

/-- A derivation as a map to the dual numbers. -/
def _root_.TrivSqZeroExt.homOfLeibniz (d : S →+ S) (hd : ∀ x y, d (x * y) = x * d y + y * d x) :
    S →+* TrivSqZeroExt S S where
  toFun x := inl x + inr (d x)
  map_one' := by
    have h1 : d 1 = 0 := by simpa using hd 1 1
    simp [h1]
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp [hd, mul_comm])
  map_zero' := by simp
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

/-- The determinant of an infinitesimal change of coordinates. -/
theorem det_one_add_inr_smul (N : Matrix n n S) :
    (1 + (inr 1 : TrivSqZeroExt S S) • N.map (inlHom S S)).det = 1 + inr N.trace := by
  have h : (inr 1 : TrivSqZeroExt S S) ^ 2 = 0 := by simp [pow_two]
  have h' : (N.map (inlHom S S)).trace = inl N.trace := (map_sum (inlHom S S) _ _).symm
  rw [det_one_add_smul, h, mul_zero, add_zero, h', inl_mul_inr, smul_eq_mul, mul_one]

/-- A derivation that acts on a matrix as an infinitesimal change of coordinates on both sides. -/
theorem map_homOfLeibniz_eq (d : S →+ S) (hd : ∀ x y, d (x * y) = x * d y + y * d x)
    (B : Matrix a n S) (N : Matrix a a S) (N' : Matrix n n S)
    (hB : ∀ i j, d (B i j) = (N * B + B * N') i j) :
    B.map (homOfLeibniz d hd) = (1 + (inr 1 : TrivSqZeroExt S S) • N.map (inlHom S S)) *
      B.map (inlHom S S) * (1 + (inr 1 : TrivSqZeroExt S S) • N'.map (inlHom S S)) := by
  have h : (inr 1 : TrivSqZeroExt S S) * inr 1 = 0 := by simp
  have h₂ : (1 + (inr 1 : TrivSqZeroExt S S) • N.map (inlHom S S)) * B.map (inlHom S S) *
      (1 + (inr 1 : TrivSqZeroExt S S) • N'.map (inlHom S S)) = B.map (inlHom S S) +
        (inr 1 : TrivSqZeroExt S S) • (N * B + B * N').map (inlHom S S) := by
    simp only [Matrix.map_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, zero_smul, add_zero,
      Matrix.map_add _ (map_add (inlHom S S)), smul_add]
    abel
  rw [h₂]
  ext k l
  · simp [homOfLeibniz]
  · simp [homOfLeibniz, ← hB]

/-- A derivation acts on the determinant of a bordered matrix as on that of a change of
coordinates. -/
theorem apply_det_bordered (d : S →+ S) (hd : ∀ x y, d (x * y) = x * d y + y * d x)
    {M N : Matrix n n S} {W : Matrix a n S} (hM : ∀ i j, d (M i j) = (N * M + M * Nᵀ) i j)
    (hW : ∀ i j, d (W i j) = (W * Nᵀ) i j) :
    d (bordered M W).det = 2 * N.trace * (bordered M W).det := by
  let i := inlHom S S
  let U : Matrix n n (TrivSqZeroExt S S) := 1 + (inr 1 : TrivSqZeroExt S S) • N.map i
  have hU : U.det = 1 + inr N.trace := det_one_add_inr_smul N
  have hM' := map_homOfLeibniz_eq d hd M N Nᵀ hM
  have hW' := map_homOfLeibniz_eq d hd W 0 Nᵀ (by simpa using hW)
  have hT : 1 + (inr 1 : TrivSqZeroExt S S) • Nᵀ.map i = Uᵀ := by
    simp [U, transpose_map]
  have h : (bordered M W).map (homOfLeibniz d hd) = bordered (U * M.map i * Uᵀ) (W.map i * Uᵀ) := by
    rw [bordered_map, hM', hW', hT]
    simp [U, i]
  have h' := congrArg snd (congrArg det h)
  rw [det_bordered_congr, hU, ← bordered_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← RingHom.map_det] at h'
  simp [homOfLeibniz, i, pow_two] at h'
  rw [h']
  ring

/-- **The logarithmic derivative of the constant in the determinant of a bordered matrix.** -/
theorem apply_det_add (d : S →+ S) (hd : ∀ x y, d (x * y) = x * d y + y * d x)
    {M N' : Matrix n n S} {A : Matrix n a S} {N : Matrix a a S} {K : Matrix a n S}
    (hA : M * A = 0) (hA' : Aᵀ * M = 0) (hK : K * A = 1)
    (hM : ∀ i j, d (M i j) = (N' * M + M * N'ᵀ) i j)
    (hN : ∀ i j, d (A i j) = (A * Nᵀ - N'ᵀ * A) i j) :
    d (M + Kᵀ * K).det = 2 * (N'.trace - N.trace) * (M + Kᵀ * K).det := by
  let ε : TrivSqZeroExt S S := inr 1
  have hε : ε * ε = 0 := by simp [ε]
  let i := inlHom S S
  let f := homOfLeibniz d hd
  have hinv {b : Type _} [Fintype b] [DecidableEq b] (Y : Matrix b b S) :
      (1 + ε • (-Y).map i) * (1 + ε • Y.map i) = 1 := by
    have h₁ : ε • Y.map i * ε • Y.map i = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε, zero_smul]
    rw [Matrix.map_neg _ (map_neg i), smul_neg, mul_add, mul_one, add_mul, one_mul, neg_mul, h₁]
    abel
  have hMf : M.map f = (1 + ε • N'.map i) * M.map i * (1 + ε • N'ᵀ.map i) :=
    map_homOfLeibniz_eq d hd M N' N'ᵀ hM
  have hAf : A.map f = (1 + ε • (-N'ᵀ).map i) * A.map i * (1 + ε • Nᵀ.map i) :=
    map_homOfLeibniz_eq d hd A (-N'ᵀ) Nᵀ fun k l ↦ by rw [hN, Matrix.neg_mul, neg_add_eq_sub]
  let U : Matrix n n (TrivSqZeroExt S S) := 1 + ε • N'.map i
  have hU : Uᵀ = 1 + ε • N'ᵀ.map i := by simp [U, transpose_map]
  let W := K.map f * (1 + ε • (-N'ᵀ).map i)
  have hKf : K.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hK, Matrix.map_one f f.map_zero f.map_one]
  have hW : (W * A.map i).det * (1 + inr N.trace) = 1 := by
    have h : W * A.map i * (1 + ε • Nᵀ.map i) = 1 := by
      have h := hKf
      rw [hAf] at h
      simpa only [W, Matrix.mul_assoc] using h
    rw [← trace_transpose, ← det_one_add_inr_smul, ← det_mul]
    exact (congrArg det h).trans det_one
  have hWU : W * Uᵀ = K.map f := by rw [hU, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have h₁ := det_bordered_eq (M := M.map f) (A := A.map f)
    (by simp [← Matrix.map_mul, hA]) (by simp [← transpose_map, ← Matrix.map_mul, hA']) hKf
    (K.map f)
  have h₂ := det_bordered_eq (M := M.map i) (A := A.map i) (K := K.map i)
    (by simp [← Matrix.map_mul, hA]) (by simp [← transpose_map, ← Matrix.map_mul, hA'])
    (by rw [← Matrix.map_mul, hK, Matrix.map_one i i.map_zero i.map_one]) W
  have hg (j : S →+* TrivSqZeroExt S S) :
      (M.map j + (K.map j)ᵀ * K.map j).det = j (M + Kᵀ * K).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add j (map_add j), Matrix.map_mul,
      transpose_map]
  have hs : ((-1 : TrivSqZeroExt S S) ^ Fintype.card a) * (-1) ^ Fintype.card a = 1 := by
    rw [← mul_pow]
    simp
  have hb : (bordered (M.map f) (K.map f)).det = U.det ^ 2 * (bordered (M.map i) W).det := by
    rw [← det_bordered_congr, hWU, hU, hMf]
  rw [hb, h₂, hKf, det_one, hg, hg, det_one_add_inr_smul] at h₁
  have h : f (M + Kᵀ * K).det * (1 + inr N.trace) ^ 2 =
      (1 + inr N'.trace) ^ 2 * i (M + Kᵀ * K).det := by
    have hW₂ : ((W * A.map i).det * (1 + inr N.trace)) ^ 2 = 1 := by rw [hW, one_pow]
    linear_combination (-(-1) ^ Fintype.card a * (1 + inr N.trace) ^ 2) * h₁ +
      ((1 + inr N'.trace) ^ 2 * i (M + Kᵀ * K).det * ((W * A.map i).det * (1 + inr N.trace)) ^ 2 -
        f (M + Kᵀ * K).det * (1 + inr N.trace) ^ 2) * hs +
      (1 + inr N'.trace) ^ 2 * i (M + Kᵀ * K).det * hW₂
  have h' := congrArg snd h
  simp [f, i, homOfLeibniz, pow_two] at h'
  linear_combination h'

end Derivation

end Matrix
