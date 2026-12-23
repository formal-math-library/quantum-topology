/-
Coordinates on `su(2)` and `SU(2)`, the determinant of the frame of orbit directions and crossed
homomorphisms of the free group on two generators, and the chain rule for its trace functions.
-/
import Canon.Lemmas.SU2Rep.Invariants
import Canon.Lemmas.SU2Rep.HomSpace

/-!
# The frame determinant of the free group on two generators

Let `ρ` be a representation of the free group on `a`, `b` in `SU(2)`.  The tangent space of
`SU(2)²` at `(ρ a, ρ b)` is `su(2)²`, the space of crossed homomorphisms for `ρ`; it contains the
three directions of the orbit of conjugation.  The main result, `SU2Rep.det_frame_freeGroup_two`,
compares two determinants built from three crossed homomorphisms `f 0`, `f 1`, `f 2`: the
determinant of the frame (orbit directions, `f 0`, `f 1`, `f 2`) in the coordinates of `su(2)²`,
and the determinant of the derivatives of the trace functions of `a`, `b`, `a b` along the
`f j`.  When `ρ a` and `ρ b` do not commute, the first is minus the second.

## Main definitions and results

* `SU2Rep.su2Coord X`: the three real coordinates of a matrix of `su(2)`.
* `SU2Rep.sum_su2Coord_mul_su2Coord`: the dot product of coordinates is minus half a trace.
* `SU2Rep.det_fromBlocks_mul_det_sub`: a determinant identity for block matrices.
* `SU2Rep.det_frame_freeGroup_two`: the frame determinant.
* `SU2Rep.exists_cocycles_det_trace`: crossed homomorphisms along which the trace functions of
  `a`, `b`, `a b` have derivatives with negative determinant.
* `SU2Rep.deform ρ f t`: the deformation of a representation of a free group along a function
  `f` with values in `su(2)`; `SU2Rep.hasDerivAt_deform`: its velocity is `f` when `f` is a
  crossed homomorphism.
* `SU2Rep.re_trace_cocycle_eq_sum_fderiv`, `SU2Rep.det_re_trace_cocycle_eq`: the chain rule for
  the trace functions of the free group on two generators, which are polynomials in the trace
  functions of `a`, `b`, `a b`.
-/

namespace SU2Rep

open Matrix

section Coordinates

/-- The three real coordinates of a `2 × 2` complex matrix that determine it when it lies in
`su(2)`, or when it is the `su(2)`-part of a matrix of `SU(2)`: the matrix `su2Mat a b c` has the
coordinates `a`, `b`, `c`. -/
def su2Coord (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(X 0 0).im, (X 0 1).re, (X 0 1).im]

/-- The coordinates of the zero matrix vanish. -/
theorem su2Coord_zero : su2Coord (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext t
  fin_cases t <;> simp [su2Coord]

/-- The coordinates of `su2Mat a b c` are `a`, `b`, `c`. -/
theorem su2Coord_su2Mat (a b c : ℝ) : su2Coord (su2Mat a b c) = ![a, b, c] := by
  simp [su2Coord, su2Mat]

/-- A matrix of `su(2)` is recovered from its coordinates. -/
theorem su2Mat_su2Coord {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    su2Mat (su2Coord X 0) (su2Coord X 1) (su2Coord X 2) = X :=
  (eq_su2Mat_of_mem hX).symm

/-- The difference of two matrices `su2Mat`, in coordinates. -/
theorem su2Mat_sub (a b c a' b' c' : ℝ) :
    su2Mat a b c - su2Mat a' b' c' = su2Mat (a - a') (b - b') (c - c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring

/-- A matrix of `SU(2)` is a real multiple of the identity plus the matrix of `su(2)` with the
same coordinates. -/
theorem coe_eq_smul_one_add (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 = ((A.1 0 0).re : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      su2Mat (su2Coord A.1 0) (su2Coord A.1 1) (su2Coord A.1 2) :=
  eq_smul_one_add_vecPart A

/-- The inverse of a matrix of `SU(2)`: the same real multiple of the identity minus the matrix
of `su(2)` with the same coordinates. -/
theorem coe_inv_eq_smul_one_sub (A : specialUnitaryGroup (Fin 2) ℂ) :
    (A⁻¹).1 = ((A.1 0 0).re : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      su2Mat (su2Coord A.1 0) (su2Coord A.1 1) (su2Coord A.1 2) := by
  obtain ⟨e1, e2, -⟩ := su2_normal_form A
  rw [coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Coord, su2Mat, Matrix.star_apply, e1, e2, Complex.ext_iff]

/-- The four real coordinates of a matrix of `SU(2)` lie on the unit sphere. -/
theorem re_sq_add_su2Coord_sq (A : specialUnitaryGroup (Fin 2) ℂ) :
    (A.1 0 0).re ^ 2 + su2Coord A.1 0 ^ 2 + su2Coord A.1 1 ^ 2 + su2Coord A.1 2 ^ 2 = 1 := by
  obtain ⟨-, -, h⟩ := su2_normal_form A
  simp only [Complex.normSq_apply] at h
  simp only [su2Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination h

/-- Conjugation of a matrix of `su(2)` by a real multiple of the identity plus a matrix of
`su(2)`, in coordinates (Rodrigues' formula, not normalised). -/
theorem smul_one_add_su2Mat_conj (a₀ a₁ a₂ a₃ x₁ x₂ x₃ : ℝ) :
    ((a₀ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat a₁ a₂ a₃) * su2Mat x₁ x₂ x₃ *
        ((a₀ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - su2Mat a₁ a₂ a₃) =
      su2Mat
        ((a₀ ^ 2 - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) * x₁ + 2 * a₀ * (a₂ * x₃ - a₃ * x₂) +
          2 * (a₁ * x₁ + a₂ * x₂ + a₃ * x₃) * a₁)
        ((a₀ ^ 2 - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) * x₂ + 2 * a₀ * (a₃ * x₁ - a₁ * x₃) +
          2 * (a₁ * x₁ + a₂ * x₂ + a₃ * x₃) * a₂)
        ((a₀ ^ 2 - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) * x₃ + 2 * a₀ * (a₁ * x₂ - a₂ * x₁) +
          2 * (a₁ * x₁ + a₂ * x₂ + a₃ * x₃) * a₃) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, sq] <;> constructor <;> ring

/-- The dot product of the coordinates of a matrix `X` of `su(2)` and of a matrix `A` of `SU(2)`
is minus one half of the trace of `X * A`. -/
theorem sum_su2Coord_mul_su2Coord {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2)
    (A : specialUnitaryGroup (Fin 2) ℂ) :
    ∑ t, su2Coord X t * su2Coord A.1 t = -(1 / 2) * (Matrix.trace (X * A.1)).re := by
  obtain ⟨x₁, x₂, x₃, rfl⟩ := mem_su2_iff_exists.mp hX
  obtain ⟨e1, e2, -⟩ := su2_normal_form A
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, e1, e2]
  simp [su2Coord, su2Mat]
  ring

/-- The coordinates of a product in `SU(2)`: with scalar parts `a₀`, `b₀` and coordinate vectors
`α`, `β` of the factors, the product has the coordinate vector `a₀ β + b₀ α + α × β`. -/
theorem su2Coord_mul (A B : specialUnitaryGroup (Fin 2) ℂ) :
    su2Coord (A * B).1 =
      ![(A.1 0 0).re * su2Coord B.1 0 + (B.1 0 0).re * su2Coord A.1 0 +
          (su2Coord A.1 1 * su2Coord B.1 2 - su2Coord A.1 2 * su2Coord B.1 1),
        (A.1 0 0).re * su2Coord B.1 1 + (B.1 0 0).re * su2Coord A.1 1 +
          (su2Coord A.1 2 * su2Coord B.1 0 - su2Coord A.1 0 * su2Coord B.1 2),
        (A.1 0 0).re * su2Coord B.1 2 + (B.1 0 0).re * su2Coord A.1 2 +
          (su2Coord A.1 0 * su2Coord B.1 1 - su2Coord A.1 1 * su2Coord B.1 0)] := by
  obtain ⟨e1, e2, -⟩ := su2_normal_form B
  ext t
  fin_cases t <;>
    simp [su2Coord, Matrix.mul_apply, Fin.sum_univ_two, e1, e2] <;> ring

/-- The matrix, in the coordinates `su2Coord`, of the map `X ↦ X - A X A⁻¹` of `su(2)`, for the
matrix `A` of `SU(2)` with scalar part `a₀` and coordinate vector `α`: its row `e` lists the
coordinates of the image of the `e`-th basis matrix. -/
def rotDefect (a₀ : ℝ) (α : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * (α 1 ^ 2 + α 2 ^ 2), -2 * a₀ * α 2 - 2 * α 0 * α 1, 2 * a₀ * α 1 - 2 * α 0 * α 2;
    2 * a₀ * α 2 - 2 * α 0 * α 1, 2 * (α 0 ^ 2 + α 2 ^ 2), -2 * a₀ * α 0 - 2 * α 1 * α 2;
    -2 * a₀ * α 1 - 2 * α 0 * α 2, 2 * a₀ * α 0 - 2 * α 1 * α 2, 2 * (α 0 ^ 2 + α 1 ^ 2)]

/-- The coordinates of `E - A E A⁻¹`, for `E` one of the three basis matrices of `su(2)` and `A`
in `SU(2)`, are a row of `rotDefect`. -/
theorem su2Coord_sub_conj (A : specialUnitaryGroup (Fin 2) ℂ) (e t : Fin 3) :
    su2Coord (![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e -
        A.1 * ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e * A⁻¹.1) t =
      rotDefect (A.1 0 0).re (su2Coord A.1) e t := by
  obtain ⟨a₀, α, hA, hAinv, hn, ha₀, hα⟩ : ∃ (a₀ : ℝ) (α : Fin 3 → ℝ),
      A.1 = (a₀ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat (α 0) (α 1) (α 2) ∧
      A⁻¹.1 = (a₀ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - su2Mat (α 0) (α 1) (α 2) ∧
      a₀ ^ 2 + α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 1 ∧ (A.1 0 0).re = a₀ ∧ su2Coord A.1 = α :=
    ⟨_, _, coe_eq_smul_one_add A, coe_inv_eq_smul_one_sub A, re_sq_add_su2Coord_sq A, rfl, rfl⟩
  rw [ha₀, hα, hAinv, hA]
  fin_cases e <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_one_add_su2Mat_conj,
      su2Mat_sub, su2Coord_su2Mat] <;>
    fin_cases t <;> simp [rotDefect] <;> linarith [hn]

/-- The sum of the matrices `rotDefect` of two matrices of `SU(2)` has determinant sixteen times
the squared length of the cross product of their coordinate vectors. -/
theorem det_rotDefect_add (a₀ b₀ : ℝ) (α β : Fin 3 → ℝ)
    (ha : a₀ ^ 2 + α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 1)
    (hb : b₀ ^ 2 + β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 = 1) :
    (rotDefect a₀ α + rotDefect b₀ β).det =
      16 * ((α 1 * β 2 - α 2 * β 1) ^ 2 + (α 2 * β 0 - α 0 * β 2) ^ 2 +
        (α 0 * β 1 - α 1 * β 0) ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [rotDefect]
  linear_combination
    (8 * ((α 1 * β 2 - α 2 * β 1) ^ 2 + (α 2 * β 0 - α 0 * β 2) ^ 2 +
      (α 0 * β 1 - α 1 * β 0) ^ 2)) * ha +
    (8 * ((α 1 * β 2 - α 2 * β 1) ^ 2 + (α 2 * β 0 - α 0 * β 2) ^ 2 +
      (α 0 * β 1 - α 1 * β 0) ^ 2)) * hb

end Coordinates

section Blocks

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A determinant identity for a matrix of four square blocks `P`, `Q`, `U`, `V`: if
`P * X + Q * Y = 0`, multiplying on the right by the block matrix with blocks `1`, `X`, `1`, `Y`
gives a block triangular matrix, and so
`det (fromBlocks P Q U V) * det (Y - X) = det (P + Q) * det (U * X + V * Y)`. -/
theorem det_fromBlocks_mul_det_sub {P Q U V X Y : Matrix n n R} (h : P * X + Q * Y = 0) :
    (Matrix.fromBlocks P Q U V).det * (Y - X).det = (P + Q).det * (U * X + V * Y).det := by
  have h1 : Matrix.fromBlocks P Q U V * Matrix.fromBlocks 1 X 1 Y =
      Matrix.fromBlocks (P + Q) 0 (U + V) (U * X + V * Y) := by
    rw [Matrix.fromBlocks_multiply]
    simp [h]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_one₁₁] at h2
  simpa using h2

end Blocks

section Frame

open FreeGroup

/-- The numbering of the six rows and of the six columns of a frame matrix of the free group on
two generators: first the three of the first block, then the three of the second block. -/
def frameIndex : Fin 3 ⊕ Fin 3 ≃ Fin (2 * 3) :=
  finSumFinEquiv.trans (finCongr (by norm_num))

/-- The first block of columns belongs to the generator `0`. -/
theorem frameIndex_inl (t : Fin 3) :
    frameIndex (Sum.inl t) = finProdFinEquiv ((0 : Fin 2), t) := by
  apply Fin.ext
  have h : ((finSumFinEquiv (Sum.inl t) : Fin (3 + 3)) : ℕ) = t := rfl
  simp [frameIndex, finProdFinEquiv, h]

/-- The second block of columns belongs to the generator `1`. -/
theorem frameIndex_inr (t : Fin 3) :
    frameIndex (Sum.inr t) = finProdFinEquiv ((1 : Fin 2), t) := by
  apply Fin.ext
  have h : ((finSumFinEquiv (Sum.inr t) : Fin (3 + 3)) : ℕ) = 3 + t := rfl
  simp [frameIndex, finProdFinEquiv, h]
  omega

variable (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)

/-- The squared length of the cross product of the coordinate vectors of two matrices of `SU(2)`
that do not commute is positive. -/
theorem cross_sq_pos {A B : specialUnitaryGroup (Fin 2) ℂ} (h : A * B ≠ B * A) :
    0 < (su2Coord A.1 1 * su2Coord B.1 2 - su2Coord A.1 2 * su2Coord B.1 1) ^ 2 +
      (su2Coord A.1 2 * su2Coord B.1 0 - su2Coord A.1 0 * su2Coord B.1 2) ^ 2 +
      (su2Coord A.1 0 * su2Coord B.1 1 - su2Coord A.1 1 * su2Coord B.1 0) ^ 2 := by
  by_contra hc
  apply h
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, commute_iff_vecPart_commute]
  have h1 : su2Coord A.1 1 * su2Coord B.1 2 - su2Coord A.1 2 * su2Coord B.1 1 = 0 := by
    nlinarith [sq_nonneg (su2Coord A.1 1 * su2Coord B.1 2 - su2Coord A.1 2 * su2Coord B.1 1),
      sq_nonneg (su2Coord A.1 2 * su2Coord B.1 0 - su2Coord A.1 0 * su2Coord B.1 2),
      sq_nonneg (su2Coord A.1 0 * su2Coord B.1 1 - su2Coord A.1 1 * su2Coord B.1 0)]
  have h2 : su2Coord A.1 2 * su2Coord B.1 0 - su2Coord A.1 0 * su2Coord B.1 2 = 0 := by
    nlinarith [sq_nonneg (su2Coord A.1 1 * su2Coord B.1 2 - su2Coord A.1 2 * su2Coord B.1 1),
      sq_nonneg (su2Coord A.1 2 * su2Coord B.1 0 - su2Coord A.1 0 * su2Coord B.1 2),
      sq_nonneg (su2Coord A.1 0 * su2Coord B.1 1 - su2Coord A.1 1 * su2Coord B.1 0)]
  have h3 : su2Coord A.1 0 * su2Coord B.1 1 - su2Coord A.1 1 * su2Coord B.1 0 = 0 := by
    nlinarith [sq_nonneg (su2Coord A.1 1 * su2Coord B.1 2 - su2Coord A.1 2 * su2Coord B.1 1),
      sq_nonneg (su2Coord A.1 2 * su2Coord B.1 0 - su2Coord A.1 0 * su2Coord B.1 2),
      sq_nonneg (su2Coord A.1 0 * su2Coord B.1 1 - su2Coord A.1 1 * su2Coord B.1 0)]
  exact (su2Mat_commute_iff _ _ _ _ _ _).2 ⟨h1, h2, h3⟩

/-- The derivative of a trace function along a conjugation orbit vanishes, in coordinates: the
coordinates of `E - A E A⁻¹` are orthogonal to those of `A`. -/
theorem sum_su2Coord_sub_conj_mul {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : E ∈ su2)
    (A : specialUnitaryGroup (Fin 2) ℂ) :
    ∑ t, su2Coord (E - A.1 * E * A⁻¹.1) t * su2Coord A.1 t = 0 := by
  rw [sum_su2Coord_mul_su2Coord (su2.sub_mem hE (conj_mem_su2 A hE))]
  rw [sub_mul, Matrix.trace_sub, mul_assoc, coe_inv, star_mul_self, mul_one,
    Matrix.trace_mul_comm A.1 E]
  simp

/-- The derivative of the trace function of a product along a conjugation orbit vanishes, in
coordinates. -/
theorem sum_su2Coord_sub_conj_mul_add {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : E ∈ su2)
    (A B : specialUnitaryGroup (Fin 2) ℂ) :
    ∑ t, su2Coord (E - A.1 * E * A⁻¹.1) t * su2Coord (A * B).1 t +
      ∑ t, su2Coord (E - B.1 * E * B⁻¹.1) t * su2Coord (B * A).1 t = 0 := by
  rw [sum_su2Coord_mul_su2Coord (su2.sub_mem hE (conj_mem_su2 A hE)),
    sum_su2Coord_mul_su2Coord (su2.sub_mem hE (conj_mem_su2 B hE))]
  have h1 : (E - A.1 * E * A⁻¹.1) * (A * B).1 = E * (A.1 * B.1) - A.1 * E * B.1 := by
    rw [Submonoid.coe_mul, sub_mul, mul_assoc (A.1 * E), ← mul_assoc A⁻¹.1, coe_inv, star_mul_self,
      one_mul]
  have h2 : (E - B.1 * E * B⁻¹.1) * (B * A).1 = E * (B.1 * A.1) - B.1 * E * A.1 := by
    rw [Submonoid.coe_mul, sub_mul, mul_assoc (B.1 * E), ← mul_assoc B⁻¹.1, coe_inv, star_mul_self,
      one_mul]
  rw [h1, h2, Matrix.trace_sub, Matrix.trace_sub]
  have h3 : Matrix.trace (A.1 * E * B.1) = Matrix.trace (E * (B.1 * A.1)) := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  have h4 : Matrix.trace (B.1 * E * A.1) = Matrix.trace (E * (A.1 * B.1)) := by
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  rw [h3, h4]
  simp only [Complex.sub_re]
  ring

/-- The derivative of the trace function of a generator along a crossed homomorphism, in
coordinates. -/
theorem re_trace_cocycle_of {f : FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) (i : Fin 2) :
    (Matrix.trace (f (of i) * (ρ (of i)).1)).re =
      -2 * ∑ t, su2Coord (f (of i)) t * su2Coord (ρ (of i)).1 t := by
  rw [sum_su2Coord_mul_su2Coord (hf.1 _)]
  ring

/-- The derivative of the trace function of the product of the two generators along a crossed
homomorphism, in coordinates. -/
theorem re_trace_cocycle_mul {f : FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) :
    (Matrix.trace (f (of 0 * of 1) * (ρ (of 0 * of 1)).1)).re =
      -2 * (∑ t, su2Coord (f (of 0)) t * su2Coord (ρ (of 0) * ρ (of 1)).1 t +
        ∑ t, su2Coord (f (of 1)) t * su2Coord (ρ (of 1) * ρ (of 0)).1 t) := by
  rw [sum_su2Coord_mul_su2Coord (hf.1 _), sum_su2Coord_mul_su2Coord (hf.1 _), hf.2, ρ.map_mul]
  have h1 : (f (of 0) + (ρ (of 0)).1 * f (of 1) * (ρ (of 0))⁻¹.1) * (ρ (of 0) * ρ (of 1)).1 =
      f (of 0) * (ρ (of 0) * ρ (of 1)).1 + (ρ (of 0)).1 * (f (of 1) * (ρ (of 1)).1) := by
    rw [add_mul, Submonoid.coe_mul, mul_assoc ((ρ (of 0)).1 * f (of 1)),
      ← mul_assoc (ρ (of 0))⁻¹.1, coe_inv, star_mul_self, one_mul, mul_assoc]
  rw [h1, Matrix.trace_add, Matrix.trace_mul_comm (ρ (of 0)).1]
  simp only [Submonoid.coe_mul, mul_assoc, Complex.add_re]
  ring

/-- **The frame determinant of the free group on two generators.**  Let `ρ` be a representation of
the free group on `a`, `b` in `SU(2)` with `ρ a` and `ρ b` not commuting, and let `f 0`, `f 1`,
`f 2` be crossed homomorphisms for `ρ`.  Let `Φ` be the `6 × 6` matrix whose rows list the
coordinates of the values at `a` and at `b` of, first, the three orbit directions
`γ ↦ E - ρ γ E (ρ γ)⁻¹`, `E` running through the basis of `su(2)`, and then `f 0`, `f 1`, `f 2`.
Then the determinant of `Φ` is minus the determinant of the matrix of the derivatives of the
trace functions of `a`, `b` and `a b` along `f 0`, `f 1`, `f 2`. -/
theorem det_frame_freeGroup_two (hρ : ρ (of 0) * ρ (of 1) ≠ ρ (of 1) * ρ (of 0))
    {f : Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ)
    (Φ : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ)
    (hΦ : ∀ (q : Fin 3 ⊕ Fin 3) (i : Fin 2) (t : Fin 3),
      Φ (frameIndex q) (finProdFinEquiv (i, t)) =
        su2Coord (Sum.elim
          (fun e => ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e -
            (ρ (of i)).1 * ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e * (ρ (of i))⁻¹.1)
          (fun j => f j (of i)) q) t) :
    Φ.det = -(Matrix.of fun i j : Fin 3 =>
      (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
        (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re).det := by
  have hκ := cross_sq_pos hρ
  have hsub : Φ.submatrix frameIndex frameIndex = Matrix.fromBlocks
      (rotDefect ((ρ (of 0)).1 0 0).re (su2Coord (ρ (of 0)).1))
      (rotDefect ((ρ (of 1)).1 0 0).re (su2Coord (ρ (of 1)).1))
      (Matrix.of fun j t => su2Coord (f j (of 0)) t)
      (Matrix.of fun j t => su2Coord (f j (of 1)) t) := by
    ext (e | j) (t | t)
    · rw [Matrix.submatrix_apply, frameIndex_inl t, hΦ, Sum.elim_inl, su2Coord_sub_conj,
        Matrix.fromBlocks_apply₁₁]
    · rw [Matrix.submatrix_apply, frameIndex_inr t, hΦ, Sum.elim_inl, su2Coord_sub_conj,
        Matrix.fromBlocks_apply₁₂]
    · rw [Matrix.submatrix_apply, frameIndex_inl t, hΦ, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply]
    · rw [Matrix.submatrix_apply, frameIndex_inr t, hΦ, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
  have hPXQY : rotDefect ((ρ (of 0)).1 0 0).re (su2Coord (ρ (of 0)).1) *
        (Matrix.of fun t l => ![su2Coord (ρ (of 0)).1 t, 0,
          su2Coord (ρ (of 0) * ρ (of 1)).1 t] l) +
      rotDefect ((ρ (of 1)).1 0 0).re (su2Coord (ρ (of 1)).1) *
        (Matrix.of fun t l => ![0, su2Coord (ρ (of 1)).1 t,
          su2Coord (ρ (of 1) * ρ (of 0)).1 t] l) = 0 := by
    ext e l
    have hE : ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e ∈ su2 := by
      fin_cases e <;> exact su2Mat_mem _ _ _
    have h1 := sum_su2Coord_sub_conj_mul hE (ρ (of 0))
    have h2 := sum_su2Coord_sub_conj_mul hE (ρ (of 1))
    have h3 := sum_su2Coord_sub_conj_mul_add hE (ρ (of 0)) (ρ (of 1))
    simp only [su2Coord_sub_conj] at h1 h2 h3
    fin_cases l
    · simpa [Matrix.mul_apply] using h1
    · simpa [Matrix.mul_apply] using h2
    · simpa [Matrix.mul_apply] using h3
  have hUXVY : (Matrix.of fun j t => su2Coord (f j (of 0)) t) *
        (Matrix.of fun t l => ![su2Coord (ρ (of 0)).1 t, 0,
          su2Coord (ρ (of 0) * ρ (of 1)).1 t] l) +
      (Matrix.of fun j t => su2Coord (f j (of 1)) t) *
        (Matrix.of fun t l => ![0, su2Coord (ρ (of 1)).1 t,
          su2Coord (ρ (of 1) * ρ (of 0)).1 t] l) =
      (-(1 / 2) : ℝ) • (Matrix.of fun i j : Fin 3 =>
        (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
          (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re)ᵀ := by
    ext j l
    have h1 := re_trace_cocycle_of ρ (hf j) 0
    have h2 := re_trace_cocycle_of ρ (hf j) 1
    have h3 := re_trace_cocycle_mul ρ (hf j)
    fin_cases l
    · simp [Matrix.mul_apply, h1]
    · simp [Matrix.mul_apply, h2]
    · rw [ρ.map_mul] at h3
      simp only [Submonoid.coe_mul] at h3
      simp [Matrix.mul_apply]
      linarith [h3]
  have hYX : ((Matrix.of fun t l => ![0, su2Coord (ρ (of 1)).1 t,
        su2Coord (ρ (of 1) * ρ (of 0)).1 t] l) -
      (Matrix.of fun t l => ![su2Coord (ρ (of 0)).1 t, 0,
        su2Coord (ρ (of 0) * ρ (of 1)).1 t] l) : Matrix (Fin 3) (Fin 3) ℝ).det =
      2 * ((su2Coord (ρ (of 0)).1 1 * su2Coord (ρ (of 1)).1 2 -
          su2Coord (ρ (of 0)).1 2 * su2Coord (ρ (of 1)).1 1) ^ 2 +
        (su2Coord (ρ (of 0)).1 2 * su2Coord (ρ (of 1)).1 0 -
          su2Coord (ρ (of 0)).1 0 * su2Coord (ρ (of 1)).1 2) ^ 2 +
        (su2Coord (ρ (of 0)).1 0 * su2Coord (ρ (of 1)).1 1 -
          su2Coord (ρ (of 0)).1 1 * su2Coord (ρ (of 1)).1 0) ^ 2) := by
    rw [su2Coord_mul (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)),
      su2Coord_mul (ρ (FreeGroup.of 1)) (ρ (FreeGroup.of 0)), Matrix.det_fin_three]
    simp
    ring
  have hPQ := det_rotDefect_add _ _ _ _ (re_sq_add_su2Coord_sq (ρ (of 0)))
    (re_sq_add_su2Coord_sq (ρ (of 1)))
  have hmain := det_fromBlocks_mul_det_sub
    (U := Matrix.of fun j t => su2Coord (f j (of 0)) t)
    (V := Matrix.of fun j t => su2Coord (f j (of 1)) t) hPXQY
  rw [← hsub, Matrix.det_submatrix_equiv_self, hYX, hPQ, hUXVY, Matrix.det_smul,
    Matrix.det_transpose, Fintype.card_fin] at hmain
  have h0 : (Φ.det + (Matrix.of fun i j : Fin 3 =>
      (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
        (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re).det) *
      (2 * ((su2Coord (ρ (of 0)).1 1 * su2Coord (ρ (of 1)).1 2 -
          su2Coord (ρ (of 0)).1 2 * su2Coord (ρ (of 1)).1 1) ^ 2 +
        (su2Coord (ρ (of 0)).1 2 * su2Coord (ρ (of 1)).1 0 -
          su2Coord (ρ (of 0)).1 0 * su2Coord (ρ (of 1)).1 2) ^ 2 +
        (su2Coord (ρ (of 0)).1 0 * su2Coord (ρ (of 1)).1 1 -
          su2Coord (ρ (of 0)).1 1 * su2Coord (ρ (of 1)).1 0) ^ 2)) = 0 := by
    linear_combination hmain
  rcases mul_eq_zero.1 h0 with h | h
  · exact eq_neg_of_add_eq_zero_left h
  · exact absurd h (by positivity)

/-- The derivative of the trace function of a generator along the crossed homomorphism with
prescribed values on the generators, in coordinates. -/
theorem re_trace_freeCocycle_of {X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ i, X i ∈ su2)
    (i : Fin 2) :
    (Matrix.trace (freeCocycle ρ X (of i) * (ρ (of i)).1)).re =
      -2 * ∑ t, su2Coord (X i) t * su2Coord (ρ (of i)).1 t := by
  rw [re_trace_cocycle_of ρ (freeCocycle_mem_cocycles ρ hX), freeCocycle_of]

/-- The derivative of the trace function of the product of the two generators along the crossed
homomorphism with prescribed values on the generators, in coordinates. -/
theorem re_trace_freeCocycle_mul {X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ i, X i ∈ su2) :
    (Matrix.trace (freeCocycle ρ X (of 0 * of 1) * (ρ (of 0 * of 1)).1)).re =
      -2 * (∑ t, su2Coord (X 0) t * su2Coord (ρ (of 0) * ρ (of 1)).1 t +
        ∑ t, su2Coord (X 1) t * su2Coord (ρ (of 1) * ρ (of 0)).1 t) := by
  rw [re_trace_cocycle_mul ρ (freeCocycle_mem_cocycles ρ hX), freeCocycle_of, freeCocycle_of]

/-- For a representation `ρ` of the free group on `a`, `b` in `SU(2)` with `ρ a` and `ρ b` not
commuting there are three crossed homomorphisms along which the derivatives of the trace functions
of `a`, `b`, `a b` form a matrix of negative determinant; for the trace functions of `b`, `a`,
`a b`, in this order, the determinant is positive. -/
theorem exists_cocycles_det_trace (hρ : ρ (of 0) * ρ (of 1) ≠ ρ (of 1) * ρ (of 0)) :
    ∃ f : Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ, (∀ j, f j ∈ cocycles ρ) ∧
      (Matrix.of fun i j : Fin 3 =>
        (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
          (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re).det < 0 ∧
      0 < (Matrix.of fun i j : Fin 3 =>
        (Matrix.trace (f j (![of 1, of 0, of 0 * of 1] i) *
          (ρ (![of 1, of 0, of 0 * of 1] i)).1)).re).det := by
  have hκ := cross_sq_pos hρ
  obtain ⟨α, hα⟩ : ∃ α : Fin 3 → ℝ, su2Coord (ρ (of 0)).1 = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin 3 → ℝ, su2Coord (ρ (of 1)).1 = β := ⟨_, rfl⟩
  rw [hα, hβ] at hκ
  obtain ⟨X₀, h00, h01⟩ : ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      X 0 = su2Mat (α 0) (α 1) (α 2) ∧ X 1 = 0 := ⟨![_, _], rfl, rfl⟩
  obtain ⟨X₁, h10, h11⟩ : ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      X 0 = 0 ∧ X 1 = su2Mat (β 0) (β 1) (β 2) := ⟨![_, _], rfl, rfl⟩
  obtain ⟨X₂, h20, h21⟩ : ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      X 0 = su2Mat (α 1 * β 2 - α 2 * β 1) (α 2 * β 0 - α 0 * β 2) (α 0 * β 1 - α 1 * β 0) ∧
        X 1 = 0 := ⟨![_, _], rfl, rfl⟩
  have hX₀ : ∀ i, X₀ i ∈ su2 := by
    intro i
    fin_cases i
    · exact h00 ▸ su2Mat_mem _ _ _
    · exact h01 ▸ su2.zero_mem
  have hX₁ : ∀ i, X₁ i ∈ su2 := by
    intro i
    fin_cases i
    · exact h10 ▸ su2.zero_mem
    · exact h11 ▸ su2Mat_mem _ _ _
  have hX₂ : ∀ i, X₂ i ∈ su2 := by
    intro i
    fin_cases i
    · exact h20 ▸ su2Mat_mem _ _ _
    · exact h21 ▸ su2.zero_mem
  have h0 : su2Coord (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext t
    fin_cases t <;> simp [su2Coord]
  have hprod : 0 < (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) := by
    nlinarith [sq_nonneg (α 0 * β 0 + α 1 * β 1 + α 2 * β 2)]
  have hpos := mul_pos hprod hκ
  refine ⟨![freeCocycle ρ X₀, freeCocycle ρ X₁, freeCocycle ρ X₂], fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · exact freeCocycle_mem_cocycles ρ hX₀
    · exact freeCocycle_mem_cocycles ρ hX₁
    · exact freeCocycle_mem_cocycles ρ hX₂
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, re_trace_freeCocycle_of ρ hX₀,
      re_trace_freeCocycle_of ρ hX₁, re_trace_freeCocycle_of ρ hX₂,
      re_trace_freeCocycle_mul ρ hX₀, re_trace_freeCocycle_mul ρ hX₁,
      re_trace_freeCocycle_mul ρ hX₂, h00, h01, h10, h11, h20, h21, su2Coord_su2Mat, h0, hα, hβ,
      su2Coord_mul, Fin.sum_univ_three, Pi.zero_apply]
    nlinarith [hpos]
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, re_trace_freeCocycle_of ρ hX₀,
      re_trace_freeCocycle_of ρ hX₁, re_trace_freeCocycle_of ρ hX₂,
      re_trace_freeCocycle_mul ρ hX₀, re_trace_freeCocycle_mul ρ hX₁,
      re_trace_freeCocycle_mul ρ hX₂, h00, h01, h10, h11, h20, h21, su2Coord_su2Mat, h0, hα, hβ,
      su2Coord_mul, Fin.sum_univ_three, Pi.zero_apply]
    nlinarith [hpos]

end Frame

section Deformation

open Complex

/-- The normalising factor `1 / √(1 + t² κ)`. -/
noncomputable def curveFactor (κ t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2 * κ))⁻¹

theorem curveFactor_zero (κ : ℝ) : curveFactor κ 0 = 1 := by
  simp [curveFactor]

theorem curveFactor_sq_mul {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    curveFactor κ t ^ 2 * (1 + t ^ 2 * κ) = 1 := by
  have h : 0 < 1 + t ^ 2 * κ := by positivity
  rw [curveFactor, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem hasDerivAt_curveFactor (κ : ℝ) : HasDerivAt (curveFactor κ) 0 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * κ) 0 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const κ).const_add 1
    simpa using this
  have h2 := h1.sqrt (by simp)
  have h3 : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * κ))⁻¹) _ 0 := h2.inv (by simp)
  exact h3.congr_deriv (by simp)

/-- The curve `t ↦ (1 + t X) / √(1 + t² det X)` in `SU(2)`, for the matrix `X` of `su(2)` with
coordinates `x`: it passes through `1` at `t = 0` with velocity `X`. -/
noncomputable def su2Curve (x : Fin 3 → ℝ) (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  su2Mk ((curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) t : ℂ) * (1 + (t : ℂ) * ((x 0 : ℂ) * I)))
    ((curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) t : ℂ) * ((t : ℂ) * ((x 1 : ℂ) + (x 2 : ℂ) * I)))
    (by
      have h := curveFactor_sq_mul (κ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) (by positivity) t
      rw [← Complex.ofReal_add, ← Complex.ofReal_one]
      refine congrArg _ ?_
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
      linear_combination h)

theorem su2Curve_coe (x : Fin 3 → ℝ) (t : ℝ) :
    (su2Curve x t).1 = (curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) t : ℂ) •
      (1 + (t : ℂ) • su2Mat (x 0) (x 1) (x 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Curve, su2Mk, su2Mat]
  all_goals ring

theorem su2Curve_zero (x : Fin 3 → ℝ) : su2Curve x 0 = 1 := by
  apply Subtype.ext
  rw [su2Curve_coe, curveFactor_zero]
  simp

/-- The entries of the curve `su2Curve x` have, at `t = 0`, the entries of the matrix of `su(2)`
with coordinates `x` as derivatives. -/
theorem hasDerivAt_su2Curve (x : Fin 3 → ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => (su2Curve x t).1 i j) (su2Mat (x 0) (x 1) (x 2) i j) 0 := by
  have hs : HasDerivAt (fun t : ℝ => ((curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) t : ℝ) : ℂ))
      ((0 : ℝ) : ℂ) 0 := (hasDerivAt_curveFactor _).ofReal_comp
  have ht : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      (t : ℂ) * su2Mat (x 0) (x 1) (x 2) i j) (su2Mat (x 0) (x 1) (x 2) i j) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
      (su2Mat (x 0) (x 1) (x 2) i j)).const_add ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
    simpa using h
  have h := hs.mul ht
  have hfun : (fun t => (su2Curve x t).1 i j) = fun t : ℝ =>
      ((curveFactor (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) t : ℝ) : ℂ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + (t : ℂ) * su2Mat (x 0) (x 1) (x 2) i j) := by
    funext t
    rw [su2Curve_coe]
    simp [Matrix.smul_apply, Matrix.add_apply]
  rw [hfun]
  refine h.congr_deriv ?_
  simp [curveFactor_zero]

/-- Product rule for the entries of a product of two curves in `SU(2)`. -/
theorem hasDerivAt_mul_apply {g h : ℝ → specialUnitaryGroup (Fin 2) ℂ}
    {D E : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : ∀ i j, HasDerivAt (fun t => (g t).1 i j) (D i j) 0)
    (hh : ∀ i j, HasDerivAt (fun t => (h t).1 i j) (E i j) 0) (i j : Fin 2) :
    HasDerivAt (fun t => (g t * h t).1 i j) ((D * (h 0).1 + (g 0).1 * E) i j) 0 := by
  have h1 := ((hg i 0).mul (hh 0 j)).add ((hg i 1).mul (hh 1 j))
  have hfun : (fun t => (g t * h t).1 i j) = fun t =>
      (g t).1 i 0 * (h t).1 0 j + (g t).1 i 1 * (h t).1 1 j := by
    funext t
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  refine h1.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The entries of the inverse of a curve in `SU(2)` have the entries of the conjugate transpose
of the derivative as derivatives. -/
theorem hasDerivAt_inv_apply {g : ℝ → specialUnitaryGroup (Fin 2) ℂ}
    {D : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : ∀ i j, HasDerivAt (fun t => (g t).1 i j) (D i j) 0) (i j : Fin 2) :
    HasDerivAt (fun t => ((g t)⁻¹).1 i j) (star D i j) 0 :=
  (hg j i).star

variable {ι : Type*} (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ)

/-- The deformation of a representation `ρ` of a free group in the direction of a function `f`
with values in `su(2)`: at time `t` the generator `i` is sent to the product of the curve
through `1` with velocity `f i` and of `ρ i`. -/
noncomputable def deform (f : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ :=
  FreeGroup.lift fun i => su2Curve (su2Coord (f (FreeGroup.of i))) t * ρ (FreeGroup.of i)

/-- At time `0` the deformation is the given representation. -/
theorem deform_zero (f : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ) : deform ρ f 0 = ρ := by
  ext i
  simp [deform, su2Curve_zero]

variable {ρ}

/-- The deformation of `ρ` in the direction of a crossed homomorphism `f` has velocity `f`: for
every element `w`, the entries of the image of `w` have the entries of `f w * ρ w` as derivatives
at `t = 0`. -/
theorem hasDerivAt_deform {f : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ)
    (w : FreeGroup ι) (i j : Fin 2) :
    HasDerivAt (fun t => (deform ρ f t w).1 i j) ((f w * (ρ w).1) i j) 0 := by
  induction w using FreeGroup.induction_on generalizing i j with
  | C1 =>
    rw [cocycle_one _ hf, zero_mul]
    simpa using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  | of a =>
    have h := hasDerivAt_mul_apply (g := fun t => su2Curve (su2Coord (f (FreeGroup.of a))) t)
      (h := fun _ => ρ (FreeGroup.of a)) (E := 0) (hasDerivAt_su2Curve _)
      (fun i j => by simpa using hasDerivAt_const (0 : ℝ) ((ρ (FreeGroup.of a)).1 i j)) i j
    have hfun : (fun t => (deform ρ f t (FreeGroup.of a)).1 i j) = fun t =>
        (su2Curve (su2Coord (f (FreeGroup.of a))) t * ρ (FreeGroup.of a)).1 i j := by
      funext t
      simp [deform]
    rw [hfun]
    refine h.congr_deriv ?_
    rw [su2Mat_su2Coord (hf.1 _)]
    simp
  | inv_of a ih =>
    have h := hasDerivAt_inv_apply ih i j
    have hfun : (fun t => (deform ρ f t (FreeGroup.of a)⁻¹).1 i j) = fun t =>
        ((deform ρ f t (FreeGroup.of a))⁻¹).1 i j := by
      funext t
      rw [map_inv]
    rw [hfun]
    refine h.congr_deriv ?_
    have h1 : star (f (FreeGroup.of a) * (ρ (FreeGroup.of a)).1) =
        f (FreeGroup.of a)⁻¹ * (ρ (FreeGroup.of a)⁻¹).1 := by
      have h2 : star (f (FreeGroup.of a)) = -f (FreeGroup.of a) := (hf.1 _).1
      rw [cocycle_inv ρ hf.2, neg_mul, mul_assoc, coe_inv_mul_self, mul_one, map_inv, star_mul,
        h2, mul_neg, coe_inv_su2]
    rw [h1]
  | mul v w hv hw =>
    have h := hasDerivAt_mul_apply hv hw i j
    have hfun : (fun t => (deform ρ f t (v * w)).1 i j) = fun t =>
        (deform ρ f t v * deform ρ f t w).1 i j := by
      funext t
      rw [map_mul]
    rw [hfun]
    refine h.congr_deriv ?_
    rw [deform_zero, hf.2 v w, map_mul, Submonoid.coe_mul]
    refine congrFun (congrFun ?_ i) j
    have hinv := coe_inv_mul_self (ρ v)
    calc f v * (ρ v).1 * (ρ w).1 + (ρ v).1 * (f w * (ρ w).1)
        = f v * ((ρ v).1 * (ρ w).1) +
            (ρ v).1 * f w * ((ρ v)⁻¹.1 * (ρ v).1) * (ρ w).1 := by
          rw [hinv]
          simp only [mul_assoc, mul_one]
      _ = (f v + (ρ v).1 * f w * (ρ v)⁻¹.1) * ((ρ v).1 * (ρ w).1) := by
          simp only [mul_assoc, add_mul]

/-- Along the deformation of `ρ` in the direction of a crossed homomorphism `f`, the trace of the
image of `w` has the derivative `re tr (f w * ρ w)` at `t = 0`. -/
theorem hasDerivAt_re_trace_deform {f : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) (w : FreeGroup ι) :
    HasDerivAt (fun t => (Matrix.trace (deform ρ f t w).1).re)
      (Matrix.trace (f w * (ρ w).1)).re 0 := by
  have h := (hasDerivAt_deform hf w 0 0).add (hasDerivAt_deform hf w 1 1)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hfun : (fun t => (Matrix.trace (deform ρ f t w).1).re) =
      (⇑Complex.reCLM ∘ fun t => (deform ρ f t w).1 0 0 + (deform ρ f t w).1 1 1) := by
    funext t
    simp [Matrix.trace_fin_two]
  rw [hfun]
  refine h2.congr_deriv ?_
  simp [Matrix.trace_fin_two]

end Deformation

section ChainRule

variable {ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ}

/-- **Chain rule for trace functions** of the free group on `a`, `b`.  If the trace of the image
of `w` is the polynomial `P` in the traces of the images of `a`, `b`, `a b`, then the derivative
of the trace function of `w` along a crossed homomorphism `f` at `ρ` is the derivative of `P` at
the trace triple of `ρ`, applied to the derivatives of the trace functions of `a`, `b`, `a b`
along `f`. -/
theorem re_trace_cocycle_eq_sum_fderiv {f : FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) (w : FreeGroup (Fin 2)) {P : MvPolynomial (Fin 3) ℤ}
    (hP : ∀ σ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
      (Matrix.trace (σ w).1).re = MvPolynomial.aeval (fun i => traceTriple σ i) P) :
    (Matrix.trace (f w * (ρ w).1)).re =
      ∑ l : Fin 3,
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => MvPolynomial.aeval (fun i => p i) P)
          (traceTriple ρ) (EuclideanSpace.single l 1) *
        (Matrix.trace (f (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] l) *
          (ρ (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] l)).1)).re := by
  set c : Fin 3 → FreeGroup (Fin 2) :=
    ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] with hc
  set v : Fin 3 → ℝ := fun l => (Matrix.trace (f (c l) * (ρ (c l)).1)).re with hv
  have htriple : ∀ σ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
      traceTriple σ = WithLp.toLp 2 fun l => (Matrix.trace (σ (c l)).1).re := by
    intro σ
    refine congrArg (WithLp.toLp 2) (funext fun l => ?_)
    fin_cases l <;> rfl
  have hcurve : HasDerivAt (fun t => traceTriple (deform ρ f t)) (WithLp.toLp 2 v) 0 := by
    have h1 : HasDerivAt (fun t => fun l : Fin 3 => (Matrix.trace (deform ρ f t (c l)).1).re)
        v 0 := hasDerivAt_pi.2 fun l => hasDerivAt_re_trace_deform hf (c l)
    have h2 := (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have hfun : (fun t => traceTriple (deform ρ f t)) =
        (⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘
          fun t => fun l : Fin 3 => (Matrix.trace (deform ρ f t (c l)).1).re) := by
      funext t
      exact htriple _
    rw [hfun]
    exact h2
  have hg : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => MvPolynomial.aeval (fun i => p i) P)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => MvPolynomial.aeval (fun i => p i) P)
        (traceTriple ρ)) (traceTriple (deform ρ f 0)) := by
    rw [deform_zero]
    exact (((contDiff_aeval_euclideanSpace P).differentiable (by simp)) _).hasFDerivAt
  have h1 := hg.comp_hasDerivAt (0 : ℝ) hcurve
  have h2 := hasDerivAt_re_trace_deform hf w
  have hfun : (fun t => (Matrix.trace (deform ρ f t w).1).re) =
      ((fun p : EuclideanSpace ℝ (Fin 3) => MvPolynomial.aeval (fun i => p i) P) ∘
        fun t => traceTriple (deform ρ f t)) := funext fun t => hP _
  rw [hfun] at h2
  rw [h2.unique h1]
  have hsum : WithLp.toLp 2 v = ∑ l : Fin 3, v l • EuclideanSpace.single l (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **Chain rule, determinants.**  Let the traces of the images of `γ 0`, `γ 1`, `γ 2` be the
polynomials `P 0`, `P 1`, `P 2` in the traces of the images of `a`, `b`, `a b`.  Then the
determinant of the derivatives of the trace functions of the `γ i` along three crossed
homomorphisms is the Jacobian determinant of the polynomial map `(P 0, P 1, P 2)` at the trace
triple of `ρ` times the determinant of the derivatives of the trace functions of `a`, `b`,
`a b`. -/
theorem det_re_trace_cocycle_eq {f : Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ j, f j ∈ cocycles ρ) (γ : Fin 3 → FreeGroup (Fin 2))
    {P : Fin 3 → MvPolynomial (Fin 3) ℤ}
    (hP : ∀ (i : Fin 3) (σ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ),
      (Matrix.trace (σ (γ i)).1).re = MvPolynomial.aeval (fun k => traceTriple σ k) (P i)) :
    (Matrix.of fun i j : Fin 3 => (Matrix.trace (f j (γ i) * (ρ (γ i)).1)).re).det =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun l =>
        fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
          (WithLp.toLp 2 fun i => MvPolynomial.aeval (fun k => p k) (P i) :
            EuclideanSpace ℝ (Fin 3)))
          (traceTriple ρ) (EuclideanSpace.single l 1)) *
      (Matrix.of fun l j : Fin 3 =>
        (Matrix.trace (f j (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] l) *
          (ρ (![FreeGroup.of 0, FreeGroup.of 1,
            FreeGroup.of 0 * FreeGroup.of 1] l)).1)).re).det := by
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    WithLp.toLp 2 fun i => MvPolynomial.aeval (fun k => p k) (P i) with hG
  have hGd : DifferentiableAt ℝ G (traceTriple ρ) :=
    differentiableAt_euclidean.2 fun i =>
      ((contDiff_aeval_euclideanSpace (P i)).differentiable (by simp)) _
  have hcomp : ∀ i l : Fin 3, fderiv ℝ G (traceTriple ρ) (EuclideanSpace.single l 1) i =
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => MvPolynomial.aeval (fun k => p k) (P i))
        (traceTriple ρ) (EuclideanSpace.single l 1) := by
    intro i l
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (traceTriple ρ)
      hGd.hasFDerivAt).fderiv
    have h2 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) ∘ G) =
        fun p : EuclideanSpace ℝ (Fin 3) => MvPolynomial.aeval (fun k => p k) (P i) := rfl
    rw [h2] at h1
    rw [h1]
    rfl
  have hT : (Matrix.of fun i j : Fin 3 => (Matrix.trace (f j (γ i) * (ρ (γ i)).1)).re) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix (fun l =>
        fderiv ℝ G (traceTriple ρ) (EuclideanSpace.single l 1)) *
      (Matrix.of fun l j : Fin 3 =>
        (Matrix.trace (f j (![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1] l) *
          (ρ (![FreeGroup.of 0, FreeGroup.of 1,
            FreeGroup.of 0 * FreeGroup.of 1] l)).1)).re) := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, re_trace_cocycle_eq_sum_fderiv (hf j) (γ i) (hP i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Module.Basis.toMatrix_apply, Matrix.of_apply, ← hcomp]
    simp
  rw [hT, Matrix.det_mul, Module.Basis.det_apply]

end ChainRule

section Bridge

open FreeGroup

variable (ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ)

/-- The frame determinant in the shape in which frames of presentations are written: the rows are
the three orbit directions followed by three crossed homomorphisms (and no normal vectors, there
being no relator), the columns are the coordinates of the values on the two generators. -/
theorem det_append_frame_freeGroup_two (hρ : ρ (of 0) * ρ (of 1) ≠ ρ (of 1) * ρ (of 0))
    {f : Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ)
    (h : 3 + (3 + 0 * 3) = 2 * 3)
    (ν : Fin 0 → Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of fun q s : Fin (2 * 3) =>
      su2Coord (Fin.append
        (fun e γ => ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e -
          (ρ γ).1 * ![su2Mat 1 0 0, su2Mat 0 1 0, su2Mat 0 0 1] e * (ρ γ)⁻¹.1)
        (Fin.append f fun q => ν (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
        (Fin.cast h.symm q) (of (finProdFinEquiv.symm s).1)) (finProdFinEquiv.symm s).2).det =
      -(Matrix.of fun i j : Fin 3 => (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
        (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re).det := by
  refine det_frame_freeGroup_two ρ hρ hf _ fun q i t => ?_
  rw [Matrix.of_apply, Equiv.symm_apply_apply]
  rcases q with e | j
  · have h1 : Fin.cast h.symm (frameIndex (Sum.inl e)) = Fin.castAdd (3 + 0 * 3) e := Fin.ext rfl
    rw [h1, Fin.append_left]
    rfl
  · have h1 : Fin.cast h.symm (frameIndex (Sum.inr j)) =
        Fin.natAdd 3 (Fin.castAdd (0 * 3) j) := Fin.ext rfl
    rw [h1, Fin.append_right, Fin.append_left]
    rfl

/-- There is a representation of the free group on `a`, `b` in `SU(2)` for which the images of
`a` and `b` do not commute. -/
theorem exists_not_commute_freeGroup_two :
    ∃ ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
      ρ (of 0) * ρ (of 1) ≠ ρ (of 1) * ρ (of 0) := by
  refine ⟨FreeGroup.lift ![su2Mk Complex.I 0 (by simp), su2Mk 0 1 (by simp)], fun h => ?_⟩
  have h1 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
  simp [su2Mk] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- For a representation `ρ` of the free group on `a`, `b` in `SU(2)` with `ρ a` and `ρ b` not
commuting there are three crossed homomorphisms along which the derivatives of the trace functions
of `a`, `b`, `a b` form a matrix of positive determinant. -/
theorem exists_cocycles_det_trace_pos (hρ : ρ (of 0) * ρ (of 1) ≠ ρ (of 1) * ρ (of 0)) :
    ∃ f : Fin 3 → FreeGroup (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ, (∀ j, f j ∈ cocycles ρ) ∧
      0 < (Matrix.of fun i j : Fin 3 =>
        (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
          (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re).det := by
  obtain ⟨f, hf, hneg, -⟩ := exists_cocycles_det_trace ρ hρ
  refine ⟨f ∘ Equiv.swap 0 1, fun j => hf _, ?_⟩
  have h1 : (Matrix.of fun i j : Fin 3 =>
      (Matrix.trace ((f ∘ Equiv.swap 0 1) j (![of 0, of 1, of 0 * of 1] i) *
        (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re) =
      (Matrix.of fun i j : Fin 3 =>
        (Matrix.trace (f j (![of 0, of 1, of 0 * of 1] i) *
          (ρ (![of 0, of 1, of 0 * of 1] i)).1)).re).submatrix id (Equiv.swap 0 1) := rfl
  rw [h1, Matrix.det_permute']
  simp only [Equiv.Perm.sign_swap', show (0 : Fin 3) ≠ 1 by decide, if_false, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  linarith

end Bridge

end SU2Rep
