/-
The Weil representation of SL(2, ℤ/3) over ℤ/7 and projective representations of level three.
-/
import Canon.Lemmas.ModularGroup.Presentation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# A projective representation of `SL(2, ℤ)` of level three

Over `ℤ/7` the element `2` is a primitive cube root of unity.  The matrices
`A = (2 ^ (x y))` and `B = diag (2 ^ (x ^ 2))`, indexed by `ℤ/3`, are the S- and T-matrix of
the pointed modular category of the quadratic form `x ↦ 2 ^ (x ^ 2)` on `ℤ/3`.  The pair
`(3 A, B)` comes from a linear representation of the finite group `SL(2, ℤ/3)`, the Weil
representation, written here by an explicit formula and checked on all pairs of elements.
Hence every projective representation of `SL(2, ℤ)` sending `S` and `T` to the classes of
`A` and `B` is trivial on the principal congruence subgroup `Γ(3)`.

* `ModularGroup.weilThreeMatrix`: the Weil representation of `SL(2, ℤ/3)` on `(ℤ/7)^(ℤ/3)`.
* `ModularGroup.Gamma_three_le_ker_of_weilThree`: the kernel contains `Γ(3)`.
-/

open Matrix MatrixGroups

namespace ModularGroup

/-- The matrix `(2 ^ (x y))` over `ℤ/7`, indexed by `ℤ/3`. -/
def weilThreeS : Matrix (ZMod 3) (ZMod 3) (ZMod 7) :=
  Matrix.of fun x y => 2 ^ (x * y).val

/-- The diagonal matrix `diag (2 ^ (x ^ 2))` over `ℤ/7`, indexed by `ℤ/3`. -/
def weilThreeT : Matrix (ZMod 3) (ZMod 3) (ZMod 7) :=
  Matrix.diagonal fun x => 2 ^ (x * x).val

/-- The two matrices satisfy the first relation of the modular group up to the scalar `5`. -/
theorem weilThreeS_mul_weilThreeT_pow_three :
    (weilThreeS * weilThreeT) ^ 3 = (5 : ZMod 7) • weilThreeS ^ 2 := by
  decide

/-- The fourth power of the first matrix is the scalar `2`. -/
theorem weilThreeS_pow_four : weilThreeS ^ 4 = (2 : ZMod 7) • (1 : Matrix _ _ (ZMod 7)) := by
  decide

/-- The third power of the second matrix is the identity. -/
theorem weilThreeT_pow_three : weilThreeT ^ 3 = 1 := by
  decide

/-- The Weil representation of `SL(2, ℤ/3)` on functions on `ℤ/3` with values in `ℤ/7`: for
`g = !![a, b; c, d]` with `c ≠ 0` the entry at `(x, y)` is `±3 · 2 ^ ((a x² + x y + d y²) / c)`,
and for `c = 0` the matrix is the monomial matrix of `x ↦ a x` with entries `± 2 ^ (a b x²)`. -/
def weilThreeMatrix (g : SL(2, ZMod 3)) : Matrix (ZMod 3) (ZMod 3) (ZMod 7) := fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then (if g 0 0 = 1 then 1 else 6) * 2 ^ (g 0 0 * g 0 1 * x * x).val else 0)
  else (if g 1 0 = 1 then 3 else 4) * 2 ^ ((g 0 0 * x * x + x * y + g 1 1 * y * y) * g 1 0).val

/-- The Weil representation sends the identity of `SL(2, ℤ/3)` to the identity matrix. -/
theorem weilThreeMatrix_one : weilThreeMatrix 1 = 1 := by
  decide

set_option maxRecDepth 100000 in
/-- The Weil representation is multiplicative. -/
theorem weilThreeMatrix_mul : ∀ g h : SL(2, ZMod 3),
    weilThreeMatrix (g * h) = weilThreeMatrix g * weilThreeMatrix h := by
  decide

/-- The Weil representation sends the reduction of `S` to `3 · (2 ^ (x y))`. -/
theorem weilThreeMatrix_map_S :
    weilThreeMatrix (SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) S) =
      (3 : ZMod 7) • weilThreeS := by
  decide

/-- The Weil representation sends the reduction of `T` to `diag (2 ^ (x ^ 2))`. -/
theorem weilThreeMatrix_map_T :
    weilThreeMatrix (SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) T) = weilThreeT := by
  decide

/-- The Weil representation relabelled along a bijection `e` of the index set with `ℤ/3`, as a
homomorphism to square matrices. -/
def weilThreeHom {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ ZMod 3) :
    SL(2, ZMod 3) →* Matrix I I (ZMod 7) where
  toFun g := (weilThreeMatrix g).submatrix e e
  map_one' := by rw [weilThreeMatrix_one, Matrix.submatrix_one_equiv]
  map_mul' g h := by rw [weilThreeMatrix_mul, Matrix.submatrix_mul_equiv]

/-- A projective representation of `SL(2, ℤ)` over `ℤ/7` that sends `S` to the class of
`(2 ^ (x y))` and `T` to the class of `diag (2 ^ (x ^ 2))`, the index set being identified with
`ℤ/3`, factors through `SL(2, ℤ/3)`: its kernel contains `Γ(3)`. -/
theorem Gamma_three_le_ker_of_weilThree {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ ZMod 3)
    (ρ : SL(2, ℤ) →* ProjGenLinGroup I (ZMod 7)) (A B : GL I (ZMod 7))
    (hA : (A : Matrix I I (ZMod 7)) = weilThreeS.submatrix e e)
    (hB : (B : Matrix I I (ZMod 7)) = weilThreeT.submatrix e e)
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B) :
    CongruenceSubgroup.Gamma 3 ≤ ρ.ker := by
  let W : SL(2, ZMod 3) →* GL I (ZMod 7) := (weilThreeHom e).toHomUnits
  let red : SL(2, ℤ) →* SL(2, ZMod 3) := SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
  have hWS : W (red S) =
      GeneralLinearGroup.scalar I (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) * A := by
    apply Units.ext
    show (weilThreeMatrix (red S)).submatrix e e = _
    rw [weilThreeMatrix_map_S, Units.val_mul, hA]
    ext i j
    simp [Matrix.smul_apply, GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.diagonal_apply]
  have hWT : W (red T) = B := by
    apply Units.ext
    show (weilThreeMatrix (red T)).submatrix e e = _
    rw [weilThreeMatrix_map_T, hB]
  have hρ : ρ = (ProjGenLinGroup.mk).comp (W.comp red) := by
    apply monoidHom_ext
    · rw [hS, MonoidHom.comp_apply, MonoidHom.comp_apply, hWS, map_mul,
        ProjGenLinGroup.mk_scalar, one_mul]
    · rw [hT, MonoidHom.comp_apply, MonoidHom.comp_apply, hWT]
  intro g hg
  rw [CongruenceSubgroup.Gamma_mem'] at hg
  rw [MonoidHom.mem_ker, hρ, MonoidHom.comp_apply, MonoidHom.comp_apply]
  have : red g = 1 := hg
  rw [this, map_one, map_one]

end ModularGroup
