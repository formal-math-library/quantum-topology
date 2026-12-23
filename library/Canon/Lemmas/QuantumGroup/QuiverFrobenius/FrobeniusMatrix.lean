/-
The matrices of the Frobenius embedding of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Subquiver

/-!
# The images of the coordinate functions

For an arrow between different vertices they are `(q - q⁻¹)^ℓ x^ℓ` and `∂^ℓ`; for a loop the
images in `D_q(Mat(Q, d))°` of a given matrix over the reflection algebra, by `A` and by `D`.

* `QuantumGroup.QuiverFrobenius.loopHomLeft`, `loopHomRight`: the reflection algebra mapped by
  the two matrices of a loop.
* `QuantumGroup.QuiverFrobenius.frobMatrix`: the images.
* `QuantumGroup.QuiverFrobenius.map_frobMatrix`: they are natural in sets of arrows.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)

/-- The matrix `A` of a loop in `D_q(Mat(Q, d))°`. -/
def loopLeft (e : Q.I₁) (h : Q.s e = Q.t e) :
    Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
  (LocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)).submatrix id (Fin.cast (congrArg d h))

/-- The matrix `D` of a loop in `D_q(Mat(Q, d))°`. -/
def loopRight (e : Q.I₁) (h : Q.s e = Q.t e) :
    Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
  (LocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)).submatrix (Fin.cast (congrArg d h)) id

/-- The inverse of `D` at the source of a loop. -/
def loopRightInv (e : Q.I₁) (h : Q.s e = Q.t e) :
    Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
  (genTargetInv q Q d e).submatrix (Fin.cast (congrArg d h)) (Fin.cast (congrArg d h))

variable {q Q d}

theorem isLoopPair_loop (e : Q.I₁) (h : Q.s e = Q.t e) :
    IsLoopPair q (loopLeft q Q d e h) (loopRight q Q d e h) :=
  (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).loop e h

theorem loopLeft_mul (e : Q.I₁) (h : Q.s e = Q.t e) :
    loopLeft q Q d e h * genSourceInv q Q d e = 1 := by
  have e' := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).source_mul e
  rwa [sourceFactor, dif_pos h] at e'

theorem mul_loopLeft (e : Q.I₁) (h : Q.s e = Q.t e) :
    genSourceInv q Q d e * loopLeft q Q d e h = 1 := by
  have e' := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).mul_source e
  rwa [sourceFactor, dif_pos h] at e'

theorem submatrix_cast_mul {B : Type*} [Ring B] {a b : ℕ} (h : a = b)
    (X Y : Matrix (Fin b) (Fin b) B) :
    (X * Y).submatrix (Fin.cast h) (Fin.cast h) =
      X.submatrix (Fin.cast h) (Fin.cast h) * Y.submatrix (Fin.cast h) (Fin.cast h) := by
  subst h; rfl

theorem submatrix_cast_one {B : Type*} [Ring B] {a b : ℕ} (h : a = b) :
    (1 : Matrix (Fin b) (Fin b) B).submatrix (Fin.cast h) (Fin.cast h) = 1 := by
  subst h; rfl

theorem loopRight_mul (e : Q.I₁) (h : Q.s e = Q.t e) :
    loopRight q Q d e h * loopRightInv q Q d e h = 1 := by
  have e' := congrArg (fun M => M.submatrix (Fin.cast (congrArg d h)) (Fin.cast (congrArg d h)))
    ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).target_mul e)
  simp only [targetFactor, dif_pos h, submatrix_cast_mul, submatrix_cast_one] at e'
  exact e'

theorem mul_loopRight (e : Q.I₁) (h : Q.s e = Q.t e) :
    loopRightInv q Q d e h * loopRight q Q d e h = 1 := by
  have e' := congrArg (fun M => M.submatrix (Fin.cast (congrArg d h)) (Fin.cast (congrArg d h)))
    ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).mul_target e)
  simp only [targetFactor, dif_pos h, submatrix_cast_mul, submatrix_cast_one] at e'
  exact e'

variable (q Q d)

/-- The reflection algebra mapped by the matrix `A` of a loop. -/
def loopHomLeft (e : Q.I₁) (h : Q.s e = Q.t e) :
    ReflectionAlgebra q (d (Q.s e)) →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d :=
  reflectionLift (loopLeft q Q d e h) (genSourceInv q Q d e) (isLoopPair_loop e h).aa
    (loopLeft_mul e h) (mul_loopLeft e h)

/-- The reflection algebra mapped by the matrix `D` of a loop. -/
def loopHomRight (e : Q.I₁) (h : Q.s e = Q.t e) :
    ReflectionAlgebra q (d (Q.s e)) →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d :=
  reflectionLift (loopRight q Q d e h) (loopRightInv q Q d e h) (isLoopPair_loop e h).dd
    (loopRight_mul e h) (mul_loopRight e h)

/-- The images of the coordinate functions: `ℓ`-th powers for arrows between different vertices,
and the matrix `C` over the reflection algebra for loops. -/
def frobMatrix (ℓ : ℕ) (C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)) :
    Q.MatrixFamily d (LocalizedQuantumQuiverAlgebra q Q d)
  | .inl e => if h : Q.s e = Q.t e then
      ((C (d (Q.s e))).map (loopHomLeft q Q d e h)).submatrix id (Fin.cast (congrArg d h.symm))
    else Matrix.of fun i j =>
      ((q : k) - ↑q⁻¹) ^ ℓ • LocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ
  | .inr e => if h : Q.s e = Q.t e then
      ((C (d (Q.s e))).map (loopHomRight q Q d e h)).submatrix (Fin.cast (congrArg d h.symm)) id
    else Matrix.of fun i j => LocalizedQuantumQuiverAlgebra.gen q Q d (.inr e) i j ^ ℓ

variable {q Q d} {p : Q.I₁ → Prop}

theorem subquiverMap_comp_loopHomLeft (e : {e // p e}) (h : Q.s e = Q.t e) :
    (subquiverMap q Q d p).comp (loopHomLeft q (subquiver Q p) d e h) = loopHomLeft q Q d e.1 h := by
  refine reflectionAlgHom_ext fun i j => ?_
  rw [AlgHom.comp_apply, loopHomLeft, loopHomLeft]
  erw [reflectionLift_gen, reflectionLift_gen]
  exact subquiverMap_gen q Q d p (.inl e) i (Fin.cast (congrArg d h) j)

theorem subquiverMap_comp_loopHomRight (e : {e // p e}) (h : Q.s e = Q.t e) :
    (subquiverMap q Q d p).comp (loopHomRight q (subquiver Q p) d e h) =
      loopHomRight q Q d e.1 h := by
  refine reflectionAlgHom_ext fun i j => ?_
  rw [AlgHom.comp_apply, loopHomRight, loopHomRight]
  erw [reflectionLift_gen, reflectionLift_gen]
  exact subquiverMap_gen q Q d p (.inr e) (Fin.cast (congrArg d h) i) j

/-- The images are natural in sets of arrows. -/
theorem map_frobMatrix (ℓ : ℕ) (C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N))
    (x : (subquiver Q p).I₁ ⊕ (subquiver Q p).I₁)
    (i : Fin (d ((subquiver Q p).doubledSource x))) (j : Fin (d ((subquiver Q p).doubledTarget x))) :
    subquiverMap q Q d p (frobMatrix q (subquiver Q p) d ℓ C x i j) =
      restrictFamily p (frobMatrix q Q d ℓ C) x i j := by
  rcases x with e | e <;> simp only [frobMatrix, restrictFamily] <;> split_ifs with h
  · rw [← subquiverMap_comp_loopHomLeft e h]
    rfl
  · simp only [Matrix.of_apply, map_smul, map_pow, subquiverMap_gen]
    rfl
  · rw [← subquiverMap_comp_loopHomRight e h]
    rfl
  · simp only [Matrix.of_apply, map_pow, subquiverMap_gen]
    rfl

end QuantumGroup.QuiverFrobenius
