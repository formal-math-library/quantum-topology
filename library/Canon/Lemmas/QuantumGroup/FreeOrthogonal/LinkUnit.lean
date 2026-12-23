import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Link

/-!
# Links of the trivial object

The trivial object is presented in the tensor power with no factor.  The renumberings
`1 * m = m` and `m * 1 = m` are related matrices for the corresponding tensor products of links.
-/

namespace FreeOrth

open Matrix

variable {n n' k m m' : ℕ}

/-- The presentation of the trivial object in the tensor power with no factor. -/
def unitFrame (n : ℕ) : Matrix (Fin 0 → Fin n) (Fin 1) ℂ :=
  Matrix.of fun _ _ => 1

/-- The frame of the trivial object is an isometry. -/
@[simp]
theorem unitFrame_isometry : (unitFrame n)ᴴ * unitFrame n = 1 := by
  ext i j
  simp [unitFrame, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]

/-- The frame of the trivial object is onto. -/
@[simp]
theorem unitFrame_mul_conjTranspose : unitFrame n * (unitFrame n)ᴴ = 1 := by
  ext i j
  simp [unitFrame, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]

/-- Renumbering the columns of a tensor with the trivial frame on the left. -/
theorem mul_castMat_one_left (A : Matrix (Fin k → Fin n) (Fin m) ℂ) :
    A * castMat (R := ℂ) (Nat.one_mul m) =
      (kronM (unitFrame n) A).submatrix (fun I i => I (Fin.cast (Nat.zero_add k) i)) id := by
  ext I y
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective y
  have e : Fin.cast (Nat.one_mul m) (finProdFinEquiv (i, x)) = x := by
    ext
    simp [finProdFinEquiv_apply_val]
  simp only [mul_castMat_apply, e, submatrix_apply, id_eq, kronM_apply, unitFrame,
    Matrix.of_apply, one_mul]
  congr 1
  funext q
  congr 1
  ext
  simp

/-- Renumbering the columns of a tensor with the trivial frame on the right. -/
theorem mul_castMat_one_right (A : Matrix (Fin k → Fin n) (Fin m) ℂ) :
    A * castMat (R := ℂ) (Nat.mul_one m) = kronM A (unitFrame n) := by
  ext I y
  obtain ⟨⟨x, i⟩, rfl⟩ := finProdFinEquiv.surjective y
  have e : Fin.cast (Nat.mul_one m) (finProdFinEquiv (x, i)) = x := by
    ext
    simp [finProdFinEquiv_apply_val]
  simp only [mul_castMat_apply, e, kronM_apply, unitFrame, Matrix.of_apply, mul_one]
  rfl

namespace Link

variable (D : CupData n) (D' : CupData n')

/-- The link of the trivial objects. -/
def unit : Link D D' 1 1 where
  index := Unit
  len _ := 0
  left _ := unitFrame n
  right _ := unitFrame n'
  left_isometry := by simp
  right_isometry := by simp
  pair _ _ := by simpa using TLPair.one (D := D) (D' := D') 0

variable {D D'}

/-- The left unit renumberings are related. -/
theorem Rel.leftUnit (P : Link D D' m m') :
    ((Link.unit D D').tensor P).Rel P (castMat (R := ℂ) (Nat.one_mul m))
      (castMat (R := ℂ) (Nat.one_mul m')) := by
  rintro a ⟨u, b⟩
  have h := (((Link.unit D D').pair u u).tensor (P.pair a b)).cast rfl (Nat.zero_add (P.len a))
  simp only [← kronM_mul_conjTranspose] at h
  change TLPair D D' (P.left a * (castMat (R := ℂ) (Nat.one_mul m)) *
      (kronM (unitFrame n) (P.left b))ᴴ)
    (P.right a * (castMat (R := ℂ) (Nat.one_mul m')) * (kronM (unitFrame n') (P.right b))ᴴ)
  rw [mul_castMat_one_left, mul_castMat_one_left]
  exact h

/-- The right unit renumberings are related. -/
theorem Rel.rightUnit (P : Link D D' m m') :
    (P.tensor (Link.unit D D')).Rel P (castMat (R := ℂ) (Nat.mul_one m))
      (castMat (R := ℂ) (Nat.mul_one m')) := by
  rintro a ⟨b, u⟩
  have h := (P.pair a b).tensor ((Link.unit D D').pair u u)
  simp only [← kronM_mul_conjTranspose] at h
  change TLPair D D' (P.left a * (castMat (R := ℂ) (Nat.mul_one m)) *
      (kronM (P.left b) (unitFrame n))ᴴ)
    (P.right a * (castMat (R := ℂ) (Nat.mul_one m')) * (kronM (P.right b) (unitFrame n'))ᴴ)
  rw [mul_castMat_one_right, mul_castMat_one_right]
  exact h

end Link

end FreeOrth
