import Canon.Other.Proofs.Category.GradedProjective.Shift
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct sums of graded projective modules

The category of finitely generated graded projective modules has binary biproducts: the shifts are
listed together and the idempotent is block diagonal.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory Limits Matrix

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

/-- The direct sum of two modules. -/
@[reducible] def sumObj (X Y : GradedProjective 𝒜) : GradedProjective 𝒜 where
  index := X.index ⊕ Y.index
  deg := Sum.elim X.deg Y.deg
  idem := fromBlocks X.idem 0 0 Y.idem
  idem_mem := by
    rintro (i | i) (j | j)
    · exact X.idem_mem i j
    · exact zero_mem _
    · exact zero_mem _
    · exact Y.idem_mem i j
  idem_mul_idem := by simp [fromBlocks_multiply, X.idem_mul_idem, Y.idem_mul_idem]

variable [SetLike.GradedMonoid 𝒜]

/-- The direct sum with its inclusions and projections. -/
def sumBicone (X Y : GradedProjective 𝒜) : BinaryBicone X Y where
  pt := sumObj X Y
  fst := homMk (fromRows X.idem 0)
    (by rintro (i | i) j; exacts [X.idem_mem i j, zero_mem _])
    (by
      show fromBlocks X.idem 0 0 Y.idem * fromRows X.idem 0 = _
      rw [fromBlocks_mul_fromRows]
      simp [X.idem_mul_idem])
    (by
      show fromRows X.idem (0 : Matrix Y.index X.index A) * X.idem = fromRows X.idem 0
      rw [fromRows_mul, X.idem_mul_idem, Matrix.zero_mul])
  snd := homMk (fromRows 0 Y.idem)
    (by rintro (i | i) j; exacts [zero_mem _, Y.idem_mem i j])
    (by
      show fromBlocks X.idem 0 0 Y.idem * fromRows 0 Y.idem = _
      rw [fromBlocks_mul_fromRows]
      simp [Y.idem_mul_idem])
    (by
      show fromRows (0 : Matrix X.index Y.index A) Y.idem * Y.idem = fromRows 0 Y.idem
      rw [fromRows_mul, Y.idem_mul_idem, Matrix.zero_mul])
  inl := homMk (fromCols X.idem 0)
    (by rintro i (j | j); exacts [X.idem_mem i j, zero_mem _])
    (by
      show X.idem * fromCols X.idem (0 : Matrix X.index Y.index A) = fromCols X.idem 0
      rw [mul_fromCols, X.idem_mul_idem, Matrix.mul_zero])
    (by
      show fromCols X.idem 0 * fromBlocks X.idem 0 0 Y.idem = _
      rw [fromCols_mul_fromBlocks]
      simp [X.idem_mul_idem])
  inr := homMk (fromCols 0 Y.idem)
    (by rintro i (j | j); exacts [zero_mem _, Y.idem_mem i j])
    (by
      show Y.idem * fromCols (0 : Matrix Y.index X.index A) Y.idem = fromCols 0 Y.idem
      rw [mul_fromCols, Y.idem_mul_idem, Matrix.mul_zero])
    (by
      show fromCols 0 Y.idem * fromBlocks X.idem 0 0 Y.idem = _
      rw [fromCols_mul_fromBlocks]
      simp [Y.idem_mul_idem])
  inl_fst := hom_ext (by
    show fromCols X.idem 0 * fromRows X.idem (0 : Matrix Y.index X.index A) = X.idem
    simp [fromCols_mul_fromRows, X.idem_mul_idem])
  inl_snd := hom_ext (by
    show fromCols X.idem 0 * fromRows 0 Y.idem = (0 : Matrix X.index Y.index A)
    simp [fromCols_mul_fromRows])
  inr_fst := hom_ext (by
    show fromCols 0 Y.idem * fromRows X.idem 0 = (0 : Matrix Y.index X.index A)
    simp [fromCols_mul_fromRows])
  inr_snd := hom_ext (by
    show fromCols (0 : Matrix Y.index X.index A) Y.idem * fromRows 0 Y.idem = Y.idem
    simp [fromCols_mul_fromRows, Y.idem_mul_idem])

omit [SetLike.GradedMonoid 𝒜] in
lemma fromRows_mul_fromCols_add (X Y : GradedProjective 𝒜) :
    fromRows X.idem (0 : Matrix Y.index X.index A) *
          fromCols X.idem (0 : Matrix X.index Y.index A) +
        fromRows (0 : Matrix X.index Y.index A) Y.idem *
          fromCols (0 : Matrix Y.index X.index A) Y.idem =
      fromBlocks X.idem 0 0 Y.idem := by
  rw [fromRows_mul, fromRows_mul]
  ext (i | i) (j | j) <;> simp [mul_fromCols, X.idem_mul_idem, Y.idem_mul_idem]

instance : HasBinaryBiproducts (GradedProjective 𝒜) where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (sumBicone X Y) (hom_ext (fromRows_mul_fromCols_add X Y))

end Canon.GradedProjective

end
