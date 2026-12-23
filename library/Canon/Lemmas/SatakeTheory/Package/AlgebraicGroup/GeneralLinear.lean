import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The general linear group of a free module of finite rank

Let `k` be a commutative ring and `V` a `k`-module with a basis `b` indexed by `Fin n`. For a
commutative `k`-algebra `R` the elements `1 ⊗ b i` form a basis of `R ⊗ V` over `R`, and the
matrix of an automorphism in this basis identifies `Aut_R (R ⊗ V)` with the group of invertible
`n × n` matrices over `R`. The identification commutes with base change along a map `R → S` of
`k`-algebras, which acts on matrices entry by entry.

The invertible `n × n` matrices over `R` are the `k`-algebra maps to `R` from the quotient of
the polynomial ring in the entries of two matrices `X` and `Y` by the entries of `XY - 1` and
`YX - 1`. Hence this quotient corepresents the general linear group of `V`
(`Module.GeneralLinearBasis.corep`), and the general linear group of every free module of finite
rank is an affine group scheme (`Module.GeneralLinearBasis.isCorepresentable`).

The homotheties of ratio `u ^ n` form a morphism from the multiplicative group to the general
linear group, its action of weight `n` on `V` (`Module.GeneralLinearBasis.weightHom`).
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace SatakePackage.Module.GeneralLinearBasis

variable {k : Type u} [CommRing k] {n : ℕ}

variable (k n)

/-- The polynomial ring in the entries `x_{ij}` (`false`) and `y_{ij}` (`true`) of two
matrices. -/
abbrev EntryPoly : Type u := MvPolynomial (Bool × Fin n × Fin n) k

/-- The matrices `X = (x_{ij})` (for `false`) and `Y = (y_{ij})` (for `true`) of
indeterminates. -/
def genericMat (c : Bool) : Matrix (Fin n) (Fin n) (EntryPoly k n) :=
  Matrix.of fun i j => MvPolynomial.X (c, i, j)

/-- The entries of `XY - 1` and of `YX - 1`. -/
def relations : Set (EntryPoly k n) :=
  Set.range (fun ij : Fin n × Fin n =>
    (genericMat k n false * genericMat k n true - 1) ij.1 ij.2) ∪
  Set.range (fun ij : Fin n × Fin n =>
    (genericMat k n true * genericMat k n false - 1) ij.1 ij.2)

/-- The coordinate ring `k[x_{ij}, y_{ij}] / (XY - 1, YX - 1)` of the general linear group. -/
abbrev CoordRing : Type u := EntryPoly k n ⧸ Ideal.span (relations k n)

variable {k n}

/-- A map that kills the relations sends `X` and `Y` to matrices inverse to each other. -/
theorem genericMat_map_mul {Y : Type u} [CommRing Y] [Algebra k Y] (g : EntryPoly k n →ₐ[k] Y)
    (hg : ∀ r ∈ relations k n, g r = 0) (c : Bool) :
    (genericMat k n c).map g * (genericMat k n (!c)).map g = 1 := by
  have hc : ∀ i j, ((genericMat k n c * genericMat k n (!c) - 1) i j) ∈ relations k n := by
    intro i j
    cases c
    · exact Or.inl ⟨(i, j), rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have key : g.toRingHom.mapMatrix (genericMat k n c * genericMat k n (!c) - 1) = 0 := by
    ext i j
    exact hg _ (hc i j)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at key
  exact key

/-- Evaluation of the `x_{ij}` at the entries of an invertible matrix and of the `y_{ij}` at
the entries of its inverse. -/
def evalAt {Y : Type u} [CommRing Y] [Algebra k Y] (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    EntryPoly k n →ₐ[k] Y :=
  MvPolynomial.aeval fun x : Bool × Fin n × Fin n =>
    if x.1 then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) x.2.1 x.2.2
    else (U : Matrix (Fin n) (Fin n) Y) x.2.1 x.2.2

/-- Evaluation at `U` sends `X` to `U` and `Y` to the inverse of `U`. -/
theorem evalAt_genericMat {Y : Type u} [CommRing Y] [Algebra k Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) (c : Bool) :
    (evalAt U).toRingHom.mapMatrix (genericMat k n c) =
      if c then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) else U := by
  ext i j
  cases c <;> simp [evalAt, genericMat]

/-- Evaluation at an invertible matrix kills the relations. -/
theorem evalAt_relations {Y : Type u} [CommRing Y] [Algebra k Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) :
    Ideal.span (relations k n) ≤ RingHom.ker (evalAt (k := k) U).toRingHom := by
  rw [Ideal.span_le]
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · change (evalAt U).toRingHom ((genericMat k n false * genericMat k n true - 1) i j) = 0
    rw [show (evalAt U).toRingHom ((genericMat k n false * genericMat k n true - 1) i j) =
      ((evalAt U).toRingHom.mapMatrix (genericMat k n false * genericMat k n true - 1)) i j
        from rfl, map_sub, map_mul, map_one, evalAt_genericMat, evalAt_genericMat]
    simp
  · change (evalAt U).toRingHom ((genericMat k n true * genericMat k n false - 1) i j) = 0
    rw [show (evalAt U).toRingHom ((genericMat k n true * genericMat k n false - 1) i j) =
      ((evalAt U).toRingHom.mapMatrix (genericMat k n true * genericMat k n false - 1)) i j
        from rfl, map_sub, map_mul, map_one, evalAt_genericMat, evalAt_genericMat]
    simp

variable (k n) in
/-- The `k`-algebra maps from the coordinate ring to `Y` are the invertible `n × n` matrices
over `Y`: a map goes to the matrix of the images of the `x_{ij}`. -/
def points (Y : Type u) [CommRing Y] [Algebra k Y] :
    (CoordRing k n →ₐ[k] Y) ≃ (Matrix (Fin n) (Fin n) Y)ˣ where
  toFun f :=
    have hg : ∀ r ∈ relations k n, (f.comp (Ideal.Quotient.mkₐ k _)) r = 0 := fun r hr => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)]
    ⟨(genericMat k n false).map (f.comp (Ideal.Quotient.mkₐ k _)),
      (genericMat k n true).map (f.comp (Ideal.Quotient.mkₐ k _)),
      genericMat_map_mul _ hg false, genericMat_map_mul _ hg true⟩
  invFun U := Ideal.Quotient.liftₐ _ (evalAt U) fun r hr => evalAt_relations U hr
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨c, i, j⟩
    cases c
    · exact congrFun (congrFun (evalAt_genericMat _ false) i) j |>.trans (by simp [genericMat])
    · exact congrFun (congrFun (evalAt_genericMat _ true) i) j |>.trans (by simp [genericMat])
  right_inv U := by
    apply Units.ext
    exact evalAt_genericMat U false

/-- The algebra map of an invertible matrix `U` sends `x_{ij}` to the entry `U i j` and `y_{ij}`
to the entry of the inverse of `U`. -/
theorem points_symm_apply (Y : Type u) [CommRing Y] [Algebra k Y]
    (U : (Matrix (Fin n) (Fin n) Y)ˣ) (c : Bool) (i j : Fin n) :
    (points k n Y).symm U (Ideal.Quotient.mk _ (MvPolynomial.X (c, i, j))) =
      if c then ((U⁻¹ : (Matrix (Fin n) (Fin n) Y)ˣ) : Matrix _ _ Y) i j
      else (U : Matrix (Fin n) (Fin n) Y) i j := by
  change evalAt U (MvPolynomial.X (c, i, j)) = _
  simp [evalAt]

end SatakePackage.Module.GeneralLinearBasis
