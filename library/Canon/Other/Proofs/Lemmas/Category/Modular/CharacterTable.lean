import Canon.Other.Proofs.Category.Fusion.FPDim
import Canon.Other.Proofs.Lemmas.Category.BasedRing.FPDim
import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.Modular.Integrality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The character table of the fusion rules of a modular category

When the S-matrix is invertible its rows, divided by the dimensions, are all the characters of the
Grothendieck ring, with values in the algebraic closure of `ℚ` in the base field. The formal
codegree of the character at `X` is `dim C / d X ^ 2`: it is at least one in every complex
embedding, the inverses of the codegrees add up to one and the Frobenius–Perron dimension of the
category is the image of one of them.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

noncomputable section

namespace Canon

/-- As many distinct ring homomorphisms to a field as a basis of the ring has elements are all
ring homomorphisms to that field. -/
theorem exists_eq_of_injective_ringHom {ι A L : Type*} [Finite ι] [Ring A] [Field L]
    (b : Basis ι ℤ A) {f : ι → A →+* L} (hf : Function.Injective f) (g : A →+* L) :
    ∃ i, f i = g := by
  classical
  cases nonempty_fintype ι
  by_contra! h
  let F : Option ι → A →* L := fun o => o.elim (g : A →* L) fun i => (f i : A →* L)
  have hinj : Function.Injective F := by
    intro o o' he
    rcases o with _ | i <;> rcases o' with _ | j
    · rfl
    · exact (h j (RingHom.ext fun a => (DFunLike.congr_fun he a).symm)).elim
    · exact (h i (RingHom.ext fun a => DFunLike.congr_fun he a)).elim
    · exact congrArg some (hf (RingHom.ext fun a => DFunLike.congr_fun he a))
  have hli := (linearIndependent_monoidHom A L).comp F hinj
  have hv : LinearIndependent L fun o j => F o (b j) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 hli c ?_
    funext a
    let T : A →+ L := ∑ o, (AddMonoidHom.mulLeft (c o)).comp
      (o.elim (g : A →+ L) fun i => (f i : A →+ L))
    have hT : ∀ x, T x = ∑ o, c o * F o x := fun x => by
      simp only [T, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.coe_mulLeft]
      exact Finset.sum_congr rfl fun o _ => by cases o <;> rfl
    have h0 : T.toIntLinearMap = 0 := b.ext fun j => by
      have := congrFun hc j
      simpa [hT, Finset.sum_apply] using this
    simpa [hT, Finset.sum_apply] using LinearMap.congr_fun h0 a
  simpa using hv.fintype_card_le_finrank

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

open GrothendieckRing in
/-- The character of the fusion rules attached to a row of the S-matrix. -/
def sMatrixChar (X : SimpleClass C) : GrothendieckRing k C →+* k :=
  haveI := simple_unit k (C := C)
  let L : GrothendieckRing k C →ₗ[ℤ] k :=
    (basis k C).constr ℤ fun Y => sMatrix k C X Y / qdim k X.rep
  { toFun := L
    map_one' := by
      have h1 : basis k C (unitClass k C) = 1 := by
        rw [← classOf_rep k (unitClass k C), one_eq_classOf]
        exact classOf_congr k (nonempty_unitClass_iso (k := k)).some
      rw [← h1]
      exact ((basis k C).constr_basis ℤ _ _).trans (sMatrix_div_unitClass X)
    map_mul' := fun x y => by
      have key : ∀ Y Z, L (basis k C Y * basis k C Z) = L (basis k C Y) * L (basis k C Z) := by
        intro Y Z
        simp only [L, Module.Basis.constr_basis]
        rw [← sum_multiplicity_mul_sMatrix_div, Module.Basis.constr_apply_fintype]
        refine Finset.sum_congr (by ext; simp) fun W _ => ?_
        rw [Module.Basis.equivFun_apply, basis_mul_basis, repr_classOf, zsmul_eq_mul,
          Int.cast_natCast]
      rw [← (basis k C).sum_repr x, ← (basis k C).sum_repr y]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_zsmul, key]
    map_zero' := map_zero L
    map_add' := map_add L }

/-- The value at a class of the character of a row is the entry divided by the dimension. -/
theorem sMatrixChar_basis (X Y : SimpleClass C) :
    sMatrixChar X (GrothendieckRing.basis k C Y) = sMatrix k C X Y / qdim k X.rep :=
  (GrothendieckRing.basis k C).constr_basis ℤ _ _

variable [CharZero k]

/-- The values of the characters of the rows are algebraic numbers. -/
theorem sMatrixChar_mem_algebraicClosure (X : SimpleClass C) (a : GrothendieckRing k C) :
    sMatrixChar X a ∈ algebraicClosure ℚ k := by
  rw [← (GrothendieckRing.basis k C).sum_repr a, map_sum]
  refine sum_mem fun Y _ => ?_
  rw [map_zsmul, sMatrixChar_basis]
  exact zsmul_mem (mem_algebraicClosure_iff.2
    ((isIntegral_sMatrix_div (k := k) X Y).tower_top (A := ℚ)).isAlgebraic) _

/-- The character of a row, with values in the algebraic numbers of the base field. -/
def algebraicChar (X : SimpleClass C) : GrothendieckRing k C →+* algebraicClosure ℚ k :=
  (sMatrixChar X).codRestrict (algebraicClosure ℚ k) (sMatrixChar_mem_algebraicClosure X)

/-- The value at a class of the algebraic character of a row. -/
theorem coe_algebraicChar_basis (X Y : SimpleClass C) :
    (algebraicChar X (GrothendieckRing.basis k C Y) : k) = sMatrix k C X Y / qdim k X.rep :=
  sMatrixChar_basis X Y

/-- The characters of the rows of an invertible S-matrix are distinct. -/
theorem algebraicChar_injective (hS : IsUnit (sMatrix k C)) :
    Function.Injective (algebraicChar (k := k) (C := C)) := by
  classical
  intro X X' h
  by_contra hne
  have h' : ∀ Y, sMatrix k C X Y / qdim k X.rep = sMatrix k C X' Y / qdim k X'.rep := fun Y => by
    rw [← coe_algebraicChar_basis, h, coe_algebraicChar_basis]
  have e : (Pi.single X (qdim k X'.rep) : SimpleClass C → k) = Pi.single X' (qdim k X.rep) := by
    apply Matrix.vecMul_injective_iff_isUnit.2 hS
    ext Y
    have := (div_eq_div_iff (qdim_simple_ne_zero X.rep) (qdim_simple_ne_zero X'.rep)).1 (h' Y)
    simp only [Matrix.single_vecMul, Pi.smul_apply, Matrix.row, smul_eq_mul]
    linear_combination this
  have := congrFun e X
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact qdim_simple_ne_zero X'.rep this

/-- Every character of the fusion rules with values in an extension of the algebraic numbers comes
from exactly one row of an invertible S-matrix. -/
theorem existsUnique_comp_algebraicChar (hS : IsUnit (sMatrix k C)) {L : Type*} [Field L]
    (φ : algebraicClosure ℚ k →+* L) (g : GrothendieckRing k C →+* L) :
    ∃! X : SimpleClass C, φ.comp (algebraicChar X) = g := by
  have hinj : Function.Injective fun X : SimpleClass C => φ.comp (algebraicChar X) :=
    fun X X' h => algebraicChar_injective hS
      (RingHom.ext fun a => φ.injective (DFunLike.congr_fun h a))
  obtain ⟨X, hX⟩ := exists_eq_of_injective_ringHom (GrothendieckRing.basis k C) hinj g
  exact ⟨X, hX, fun X' hX' => hinj (hX'.trans hX.symm)⟩

/-- The algebraic dimension of a simple class: the value of the character of the unit row. -/
theorem coe_algebraicChar_unitClass (Y : SimpleClass C) :
    (algebraicChar (unitClass k C) (GrothendieckRing.basis k C Y) : k) = qdim k Y.rep := by
  rw [coe_algebraicChar_basis, sMatrix_unitClass_left, qdim_unitClass, div_one]

/-- The pairing of two rows: `dim C / d X ^ 2` for dual rows and zero otherwise. -/
theorem coe_sum_algebraicChar_mul (hS : IsUnit (sMatrix k C)) (X W : SimpleClass C) :
    ((∑ Y, algebraicChar X (GrothendieckRing.basis k C Y) *
        algebraicChar W (GrothendieckRing.basis k C Y) : algebraicClosure ℚ k) : k) =
      if GrothendieckRing.dualClass k X = W then sphericalDim k C / qdim k X.rep ^ 2 else 0 := by
  push_cast
  simp only [coe_algebraicChar_basis, sMatrix_comm W, div_mul_div_comm, ← Finset.sum_div,
    sum_sMatrix_mul_sMatrix hS]
  split_ifs with h
  · rw [← h, qdim_dualClass, sq]
  · simp

/-- The formal codegree of the character of a row, as an algebraic number. -/
def rowCodegree (X : SimpleClass C) : algebraicClosure ℚ k :=
  ∑ Y, algebraicChar X (GrothendieckRing.basis k C Y) *
    algebraicChar (GrothendieckRing.dualClass k X) (GrothendieckRing.basis k C Y)

/-- The formal codegree of a row is the dimension divided by the squared dimension of the class. -/
theorem coe_rowCodegree (hS : IsUnit (sMatrix k C)) (X : SimpleClass C) :
    (rowCodegree (k := k) X : k) = sphericalDim k C / qdim k X.rep ^ 2 := by
  rw [rowCodegree, coe_sum_algebraicChar_mul hS, if_pos rfl]

/-- The formal codegree of a row is an algebraic integer. -/
theorem isIntegral_rowCodegree (X : SimpleClass C) : IsIntegral ℤ (rowCodegree (k := k) X) := by
  have h : ∀ X Y : SimpleClass C,
      IsIntegral ℤ (algebraicChar (k := k) X (GrothendieckRing.basis k C Y)) := fun X Y => by
    refine (isIntegral_algebraMap_iff (algebraMap (algebraicClosure ℚ k) k).injective).1 ?_
    rw [show algebraMap (algebraicClosure ℚ k) k
      (algebraicChar X (GrothendieckRing.basis k C Y)) = _ from coe_algebraicChar_basis X Y]
    exact isIntegral_sMatrix_div X Y
  exact IsIntegral.sum _ fun Y _ => (h X Y).mul (h _ Y)

/-- The dual row in a complex embedding is the conjugate row. -/
theorem map_algebraicChar_dualClass_left (hS : IsUnit (sMatrix k C))
    (φ : algebraicClosure ℚ k →+* ℂ) (X Y : SimpleClass C) :
    φ (algebraicChar (GrothendieckRing.dualClass k X) (GrothendieckRing.basis k C Y)) =
      (starRingEnd ℂ) (φ (algebraicChar X (GrothendieckRing.basis k C Y))) := by
  obtain ⟨Z, hZ, -⟩ :=
    existsUnique_comp_algebraicChar hS φ ((starRingEnd ℂ).comp (φ.comp (algebraicChar X)))
  have hZ' : ∀ a, φ (algebraicChar Z a) = (starRingEnd ℂ) (φ (algebraicChar X a)) := fun a =>
    DFunLike.congr_fun hZ a
  suffices h : GrothendieckRing.dualClass k X = Z by rw [h]; exact hZ' _
  by_contra hne
  set s := ∑ W, algebraicChar X (GrothendieckRing.basis k C W) *
    algebraicChar Z (GrothendieckRing.basis k C W)
  have hs : s = 0 := Subtype.ext (by
    rw [coe_sum_algebraicChar_mul hS, if_neg hne, ZeroMemClass.coe_zero])
  have h1 : φ s = ((∑ W : SimpleClass C,
      Complex.normSq (φ (algebraicChar X (GrothendieckRing.basis k C W))) : ℝ) : ℂ) := by
    rw [map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun W _ => by rw [map_mul, hZ', Complex.mul_conj]
  rw [hs, map_zero, eq_comm, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun W _ => Complex.normSq_nonneg _] at h1
  have h2 := h1 (unitClass k C) (Finset.mem_univ _)
  rw [Complex.normSq_eq_zero, map_eq_zero] at h2
  refine one_ne_zero (α := k) ?_
  rw [← ZeroMemClass.coe_zero (algebraicClosure ℚ k), ← h2, coe_algebraicChar_basis,
    sMatrix_div_unitClass]

/-- In every complex embedding the formal codegree of a row is a sum of squared absolute
values. -/
theorem map_rowCodegree_eq_normSq (hS : IsUnit (sMatrix k C)) (φ : algebraicClosure ℚ k →+* ℂ)
    (X : SimpleClass C) :
    φ (rowCodegree X) = ((∑ Y : SimpleClass C,
      Complex.normSq (φ (algebraicChar X (GrothendieckRing.basis k C Y))) : ℝ) : ℂ) := by
  rw [rowCodegree, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun Y _ => by
    rw [map_mul, map_algebraicChar_dualClass_left hS, Complex.mul_conj]

/-- In every complex embedding the formal codegree of a row is real and at least one. -/
theorem exists_one_le_map_rowCodegree (hS : IsUnit (sMatrix k C))
    (φ : algebraicClosure ℚ k →+* ℂ) (X : SimpleClass C) :
    ∃ r : ℝ, 1 ≤ r ∧ φ (rowCodegree X) = r := by
  refine ⟨_, ?_, map_rowCodegree_eq_normSq hS φ X⟩
  refine le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun Y : SimpleClass C => Complex.normSq _)
      (fun Y _ => Complex.normSq_nonneg _) (Finset.mem_univ (unitClass k C)))
  rw [show algebraicChar X (GrothendieckRing.basis k C (unitClass k C)) = 1 from
    Subtype.ext ((coe_algebraicChar_basis X _).trans (sMatrix_div_unitClass X)), map_one,
    Complex.normSq_one]

/-- The formal codegree of a row is not zero. -/
theorem rowCodegree_ne_zero (hS : IsUnit (sMatrix k C)) (X : SimpleClass C) :
    rowCodegree (k := k) X ≠ 0 := by
  intro h
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  obtain ⟨φ⟩ : Nonempty (algebraicClosure ℚ k →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  obtain ⟨r, hr, e⟩ := exists_one_le_map_rowCodegree hS φ.toRingHom X
  rw [h, map_zero, eq_comm, Complex.ofReal_eq_zero] at e
  linarith

/-- The inverses of the formal codegrees of the rows add up to one. -/
theorem sum_inv_rowCodegree (hS : IsUnit (sMatrix k C)) :
    ∑ X : SimpleClass C, (rowCodegree (k := k) X)⁻¹ = 1 := by
  refine Subtype.ext ?_
  push_cast
  simp only [coe_rowCodegree hS, inv_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (sphericalDim_ne_zero_of_isUnit_sMatrix hS), sphericalDim_eq_globalDim,
    globalDim_eq_sum_qdim_sq]

/-- In every complex embedding some row is the Frobenius–Perron dimension. -/
theorem exists_map_algebraicChar_eq_fpDim (hS : IsUnit (sMatrix k C))
    (φ : algebraicClosure ℚ k →+* ℂ) :
    ∃ X : SimpleClass C, ∀ a,
      φ (algebraicChar X a) = (BasedRing.fpDim (GrothendieckRing.basis k C) a : ℂ) := by
  have hb := GrothendieckRing.isFusionRing k C
  let f : GrothendieckRing k C →+* ℂ :=
    { toFun := fun a => (BasedRing.fpDim (GrothendieckRing.basis k C) a : ℂ)
      map_one' := by rw [BasedRing.fpDim_one hb, Complex.ofReal_one]
      map_mul' := fun x y => by rw [BasedRing.fpDim_mul hb, Complex.ofReal_mul]
      map_zero' := by rw [map_zero, Complex.ofReal_zero]
      map_add' := fun x y => by rw [map_add, Complex.ofReal_add] }
  obtain ⟨X, hX, -⟩ := existsUnique_comp_algebraicChar hS φ f
  exact ⟨X, fun a => DFunLike.congr_fun hX a⟩

/-- In every complex embedding the Frobenius–Perron dimension of the category is the formal
codegree of some row. -/
theorem exists_map_rowCodegree_eq_fpDimCategory (hS : IsUnit (sMatrix k C))
    (φ : algebraicClosure ℚ k →+* ℂ) :
    ∃ X : SimpleClass C, φ (rowCodegree X) = (fpDimCategory k C : ℂ) := by
  set b := GrothendieckRing.basis k C
  obtain ⟨X, hX⟩ := exists_map_algebraicChar_eq_fpDim hS φ
  refine ⟨X, ?_⟩
  rw [map_rowCodegree_eq_normSq hS, fpDimCategory, BasedRing.fpDimTotal_eq_sum]
  refine congrArg Complex.ofReal (Finset.sum_congr (by ext; simp) fun Y _ => ?_)
  rw [show φ (algebraicChar X (b Y)) = (BasedRing.fpDim b (b Y) : ℂ) from hX _,
    Complex.normSq_ofReal, sq]

end Canon

end
