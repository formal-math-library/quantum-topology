import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthogonality of the rows of the S-matrix

The rows of the S-matrix of a pre-modular category, divided by dimensions, are characters of the
fusion rules. Hence a row that is not proportional to the row of dimensions is orthogonal to it.
When the S-matrix is invertible this gives `S * S = dim • C`, where `C` is charge conjugation, and
the global dimension is nonzero.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]

/-- The class of the tensor unit of a fusion category. -/
noncomputable def unitClass : SimpleClass C :=
  have := simple_unit k (C := C)
  SimpleClass.mk (𝟙_ C)

variable {k C}

omit [BraidedCategory C] [RibbonCategory C] [IsAlgClosed k] in
/-- The representative of the class of the unit is isomorphic to the unit. -/
lemma nonempty_unitClass_iso : Nonempty ((unitClass k C).rep ≅ 𝟙_ C) :=
  have := simple_unit k (C := C)
  SimpleClass.rep_mk (𝟙_ C)

omit [IsAlgClosed k] in
/-- The class of the unit has dimension one. -/
lemma qdim_unitClass : qdim k (unitClass k C).rep = 1 := by
  rw [qdim_congr (nonempty_unitClass_iso (k := k)).some, qdim_tensorUnit]

/-- Dual classes have the same dimension. -/
lemma qdim_dualClass (s : SimpleClass C) :
    qdim k (GrothendieckRing.dualClass k s).rep = qdim k s.rep := by
  rw [← qdim_congr ((GrothendieckRing.dualClass_eq_iff k s _).1 rfl).some, qdim_rightDual]

variable [Finite (SimpleClass C)]

omit [IsAlgClosed k] [Finite (SimpleClass C)] in
/-- The row of the unit is the row of dimensions. -/
lemma sMatrix_unitClass_left (X : SimpleClass C) :
    sMatrix k C (unitClass k C) X = qdim k X.rep := by
  rw [sMatrix, Matrix.of_apply,
    hopfLinkScalar_congr (nonempty_unitClass_iso (k := k)).some (Iso.refl X.rep),
    hopfLinkScalar_unit_left]

omit [IsAlgClosed k] [Finite (SimpleClass C)] in
/-- The column of the unit is the column of dimensions. -/
lemma sMatrix_unitClass_right (X : SimpleClass C) :
    sMatrix k C X (unitClass k C) = qdim k X.rep := by
  rw [sMatrix_comm, sMatrix_unitClass_left]

/-- The fusion rule for the rows of the S-matrix. -/
theorem sMatrix_mul_eq_sum (X Y Z : SimpleClass C) :
    sMatrix k C X Y * sMatrix k C X Z =
      qdim k X.rep * ∑ W, (multiplicity k (Y.rep ⊗ Z.rep) W : k) * sMatrix k C X W :=
  hopfLinkScalar_mul_eq_sum X.rep Y.rep Z.rep

omit [Finite (SimpleClass C)] [RibbonCategory C] in
/-- Rotation of the fusion rules. -/
theorem multiplicity_rotate (Y Z W : SimpleClass C) :
    multiplicity k (Z.rep ⊗ Y.rep) W =
      multiplicity k (Z.rep ⊗ (GrothendieckRing.dualClass k W).rep)
        (GrothendieckRing.dualClass k Y) := by
  obtain ⟨a⟩ := (GrothendieckRing.dualClass_eq_iff k W _).1 rfl
  obtain ⟨b⟩ := (GrothendieckRing.dualClass_eq_iff k Y _).1 rfl
  simp only [multiplicity_eq_finrank_hom]
  rw [HomFinrank.finrank_hom_congr b.symm (Iso.refl _),
    ← HomFinrank.finrank_hom_unit_tensor Y.rep (Y.repᘁ),
    HomFinrank.finrank_hom_congr (λ_ W.rep).symm (Iso.refl _),
    (HomFinrank.tensorRightLinearEquiv k (𝟙_ C) W.rep (W.repᘁ) _).finrank_eq]
  exact HomFinrank.finrank_hom_congr (Iso.refl _)
    ((Iso.refl _ ⊗ᵢ a) ≪≫ (β_ Z.rep Y.rep ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _)

omit [IsAlgClosed k] in
/-- The fusion rule read from the row of dimensions. -/
theorem qdim_mul_eq_sum (Y Z : SimpleClass C) :
    qdim k Y.rep * qdim k Z.rep =
      ∑ W : SimpleClass C, (multiplicity k (Y.rep ⊗ Z.rep) W : k) * qdim k W.rep := by
  rw [← qdim_tensor, qdim_eq_sum_multiplicity]

/-- A row of the S-matrix that is not proportional to the dimensions is orthogonal to them. -/
theorem sum_sMatrix_mul_qdim_eq_zero (X : SimpleClass C)
    (h : ∃ Z, sMatrix k C X Z ≠ qdim k X.rep * qdim k Z.rep) :
    ∑ Y, sMatrix k C X Y * qdim k Y.rep = 0 := by
  obtain ⟨Z, hZ⟩ := h
  set D := GrothendieckRing.dualClass k (C := C)
  have hD : Function.Involutive D := GrothendieckRing.dualClass_dualClass k
  have key : sMatrix k C X Z * ∑ Y, sMatrix k C X Y * qdim k Y.rep =
      qdim k X.rep * qdim k Z.rep * ∑ Y, sMatrix k C X Y * qdim k Y.rep := by
    calc sMatrix k C X Z * ∑ Y, sMatrix k C X Y * qdim k Y.rep
        = ∑ Y : SimpleClass C, ∑ W : SimpleClass C, qdim k X.rep *
            ((multiplicity k (Z.rep ⊗ Y.rep) W : k) * sMatrix k C X W * qdim k Y.rep) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [← mul_assoc, sMatrix_mul_eq_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun W _ => by ring
      _ = ∑ W, qdim k X.rep * sMatrix k C X W *
            ∑ Y : SimpleClass C,
              (multiplicity k (Z.rep ⊗ (D W).rep) (D Y) : k) * qdim k (D Y).rep := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [multiplicity_rotate, qdim_dualClass]
          ring
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ => ?_
          have e := Equiv.sum_comp hD.toPerm fun Y : SimpleClass C =>
            (multiplicity k (Z.rep ⊗ (D W).rep) Y : k) * qdim k Y.rep
          simp only [Function.Involutive.coe_toPerm] at e
          rw [e, ← qdim_mul_eq_sum, qdim_dualClass]
          ring
  exact (mul_eq_mul_right_iff.1 key).resolve_left hZ

omit [IsAlgClosed k] in
/-- For an invertible S-matrix only the unit row is proportional to the dimensions. -/
theorem exists_sMatrix_ne (hS : IsUnit (sMatrix k C)) {X : SimpleClass C}
    (hX : X ≠ unitClass k C) : ∃ Z, sMatrix k C X Z ≠ qdim k X.rep * qdim k Z.rep := by
  classical
  by_contra! h
  refine hX ?_
  have hd : IsUnit (sMatrix k C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  have e : Pi.single X (1 : k) = qdim k X.rep • Pi.single (unitClass k C) 1 := by
    apply Matrix.vecMul_injective_iff_isUnit.2 hS
    ext Z
    simp [Matrix.smul_vecMul, h Z, sMatrix_unitClass_left]
  by_contra hne
  simpa [Pi.single_eq_of_ne hne] using congrFun e X

/-- Orthogonality of the unit row of an invertible S-matrix to all other rows. -/
theorem sum_sMatrix_mul_qdim (hS : IsUnit (sMatrix k C)) (X : SimpleClass C) :
    ∑ Y, sMatrix k C X Y * qdim k Y.rep = if X = unitClass k C then globalDim k C else 0 := by
  split_ifs with hX
  · subst hX
    simp only [sMatrix_unitClass_left, globalDim_eq_sum_qdim_sq, sq]
  · exact sum_sMatrix_mul_qdim_eq_zero X (exists_sMatrix_ne hS hX)

omit [Finite (SimpleClass C)] [RibbonCategory C] [BraidedCategory C] in
/-- The unit occurs in a product of two simples exactly when they are dual. -/
theorem multiplicity_unitClass (X Z : SimpleClass C) :
    multiplicity k (X.rep ⊗ Z.rep) (unitClass k C) =
      if GrothendieckRing.dualClass k X = Z then 1 else 0 := by
  rw [← GrothendieckRing.finrank_hom_unit_rep_tensor_rep k X Z, multiplicity_eq_finrank_hom]
  exact HomFinrank.finrank_hom_congr (nonempty_unitClass_iso (k := k)).some (Iso.refl _)

/-- The square of an invertible S-matrix is the global dimension times charge conjugation. -/
theorem sMatrix_mul_self_apply (hS : IsUnit (sMatrix k C)) (X Z : SimpleClass C) :
    (sMatrix k C * sMatrix k C) X Z =
      if GrothendieckRing.dualClass k X = Z then globalDim k C else 0 := by
  rw [Matrix.mul_apply]
  calc ∑ Y, sMatrix k C X Y * sMatrix k C Y Z
      = ∑ Y, ∑ W, (multiplicity k (X.rep ⊗ Z.rep) W : k) *
          (sMatrix k C W Y * qdim k Y.rep) := by
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [sMatrix_comm X Y, sMatrix_mul_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun W _ => by rw [sMatrix_comm Y W]; ring
    _ = ∑ W, (multiplicity k (X.rep ⊗ Z.rep) W : k) *
          (if W = unitClass k C then globalDim k C else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun W _ => by rw [← Finset.mul_sum, sum_sMatrix_mul_qdim hS]
    _ = _ := by
        simp [multiplicity_unitClass]

/-- The global dimension is nonzero when the S-matrix is invertible. -/
theorem globalDim_ne_zero_of_isUnit_sMatrix (hS : IsUnit (sMatrix k C)) : globalDim k C ≠ 0 := by
  intro h
  have h0 : sMatrix k C * sMatrix k C = 0 := by
    ext X Z
    rw [sMatrix_mul_self_apply hS, h, ite_self, Matrix.zero_apply]
  have : sMatrix k C = 0 := by simpa using (hS.mul_right_eq_zero).1 h0
  have := congrFun (congrFun this (unitClass k C)) (unitClass k C)
  rw [sMatrix_unitClass_left, qdim_unitClass] at this
  simp at this

/-- The orthogonality relation in terms of the spherical dimension. -/
theorem sum_sMatrix_mul_sMatrix (hS : IsUnit (sMatrix k C)) (X Z : SimpleClass C) :
    ∑ Y, sMatrix k C X Y * sMatrix k C Y Z =
      if GrothendieckRing.dualClass k X = Z then sphericalDim k C else 0 := by
  rw [← Matrix.mul_apply, sMatrix_mul_self_apply hS, sphericalDim_eq_globalDim]

/-- The spherical dimension is nonzero when the S-matrix is invertible. -/
theorem sphericalDim_ne_zero_of_isUnit_sMatrix (hS : IsUnit (sMatrix k C)) :
    sphericalDim k C ≠ 0 :=
  sphericalDim_eq_globalDim (k := k) (C := C) ▸ globalDim_ne_zero_of_isUnit_sMatrix hS

end Canon
