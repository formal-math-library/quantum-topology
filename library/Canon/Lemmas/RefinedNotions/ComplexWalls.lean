/-
Equivalent and inequivalent domain walls in complex vector spaces.
-/
import Canon.Lemmas.DefectTQFT.Walls.ComplexLabels
import Canon.Lemmas.DefectTQFT.Walls.SandwichAlgebra
import Canon.Lemmas.Frobenius.HandleTwisted
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Domain walls in complex vector spaces

In finite-dimensional complex vector spaces with the trivial twist, the matrices with two rows and
columns label a wall between two phases of the field.  The row vectors are a line from the
transparent wall to this one, the column vectors are a line back, and the composites of the two are
the identity lines.  The zero algebra labels a wall as well, and all lines through it are zero.

* `RefinedNotions.ComplexWalls.matricesLabel`, `RefinedNotions.ComplexWalls.zeroLabel`: the labels.
* `RefinedNotions.ComplexWalls.rows`, `RefinedNotions.ComplexWalls.columns`: the two lines.
* `RefinedNotions.ComplexWalls.equivalence`: the matrices are Morita equivalent to the field.
* `RefinedNotions.ComplexWalls.zeroLine`: the zero line between two walls.
-/

noncomputable section

namespace RefinedNotions.ComplexWalls

open CategoryTheory Limits MonoidalCategory MonObj DefectTQFT TensorCat ComplexLabels Frobenius
open scoped TensorProduct Matrix

attribute [local instance] ComplexLabels.pivotal FrobeniusObj.instTensorUnit

/-- The transparent wall is not zero. -/
theorem not_isZero_unit : ¬ IsZero unitLabel.algebra.obj := fun hz =>
  one_ne_zero (α := ℂ) (congrArg (fun f => f.hom.hom (1 : ℂ)) ((IsZero.iff_id_eq_zero _).1 hz))

/-- The zero space with its only Frobenius structure. -/
@[instance_reducible]
def zeroFrobenius : FrobeniusObj (FGModuleCat.of ℂ (Fin 0 → ℂ)) :=
  FGModuleCat.weightedFrobenius ℂ fun _ : Fin 0 => (1 : ℂˣ)

/-- The zero space is a zero object. -/
theorem isZero_zeroSpace : IsZero (FGModuleCat.of ℂ (Fin 0 → ℂ)) :=
  (IsZero.iff_id_eq_zero _).2 (FGModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

attribute [local instance] zeroFrobenius in
/-- The zero algebra labels a wall between two phases of the field. -/
def zeroLabel : WallLabel (𝟙_ (FGModuleCat.{0} ℂ)) (𝟙_ (FGModuleCat.{0} ℂ)) where
  algebra := UnitBimoduleWalls.over (FGModuleCat.of ℂ (Fin 0 → ℂ))
  isDeltaSeparableSymmetric :=
    ⟨isZero_zeroSpace.eq_of_src _ _, isZero_zeroSpace.eq_of_src _ _⟩

/-- The complex matrices with two rows and columns. -/
abbrev matricesObj : FGModuleCat.{0} ℂ := FGModuleCat.of ℂ (Matrix (Fin 2) (Fin 2) ℂ)

/-- Twice the identity matrix. -/
def two : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := (2 : ℂ) • 1
  inv := (1 / 2 : ℂ) • 1
  val_inv := by simp [smul_smul]
  inv_val := by simp [smul_smul]

/-- The matrices with twice the trace as counit. -/
@[instance_reducible]
def doubledTrace : FrobeniusObj matricesObj :=
  letI := twistedMatrixCoalgebra ℂ (Fin 2) two
  haveI : FrobeniusAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  FGModuleCat.frobeniusObj ℂ (Matrix (Fin 2) (Fin 2) ℂ)

attribute [local instance] doubledTrace

/-- The matrices label a wall between two phases of the field. -/
def matricesLabel : WallLabel (𝟙_ (FGModuleCat.{0} ℂ)) (𝟙_ (FGModuleCat.{0} ℂ)) where
  algebra := UnitBimoduleWalls.over matricesObj
  isDeltaSeparableSymmetric := by
    let _ := twistedMatrixCoalgebra ℂ (Fin 2) two
    have : FrobeniusAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
      FrobeniusAlgebra.of_copairing _ _ _ _ _ _
    refine isDeltaSeparableSymmetric_of _ ?_ fun a b => ?_
    · rw [mul'_comul_one_twistedMatrix]
      simp [two]
    · change Matrix.trace (a * b * (two : Matrix (Fin 2) (Fin 2) ℂ)) =
        Matrix.trace (b * a * (two : Matrix (Fin 2) (Fin 2) ℂ))
      simp [two, Matrix.trace_mul_comm a b]

/-- The row vectors as a line from the transparent wall to that of the matrices. -/
def rows : Bimod (.mk unitLabel.algebra.obj) (.mk matricesLabel.algebra.obj) where
  X := FGModuleCat.of ℂ (Fin 2 → ℂ)
  actLeft := (λ_ _).hom
  actRight := FGModuleCat.ofHom (TensorProduct.lift (Matrix.vecMulBilin ℂ ℂ))
  one_actLeft := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  left_assoc := FGModuleCat.hom_ext (TensorProduct.ext_threefold fun a b v => by
    exact mul_smul (α := ℂ) a b v)
  actRight_one := FGModuleCat.hom_ext (TensorProduct.ext' fun (v : Fin 2 → ℂ) (c : ℂ) => by
    change v ᵥ* (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c) = c • v
    rw [Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one])
  right_assoc := FGModuleCat.hom_ext (TensorProduct.ext_threefold' fun v M N => by
    exact (Matrix.vecMul_vecMul v M N).symm)
  middle_assoc := FGModuleCat.hom_ext (TensorProduct.ext_threefold fun (a : ℂ) v M => by
    exact Matrix.smul_vecMul a v M)

/-- The column vectors as a line from the wall of the matrices to the transparent one. -/
def columns : Bimod (.mk matricesLabel.algebra.obj) (.mk unitLabel.algebra.obj) where
  X := FGModuleCat.of ℂ (Fin 2 → ℂ)
  actLeft := FGModuleCat.ofHom (TensorProduct.lift (Matrix.mulVecBilin ℂ ℂ))
  actRight := (ρ_ _).hom
  one_actLeft := FGModuleCat.hom_ext (TensorProduct.ext' fun (c : ℂ) (v : Fin 2 → ℂ) => by
    change (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c) *ᵥ v = c • v
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec])
  left_assoc := FGModuleCat.hom_ext (TensorProduct.ext_threefold fun M N v => by
    exact (Matrix.mulVec_mulVec v M N).symm)
  actRight_one := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_assoc := FGModuleCat.hom_ext (TensorProduct.ext_threefold' fun v (a b : ℂ) => by
    exact (congrArg (· • v) (_root_.mul_comm a b)).trans (mul_smul b a v))
  middle_assoc := FGModuleCat.hom_ext (TensorProduct.ext_threefold fun M v (a : ℂ) => by
    exact (Matrix.mulVec_smul M a v).symm)

/-- Tensoring with a space preserves colimits. -/
theorem preservesColimits_tensorRight (X : FGModuleCat.{0} ℂ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

attribute [local instance] preservesColimits_tensorRight

section Zero

variable {F G : WallLabel (𝟙_ (FGModuleCat.{0} ℂ)) (𝟙_ (FGModuleCat.{0} ℂ))}

/-- A composite that begins with a zero line is zero. -/
theorem isZero_comp {X : F ⟶ G} (hX : IsZero X.obj.X) (Y : G ⟶ F) : IsZero (X ≫ Y).obj.X := by
  refine IsZero.of_epi (Bimod.tensorπ X.obj Y.obj) ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← id_whiskerRight, (IsZero.iff_id_eq_zero _).1 hX, MonoidalPreadditive.zero_whiskerRight]

/-- All lines to the wall of a zero algebra are zero. -/
theorem isZero_line (hG : IsZero G.algebra.obj) (X : F ⟶ G) : IsZero X.obj.X := by
  have h := X.obj.actRight_one
  rw [hG.eq_of_tgt η[G.mon.X] 0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h
  rw [IsZero.iff_id_eq_zero, ← (ρ_ X.obj.X).inv_hom_id, ← h, comp_zero]

variable (F G) in
/-- The zero line. -/
def zeroLine : F ⟶ G where
  obj :=
    { X := FGModuleCat.of ℂ (Fin 0 → ℂ)
      actLeft := 0
      actRight := 0
      one_actLeft := isZero_zeroSpace.eq_of_tgt _ _
      left_assoc := isZero_zeroSpace.eq_of_tgt _ _
      actRight_one := isZero_zeroSpace.eq_of_tgt _ _
      right_assoc := isZero_zeroSpace.eq_of_tgt _ _
      middle_assoc := isZero_zeroSpace.eq_of_tgt _ _ }
  property := UnitBimoduleWalls.isBimoduleOver _ _ _

end Zero

/-- A column times a row is a matrix, and every matrix is a sum of such products. -/
theorem nonempty_columns_rows :
    Nonempty (columns.tensorBimod rows ≅ Bimod.regular (.mk matricesLabel.algebra.obj)) := by
  let f : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    TensorProduct.lift (vecMulVecBilin ℂ ℂ)
  let g : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
    ∑ i, (TensorProduct.mk ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).flip (Pi.single i 1) ∘ₗ
      (Matrix.mulVecBilin ℂ ℂ).flip (Pi.single i 1)
  have hg (M : Matrix (Fin 2) (Fin 2) ℂ) : g M = ∑ i, (M *ᵥ Pi.single i 1) ⊗ₜ[ℂ] Pi.single i 1 := by
    simp [g]
  have hfg (M : Matrix (Fin 2) (Fin 2) ℂ) : f (g M) = M := by
    rw [hg, map_sum]
    change ∑ i, Matrix.vecMulVec (M *ᵥ Pi.single i 1) (Pi.single i 1) = M
    simp_rw [← Matrix.mul_vecMulVec, ← Matrix.single_eq_single_vecMulVec_single, ← Matrix.mul_sum]
    rw [Matrix.sum_single_one, Matrix.mul_one]
  have hgf : g ∘ₗ f = .id := TensorProduct.ext' fun v w => by
    refine (hg _).trans ?_
    change ∑ i, (Matrix.vecMulVec v w *ᵥ Pi.single i 1) ⊗ₜ[ℂ] Pi.single i 1 = v ⊗ₜ[ℂ] w
    simp_rw [Matrix.vecMulVec_mulVec, dotProduct_single, _root_.mul_one, op_smul_eq_smul,
      TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    ext i
    simp [Pi.single_apply]
  refine Walls.nonempty_tensorBimod_iso columns rows (.regular (.mk matricesLabel.algebra.obj))
    (FGModuleCat.ofHom f)
    (FGModuleCat.hom_ext (TensorProduct.ext_threefold fun (v : Fin 2 → ℂ) (a : ℂ) w => ?_))
    (FGModuleCat.hom_ext (TensorProduct.ext_threefold' fun M v w => ?_))
    (FGModuleCat.hom_ext (TensorProduct.ext_threefold fun v w M => ?_))
    (FGModuleCat.ofHom g) (FGModuleCat.hom_ext (LinearMap.ext hfg)) ?_
  · exact (Matrix.smul_vecMulVec a v w).trans (Matrix.vecMulVec_smul a v w).symm
  · exact Matrix.mul_vecMulVec M v w
  · exact Matrix.vecMulVec_mul v w M
  · have h : FGModuleCat.ofHom f ≫ FGModuleCat.ofHom g = 𝟙 _ := FGModuleCat.hom_ext hgf
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- A row times a column is a number, and over the matrices every such product comes from the product
of the first unit vectors. -/
theorem nonempty_rows_columns :
    Nonempty (rows.tensorBimod columns ≅ Bimod.regular (.mk unitLabel.algebra.obj)) := by
  let e : Fin 2 → ℂ := Pi.single 0 1
  refine Walls.nonempty_tensorBimod_iso rows columns (.regular (.mk unitLabel.algebra.obj))
    (FGModuleCat.ofHom (TensorProduct.lift (dotProductBilin ℂ ℂ)))
    (FGModuleCat.hom_ext (TensorProduct.ext_threefold fun v M w => ?_))
    (FGModuleCat.hom_ext (TensorProduct.ext_threefold' fun (a : ℂ) v w => ?_))
    (FGModuleCat.hom_ext (TensorProduct.ext_threefold fun (v : Fin 2 → ℂ) w (a : ℂ) => ?_))
    (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ (e ⊗ₜ[ℂ] e)))
    (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))
    (FGModuleCat.hom_ext (TensorProduct.ext' fun (v : Fin 2 → ℂ) (w : Fin 2 → ℂ) => ?_))
  · exact (Matrix.dotProduct_mulVec v M w).symm
  · exact (smul_dotProduct a v w).symm
  · exact (_root_.mul_comm _ a).trans (dotProduct_smul a v w).symm
  · change TensorProduct.lift (dotProductBilin ℂ ℂ) ((1 : ℂ) • (e ⊗ₜ[ℂ] e)) = (1 : ℂ)
    simp [e]
  · have h := congrArg (fun t => t.hom.hom ((e ⊗ₜ[ℂ] Matrix.vecMulVec e v) ⊗ₜ[ℂ] w))
      (Bimod.tensorπ_condition rows columns)
    change (Bimod.tensorπ rows columns).hom.hom ((e ᵥ* Matrix.vecMulVec e v) ⊗ₜ[ℂ] w) =
      (Bimod.tensorπ rows columns).hom.hom (e ⊗ₜ[ℂ] (Matrix.vecMulVec e v *ᵥ w)) at h
    rw [Matrix.vecMul_vecMulVec, Matrix.vecMulVec_mulVec] at h
    change (Bimod.tensorπ rows columns).hom.hom ((v ⬝ᵥ w) • (e ⊗ₜ[ℂ] e)) =
      (Bimod.tensorπ rows columns).hom.hom (v ⊗ₜ[ℂ] w)
    have he : e ⬝ᵥ e = 1 := by simp [e]
    rw [he, one_smul, op_smul_eq_smul] at h
    have he' : (v ⬝ᵥ w) • (e ⊗ₜ[ℂ] e) = e ⊗ₜ[ℂ] ((v ⬝ᵥ w) • e) := by
      rw [TensorProduct.tmul_smul]
    exact (congrArg (Bimod.tensorπ rows columns).hom.hom he').trans h.symm

/-- **The matrices are Morita equivalent to the field**: the wall of the matrices is equivalent to
the transparent one in the bicategory of labels. -/
def equivalence : Bicategory.Equivalence unitLabel matricesLabel :=
  let X : unitLabel ⟶ matricesLabel := ⟨rows, UnitBimoduleWalls.isBimoduleOver _ _ _⟩
  let Y : matricesLabel ⟶ unitLabel := ⟨columns, UnitBimoduleWalls.isBimoduleOver _ _ _⟩
  .mkOfAdjointifyCounit (f := X) (g := Y)
    (ObjectProperty.isoMk _ nonempty_rows_columns.some).symm
    (ObjectProperty.isoMk _ nonempty_columns_rows.some)

end RefinedNotions.ComplexWalls

end
