/-
The modular character of the mirabolic group.
-/
import Canon.Lemmas.MeasureTheory.SemidirectModulus
import Canon.RepresentationTheory.Smooth.GLn.Derivative

/-!
# The modular character of the mirabolic group

The general linear group over a locally compact field is unimodular, because its modular character
is invariant under inverse transposition.  The mirabolic group is its semidirect product with the
columns.  So the modular character of the mirabolic group at `diag(g, 1)` is the factor by which `g`
scales the Haar measure of the columns.

## Main results

* `MirabolicModulus.modularCharacter_generalLinearGroup`: the general linear group is unimodular.
* `MirabolicModulus.modularCharacter_mirabolicEmbedding`: the modular character of the mirabolic
  group.
-/

open MeasureTheory Measure Matrix GeneralLinearGroup

open scoped NNReal

noncomputable section

namespace MirabolicModulus

variable {F : Type*} [Field F]

section General

variable [TopologicalSpace F] [IsTopologicalRing F] {n : Type*} [Fintype n] [DecidableEq n]

/-- Inverse transposition, as an automorphism of the topological group. -/
def contragredient : GL n F ≃ₜ* GL n F where
  toFun g := ⟨(↑g⁻¹ : Matrix n n F)ᵀ, (g : Matrix n n F)ᵀ, by
    rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one], by
    rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]⟩
  invFun g := ⟨(↑g⁻¹ : Matrix n n F)ᵀ, (g : Matrix n n F)ᵀ, by
    rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one], by
    rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]⟩
  left_inv _ := Units.ext (transpose_transpose _)
  right_inv _ := Units.ext (transpose_transpose _)
  map_mul' g h := Units.ext (by simp [transpose_mul])
  continuous_toFun := Units.continuous_iff.2
    ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
      Units.continuous_val.matrix_transpose⟩
  continuous_invFun := Units.continuous_iff.2
    ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
      Units.continuous_val.matrix_transpose⟩

/-- A character of `GL_n` with values in the nonnegative reals that is invariant under inverse
transposition is trivial, when the field has a third element. -/
theorem eq_one_of_contragredient (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) (χ : GL n F →* ℝ≥0)
    (hχ : ∀ g, χ (contragredient g) = χ g) (g : GL n F) : χ g = 1 := by
  obtain ⟨a, ha0, ha1⟩ := hF
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun A => ∀ g : GL n F, (g : Matrix n n F) = A → χ g = 1) g (GeneralLinearGroup.det_ne_zero g)
    (fun D _ g hg => ?_) (fun t g hg => ?_) (fun A B hA hB ihA ihB g hg => ?_) g rfl
  · have h : contragredient g = g⁻¹ := by
      refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
      change (↑g⁻¹ : Matrix n n F)ᵀ * (g : Matrix n n F) = 1
      conv_lhs => rw [hg, ← diagonal_transpose, ← transpose_mul, ← hg, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, transpose_one]
    have h2 : χ g * χ g = 1 := by
      nth_rw 1 [← hχ g, h, ← map_mul, inv_mul_cancel, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ((sq _).trans h2)
  · obtain ⟨i, j, hij, c⟩ := t
    have hT : ∀ c : F, (transvection i j c).det ≠ 0 := fun c => by
      rw [det_transvection_of_ne i j hij]; exact one_ne_zero
    let T : F → GL n F := fun c => mkOfDetNeZero _ (hT c)
    have hD : (diagonal (Function.update (1 : n → F) i a)).det ≠ 0 := by
      rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simpa using ha0
    let D : GL n F := mkOfDetNeZero _ hD
    have hDT : ∀ c, D * T c = T (a * c) * D := fun c => Units.ext <| by
      change diagonal _ * transvection i j c = transvection i j (a * c) * diagonal _
      rw [transvection, transvection, mul_add, add_mul, mul_one, one_mul]
      congr 1
      ext k l
      rw [diagonal_mul, mul_diagonal]
      by_cases hkl : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := hkl
        rw [single_apply_same, single_apply_same, Function.update_self,
          Function.update_of_ne hij.symm, Pi.one_apply, mul_one]
      · rw [single_apply_of_ne _ _ _ _ _ hkl, single_apply_of_ne _ _ _ _ _ hkl, mul_zero, zero_mul]
    have hadd : ∀ c c', T (c + c') = T c * T c' := fun c c' => Units.ext
      (transvection_mul_transvection_same i j hij c c').symm
    have hne : ∀ g, χ g ≠ 0 := fun g h => one_ne_zero (α := ℝ≥0) <| by
      rw [← map_one χ, ← mul_inv_cancel g, map_mul, h, zero_mul]
    have h1 : χ (T (c / (a - 1))) = χ (T (a * (c / (a - 1)))) := by
      refine mul_left_cancel₀ (hne D) ?_
      rw [← map_mul, hDT, map_mul, mul_comm]
    rw [show a * (c / (a - 1)) = c + c / (a - 1) by field_simp [sub_ne_zero.2 ha1]; ring, hadd,
      map_mul] at h1
    rw [show g = T c from Units.ext hg]
    exact mul_right_cancel₀ (hne _) (h1.symm.trans (one_mul _).symm)
  · rw [show g = mkOfDetNeZero A hA * mkOfDetNeZero B hB from Units.ext hg, map_mul, ihA _ rfl,
      ihB _ rfl, mul_one]

/-- The general linear group over a locally compact field is unimodular. -/
theorem modularCharacter_generalLinearGroup [LocallyCompactSpace (GL n F)] (g : GL n F) :
    modularCharacter g = 1 := by
  by_cases hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1
  · exact eq_one_of_contragredient hF _
      (SemidirectModulus.modularCharacter_apply_equiv contragredient) g
  · push Not at hF
    have : Finite F := Set.finite_univ_iff.1 <| (Set.toFinite {0, 1}).subset fun a _ => by
      by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr (hF a ha)
    have h := congrArg modularCharacter (pow_card_eq_one' (x := g))
    rw [map_pow, map_one] at h
    exact (pow_eq_one_iff_of_nonneg zero_le Nat.card_pos.ne').1 h

end General

variable {p : ℕ}

/-- The unipotent matrix with a given last column. -/
def columnMatrix (v : Fin p → F) : Matrix (Fin (p + 1)) (Fin (p + 1)) F :=
  (fromBlocks 1 (replicateCol (Fin 1) v) 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Unipotent matrices are multiplied by adding their columns. -/
theorem columnMatrix_mul (v w : Fin p → F) :
    columnMatrix v * columnMatrix w = columnMatrix (v + w) := by
  rw [columnMatrix, columnMatrix, submatrix_mul_equiv, fromBlocks_multiply]
  congr 1
  simp [add_comm, replicateCol_add]

/-- The column zero gives the identity. -/
theorem columnMatrix_zero : columnMatrix (0 : Fin p → F) = 1 := by
  rw [columnMatrix, replicateCol_zero, fromBlocks_one, submatrix_one_equiv]

/-- The element of the unipotent radical with a given last column. -/
def column (v : Fin p → F) : mirabolic F (Fin.last p) :=
  ⟨⟨columnMatrix v, columnMatrix (-v), by rw [columnMatrix_mul, add_neg_cancel, columnMatrix_zero],
    by rw [columnMatrix_mul, neg_add_cancel, columnMatrix_zero]⟩,
    (mem_mirabolic F).2 <| funext fun j => by
      cases j using Fin.lastCases <;> simp [columnMatrix]⟩

/-- The last column of a matrix of the mirabolic group, without its last entry. -/
def lastColumn (x : mirabolic F (Fin.last p)) : Fin p → F :=
  fun i => (x.1 : Matrix (Fin (p + 1)) (Fin (p + 1)) F) i.castSucc (Fin.last p)

/-- An element of the mirabolic group is given by its block and its last column. -/
theorem mirabolic_ext {x y : mirabolic F (Fin.last p)}
    (h : mirabolicProjection F p x = mirabolicProjection F p y) (h' : lastColumn x = lastColumn y) :
    x = y := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  cases i using Fin.lastCases with
  | last => rw [(mem_mirabolic F).1 x.2, (mem_mirabolic F).1 y.2]
  | cast i =>
    cases j using Fin.lastCases with
    | last => exact congrFun h' i
    | cast j =>
      have h1 : (mirabolicProjection F p x : Matrix (Fin p) (Fin p) F) =
        mirabolicProjection F p y := by rw [h]
      exact congrFun₂ h1 i j

/-- The last column of a product. -/
theorem lastColumn_mul (x y : mirabolic F (Fin.last p)) :
    lastColumn (x * y) =
      (mirabolicProjection F p x : Matrix (Fin p) (Fin p) F) *ᵥ lastColumn y + lastColumn x := by
  funext i
  change ((x.1 : Matrix (Fin (p + 1)) (Fin (p + 1)) F) * y.1.1) i.castSucc (Fin.last p) = _
  rw [mul_apply, Fin.sum_univ_castSucc, (mem_mirabolic F).1 y.2, Pi.single_eq_same, mul_one]
  rfl

/-- The last column of a unipotent element. -/
theorem lastColumn_column (v : Fin p → F) : lastColumn (column v) = v := by
  funext i
  simp [lastColumn, column, columnMatrix]

/-- The block of a unipotent element is the identity. -/
theorem projection_column (v : Fin p → F) : mirabolicProjection F p (column v) = 1 :=
  Units.ext <| Matrix.ext fun i j => by
    simp [mirabolicProjection, column, columnMatrix]

/-- The block of `diag(g, 1)` is `g`. -/
theorem projection_embedding (g : GL (Fin p) F) :
    mirabolicProjection F p (mirabolicEmbedding F p g) = g :=
  Units.ext <| Matrix.ext fun i j => by
    simp [mirabolicProjection, mirabolicEmbedding]

/-- The last column of `diag(g, 1)` vanishes above the corner. -/
theorem lastColumn_embedding (g : GL (Fin p) F) : lastColumn (mirabolicEmbedding F p g) = 0 := by
  funext i
  simp [lastColumn, mirabolicEmbedding]

/-- The block of `diag(g, 1)` times a unipotent element. -/
theorem projection_mul_column (g : GL (Fin p) F) (v : Fin p → F) :
    mirabolicProjection F p (mirabolicEmbedding F p g * column v) = g := by
  rw [map_mul, projection_embedding, projection_column, mul_one]

/-- The last column of `diag(g, 1)` times a unipotent element. -/
theorem lastColumn_mul_column (g : GL (Fin p) F) (v : Fin p → F) :
    lastColumn (mirabolicEmbedding F p g * column v) = (g : Matrix (Fin p) (Fin p) F) *ᵥ v := by
  rw [lastColumn_mul, projection_embedding, lastColumn_column, lastColumn_embedding, add_zero]

variable [TopologicalSpace F]

/-- The unipotent matrix depends continuously on its column. -/
theorem continuous_columnMatrix :
    Continuous (columnMatrix : (Fin p → F) → Matrix (Fin (p + 1)) (Fin (p + 1)) F) :=
  (continuous_const.matrix_fromBlocks continuous_id.matrix_replicateCol continuous_const
    continuous_const).matrix_submatrix _ _

/-- The last column is continuous. -/
theorem continuous_lastColumn : Continuous (lastColumn : mirabolic F (Fin.last p) → Fin p → F) :=
  continuous_pi fun _ => (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _

variable [IsTopologicalRing F]

/-- The embedding of `GL_p` is continuous. -/
theorem continuous_embedding : Continuous (mirabolicEmbedding F p) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact (Units.continuous_val.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_submatrix _ _
  · exact ((Units.continuous_val.comp continuous_inv).matrix_fromBlocks continuous_const
      continuous_const continuous_const).matrix_submatrix _ _

/-- The unipotent element depends continuously on its column. -/
theorem continuous_column : Continuous (column : (Fin p → F) → mirabolic F (Fin.last p)) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact continuous_columnMatrix
  · exact continuous_columnMatrix.comp continuous_neg

/-- The projection to `GL_p` is continuous. -/
theorem continuous_projection : Continuous (mirabolicProjection F p) :=
  Units.continuous_iff.2
    ⟨(Units.continuous_val.comp continuous_subtype_val).matrix_submatrix _ _,
      (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)).matrix_submatrix _ _⟩

/-- An invertible matrix as an automorphism of the topological group of columns. -/
def onColumns (g : GL (Fin p) F) : (Fin p → F) ≃ₜ+ (Fin p → F) where
  toFun v := (g : Matrix (Fin p) (Fin p) F) *ᵥ v
  invFun v := (↑g⁻¹ : Matrix (Fin p) (Fin p) F) *ᵥ v
  left_inv v := (mulVec_mulVec v _ _).trans <| by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  right_inv v := (mulVec_mulVec v _ _).trans <| by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  map_add' := mulVec_add _
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

/-- The mirabolic group is the product of `GL_p` and the columns. -/
def mirabolicHomeomorph : GL (Fin p) F × (Fin p → F) ≃ₜ mirabolic F (Fin.last p) where
  toFun x := mirabolicEmbedding F p x.1 * column x.2
  invFun x :=
    ⟨mirabolicProjection F p x, (onColumns (mirabolicProjection F p x)).symm (lastColumn x)⟩
  left_inv x := Prod.ext (projection_mul_column _ _) <| by
    change (onColumns (mirabolicProjection F p (mirabolicEmbedding F p x.1 * column x.2))).symm
      (lastColumn (mirabolicEmbedding F p x.1 * column x.2)) = x.2
    rw [projection_mul_column, lastColumn_mul_column]
    exact (onColumns x.1).symm_apply_apply x.2
  right_inv x := mirabolic_ext (projection_mul_column _ _) <| by
    rw [lastColumn_mul_column]
    exact (onColumns _).apply_symm_apply _
  continuous_toFun := (continuous_embedding.comp continuous_fst).mul
    (continuous_column.comp continuous_snd)
  continuous_invFun := continuous_projection.prodMk
    ((Units.continuous_val.comp (continuous_inv.comp continuous_projection)).matrix_mulVec
      continuous_lastColumn)

/-- The modular character of the mirabolic group at `diag(g, 1)` is the factor by which `g` scales
the Haar measure of the columns. -/
theorem modularCharacter_mirabolicEmbedding [T1Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [LocallyCompactSpace (mirabolic F (Fin.last p))]
    [MeasurableSpace F] [BorelSpace F] (g : GL (Fin p) F) :
    modularCharacter (mirabolicEmbedding F p g) = addEquivAddHaarChar (onColumns g) := by
  have : LocallyCompactSpace (Matrix (Fin p) (Fin p) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin p → Fin p → F))
  have : SecondCountableTopology (Matrix (Fin p) (Fin p) F) :=
    inferInstanceAs (SecondCountableTopology (Fin p → Fin p → F))
  have : SecondCountableTopology (Matrix (Fin p) (Fin p) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (GL (Fin p) F) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have h := SemidirectModulus.modularCharacter_semidirect mirabolicHomeomorph onColumns
    (fun m₀ v₀ m v => mirabolic_ext
      ((map_mul _ _ _).trans <| (congrArg₂ _ (projection_mul_column _ _)
        (projection_mul_column _ _)).trans (projection_mul_column _ _).symm) <| by
      change lastColumn (mirabolicEmbedding F p m₀ * column v₀ * (mirabolicEmbedding F p m *
        column v)) = lastColumn (mirabolicEmbedding F p (m₀ * m) * column _)
      rw [lastColumn_mul, projection_mul_column, lastColumn_mul_column, lastColumn_mul_column,
        lastColumn_mul_column, mulVec_add, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        add_comm]
      congr 2
      exact ((onColumns m).apply_symm_apply v₀).symm) g
  rw [modularCharacter_generalLinearGroup, one_mul] at h
  refine (congrArg _ (mirabolic_ext ?_ ?_)).trans h
  · exact (projection_embedding g).trans (projection_mul_column g 0).symm
  · exact (lastColumn_embedding g).trans ((mulVec_zero _).symm.trans
      (lastColumn_mul_column g 0).symm)

end MirabolicModulus
