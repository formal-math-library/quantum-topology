/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ReindexForms
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingSection
import Canon.Lemmas.OblomkovRozansky.Markov.ExteriorLines
import Canon.Lemmas.OblomkovRozansky.Markov.ProjectionPieces
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# What stands beside the crossing, on the row space

At the points of the row space the operators of the word beside the crossing are those of its
restriction to the closure of one rank less, pulled back along forgetting the first row, and the
group acts on it as there up to a character.  The exterior power splits along the first
coordinate, so this is the closure beside the two exterior powers of one rank less.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.sectionTwist`: the character.
* `OblomkovRozansky.Markov.wordCollapse`: the word without the line of the ratio.
* `OblomkovRozansky.Markov.sectionSplit`, `OblomkovRozansky.Markov.sectionSplitZero`: the pieces.

## Main results

* `OblomkovRozansky.Markov.sectionSplit_rep`, `OblomkovRozansky.Markov.sectionSplit_sign`,
  `OblomkovRozansky.Markov.sectionSplit_field` and the same for the power `0`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (tensorObj constantObj)
open scoped TensorProduct

namespace OblomkovRozansky.Markov

variable {n m k : ℕ}

/-! ### The word -/

variable (n) in
/-- By this the group acts on the word more than on its restriction to the closure. -/
def sectionTwist : EquivGroup Unit (n + 1) 1 →* ℂˣ :=
  (bottomRatio n).comp ((strongProj (GL (Fin (n + 1)) ℂ) (n + 1) 2).comp (closureHom (n + 1))) *
    ((closureCharacter n).comp (dropHom Unit n 1))⁻¹

variable (X : MixedFactorization (configurationSpace n 2) (potential n))

/-- The word without the line of the ratio. -/
def wordCollapse : (tensorObj (blockPullback X) (ratioObj n)).carrier ≃ₗ[ℂ] X.carrier :=
  TensorProduct.congr (LinearEquiv.refl ℂ X.carrier) (LinearEquiv.funUnique Unit ℂ ℂ) ≪≫ₗ
    TensorProduct.rid ℂ X.carrier

theorem wordCollapse_tmul (x : X.carrier) (c : Unit → ℂ) :
    wordCollapse X (x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ)) = c () • x := by
  show TensorProduct.rid ℂ X.carrier (x ⊗ₜ c default) = _
  rw [TensorProduct.rid_tmul]

/-- Two maps of the word agree when they agree on simple tensors. -/
theorem word_ext {V : Type} [AddCommGroup V] [Module ℂ V]
    {f g : (tensorObj (blockPullback X) (ratioObj n)).carrier →ₗ[ℂ] V}
    (h : ∀ (x : X.carrier) (c : Unit → ℂ),
      f (x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ)) = g (x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ))) :
    f = g :=
  TensorProduct.ext' h

theorem wordCollapse_rep (h : EquivGroup Unit (n + 1) 1)
    (a : (tensorObj (blockPullback X) (ratioObj n)).carrier) :
    wordCollapse X ((tensorObj (blockPullback X) (ratioObj n)).rep (closureHom (n + 1) h) a) =
      ((sectionTwist n h : ℂˣ) : ℂ) •
        closureRep X (dropHom Unit n 1 h) (wordCollapse X a) := by
  refine LinearMap.congr_fun (f := (wordCollapse X).toLinearMap ∘ₗ
      (tensorObj (blockPullback X) (ratioObj n)).rep (closureHom (n + 1) h))
    (g := ((sectionTwist n h : ℂˣ) : ℂ) •
      (closureRep X (dropHom Unit n 1 h) ∘ₗ (wordCollapse X).toLinearMap))
    (word_ext X fun x c => ?_) a
  show wordCollapse X ((X.rep (closureHom n (dropHom Unit n 1 h)) x ⊗ₜ[ℂ]
      diagRep (fun _ : Unit => bottomRatio n) (closureHom (n + 1) h) c :
        X.carrier ⊗[ℂ] (Unit → ℂ))) =
    ((sectionTwist n h : ℂˣ) : ℂ) •
      closureRep X (dropHom Unit n 1 h) (wordCollapse X (x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ)))
  rw [wordCollapse_tmul, wordCollapse_tmul, map_smul, closureRep_apply, smul_smul, smul_smul,
    diagRep_apply]
  refine congrArg (fun r : ℂ => r • _) ?_
  have hne := (closureCharacter n (dropHom Unit n 1 h)).ne_zero
  simp only [sectionTwist, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
    Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

theorem wordCollapse_sign (a : (tensorObj (blockPullback X) (ratioObj n)).carrier) :
    wordCollapse X ((tensorObj (blockPullback X) (ratioObj n)).sign a) =
      (-1 : ℂ) ^ lowerCount n • closureSign X (wordCollapse X a) := by
  refine LinearMap.congr_fun (f := (wordCollapse X).toLinearMap ∘ₗ
      (tensorObj (blockPullback X) (ratioObj n)).sign)
    (g := (-1 : ℂ) ^ lowerCount n • (closureSign X ∘ₗ (wordCollapse X).toLinearMap))
    (word_ext X fun x c => ?_) a
  show wordCollapse X (X.sign x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ)) = (-1 : ℂ) ^ lowerCount n •
      ((-1 : ℂ) ^ lowerCount n • X.sign (wordCollapse X (x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ))))
  rw [wordCollapse_tmul, wordCollapse_tmul, map_smul, smul_smul, ← mul_pow]
  simp

/-! ### The operators at a point of the row space -/

theorem framedBlock_rowThin (z : RowPoint m) :
    (framedBlock (m + 1)).toFun ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1 =
      closurePoint z.drop := by
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · show (secondX (liftPoint (rowThin z) 0).1.config).submatrix Fin.succ Fin.succ =
      (dropTriple z.1.1).X
    simp [secondX, liftPoint, rowThin, dropTriple]
  · fin_cases k
    · refine Units.ext ?_
      show (backTransition (liftPoint (rowThin z) 0).1.config).val.submatrix Fin.succ Fin.succ = _
      simp [backTransition, liftPoint, closurePoint, submatrix_one _ (Fin.succ_injective _)]
    · rfl
  · show ((liftPoint (rowThin z) 0).1.config.Y k).submatrix Fin.succ Fin.succ = _
    fin_cases k
    · ext i j
      simp [liftPoint, rowThin, closurePoint, RowPoint.drop, rowBlock]
    · rfl

theorem reindex_framedBlock_rowThin {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Finset (Root (m + 1) 2) → ConfigPoint (m + 1) 2 → V) (U : Finset (Root (m + 2) 2))
    (z : RowPoint m) :
    Forms.reindex (framedBlock (m + 1)).rootMap (framedBlock (m + 1)).toFun
        (Forms.reindex (Root.succ (n := m + 1) (ℓ := 2))
          (id : ConfigPoint (m + 1) 2 → ConfigPoint (m + 1) 2) f) U
        ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1 =
      ∑ A, Forms.reindexCoeff (Root.succ (n := m + 1) (ℓ := 2)) A U •
        f A (closurePoint z.drop) := by
  refine ((congrFun (congrFun (Forms.reindex_reindex _ _ _ _ f) U) _).trans
    (Forms.reindex_apply _ _ _ _ _)).trans ?_
  refine Finset.sum_congr rfl fun A _ => ?_
  show _ • f A ((framedBlock (m + 1)).toFun _) = _
  rw [framedBlock_rowThin]
  rfl

theorem reindex_forgetRow {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Finset (Root (m + 1) 2) → ConfigPoint (m + 1) 2 → V) (T : Finset (Root (m + 2) 1))
    (z : RowPoint m) :
    Forms.reindex (forgetRow m).rootMap (forgetRow m).toFun
        (Forms.reindex (Root.succ (n := m + 1) (ℓ := 1))
          (id : RestrictedPoint (m + 1) → RestrictedPoint (m + 1))
          (Forms.reindex (fun b : Root (m + 1) 2 => b.moveTo (0 : Fin 1)) closurePoint f)) T z =
      ∑ A, Forms.reindexCoeff (fun b : Root (m + 1) 2 => (b.moveTo (0 : Fin 1)).succ) A T •
        f A (closurePoint z.drop) := by
  refine ((congrFun (congrFun ((congrArg _ (Forms.reindex_reindex _ _ _ _ f)).trans
    (Forms.reindex_reindex _ _ _ _ f)) T) z).trans (Forms.reindex_apply _ _ _ _ _)).trans ?_
  rfl

/-- One component of the operators of the word at a point of the row space. -/
theorem wordCollapse_diff (X : MixedFactorization (configurationSpace (m + 1) 2)
      (potential (m + 1))) (U : Finset (Root (m + 2) 2)) (z : RowPoint m)
    (a : (tensorObj (blockPullback X) (ratioObj (m + 1))).carrier) :
    wordCollapse X ((tensorObj (blockPullback X) (ratioObj (m + 1))).diff U
        ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1 a) =
      (∑ A, Forms.reindexCoeff (Root.succ (n := m + 1) (ℓ := 2)) A U •
        X.diff A (closurePoint z.drop)) (wordCollapse X a) := by
  have hpull : (framedBlock (m + 1)).pull (inflateObj X).diff U
      ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1 =
      ∑ A, Forms.reindexCoeff (Root.succ (n := m + 1) (ℓ := 2)) A U •
        X.diff A (closurePoint z.drop) :=
    reindex_framedBlock_rowThin (V := X.carrier →ₗ[ℂ] X.carrier) X.diff U z
  refine LinearMap.congr_fun (f := (wordCollapse X).toLinearMap ∘ₗ
      (tensorObj (blockPullback X) (ratioObj (m + 1))).diff U
        ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1)
    (g := (∑ A, Forms.reindexCoeff (Root.succ (n := m + 1) (ℓ := 2)) A U •
        X.diff A (closurePoint z.drop)) ∘ₗ (wordCollapse X).toLinearMap)
    (word_ext X fun x c => ?_) a
  show wordCollapse X ((tensorObj (blockPullback X) (ratioObj (m + 1))).diff U
      ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1
      (x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ))) = _
  rw [show (tensorObj (blockPullback X) (ratioObj (m + 1))).diff =
      (framedStrands (m + 1)).leftField (Unit → ℂ) (blockPullback X).diff from
    EquivariantFactorization.tensorObj_constantObj_diff _ _ _]
  refine (wordCollapse_tmul X _ c).trans ?_
  show c () • (framedBlock (m + 1)).pull (inflateObj X).diff U
      ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1 x =
    (∑ A, Forms.reindexCoeff (Root.succ (n := m + 1) (ℓ := 2)) A U •
      X.diff A (closurePoint z.drop)) (wordCollapse X (x ⊗ₜ[ℂ] c : X.carrier ⊗[ℂ] (Unit → ℂ)))
  rw [hpull, wordCollapse_tmul, map_smul]
  rfl

theorem wordCollapse_field (X : MixedFactorization (configurationSpace (m + 1) 2)
      (potential (m + 1))) (T : Finset (Root (m + 2) 1)) (z : RowPoint m)
    (a : (tensorObj (blockPullback X) (ratioObj (m + 1))).carrier) :
    wordCollapse X ((∑ U, Forms.reindexCoeff (fun b : Root (m + 2) 2 => b.moveTo (0 : Fin 1)) U T •
        (tensorObj (blockPullback X) (ratioObj (m + 1))).diff U
          ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1) a) =
      (forgetRow m).pull (inflateForms (restrictField X.diff)) T z (wordCollapse X a) := by
  have hrow : (forgetRow m).pull (inflateForms (restrictField X.diff)) T z =
      ∑ A, Forms.reindexCoeff (fun b : Root (m + 1) 2 => (b.moveTo (0 : Fin 1)).succ) A T •
        X.diff A (closurePoint z.drop) := by
    rw [show restrictField X.diff = Forms.reindex (fun b : Root (m + 1) 2 => b.moveTo (0 : Fin 1))
      closurePoint X.diff from mergeForms_eq_reindex _ _]
    exact reindex_forgetRow (V := X.carrier →ₗ[ℂ] X.carrier) X.diff T z
  refine ((congrArg (wordCollapse X) (LinearMap.sum_apply _ _ _)).trans ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun U _ => (map_smul (wordCollapse X) _ _).trans
      (congrArg (_ • ·) (wordCollapse_diff X U z a))))).trans ?_
  have hsum : ∑ U, Forms.reindexCoeff (fun b : Root (m + 2) 2 => b.moveTo (0 : Fin 1)) U T •
      ∑ A, Forms.reindexCoeff (Root.succ (n := m + 1) (ℓ := 2)) A U •
        X.diff A (closurePoint z.drop) =
      (forgetRow m).pull (inflateForms (restrictField X.diff)) T z := by
    refine Eq.trans ?_ hrow.symm
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_smul]
    exact congrArg (· • _) ((Finset.sum_congr rfl fun U _ => mul_comm _ _).trans
      (Forms.sum_reindexCoeff_mul _ _ A T))
  rw [← hsum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

theorem sectionField_tmul (X : MixedFactorization (configurationSpace (m + 1) 2)
      (potential (m + 1))) (l : ℕ) (T : Finset (Root (m + 2) 1)) (z : RowPoint m)
    (a : (tensorObj (blockPullback X) (ratioObj (m + 1))).carrier)
    (u : ExteriorCoefficient (m + 1) l) :
    sectionField X l T (rowThin z) (a ⊗ₜ u) =
      ((∑ U, Forms.reindexCoeff (fun b : Root (m + 2) 2 => b.moveTo (0 : Fin 1)) U T •
        (tensorObj (blockPullback X) (ratioObj (m + 1))).diff U
          ((columnInclusion (m + 1)).toFun (liftPoint (rowThin z) 0)).1) a) ⊗ₜ u := by
  simp only [sectionField, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.rTensor_tmul,
    TensorProduct.sum_tmul, TensorProduct.smul_tmul']

/-! ### The pieces -/

variable {X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1))}

variable (X) in
/-- The two pieces: without and with the first coordinate. -/
def sectionSplit (k : ℕ) : TraceCoefficient X (k + 1) ≃ₗ[ℂ]
    (closurePiece X (k + 1)).carrier × (closurePiece X k).carrier :=
  TensorProduct.congr (wordCollapse X) (exteriorSplit (m + 1) k).symm ≪≫ₗ
    TensorProduct.prodRight ℂ ℂ X.carrier _ _

variable (X) in
/-- The piece of the power `0`. -/
def sectionSplitZero : TraceCoefficient X 0 ≃ₗ[ℂ] (closurePiece X 0).carrier :=
  TensorProduct.congr (wordCollapse X) (exteriorSplitZero (m + 1)).symm

theorem rowPullback_closurePiece_diff (l : ℕ) (T : Finset (Root (m + 2) 1)) (z : RowPoint m) :
    (rowPullback (closurePiece X l)).diff T z =
      ((forgetRow m).pull (inflateForms (restrictField X.diff)) T z).rTensor _ := by
  have hd : ∀ A y, (closurePiece X l).diff A y = (restrictField X.diff A y).rTensor _ := fun A y =>
    congrFun (congrFun (EquivariantFactorization.tensorObj_constantObj_diff (restrictToClosureObj X)
      (exteriorDualRep (m + 1) l) (isRationalRep_exteriorDualRep l)) A) y
  show (forgetRow m).pull (inflateForms (S := restrictedSpace (m + 1))
    (closurePiece X l).diff) T z = _
  have hR : (∑ B, Forms.reindexCoeff (forgetRow m).rootMap B T • ∑ A,
      Forms.reindexCoeff Root.succ A B • (restrictField X.diff A z.drop).rTensor
        (⋀[ℂ]^l (RowForms (m + 1)))) =
      (∑ B, Forms.reindexCoeff (forgetRow m).rootMap B T • ∑ A,
        Forms.reindexCoeff Root.succ A B • restrictField X.diff A z.drop).rTensor
          (⋀[ℂ]^l (RowForms (m + 1))) := by
    rw [← LinearMap.coe_rTensorHom]
    simp only [map_sum, map_smul]
  simp only [CopyMap.pull, inflateForms, Forms.reindex_apply, hd]
  exact hR

theorem sectionSplit_tmul (a : (tensorObj (blockPullback X) (ratioObj (m + 1))).carrier)
    (p : ⋀[ℂ]^(k + 1) (RowForms (m + 1))) (r : ⋀[ℂ]^k (RowForms (m + 1))) :
    sectionSplit X k (a ⊗ₜ exteriorSplit (m + 1) k (p, r)) =
      ((wordCollapse X a ⊗ₜ[ℂ] p : X.carrier ⊗[ℂ] _),
        (wordCollapse X a ⊗ₜ[ℂ] r : X.carrier ⊗[ℂ] _)) := by
  show TensorProduct.prodRight ℂ ℂ X.carrier _ _
    (wordCollapse X a ⊗ₜ (exteriorSplit (m + 1) k).symm (exteriorSplit (m + 1) k (p, r))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem sectionSplitZero_tmul (a : (tensorObj (blockPullback X) (ratioObj (m + 1))).carrier)
    (p : ⋀[ℂ]^0 (RowForms (m + 1))) :
    sectionSplitZero X (a ⊗ₜ exteriorSplitZero (m + 1) p) =
      (wordCollapse X a ⊗ₜ[ℂ] p : X.carrier ⊗[ℂ] _) := by
  show wordCollapse X a ⊗ₜ (exteriorSplitZero (m + 1)).symm (exteriorSplitZero (m + 1) p) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable (X) in
/-- The part of the moved first coordinate, beside the word. -/
def sectionShift (k : ℕ) (h : EquivGroup Unit (m + 2) 1) :
    (closurePiece X k).carrier →ₗ[ℂ] (closurePiece X (k + 1)).carrier :=
  TensorProduct.map LinearMap.id (frontForm LinearMap.id k (cornerShift h))

/-- **The group on the pieces.** -/
theorem sectionSplit_rep (h : EquivGroup Unit (m + 2) 1) (w : TraceCoefficient X (k + 1)) :
    sectionSplit X k (sectionRep X (k + 1) h w) =
      ((sectionTwist (m + 1) h : ℂˣ) : ℂ) •
        ((closurePiece X (k + 1)).rep (dropHom Unit (m + 1) 1 h) (sectionSplit X k w).1 +
            sectionShift X k h
              ((closurePiece X k).rep (dropHom Unit (m + 1) 1 h) (sectionSplit X k w).2),
          ((cornerCharacter (m + 1) h : ℂˣ) : ℂ) •
            (closurePiece X k).rep (dropHom Unit (m + 1) 1 h) (sectionSplit X k w).2) := by
  rw [sectionRep_apply]
  induction w using TensorProduct.induction_on with
  | zero => simp [Prod.ext_iff]
  | add a b ha hb =>
    simp only [map_add, ha, hb, Prod.fst_add, Prod.snd_add, smul_add, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; abel
    · simp only [Prod.snd_add]
  | tmul a u =>
    obtain ⟨⟨p, r⟩, rfl⟩ := (exteriorSplit (m + 1) k).surjective u
    rw [TensorProduct.map_tmul, exteriorSplit_rep, sectionSplit_tmul, sectionSplit_tmul,
      wordCollapse_rep]
    refine Prod.ext ?_ ?_
    · show ((_ • closureRep X _ (wordCollapse X a)) ⊗ₜ[ℂ] _ : X.carrier ⊗[ℂ] _) =
        _ • (TensorProduct.map (closureRep X (dropHom Unit (m + 1) 1 h))
            (exteriorDualRep (m + 1) (k + 1) (dropHom Unit (m + 1) 1 h))
            (wordCollapse X a ⊗ₜ[ℂ] p : X.carrier ⊗[ℂ] _) +
          TensorProduct.map LinearMap.id (frontForm LinearMap.id k (cornerShift h))
            (TensorProduct.map (closureRep X (dropHom Unit (m + 1) 1 h))
              (exteriorDualRep (m + 1) k (dropHom Unit (m + 1) 1 h))
              (wordCollapse X a ⊗ₜ[ℂ] r : X.carrier ⊗[ℂ] _)))
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.tmul_add]
      exact (TensorProduct.smul_tmul' _ _ _).symm
    · show ((_ • closureRep X _ (wordCollapse X a)) ⊗ₜ[ℂ] (_ • _) : X.carrier ⊗[ℂ] _) =
        _ • _ • TensorProduct.map (closureRep X (dropHom Unit (m + 1) 1 h))
          (exteriorDualRep (m + 1) k (dropHom Unit (m + 1) 1 h))
          (wordCollapse X a ⊗ₜ[ℂ] r : X.carrier ⊗[ℂ] _)
      simp only [TensorProduct.map_tmul, TensorProduct.tmul_smul]
      exact (congrArg _ (TensorProduct.smul_tmul' _ _ _).symm).trans (smul_comm _ _ _)

/-- **The parity on the pieces.** -/
theorem sectionSplit_sign (w : TraceCoefficient X (k + 1)) :
    sectionSplit X k (sectionSign X (k + 1) w) =
      (-1 : ℂ) ^ lowerCount (m + 1) • ((closurePiece X (k + 1)).sign (sectionSplit X k w).1,
        (closurePiece X k).sign (sectionSplit X k w).2) := by
  induction w using TensorProduct.induction_on with
  | zero => simp [Prod.ext_iff]
  | add a b ha hb =>
    simp only [map_add, ha, hb, Prod.fst_add, Prod.snd_add, smul_add, Prod.smul_mk]
    rfl
  | tmul a u =>
    obtain ⟨⟨p, r⟩, rfl⟩ := (exteriorSplit (m + 1) k).surjective u
    show sectionSplit X k (((tensorObj (blockPullback X) (ratioObj (m + 1))).sign a) ⊗ₜ
      exteriorSplit (m + 1) k (p, r)) = _
    rw [sectionSplit_tmul, sectionSplit_tmul, wordCollapse_sign]
    refine Prod.ext ?_ ?_ <;>
      exact TensorProduct.smul_tmul' _ _ _

/-- **The operators on the pieces.** -/
theorem sectionSplit_field (T : Finset (Root (m + 2) 1)) (z : RowPoint m)
    (w : TraceCoefficient X (k + 1)) :
    sectionSplit X k (sectionField X (k + 1) T (rowThin z) w) =
      ((rowPullback (closurePiece X (k + 1))).diff T z (sectionSplit X k w).1,
        (rowPullback (closurePiece X k)).diff T z (sectionSplit X k w).2) := by
  induction w using TensorProduct.induction_on with
  | zero => simp [Prod.ext_iff]
  | add a b ha hb =>
    simp only [map_add, ha, hb, Prod.fst_add, Prod.snd_add]
    rfl
  | tmul a u =>
    obtain ⟨⟨p, r⟩, rfl⟩ := (exteriorSplit (m + 1) k).surjective u
    rw [sectionField_tmul, sectionSplit_tmul, sectionSplit_tmul, wordCollapse_field,
      rowPullback_closurePiece_diff, rowPullback_closurePiece_diff]
    rfl

/-- **The group, in the power `0`.** -/
theorem sectionSplitZero_rep (h : EquivGroup Unit (m + 2) 1) (w : TraceCoefficient X 0) :
    sectionSplitZero X (sectionRep X 0 h w) = ((sectionTwist (m + 1) h : ℂˣ) : ℂ) •
      (closurePiece X 0).rep (dropHom Unit (m + 1) 1 h) (sectionSplitZero X w) := by
  rw [sectionRep_apply]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | tmul a u =>
    obtain ⟨p, rfl⟩ := (exteriorSplitZero (m + 1)).surjective u
    rw [TensorProduct.map_tmul, exteriorSplitZero_rep, sectionSplitZero_tmul,
      sectionSplitZero_tmul, wordCollapse_rep]
    exact (TensorProduct.smul_tmul' _ _ _).symm

/-- **The parity, in the power `0`.** -/
theorem sectionSplitZero_sign (w : TraceCoefficient X 0) :
    sectionSplitZero X (sectionSign X 0 w) = (-1 : ℂ) ^ lowerCount (m + 1) •
      (closurePiece X 0).sign (sectionSplitZero X w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | tmul a u =>
    obtain ⟨p, rfl⟩ := (exteriorSplitZero (m + 1)).surjective u
    show sectionSplitZero X (((tensorObj (blockPullback X) (ratioObj (m + 1))).sign a) ⊗ₜ
      exteriorSplitZero (m + 1) p) = _
    rw [sectionSplitZero_tmul, sectionSplitZero_tmul, wordCollapse_sign]
    exact (TensorProduct.smul_tmul' _ _ _).symm

/-- **The operators, in the power `0`.** -/
theorem sectionSplitZero_field (T : Finset (Root (m + 2) 1)) (z : RowPoint m)
    (w : TraceCoefficient X 0) :
    sectionSplitZero X (sectionField X 0 T (rowThin z) w) =
      (rowPullback (closurePiece X 0)).diff T z (sectionSplitZero X w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a u =>
    obtain ⟨p, rfl⟩ := (exteriorSplitZero (m + 1)).surjective u
    rw [sectionField_tmul, sectionSplitZero_tmul, sectionSplitZero_tmul, wordCollapse_field,
      rowPullback_closurePiece_diff]
    rfl

end OblomkovRozansky.Markov

end
