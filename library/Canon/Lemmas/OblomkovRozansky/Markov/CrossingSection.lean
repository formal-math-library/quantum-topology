/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingLevels
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingThin
import Canon.Lemmas.OblomkovRozansky.Markov.StrandsSection

/-!
# A level against the first crossing on the column section

A level of a word against the first crossing, restricted to the column section, is given by the
entries of the crossing at one copy and by the operators of the word, which there come from the
thin space.  So its Čech homology is that of its bottom on the row space.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.sectionMonomials`: the monomials of the restricted level.
* `OblomkovRozansky.Markov.sectionRep`, `OblomkovRozansky.Markov.sectionField`: what stands beside
  the crossing.

## Main results

* `OblomkovRozansky.Markov.isCrossingSlice_crossingLevel`.
* `OblomkovRozansky.Markov.nonempty_homology_crossingLevel_rowLevel`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (tensorObj)
open OblomkovRozansky (componentAt monomialAt)
open scoped TensorProduct

namespace MatrixFactorization.Forms

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] [Fintype I] [Fintype J]
  [Fintype K]

/-- The coefficients of two maps of generators compose. -/
theorem sum_reindexCoeff_mul (e : I → J) (e' : J → K) (A : Finset I) (T : Finset K) :
    ∑ U, reindexCoeff e A U * reindexCoeff e' U T = reindexCoeff (e' ∘ e) A T := by
  have h := congrFun (congrFun (reindex_reindex (V := ℂ) (Z'' := Unit) e (id : Unit → Unit) e'
    (id : Unit → Unit) (single A fun _ => 1)) T) ()
  rw [reindex_single, reindex_apply, reindex_single, monomialImage_single_apply, smul_eq_mul,
    mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [monomialImage_single_apply, smul_eq_mul, mul_one]
  ring

end MatrixFactorization.Forms

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart)

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ}

/-! ### The operators of the word on the section -/

theorem framedBlock_columnInclusion (y : (columnSection n).Point) :
    (framedBlock n).toFun ((columnInclusion n).toFun y).1 =
      (framedBlock n).toFun ((columnInclusion n).toFun (liftPoint (thinPoint y) 0)).1 := by
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · show (secondX y.1.config).submatrix Fin.succ Fin.succ =
      (secondX (liftPoint (thinPoint y) 0).1.config).submatrix Fin.succ Fin.succ
    simp [secondX, y.2.2.1, liftPoint, thinPoint]
  · fin_cases k
    · refine Units.ext ?_
      show (backTransition y.1.config).val.submatrix Fin.succ Fin.succ =
        (backTransition (liftPoint (thinPoint y) 0).1.config).val.submatrix Fin.succ Fin.succ
      simp [backTransition, y.2.1, y.2.2.1, liftPoint]
    · rfl
  · show (y.1.config.Y k).submatrix Fin.succ Fin.succ =
      ((liftPoint (thinPoint y) 0).1.config.Y k).submatrix Fin.succ Fin.succ
    fin_cases k <;> rfl

variable (X : MixedFactorization (configurationSpace n 2) (potential n)) (k : ℕ)

/-- The operators of the word depend on the point of rank `n` only. -/
theorem blockTensor_diff_congr (U : Finset (Root (n + 1) 2)) {w w' : (framedStrands n).Point}
    (h : (framedBlock n).toFun w = (framedBlock n).toFun w') :
    (tensorObj (blockPullback X) (ratioObj n)).diff U w =
      (tensorObj (blockPullback X) (ratioObj n)).diff U w' := by
  have hd : ∀ w, (blockPullback X).diff U w = (framedBlock n).pull (inflateObj X).diff U w :=
    fun _ => rfl
  have hp : (framedBlock n).pull (inflateObj X).diff U w =
      (framedBlock n).pull (inflateObj X).diff U w' := by
    simp only [CopyMap.pull, Forms.reindex_apply, h]
  rw [ratioObj, EquivariantFactorization.tensorObj_constantObj_diff]
  exact congrArg (LinearMap.rTensor _) ((hd w).trans (hp.trans (hd w').symm))

/-- The parity of what stands beside the crossing. -/
def sectionSign : Module.End ℂ (TraceCoefficient X k) :=
  (tensorObj (blockPullback X) (ratioObj n)).sign.rTensor (ExteriorCoefficient n k)

theorem sectionSign_sectionSign (m : TraceCoefficient X k) :
    sectionSign X k (sectionSign X k m) = m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a u => simp [sectionSign, EquivariantFactorization.sign_sign]

/-- The group on what stands beside the crossing, on the section. -/
def sectionRep : Representation ℂ (EquivGroup Unit (n + 1) 1) (TraceCoefficient X k) :=
  (columnInclusion n).pullRep
    ((tensorObj (blockPullback X) (ratioObj n)).rep.tprod (frameExteriorRep (n + 1) 2 k))

theorem sectionRep_apply (h : EquivGroup Unit (n + 1) 1) :
    sectionRep X k h = TensorProduct.map
      ((tensorObj (blockPullback X) (ratioObj n)).rep (closureHom (n + 1) h))
      (exteriorDualRep (n + 1) k h) := by
  rw [← frameExteriorRep_closureHom]
  rfl

theorem isRationalRep_sectionRep : IsRationalRep unitFunctions (sectionRep X k) :=
  (columnInclusion n).isRationalRep_pullRep (isRationalRep_tprod
    (tensorObj (blockPullback X) (ratioObj n)).rational (isRationalRep_frameExteriorRep k))

/-- The operators of the word on the thin space. -/
def sectionField : (thinSpace n).Field (TraceCoefficient X k) (TraceCoefficient X k) := fun T z =>
  ∑ U, Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) U T •
    ((tensorObj (blockPullback X) (ratioObj n)).diff U
      ((columnInclusion n).toFun (liftPoint z 0)).1).rTensor (ExteriorCoefficient n k)

theorem sectionSign_diff (T : Finset (Root (n + 1) 2)) (w : (framedStrands n).Point)
    (m : TraceCoefficient X k) :
    sectionSign X k (((tensorObj (blockPullback X) (ratioObj n)).diff T w).rTensor
        (ExteriorCoefficient n k) m) =
      (-1 : ℂ) ^ (1 + T.card) • ((tensorObj (blockPullback X) (ratioObj n)).diff T w).rTensor
        (ExteriorCoefficient n k) (sectionSign X k m) := by
  set A := tensorObj (blockPullback X) (ratioObj n) with hA
  have hd : A.sign ∘ₗ A.diff T w = ((-1 : ℂ) ^ (1 + T.card)) • (A.diff T w ∘ₗ A.sign) :=
    LinearMap.ext fun a => (A.homogeneous.parity T w a).trans (by
      rw [show (1 : ℤ) + T.card = ((1 + T.card : ℕ) : ℤ) by omega, zpow_natCast]
      rfl)
  exact LinearMap.congr_fun ((LinearMap.rTensor_comp _ A.sign (A.diff T w)).symm.trans
    ((congrArg (LinearMap.rTensor (ExteriorCoefficient n k)) hd).trans
      ((LinearMap.rTensor_smul _ _ _).trans
        (congrArg (_ • ·) (LinearMap.rTensor_comp _ (A.diff T w) A.sign))))) m

theorem sectionSign_pow_diff (T : Finset (Root (n + 1) 2)) (w : (framedStrands n).Point) (p : ℕ)
    (m : TraceCoefficient X k) :
    (sectionSign X k ^ p) ((-1 : ℂ) ^ ((1 + T.card) * p) •
        ((tensorObj (blockPullback X) (ratioObj n)).diff T w).rTensor (ExteriorCoefficient n k)
          ((sectionSign X k ^ p) m)) =
      ((tensorObj (blockPullback X) (ratioObj n)).diff T w).rTensor (ExteriorCoefficient n k) m := by
  have h := (pow_comm_of_parity (k := 1 + T.card) (sectionSign_diff X k T w) p
    ((sectionSign X k ^ p) m)).trans (congrArg (fun x => _ • ((tensorObj (blockPullback X)
      (ratioObj n)).diff T w).rTensor (ExteriorCoefficient n k) x)
        (pow_pow_self (sectionSign_sectionSign X k) p m))
  rw [LinearMap.map_smul, h, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

theorem sectionSign_rep (h : EquivGroup Unit (n + 1) 1) (m : TraceCoefficient X k) :
    sectionSign X k (sectionRep X k h m) = sectionRep X k h (sectionSign X k m) := by
  rw [sectionRep_apply]
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a u => simp [sectionSign, EquivariantFactorization.sign_rep]

theorem sectionSign_pow_rep (h : EquivGroup Unit (n + 1) 1) (p : ℕ) (m : TraceCoefficient X k) :
    (sectionSign X k ^ p) (sectionRep X k h ((sectionSign X k ^ p) m)) = sectionRep X k h m := by
  induction p generalizing m with
  | zero => rfl
  | succ p ih =>
    conv_lhs => arg 1; rw [pow_succ]
    conv_lhs => arg 2; rw [pow_succ']
    rw [Module.End.mul_apply, Module.End.mul_apply, sectionSign_rep, sectionSign_sectionSign]
    exact ih m

theorem pow_pow_of_even {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Module.End ℂ W}
    (hσ : ∀ m, σ (σ m) = m) {a b c : ℕ} (h : Even (a + b + c)) (m : W) :
    (σ ^ a) ((σ ^ b) m) = (σ ^ c) m := by
  obtain ⟨q, hq⟩ := h
  conv_lhs => rw [← pow_pow_self hσ c m]
  rw [← Module.End.mul_apply, ← pow_add, ← Module.End.mul_apply, ← pow_add, hq, pow_add,
    Module.End.mul_apply]
  exact pow_pow_self hσ q _

/-! ### The formulas -/

section Formulas

variable {D : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
  {i : Fin (n + 1 - 1)} {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ} {p₀ : ℕ}
  {e : Module.Basis (Finset (Root (n + 1) 2)) ℂ D.carrier}

variable (n) in
/-- The monomials of a level, by their block. -/
def levelMonomialEquiv (i : Fin (n + 1 - 1)) (v : ℕ) :
    LevelMonomial i v ≃ LevelIndex (blockRoot n) (crossingRoots i) v :=
  Equiv.subtypeEquivRight fun A => by rw [isBlockFree_iff_disjoint, and_comm]

/-- The monomials of the level, twisted by the parity. -/
def sectionMonomials (v : ℕ) :
    (LevelIndex (blockRoot n) (crossingRoots i) v → TraceCoefficient X k) ≃ₗ[ℂ]
      (LevelMonomial i v → TraceCoefficient X k) :=
  (LinearEquiv.funCongrLeft ℂ (TraceCoefficient X k) (levelMonomialEquiv n i v)).trans
    (LinearEquiv.piCongrRight fun A : LevelMonomial i v =>
      involutionPower (sectionSign X k) (sectionSign_sectionSign X k) A.1.card)

theorem sectionMonomials_apply {v : ℕ}
    (f : LevelIndex (blockRoot n) (crossingRoots i) v → TraceCoefficient X k)
    (A : LevelMonomial i v) :
    sectionMonomials X k v f A =
      (sectionSign X k ^ A.1.card) (f (levelMonomialEquiv n i v A)) :=
  rfl

theorem sectionMonomials_symm_single {v : ℕ} (A : LevelMonomial i v) (m : TraceCoefficient X k) :
    (sectionMonomials X k v).symm (Pi.single A m) =
      Pi.single (levelMonomialEquiv n i v A) ((sectionSign X k ^ A.1.card) m) := by
  rw [LinearEquiv.symm_apply_eq]
  funext B
  rw [sectionMonomials_apply]
  rcases eq_or_ne B A with rfl | hB
  · rw [Pi.single_eq_same, Pi.single_eq_same, pow_pow_self (sectionSign_sectionSign X k)]
  · rw [Pi.single_eq_of_ne hB, Pi.single_eq_of_ne fun h => hB ((levelMonomialEquiv n i v).injective h),
      map_zero]

variable (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
include hS

theorem even_of_crossingEntry_ne_zero {T : Finset (Root (n + 1) 2)} {w : (framedStrands n).Point}
    {C C' : Finset (Root (n + 1) 2)} (h : crossingEntry e T w C C' ≠ 0) :
    Even (C'.card + C.card + (1 + T.card)) := by
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hc, hU⟩ := mul_ne_zero_iff.1 hU
  have hT := (Forms.eq_image_of_reindexCoeff_ne_zero _ hc).2
  have hp := congrArg (fun x => e.repr x C') (D.homogeneous.parity U (crossingPoint w) (e C))
  have hsign : ∀ x, e.repr (D.sign x) C' = (-1 : ℂ) ^ (p₀ + C'.card) * e.repr x C' := fun x => by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, hS.sign, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Module.Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single C' (fun B _ hB => by simp [hB.symm]) (by simp), Finsupp.single_eq_same]
    ring
  simp only [hsign, map_smul, Finsupp.smul_apply, hS.sign, smul_eq_mul] at hp
  rw [show (1 : ℤ) + U.card = ((1 + T.card : ℕ) : ℤ) by omega, zpow_natCast, ← mul_assoc,
    ← pow_add, mul_left_inj' hU] at hp
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have he : (-1 : ℂ) ^ (p₀ + C'.card + (1 + T.card + (p₀ + C.card))) = -1 :=
    Odd.neg_one_pow (by
      obtain ⟨q, hq⟩ := hodd
      exact ⟨q + p₀, by omega⟩)
  rw [pow_add, hp, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩] at he
  norm_num at he

omit hS in
theorem levelIncl_single {v : ℕ} (C : LevelIndex (blockRoot n) (crossingRoots i) v)
    (m : TraceCoefficient X k) :
    levelIncl (blockRoot n) (traceMonomials X k e) (crossingRoots i) v (Pi.single C m) =
      monomialAt (traceMonomials X k e) C.1 m := by
  rw [levelIncl, LinearMap.sum_apply, Finset.sum_eq_single C (fun B _ hB => ?_)
    fun h => absurd (Finset.mem_univ C) h]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hB, map_zero]

omit hS in
/-- An operator along the twisted monomials of a level. -/
theorem sectionMonomials_component {v : ℕ}
    (L : (blockTrace X (exteriorTwist k D)).carrier →ₗ[ℂ] (blockTrace X (exteriorTwist k D)).carrier)
    (A A' : LevelMonomial i v) (m : TraceCoefficient X k) :
    sectionMonomials X k v (levelProj (blockRoot n) (traceMonomials X k e) (crossingRoots i) v
        (L (levelIncl (blockRoot n) (traceMonomials X k e) (crossingRoots i) v
          ((sectionMonomials X k v).symm (Pi.single A m))))) A' =
      (sectionSign X k ^ A'.1.card) (componentAt (traceMonomials X k e) A'.1
        (L (monomialAt (traceMonomials X k e) A.1 ((sectionSign X k ^ A.1.card) m)))) := by
  rw [sectionMonomials_apply, sectionMonomials_symm_single, levelProj_apply, levelIncl_single]
  rfl

variable (hi : i.val = 0) (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) (v : ℕ)
include hi hχ₀

/-- The group along the monomials of the restricted level. -/
theorem sectionMonomials_rep (h : EquivGroup Unit (n + 1) 1) (A A' : LevelMonomial i v)
    (m : TraceCoefficient X k) :
    sectionMonomials X k v ((columnObj (crossingLevelObj X k hS hi hχ₀ v)).rep h
        ((sectionMonomials X k v).symm (Pi.single A m))) A' =
      e.coord A'.1 (D.rep (closureHom (n + 1) h) (e A.1)) • sectionRep X k h m := by
  refine (congrArg (fun f => sectionMonomials X k v f A')
    ((columnObj_rep _ _ _).trans
      ((isMonomialLevels_traceMonomials X k hS hi hχ₀).levelObj_rep v _ _))).trans
    ((sectionMonomials_component X k _ A A' m).trans
      ((congrArg (sectionSign X k ^ A'.1.card) (componentAt_traceMonomials_rep X k hS
        (closureHom (n + 1) h) A.1 A'.1 ((sectionSign X k ^ A.1.card) m))).trans ?_))
  change (sectionSign X k ^ A'.1.card) (e.coord A'.1 (D.rep (closureHom (n + 1) h) (e A.1)) •
    sectionRep X k h ((sectionSign X k ^ A.1.card) m)) = _
  by_cases hc : e.coord A'.1 (D.rep (closureHom (n + 1) h) (e A.1)) = 0
  · rw [hc, zero_smul, map_zero, zero_smul]
  · rw [map_smul, (isRaise_of_coord_rep_ne_zero hi hS hc).card_eq]
    exact congrArg (_ • ·) (sectionSign_pow_rep X k h A.1.card m)

/-- The parity along the monomials of the restricted level. -/
theorem sectionMonomials_sign (A A' : LevelMonomial i v) (m : TraceCoefficient X k) :
    sectionMonomials X k v ((columnObj (crossingLevelObj X k hS hi hχ₀ v)).sign
        ((sectionMonomials X k v).symm (Pi.single A m))) A' =
      if A = A' then (-1 : ℂ) ^ (p₀ + A.1.card) • sectionSign X k m else 0 := by
  refine (congrArg (fun f => sectionMonomials X k v f A')
    ((isMonomialLevels_traceMonomials X k hS hi hχ₀).levelObj_sign v _)).trans
    ((sectionMonomials_component X k _ A A' m).trans
      ((congrArg (sectionSign X k ^ A'.1.card) (componentAt_traceMonomials_sign X k hS
        A.1 A'.1 ((sectionSign X k ^ A.1.card) m))).trans ?_))
  rcases eq_or_ne A A' with rfl | hne
  · rw [if_pos rfl, if_pos rfl, map_smul]
    refine congrArg (_ • ·) ?_
    change (sectionSign X k ^ A.1.card) (sectionSign X k ((sectionSign X k ^ A.1.card) m)) = _
    rw [← Module.End.mul_apply (sectionSign X k ^ A.1.card), ← pow_succ, pow_succ',
      Module.End.mul_apply, pow_pow_self (sectionSign_sectionSign X k)]
  · rw [if_neg hne, if_neg fun h => hne (Subtype.ext h.symm), map_zero]

omit hS hi hχ₀ in
/-- The entries of the crossing with the forms of one copy. -/
theorem sliceEntry_eq_sum_crossingEntry (T : Finset (Root (n + 1) 1))
    (y : (columnSection n).Point) (A A' : Finset (Root (n + 1) 2)) :
    sliceEntry e T y A A' = ∑ U,
      Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) U T *
        crossingEntry e U ((columnInclusion n).toFun y).1 A A' := by
  simp only [crossingEntry, Finset.mul_sum]
  rw [Finset.sum_comm, sliceEntry]
  refine Finset.sum_congr rfl fun V _ => ?_
  have hf : ((fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) ∘ (crossingMap n).rootMap) =
      fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1) := rfl
  conv_lhs => rw [← hf, ← Forms.sum_reindexCoeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  change _ * _ * e.repr (D.diff V (swapPoint y) (e A)) A' = _
  ring_nf
  rfl

omit hi hχ₀ in
/-- One operator of the trace along the twisted monomials of a level. -/
theorem sectionMonomials_trace_diff {v : ℕ} (U : Finset (Root (n + 1) 2))
    (w : (framedStrands n).Point) (A A' : LevelMonomial i v) (m : TraceCoefficient X k) :
    sectionMonomials X k v (levelProj (blockRoot n) (traceMonomials X k e) (crossingRoots i) v
      ((blockTrace X (exteriorTwist k D)).diff U w
        (levelIncl (blockRoot n) (traceMonomials X k e) (crossingRoots i) v
          ((sectionMonomials X k v).symm (Pi.single A m))))) A' =
      (if A = A' then ((tensorObj (blockPullback X) (ratioObj n)).diff U w).rTensor
          (ExteriorCoefficient n k) m else 0) +
        crossingEntry e U w A.1 A'.1 • (sectionSign X k ^ (1 + U.card)) m := by
  refine ((sectionMonomials_component X k ((blockTrace X (exteriorTwist k D)).diff U w) A A'
      m).trans ((congrArg (sectionSign X k ^ A'.1.card) (componentAt_traceMonomials_diff X k hS U w
        A.1 A'.1 ((sectionSign X k ^ A.1.card) m))).trans
        ((map_add _ _ _).trans (add_comm _ _)))).trans ?_
  congr 1
  · rcases eq_or_ne A A' with rfl | hne
    · rw [if_pos rfl, if_pos rfl]
      exact sectionSign_pow_diff X k U w A.1.card m
    · rw [if_neg hne, if_neg fun h => hne (Subtype.ext h.symm), map_zero]
  · refine (map_smul _ _ _).trans ?_
    by_cases hc : crossingEntry e U w A.1 A'.1 = 0
    · rw [hc, zero_smul, zero_smul]
    · refine congrArg (_ • ·) ?_
      exact pow_pow_of_even (sectionSign_sectionSign X k) (even_of_crossingEntry_ne_zero hS hc) m

/-- The operators along the monomials of the restricted level. -/
theorem sectionMonomials_diff (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point)
    (A A' : LevelMonomial i v) (m : TraceCoefficient X k) :
    sectionMonomials X k v ((columnObj (crossingLevelObj X k hS hi hχ₀ v)).diff T y
        ((sectionMonomials X k v).symm (Pi.single A m))) A' =
      (if A = A' then sectionField X k T (thinPoint y) m else 0) +
        sliceEntry e T y A.1 A'.1 • (sectionSign X k ^ (1 + T.card)) m := by
  let c : Finset (Root (n + 1) 2) → ℂ := fun U =>
    Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) U T
  let g : Finset (Root (n + 1) 2) →
      (LevelIndex (blockRoot n) (crossingRoots i) v → TraceCoefficient X k) := fun U =>
    levelProj (blockRoot n) (traceMonomials X k e) (crossingRoots i) v
      ((blockTrace X (exteriorTwist k D)).diff U ((columnInclusion n).toFun y).1
        (levelIncl (blockRoot n) (traceMonomials X k e) (crossingRoots i) v
          ((sectionMonomials X k v).symm (Pi.single A m))))
  have hf : (columnObj (crossingLevelObj X k hS hi hχ₀ v)).diff T y
      ((sectionMonomials X k v).symm (Pi.single A m)) =
        ((∑ U, c U • g U : LevelIndex (blockRoot n) (crossingRoots i) v → TraceCoefficient X k)) :=
    (columnObj_diff _ _ _ _).trans (Finset.sum_congr rfl fun U _ => congrArg (_ • ·)
      ((isMonomialLevels_traceMonomials X k hS hi hχ₀).levelObj_diff v U
        ((columnInclusion n).toFun y) _))
  have hg : ∀ U, sectionMonomials X k v (g U) A' = _ := fun U =>
    sectionMonomials_trace_diff X k hS U ((columnInclusion n).toFun y).1 A A' m
  refine (congrArg (fun f => sectionMonomials X k v f A') hf).trans ?_
  clear hf
  clear_value g
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hg, smul_add,
    Finset.sum_add_distrib, c]
  congr 1
  · rcases eq_or_ne A A' with rfl | hne
    · rw [if_pos rfl, sectionField, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [if_pos rfl, LinearMap.smul_apply]
      exact congrArg (_ • ·) (LinearMap.congr_fun (congrArg (LinearMap.rTensor _)
        (blockTensor_diff_congr X U (framedBlock_columnInclusion y))) m)
    · simp only [if_neg hne, smul_zero, Finset.sum_const_zero]
  · rw [sliceEntry_eq_sum_crossingEntry, Finset.sum_smul]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hT : Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) U T = 0
    · simp only [hT, zero_mul, zero_smul]
    · rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ hT).2, mul_smul]

/-- **The formulas of a level on the section.** -/
theorem isCrossingSlice_crossingLevel :
    IsCrossingSlice e (columnObj (crossingLevelObj X k hS hi hχ₀ v)) (sectionMonomials X k v)
      (sectionRep X k) (sectionSign X k) (sectionField X k) p₀ where
  sign_sign := sectionSign_sectionSign X k
  rational := isRationalRep_sectionRep X k
  rep := sectionMonomials_rep X k hS hi hχ₀ v
  sign := sectionMonomials_sign X k hS hi hχ₀ v
  diff := sectionMonomials_diff X k hS hi hχ₀ v

end Formulas

section Row

variable {m : ℕ} (X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)))
  (k : ℕ) {D : MixedFactorization (configurationSpace (m + 1 + 1) 2) (potential (m + 1 + 1))}
  {i : Fin (m + 1 + 1 - 1)} {χ₀ : StrongGroup (GL (Fin (m + 1 + 1)) ℂ) (m + 1 + 1) 2 → ℂˣ}
  {p₀ : ℕ} {e : Module.Basis (Finset (Root (m + 1 + 1) 2)) ℂ D.carrier}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
  (hi : i.val = 0) (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) (v : ℕ)

/-- The homology of a factorisation on the triangular points with the formulas of a level on the
section is that of the bottom of the level. -/
theorem nonempty_homology_rowLevel_of_columnObj {M : Type} [AddCommGroup M] [Module ℂ M]
    {P : MixedFactorization (triangularSpace (m + 1))
      (0 : (triangularSpace (m + 1)).Point → ℂ)}
    {Ψ : (columnObj P).carrier ≃ₗ[ℂ] (LevelMonomial i v → M)}
    {ρ : Representation ℂ (EquivGroup Unit (m + 1 + 1) 1) M} {σ : Module.End ℂ M}
    {d : (thinSpace (m + 1)).Field M M} {p₁ : ℕ}
    (hP : IsCrossingSlice e (columnObj P) Ψ ρ σ d p₁) (hX : D.LeftTrivial) (q t : ℤ) (ε : ZMod 2) :
    Nonempty ((P.cechModule (triangularCover (m + 1))).Homology Finset.univ
        (cochainDegree (m + 1 + 1) 2 q t ε) ≃ₗ[ℂ]
      ((IsCrossingSlice.rowLevel hi hP hS hX).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 1 + 1) 1 q t ε)) := by
  obtain ⟨a⟩ := nonempty_homology_columnObj P q t ε
  obtain ⟨b⟩ := IsCrossingSlice.nonempty_homology_rowLevel hi hP hS hX
    (cochainDegree (m + 1 + 1) 1 q t ε)
  exact ⟨a.trans b⟩

/-- **The homology of a level is that of its bottom on the row space.** -/
theorem nonempty_homology_crossingLevel_rowLevel (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((crossingLevelObj X k hS hi hχ₀ v).cechModule (triangularCover (m + 1))).Homology
        Finset.univ (cochainDegree (m + 1 + 1) 2 q t ε) ≃ₗ[ℂ]
      ((IsCrossingSlice.rowLevel hi (isCrossingSlice_crossingLevel X k hS hi hχ₀ v) hS
          (leftTrivial hS hχ₀)).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 1 + 1) 1 q t ε)) := by
  exact nonempty_homology_rowLevel_of_columnObj hS hi v
    (isCrossingSlice_crossingLevel X k hS hi hχ₀ v) (leftTrivial hS hχ₀) q t ε

end Row

end OblomkovRozansky.Markov
