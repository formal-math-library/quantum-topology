/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.UnitAugmentation

/-!
# The unit maps are acyclic

The two stages of the unit pulled back along `π₁₂` lead from the free module of `U ⋆ Y` to the
forms on the diagonal of the middle copy fixed by its torus, and on to the free module of `Y`; the
composite is the left unit map, which is therefore an acyclic map. The same holds along `π₂₃` for
`Y ⋆ U`.

## Main results

* `OblomkovRozansky.IsSplitBasis.isAcyclicMap_leftUnitMap`,
  `OblomkovRozansky.IsSplitBasis.isAcyclicMap_rightUnitMap`.
-/

noncomputable section

open MatrixFactorization TensorProduct EquivariantFactorization
open MatrixFactorization.BorelSpace (locusColumn)

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

namespace IsSplitBasis

variable {n : ℕ} {U Y C : MixedFactorization (configurationSpace n 2) (potential n)}
  {eb : Module.Basis (Finset (Root n 2)) ℂ U.carrier}
  (hS : IsSplitBasis unitRow unitRowWeight unitBottom (lowerCount n) (framedRoots n) eb)
include hS

set_option maxRecDepth 4000 in
/-- The two stages of the unit along `π₁₂`, from the fixed forms on the whole space. -/
theorem isAcyclicMap_leftStages (hU : U.LeftTrivial) (hY : Y.LeftTrivial)
    {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ (U.carrier ⊗[ℂ] Y.carrier)}
    {D : Module.End ℂ ((configurationSpace n 3).LocusForms ⊤ (U.carrier ⊗[ℂ] Y.carrier))}
    (hw : IntertwinesUpTo ((configurationSpace n 3).locusAction ⊤ ρ)
      ((configurationSpace n 3).locusAction ⊤ ρ) (degreeCharacter n 3 1) D)
    (hD : IsSemilinearFactor ScalarForms.parity (configurationSpace n 3).invariantCe
      ((proj13 n).toMorphism.invariantComap
        (invariantPotential (potential_mem_leftInvariants n))) D)
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤)
    (hρ' : ∀ x, ρ x = TensorProduct.map (leftFactorAction U x) (rightFactorAction Y x))
    (hcol : locusColumn D = tensorColumn (W := U.carrier) (U := Y.carrier) U.sign
      (pullColumn (Root.mapCopy (n := n) (proj12 n).copies)
        (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point) => (proj12 n).toFun z.1) (totalColumn U hU))
      (pullColumn (Root.mapCopy (n := n) (proj23 n).copies)
        (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point) => (proj23 n).toFun z.1) (totalColumn Y hY)))
    {hC : C.LeftTrivial}
    {f : (configurationSpace n 2).InvariantForms ⊗[ℂ] C.carrier →ₗ[ℂ]
      (proj13 n).locusInvariants ⊤ ρ}
    (hf : IsAcyclicMap (potential n) C.freeAction ((proj13 n).locusInvariantsAction ⊤ ρ)
      (freeTotal hC) ((proj13 n).fixedEnd hw) f) :
    IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC) (freeTotal hY)
      (unitRestriction Y 0 ∘ₗ
        (configurationSpace n 3).locusPullback (diagonalLocus n 0) Y.carrier ∘ₗ
        ((configurationSpace n 3).locusBaseChange (diagonalLocus n 0)
          ((TensorProduct.lid ℂ Y.carrier).toLinearMap ∘ₗ (splitBottom eb (framedRoots n)).rTensor
              Y.carrier)).restrictScalars ℂ ∘ₗ
        ((configurationSpace n 3).locusRestrict (U.carrier ⊗[ℂ] Y.carrier) le_top).restrictScalars
            ℂ ∘ₗ
        ((proj13 n).locusInvariants ⊤ ρ).subtype ∘ₗ f) := by
  classical
  have hF := potential_mem_leftInvariants n
  -- first stage
  have hgr₁ : ∀ x (B B' : Finset {a // a ∉ framedRoots n}), B ≠ B' → ∀ v,
      componentAt (splitEquiv eb (framedRoots n)) B'
        (leftFactorAction U x (monomialAt (splitEquiv eb (framedRoots n)) B v)) = 0 :=
    fun x => hS.componentAt_splitEquiv_generatorAction _
  have hM₁ := IsRelativeKoszulModel.tensorLeft (W := U.carrier) (U := Y.carrier)
    (Φ := splitEquiv eb (framedRoots n))
    (row := fun a : {a // a ∉ framedRoots n} => pullInvariant (proj12 n) (unitRow_mem a.1))
    hD hw hρ
    (ρU := rightFactorAction Y) hρ' hgr₁
    (generatorAction_neg_one U) hcol
    ((hS.isKoszulColumns_splitEquiv hU).pull _ _)
  have hP₁ := isRelativePresentation_transitionRows (isPairProjection_proj12 n)
    (P := framedRoots n) subset_rfl (fun z => mem_triangularLocus_iff) (fun a _ => rfl) unitRow_mem
  have hcol₁ := RelativeAugmentation.locusColumn_bottomTotal_tensorLeft hM₁ hP₁ hgr₁
    (generatorAction_neg_one U) hcol
    (fun u T z => pullColumn_restrict _ _
      (fun z : (proj12 n).preimageLocus (triangularLocus n) =>
        (⟨z.1, hP₁.le z.2⟩ : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point))) _ u T z)
  rw [bottomColumn_pullColumn _
    (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point) =>
      (proj12 n).toFun z.1) (Subtype.val : triangularLocus n → _) (totalColumn U hU)
    (fun z : (proj12 n).preimageLocus (triangularLocus n) => ⟨z.1, hP₁.le z.2⟩)
    (fun z : (proj12 n).preimageLocus (triangularLocus n) =>
      (⟨(proj12 n).toFun z.1, z.2⟩ : triangularLocus n)) fun z => rfl] at hcol₁
  -- second stage
  have hgr₂ : ∀ x (B B' : Finset {a // a ∈ framedRoots n}), B ≠ B' → ∀ v,
      componentAt (complementEquiv {a // a ∈ framedRoots n}) B'
        (gradedPart hgr₁ x (monomialAt (complementEquiv {a // a ∈ framedRoots n}) B v)) = 0 :=
    fun x => hS.componentAt_complementEquiv_generatorAction _
  have hρ₂ : ∀ x, RelativeAugmentation.bottomAction hM₁ x =
      TensorProduct.map (gradedPart hgr₁ x) (rightFactorAction Y x) :=
    fun x => RelativeAugmentation.bottomAction_tensorLeft hM₁ hρ' x
  have hM₂ := IsRelativeKoszulModel.tensorLeft (W := Finset {a // a ∈ framedRoots n} → ℂ)
    (U := Y.carrier) (Φ := complementEquiv {a // a ∈ framedRoots n})
    (row := fun a : {a // a ∈ framedRoots n} => pullInvariant (proj12 n) (unitDual_mem a.1))
    (RelativeAugmentation.isSemilinearFactor_bottomTotal hM₁ hP₁)
    (RelativeAugmentation.intertwinesUpTo_bottomTotal hM₁ hP₁)
    (RelativeAugmentation.iSup_weightVectors_bottomAction hM₁)
    (ρW := gradedPart hgr₁) (ρU := rightFactorAction Y)
    hρ₂ hgr₂
    (congrArg (bottomPart (splitEquiv eb (framedRoots n))) (generatorAction_neg_one U))
    hcol₁ ((hS.isKoszulColumns_complementEquiv hU (f := (Subtype.val : triangularLocus n → _))
      (q := fun a => unitDual a.1) fun z => hasDualAt_unit z.2).pull _ _)
  have hP₂ : IsRelativePresentation (configurationSpace n 3)
      ((proj12 n).preimageLocus (triangularLocus n)) (diagonalLocus n 0)
      fun a : {a // a ∈ framedRoots n} => pullInvariant (proj12 n) (unitDual_mem a.1) :=
    preimageLocus_proj12_triangularGraph n ▸
      isRelativePresentation_unitDual (isPairProjection_proj12 n)
  have hcol₂ := RelativeAugmentation.locusColumn_bottomTotal_tensorLeft hM₂ hP₂ hgr₂
    (congrArg (bottomPart (splitEquiv eb (framedRoots n))) (generatorAction_neg_one U)) hcol₁
    (fun u T z => pullColumn_restrict _ _
      (fun z : diagonalLocus n 0 =>
        (⟨z.1, hP₂.le z.2⟩ : (proj12 n).preimageLocus (triangularLocus n))) _ u T z)
  rw [bottomColumn_pullColumn _
    (fun z : (proj12 n).preimageLocus (triangularLocus n) =>
      (⟨(proj12 n).toFun z.1, z.2⟩ : triangularLocus n)) id _
    (fun z : diagonalLocus n 0 => ⟨z.1, hP₂.le z.2⟩)
    (fun z : diagonalLocus n 0 => (⟨(proj12 n).toFun z.1, hP₂.le z.2⟩ : triangularLocus n))
    fun z => rfl,
    hS.bottomColumn_eq_zero hU (Subtype.val : triangularLocus n → _)
      (fun r a _ => exists_lie_unitRow_self r a) (fun a => (unitRow_mem a).1)
      (fun z => hasDualAt_unit z.2) id,
    pullColumn_zero, hS.bottomPart_sign even_unit] at hcol₂
  -- the values
  have hν : ∀ p v, TensorProduct.lid ℂ Y.carrier (RelativeAugmentation.bottomAction hM₂ p v) =
      Y.generatorAction (restrictTorus n (diagonalInner n 0).copies p.1, p.2)
        (TensorProduct.lid ℂ Y.carrier v) := fun p v => by
    refine (congrArg _ (LinearMap.congr_fun
      (RelativeAugmentation.bottomAction_tensorLeft hM₂ hρ₂ p) v)).trans ?_
    induction v with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a y =>
      have h₁ : bottomPart (complementEquiv {a // a ∈ framedRoots n}) (gradedPart hgr₁ p) a = a :=
        (hS.splitBottom_generatorAction_unit _ _).trans (splitBottom_monomialAt a)
      rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, h₁, map_smul]
      rfl
  have hu := isAcyclicMap_valueUnitor (o := 0) (ν := TensorProduct.lid ℂ Y.carrier) hν hY
    (RelativeAugmentation.intertwinesUpTo_bottomTotal hM₂ hP₂)
    (RelativeAugmentation.isSemilinearFactor_bottomTotal hM₂ hP₂).map_smul
    (fun v T z => by
      rw [hcol₂]
      induction v with
      | zero => simp
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      | tmul a y =>
        rw [tensorColumn_tmul, TensorProduct.lid_tmul, map_add, TensorProduct.lid_tmul,
          TensorProduct.lid_tmul, one_pow, Module.End.one_apply, map_smul]
        simp only [LinearMap.zero_apply, Pi.zero_apply, zero_smul, zero_add, Pi.smul_apply]
        rfl)
  have hA₁ := RelativeAugmentation.isAcyclicMap_fixedAugmentation (proj13 n) hF hM₁ hP₁
  have hA₂ := RelativeAugmentation.isAcyclicMap_fixedAugmentation (proj13 n) hF hM₂ hP₂
  have h' := (hu.comp hA₂).comp hA₁
  refine Eq.mp (congrArg (IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC)
    (freeTotal hY)) ?_) (h'.comp hf)
  refine LinearMap.ext fun x => congrArg
    (fun y => unitRestriction Y 0 ((configurationSpace n 3).locusPullback _ Y.carrier y)) ?_
  show (configurationSpace n 3).locusBaseChange (diagonalLocus n 0)
      (TensorProduct.lid ℂ Y.carrier).toLinearMap
      (RelativeAugmentation.fixedAugmentation (proj13 n) hM₂ hP₂
        (RelativeAugmentation.fixedAugmentation (proj13 n) hM₁ hP₁ (f x))).1 = _
  rw [RelativeAugmentation.coe_fixedAugmentation, RelativeAugmentation.coe_fixedAugmentation]
  refine BorelSpace.ext_locusEval fun T z => ?_
  simp only [RelativeAugmentation.augmentation_apply, BorelSpace.locusEval_locusBaseChange,
    BorelSpace.locusEval_locusRestrict, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    Submodule.coe_subtype]
  generalize (configurationSpace n 3).locusEval ⊤ (U.carrier ⊗[ℂ] Y.carrier) _ T _ = w
  induction w with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [splitBottom]

/-- **The left unit map is acyclic.** -/
theorem isAcyclicMap_leftUnitMap (hU : U.LeftTrivial) (hY : Y.LeftTrivial) (hC : C.LeftTrivial)
    (e : C ≅ convolutionObj U Y) :
    IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC) (freeTotal hY)
      (leftUnitMap e hC hU hY (splitBottom eb (framedRoots n))) := by
  have hF := potential_mem_leftInvariants n
  have hF3 := (proj13 n).toMorphism.comp_mem_leftInvariants hF
  have hK := leftTrivial_convolutionKernel hU hY
  have hf := IsAcyclicMap.of_bijective (F :=
      potential n) ((proj13 n).isModuleHom_pushLocusTop e hC hK hF3)
    ((proj13 n).pushLocusTop_bijective e hC hK hF3)
  have h := hS.isAcyclicMap_leftStages hU hY (intertwinesUpTo_locusTotal hK hF3 ⊤)
    (((proj13 n).toMorphism.invariantComap_invariantPotential hF).symm ▸
      isSemilinearFactor_locusTotal hK hF3 ⊤)
    (convolutionKernel U Y).iSup_weightVectors_generatorAction
    (fun x => generatorAction_kernel x)
    (locusColumn_locusTotal_kernel hU hY hF3 ⊤)
    hf
  refine Eq.mp (congrArg (IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC)
    (freeTotal hY)) ?_) h
  have key : ∀ y : (configurationSpace n 3).InvariantForms ⊗[ℂ] (U.carrier ⊗[ℂ] Y.carrier),
      (configurationSpace n 3).locusPullback _ Y.carrier
        ((configurationSpace n 3).locusBaseChange (diagonalLocus n 0)
          ((TensorProduct.lid ℂ Y.carrier).toLinearMap ∘ₗ
          (splitBottom eb (framedRoots n)).rTensor Y.carrier)
          ((configurationSpace n 3).locusRestrict _ le_top
            ((configurationSpace n 3).toLocus ⊤ _ y))) =
        leftDiagonalValues (splitBottom eb (framedRoots n)) Y y := fun y => by
    induction y with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω w => rfl
  refine LinearMap.ext fun x => congrArg (unitRestriction Y 0) ?_
  exact (congrArg (fun w : (configurationSpace n 3).LocusForms ⊤ (U.carrier ⊗[ℂ] Y.carrier) =>
    (configurationSpace n 3).locusPullback _ Y.carrier
      ((configurationSpace n 3).locusBaseChange (diagonalLocus n 0)
        ((TensorProduct.lid ℂ Y.carrier).toLinearMap ∘ₗ
          (splitBottom eb (framedRoots n)).rTensor Y.carrier)
        ((configurationSpace n 3).locusRestrict _ le_top w)))
    ((proj13 n).coe_pushLocusTop e hC hK hF3 x)).trans (key _)

/-- The two stages of the unit along `π₂₃`, from the fixed forms on the whole space. -/
theorem isAcyclicMap_rightStages (hU : U.LeftTrivial) (hY : Y.LeftTrivial)
    {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ (Y.carrier ⊗[ℂ] U.carrier)}
    {D : Module.End ℂ ((configurationSpace n 3).LocusForms ⊤ (Y.carrier ⊗[ℂ] U.carrier))}
    (hw : IntertwinesUpTo ((configurationSpace n 3).locusAction ⊤ ρ)
      ((configurationSpace n 3).locusAction ⊤ ρ) (degreeCharacter n 3 1) D)
    (hD : IsSemilinearFactor ScalarForms.parity (configurationSpace n 3).invariantCe
      ((proj13 n).toMorphism.invariantComap
        (invariantPotential (potential_mem_leftInvariants n))) D)
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤)
    (hρ' : ∀ x, ρ x = TensorProduct.map (leftFactorAction Y x) (rightFactorAction U x))
    (hcol : locusColumn D = tensorColumn (W := Y.carrier) (U := U.carrier) Y.sign
      (pullColumn (Root.mapCopy (n := n) (proj12 n).copies)
        (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point) => (proj12 n).toFun z.1) (totalColumn Y hY))
      (pullColumn (Root.mapCopy (n := n) (proj23 n).copies)
        (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point) => (proj23 n).toFun z.1) (totalColumn U hU)))
    {hC : C.LeftTrivial}
    {f : (configurationSpace n 2).InvariantForms ⊗[ℂ] C.carrier →ₗ[ℂ]
      (proj13 n).locusInvariants ⊤ ρ}
    (hf : IsAcyclicMap (potential n) C.freeAction ((proj13 n).locusInvariantsAction ⊤ ρ)
      (freeTotal hC) ((proj13 n).fixedEnd hw) f) :
    IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC) (freeTotal hY)
      (unitRestriction Y 1 ∘ₗ
        (configurationSpace n 3).locusPullback (diagonalLocus n 1) Y.carrier ∘ₗ
        ((configurationSpace n 3).locusBaseChange (diagonalLocus n 1)
          ((TensorProduct.rid ℂ Y.carrier).toLinearMap ∘ₗ (splitBottom eb (framedRoots n)).lTensor
              Y.carrier)).restrictScalars ℂ ∘ₗ
        ((configurationSpace n 3).locusRestrict (Y.carrier ⊗[ℂ] U.carrier) le_top).restrictScalars
            ℂ ∘ₗ
        ((proj13 n).locusInvariants ⊤ ρ).subtype ∘ₗ f) := by
  classical
  have hF := potential_mem_leftInvariants n
  -- first stage
  have hgr₁ : ∀ x (B B' : Finset {a // a ∉ framedRoots n}), B ≠ B' → ∀ v,
      componentAt (splitEquiv eb (framedRoots n)) B'
        (rightFactorAction U x (monomialAt (splitEquiv eb (framedRoots n)) B v)) = 0 :=
    fun x => hS.componentAt_splitEquiv_generatorAction _
  have hM₁ := IsRelativeKoszulModel.tensorRight (W := U.carrier) (U := Y.carrier)
    (Φ := splitEquiv eb (framedRoots n))
    (row := fun a : {a // a ∉ framedRoots n} => pullInvariant (proj23 n) (unitRow_mem a.1))
    Y.sign_sign hD hw hρ
    (ρU := leftFactorAction Y) hρ' hgr₁
    hcol
    ((hS.isKoszulColumns_splitEquiv hU).pull _ _)
  have hP₁ := isRelativePresentation_transitionRows (isPairProjection_proj23 n)
    (P := framedRoots n) subset_rfl (fun z => mem_triangularLocus_iff) (fun a _ => rfl) unitRow_mem
  have hcol₁ := RelativeAugmentation.locusColumn_bottomTotal_tensorRight hM₁ hP₁
    hcol
    (fun u T z => pullColumn_restrict _ _
      (fun z : (proj23 n).preimageLocus (triangularLocus n) =>
        (⟨z.1, hP₁.le z.2⟩ : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point))) _ u T z)
  rw [bottomColumn_pullColumn _
    (fun z : (⊤ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3)
          (configurationSpace n 3).Point) =>
      (proj23 n).toFun z.1) (Subtype.val : triangularLocus n → _) (totalColumn U hU)
    (fun z : (proj23 n).preimageLocus (triangularLocus n) => ⟨z.1, hP₁.le z.2⟩)
    (fun z : (proj23 n).preimageLocus (triangularLocus n) =>
      (⟨(proj23 n).toFun z.1, z.2⟩ : triangularLocus n)) fun z => rfl] at hcol₁
  -- second stage
  have hgr₂ : ∀ x (B B' : Finset {a // a ∈ framedRoots n}), B ≠ B' → ∀ v,
      componentAt (complementEquiv {a // a ∈ framedRoots n}) B'
        (gradedPart hgr₁ x (monomialAt (complementEquiv {a // a ∈ framedRoots n}) B v)) = 0 :=
    fun x => hS.componentAt_complementEquiv_generatorAction _
  have hρ₂ : ∀ x, RelativeAugmentation.bottomAction hM₁ x =
      TensorProduct.map (leftFactorAction Y x) (gradedPart hgr₁ x) :=
    fun x => RelativeAugmentation.bottomAction_tensorRight hM₁ hρ' x
  have hM₂ := IsRelativeKoszulModel.tensorRight (W := Finset {a // a ∈ framedRoots n} → ℂ)
    (U := Y.carrier) (Φ := complementEquiv {a // a ∈ framedRoots n})
    (row := fun a : {a // a ∈ framedRoots n} => pullInvariant (proj23 n) (unitDual_mem a.1))
    Y.sign_sign (RelativeAugmentation.isSemilinearFactor_bottomTotal hM₁ hP₁)
    (RelativeAugmentation.intertwinesUpTo_bottomTotal hM₁ hP₁)
    (RelativeAugmentation.iSup_weightVectors_bottomAction hM₁)
    (ρW := gradedPart hgr₁) (ρU := leftFactorAction Y)
    hρ₂ hgr₂
    hcol₁ ((hS.isKoszulColumns_complementEquiv hU (f := (Subtype.val : triangularLocus n → _))
      (q := fun a => unitDual a.1) fun z => hasDualAt_unit z.2).pull _ _)
  have hP₂ : IsRelativePresentation (configurationSpace n 3)
      ((proj23 n).preimageLocus (triangularLocus n)) (diagonalLocus n 1)
      fun a : {a // a ∈ framedRoots n} => pullInvariant (proj23 n) (unitDual_mem a.1) :=
    preimageLocus_proj23_triangularGraph n ▸
      isRelativePresentation_unitDual (isPairProjection_proj23 n)
  have hcol₂ := RelativeAugmentation.locusColumn_bottomTotal_tensorRight hM₂ hP₂ hcol₁
    (fun u T z => pullColumn_restrict _ _
      (fun z : diagonalLocus n 1 =>
        (⟨z.1, hP₂.le z.2⟩ : (proj23 n).preimageLocus (triangularLocus n))) _ u T z)
  rw [bottomColumn_pullColumn _
    (fun z : (proj23 n).preimageLocus (triangularLocus n) =>
      (⟨(proj23 n).toFun z.1, z.2⟩ : triangularLocus n)) id _
    (fun z : diagonalLocus n 1 => ⟨z.1, hP₂.le z.2⟩)
    (fun z : diagonalLocus n 1 => (⟨(proj23 n).toFun z.1, hP₂.le z.2⟩ : triangularLocus n))
    fun z => rfl,
    hS.bottomColumn_eq_zero hU (Subtype.val : triangularLocus n → _)
      (fun r a _ => exists_lie_unitRow_self r a) (fun a => (unitRow_mem a).1)
      (fun z => hasDualAt_unit z.2) id,
    pullColumn_zero] at hcol₂
  -- the values
  have hν : ∀ p v, TensorProduct.rid ℂ Y.carrier (RelativeAugmentation.bottomAction hM₂ p v) =
      Y.generatorAction (restrictTorus n (diagonalInner n 1).copies p.1, p.2)
        (TensorProduct.rid ℂ Y.carrier v) := fun p v => by
    refine (congrArg _ (LinearMap.congr_fun
      (RelativeAugmentation.bottomAction_tensorRight hM₂ hρ₂ p) v)).trans ?_
    induction v with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul y a =>
      have h₁ : bottomPart (complementEquiv {a // a ∈ framedRoots n}) (gradedPart hgr₁ p) a = a :=
        (hS.splitBottom_generatorAction_unit _ _).trans (splitBottom_monomialAt a)
      rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, h₁, map_smul]
      rfl
  have hu := isAcyclicMap_valueUnitor (o := 1) (ν := TensorProduct.rid ℂ Y.carrier) hν hY
    (RelativeAugmentation.intertwinesUpTo_bottomTotal hM₂ hP₂)
    (RelativeAugmentation.isSemilinearFactor_bottomTotal hM₂ hP₂).map_smul
    (fun v T z => by
      rw [hcol₂]
      induction v with
      | zero => simp
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      | tmul y a =>
        rw [tensorColumn_tmul, TensorProduct.rid_tmul, map_add, TensorProduct.rid_tmul,
          TensorProduct.rid_tmul, map_smul]
        simp only [LinearMap.zero_apply, Pi.zero_apply, zero_smul, add_zero, Pi.smul_apply]
        rfl)
  have hA₁ := RelativeAugmentation.isAcyclicMap_fixedAugmentation (proj13 n) hF hM₁ hP₁
  have hA₂ := RelativeAugmentation.isAcyclicMap_fixedAugmentation (proj13 n) hF hM₂ hP₂
  have h' := (hu.comp hA₂).comp hA₁
  refine Eq.mp (congrArg (IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC)
    (freeTotal hY)) ?_) (h'.comp hf)
  refine LinearMap.ext fun x => congrArg
    (fun y => unitRestriction Y 1 ((configurationSpace n 3).locusPullback _ Y.carrier y)) ?_
  show (configurationSpace n 3).locusBaseChange (diagonalLocus n 1)
      (TensorProduct.rid ℂ Y.carrier).toLinearMap
      (RelativeAugmentation.fixedAugmentation (proj13 n) hM₂ hP₂
        (RelativeAugmentation.fixedAugmentation (proj13 n) hM₁ hP₁ (f x))).1 = _
  rw [RelativeAugmentation.coe_fixedAugmentation, RelativeAugmentation.coe_fixedAugmentation]
  refine BorelSpace.ext_locusEval fun T z => ?_
  simp only [RelativeAugmentation.augmentation_apply, BorelSpace.locusEval_locusBaseChange,
    BorelSpace.locusEval_locusRestrict, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    Submodule.coe_subtype]
  generalize (configurationSpace n 3).locusEval ⊤ (Y.carrier ⊗[ℂ] U.carrier) _ T _ = w
  induction w with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [splitBottom]

/-- **The right unit map is acyclic.** -/
theorem isAcyclicMap_rightUnitMap (hU : U.LeftTrivial) (hY : Y.LeftTrivial) (hC : C.LeftTrivial)
    (e : C ≅ convolutionObj Y U) :
    IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC) (freeTotal hY)
      (rightUnitMap e hC hU hY (splitBottom eb (framedRoots n))) := by
  have hF := potential_mem_leftInvariants n
  have hF3 := (proj13 n).toMorphism.comp_mem_leftInvariants hF
  have hK := leftTrivial_convolutionKernel hY hU
  have hf := IsAcyclicMap.of_bijective (F :=
      potential n) ((proj13 n).isModuleHom_pushLocusTop e hC hK hF3)
    ((proj13 n).pushLocusTop_bijective e hC hK hF3)
  have h := hS.isAcyclicMap_rightStages hU hY (intertwinesUpTo_locusTotal hK hF3 ⊤)
    (((proj13 n).toMorphism.invariantComap_invariantPotential hF).symm ▸
      isSemilinearFactor_locusTotal hK hF3 ⊤)
    (convolutionKernel Y U).iSup_weightVectors_generatorAction
    (fun x => generatorAction_kernel x)
    (locusColumn_locusTotal_kernel hY hU hF3 ⊤)
    hf
  refine Eq.mp (congrArg (IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC)
    (freeTotal hY)) ?_) h
  have key : ∀ y : (configurationSpace n 3).InvariantForms ⊗[ℂ] (Y.carrier ⊗[ℂ] U.carrier),
      (configurationSpace n 3).locusPullback _ Y.carrier
        ((configurationSpace n 3).locusBaseChange (diagonalLocus n 1)
          ((TensorProduct.rid ℂ Y.carrier).toLinearMap ∘ₗ
          (splitBottom eb (framedRoots n)).lTensor Y.carrier)
          ((configurationSpace n 3).locusRestrict _ le_top
            ((configurationSpace n 3).toLocus ⊤ _ y))) =
        rightDiagonalValues (splitBottom eb (framedRoots n)) Y y := fun y => by
    induction y with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω w => rfl
  refine LinearMap.ext fun x => congrArg (unitRestriction Y 1) ?_
  exact (congrArg (fun w : (configurationSpace n 3).LocusForms ⊤ (Y.carrier ⊗[ℂ] U.carrier) =>
    (configurationSpace n 3).locusPullback _ Y.carrier
      ((configurationSpace n 3).locusBaseChange (diagonalLocus n 1)
        ((TensorProduct.rid ℂ Y.carrier).toLinearMap ∘ₗ
          (splitBottom eb (framedRoots n)).lTensor Y.carrier)
        ((configurationSpace n 3).locusRestrict _ le_top w)))
    ((proj13 n).coe_pushLocusTop e hC hK hF3 x)).trans (key _)

end IsSplitBasis

end OblomkovRozansky
