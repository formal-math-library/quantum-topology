/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ChainTools
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalAssociator
import Canon.Lemmas.OblomkovRozansky.DiagonalUnitor
import Canon.Lemmas.OblomkovRozansky.ModuleMapHom

/-!
# The unit maps of the convolution

A linear form `ε` on the representation of `U`, even for the parity, and restriction to a diagonal
of the middle copy at `b = 1` send the free module of `U ⋆ Y`, and that of `Y ⋆ U`, to that of `Y`.
These maps are natural in `Y` on the nose.

## Main definitions

* `OblomkovRozansky.leftUnitMap`, `OblomkovRozansky.rightUnitMap`.

## Main results

* `MatrixFactorization.BorelSpace.Projection.pushFree_freeMap`.
* `OblomkovRozansky.leftUnitMap_natural`, `OblomkovRozansky.rightUnitMap_natural`.
-/

noncomputable section

open CategoryTheory TensorProduct MatrixFactorization

namespace MatrixFactorization

open EquivariantFactorization OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The inclusion of the free module of a pushed factorisation is natural. -/
theorem BorelSpace.Projection.pushFree_freeMap {S' : BorelSpace G R₀ n (ℓ + 1)}
    {S : BorelSpace G R₀ n ℓ} (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    {X X' : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
    {Y Y' : MixedFactorization S F} {e : Y ≅ P.pushObj X} {e' : Y' ≅ P.pushObj X'}
    {k : X ⟶ X'} {ψ : Y ⟶ Y'} (hψ : ψ ≫ e'.hom = e.hom ≫ P.pushMap k)
    (hY : Y.LeftTrivial) (hY' : Y'.LeftTrivial) (hX : X.LeftTrivial) (hX' : X'.LeftTrivial)
    (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    P.pushFree e' hY' hX' (freeMap hY hY' ψ x) = freeMap hX hX' k (P.pushFree e hY hX x) := by
  have hm : S.act Y.sign (P.pushObj X).sign e.hom.field (Y.toForms x) ∈
      S.cochains (P.pushObj X).carrier :=
    BorelSpace.act_mem_cochains e.hom.homogeneous.regular (Y.toForms_mem_cochains x)
  refine tensorToForms_injective ?_
  show X'.toForms _ = X'.toForms _
  rw [toForms_freeMap, P.toForms_pushFree, P.toForms_pushFree, P.coe_pushCochains,
    P.coe_pushCochains, coe_freeCochains, coe_freeCochains, toForms_freeMap,
    ← BorelSpace.act_compField Y'.sign_sign, ← comp_field, hψ, comp_field,
    BorelSpace.act_compField (P.pushObj X).sign_sign]
  exact BorelSpace.Projection.flatten_act_pushField X.sign_rep X'.sign_rep X.sign_sign
    (P.isFibreOperator_act X.sign_sign k.homogeneous) hm

end MatrixFactorization

namespace OblomkovRozansky

open MatrixFactorization.EquivariantFactorization

variable {n : ℕ} {U Y Y' : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The values on the diagonal: `ε` on the factor `U` in the left one. -/
def leftDiagonalValues (ε : U.carrier →ₗ[ℂ] ℂ)
    (Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    (configurationSpace n 3).InvariantForms ⊗[ℂ] (U.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ]
      (diagonalSpace n 0).InvariantForms ⊗[ℂ] Y.carrier :=
  TensorProduct.map ((configurationSpace n 3).inclusion (diagonalLocus n
      0)).invariantComap.toLinearMap
    ((TensorProduct.lid ℂ Y.carrier).toLinearMap ∘ₗ ε.rTensor Y.carrier)

/-- The values on the diagonal: `ε` on the factor `U` in the right one. -/
def rightDiagonalValues (ε : U.carrier →ₗ[ℂ] ℂ)
    (Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    (configurationSpace n 3).InvariantForms ⊗[ℂ] (Y.carrier ⊗[ℂ] U.carrier) →ₗ[ℂ]
      (diagonalSpace n 1).InvariantForms ⊗[ℂ] Y.carrier :=
  TensorProduct.map ((configurationSpace n 3).inclusion (diagonalLocus n
      1)).invariantComap.toLinearMap
    ((TensorProduct.rid ℂ Y.carrier).toLinearMap ∘ₗ ε.lTensor Y.carrier)

/-- The coefficients of the values. -/
theorem tensorToForms_leftDiagonalValues (ε : U.carrier →ₗ[ℂ] ℂ)
    (x : (configurationSpace n 3).InvariantForms ⊗[ℂ] (U.carrier ⊗[ℂ] Y.carrier))
    (T : Finset (Root n 3)) (z : (diagonalSpace n 0).Point) :
    tensorToForms (Root n 3) (diagonalSpace n 0).leftInvariants Y.carrier
        (leftDiagonalValues ε Y x) T z =
      TensorProduct.lid ℂ Y.carrier (ε.rTensor Y.carrier
        (tensorToForms (Root n 3) (configurationSpace n 3).leftInvariants _ x T z.1)) := by
  have h : leftDiagonalValues ε Y x =
      ((configurationSpace n 3).inclusion (diagonalLocus n 0)).invariantComap.toLinearMap.rTensor
        Y.carrier (((TensorProduct.lid ℂ Y.carrier).toLinearMap ∘ₗ ε.rTensor Y.carrier).lTensor
          _ x) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
    rfl
  rw [h, BorelSpace.tensorToForms_inclusion]
  clear h
  induction x with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul ω w => simp

/-- The coefficients of the values. -/
theorem tensorToForms_rightDiagonalValues (ε : U.carrier →ₗ[ℂ] ℂ)
    (x : (configurationSpace n 3).InvariantForms ⊗[ℂ] (Y.carrier ⊗[ℂ] U.carrier))
    (T : Finset (Root n 3)) (z : (diagonalSpace n 1).Point) :
    tensorToForms (Root n 3) (diagonalSpace n 1).leftInvariants Y.carrier
        (rightDiagonalValues ε Y x) T z =
      TensorProduct.rid ℂ Y.carrier (ε.lTensor Y.carrier
        (tensorToForms (Root n 3) (configurationSpace n 3).leftInvariants _ x T z.1)) := by
  have h : rightDiagonalValues ε Y x =
      ((configurationSpace n 3).inclusion (diagonalLocus n 1)).invariantComap.toLinearMap.rTensor
        Y.carrier (((TensorProduct.rid ℂ Y.carrier).toLinearMap ∘ₗ ε.lTensor Y.carrier).lTensor
          _ x) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
    rfl
  rw [h, BorelSpace.tensorToForms_inclusion]
  clear h
  induction x with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul ω w => simp

/-- The map of the free module of `U ⋆ Y` to that of `Y`. -/
def leftUnitMap {C : MixedFactorization (configurationSpace n 2) (potential n)}
    (e : C ≅ convolutionObj U Y) (hC : C.LeftTrivial) (hU : U.LeftTrivial) (hY : Y.LeftTrivial)
    (ε : U.carrier →ₗ[ℂ] ℂ) :
    (configurationSpace n 2).InvariantForms ⊗[ℂ] C.carrier →ₗ[ℂ]
      (configurationSpace n 2).InvariantForms ⊗[ℂ] Y.carrier :=
  unitRestriction Y 0 ∘ₗ leftDiagonalValues ε Y ∘ₗ
    (proj13 n).pushFree e hC (leftTrivial_convolutionKernel hU hY)

/-- The map of the free module of `Y ⋆ U` to that of `Y`. -/
def rightUnitMap {C : MixedFactorization (configurationSpace n 2) (potential n)}
    (e : C ≅ convolutionObj Y U) (hC : C.LeftTrivial) (hU : U.LeftTrivial) (hY : Y.LeftTrivial)
    (ε : U.carrier →ₗ[ℂ] ℂ) :
    (configurationSpace n 2).InvariantForms ⊗[ℂ] C.carrier →ₗ[ℂ]
      (configurationSpace n 2).InvariantForms ⊗[ℂ] Y.carrier :=
  unitRestriction Y 1 ∘ₗ rightDiagonalValues ε Y ∘ₗ
    (proj13 n).pushFree e hC (leftTrivial_convolutionKernel hY hU)

variable (hU : U.LeftTrivial) (hY : Y.LeftTrivial) (hY' : Y'.LeftTrivial)

/-- The values on the diagonal carry `1 ⊗ φ` to `φ` pulled back. -/
theorem leftDiagonalValues_freeMap {ε : U.carrier →ₗ[ℂ] ℂ} (hε : ε ∘ₗ U.sign = ε) (φ : Y ⟶ Y') :
    leftDiagonalValues ε Y' ∘ₗ freeMap (leftTrivial_convolutionKernel hU hY)
        (leftTrivial_convolutionKernel hU hY') (kernelHom (𝟙 U) φ) =
      extend (AlgHom.id ℂ _) ((diagonalInner n 0).invariantComap.toLinearMap.rTensor Y'.carrier ∘ₗ
        (freeMap hY hY' φ ∘ₗ TensorProduct.mk ℂ _ _ 1)) ∘ₗ leftDiagonalValues ε Y := by
  have hs : ∀ (k : ℕ) w, ε ((U.sign ^ k) w) = ε w := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, ih]
      exact LinearMap.congr_fun hε w
  have hsmul : ∀ (η : (configurationSpace n 3).InvariantForms) y,
      leftDiagonalValues ε Y' (η • y) =
        ((configurationSpace n 3).inclusion (diagonalLocus n 0)).invariantComap η •
          leftDiagonalValues ε Y' y := fun η y => by
    induction y with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul r u => simp [leftDiagonalValues, smul_tmul', smul_eq_mul]
  have hcore : ∀ (w : U.carrier) (v : Y.carrier),
      leftDiagonalValues ε Y' (freeMap (leftTrivial_convolutionKernel hU hY)
        (leftTrivial_convolutionKernel hU hY') (kernelHom (𝟙 U) φ) (1 ⊗ₜ (w ⊗ₜ[ℂ] v))) =
      ε w • (diagonalInner n 0).invariantComap.toLinearMap.rTensor Y'.carrier
        (freeMap hY hY' φ (1 ⊗ₜ v)) := fun w v => by
    refine tensorToForms_injective (funext fun T => funext fun z => ?_)
    refine (tensorToForms_leftDiagonalValues ε _ T z).trans (Eq.trans ?_ (congrFun (congrFun
      ((map_smul (tensorToForms (Root n 3) (diagonalSpace n 0).leftInvariants Y'.carrier) (ε w)
        _).trans (congrArg (ε w • ·)
          ((diagonalInner n 0).tensorToForms_rTensor_invariantComap _))) T) z).symm)
    show TensorProduct.lid ℂ _ (ε.rTensor _ ((convolutionKernel U Y').toForms (freeMap _ _
      (kernelHom (𝟙 U) φ) (1 ⊗ₜ (w ⊗ₜ[ℂ] v))) T z.1)) = ε w • (diagonalInner n 0).comap
        (Y'.toForms (freeMap hY hY' φ (1 ⊗ₜ v))) T z
    rw [toForms_freeMap, toForms_freeMap, toForms_one_tmul]
    have htensor : (Forms.single ∅ fun _ => w ⊗ₜ[ℂ] v :
        Finset (Root n 3) → (configurationSpace n 3).Point → U.carrier ⊗[ℂ] Y.carrier) =
        Forms.tensor U.sign (Forms.single ∅ fun _ => w) (Forms.single ∅ fun _ => v) := by
      rw [Forms.tensor, Forms.single_empty_mul]
      funext T z
      by_cases h : T = ∅
      · subst h; simp [Forms.single_apply_self]
      · simp [Forms.single_apply_ne h]
    refine (congrArg (fun m => TensorProduct.lid ℂ Y'.carrier (ε.rTensor _
      ((configurationSpace n 3).act (TensorProduct.map U.sign Y.sign)
        (TensorProduct.map U.sign Y'.sign)
        (tensorField ((proj12 n).pullbackObj U) ((proj23 n).pullbackObj Y)
          ((proj23 n).pullbackObj Y') 0 ((proj12 n).pullbackMap (𝟙 U)).field
          ((proj23 n).pullbackMap φ).field) m T z.1)))
      (((convolutionKernel U Y).toForms_one_tmul (w ⊗ₜ[ℂ] v)).trans htensor)).trans ?_
    refine (congrArg (fun m => TensorProduct.lid ℂ Y'.carrier (ε.rTensor _ (m T z.1)))
      (act_tensorField (X := (proj12 n).pullbackObj U) (X' := (proj12 n).pullbackObj U)
        (Y := (proj23 n).pullbackObj Y) (Y' := (proj23 n).pullbackObj Y')
        ((proj12 n).pullbackMap (𝟙 U)).field ((proj23 n).pullbackMap φ).homogeneous.parity
        (Forms.single ∅ fun _ => w) (Forms.single ∅ fun _ => v))).trans ?_
    show TensorProduct.lid ℂ Y'.carrier (ε.rTensor _ (Forms.tensor U.sign (Forms.passing U.sign 0
      ((configurationSpace n 3).act U.sign U.sign ((proj12 n).pullbackMap (𝟙 U)).field
        (Forms.single ∅ fun _ => w))) ((configurationSpace n 3).act Y.sign Y'.sign
          ((proj23 n).pullbackMap φ).field (Forms.single ∅ fun _ => v)) T z.1)) = _
    have hid : (configurationSpace n 3).act U.sign U.sign ((proj12 n).pullbackMap (𝟙 U)).field
        (Forms.single ∅ fun _ => w) = Forms.single ∅ fun _ => w := by
      rw [← (proj12 n).comap_single_empty w]
      refine ((proj12 n).act_comap _ _ _ _).trans ?_
      rw [EquivariantFactorization.id_field, BorelSpace.act_idField U.sign_sign]
    rw [hid, Forms.passing_zero, Forms.tensor, Forms.single_empty_mul]
    refine ((TensorProduct.lid_tmul _ _).trans (congrArg₂ (· • ·) (hs T.card w) ?_))
    rw [← (proj23 n).comap_single_empty v]
    refine (congrFun (congrFun ((proj23 n).act_comap _ _ _ _) T) z.1).trans ?_
    by_cases hT : ∃ V : Finset (Root n 2), T = V.map (Root.mapCopy (proj23 n).copies)
    · obtain ⟨V, rfl⟩ := hT
      exact (congrFun (Forms.comap_apply_map _ _ V) z.1).trans
        (congrFun (Forms.comap_apply_map (e := Root.mapCopy (proj23 n).copies)
          (diagonalInner n 0).toFun _ V) z).symm
    · push Not at hT
      exact (congrFun (Forms.comap_apply_of_forall_ne _ _ hT) z.1).trans
        (congrFun (Forms.comap_apply_of_forall_ne (diagonalInner n 0).toFun _ hT) z).symm
  refine TensorProduct.ext (LinearMap.ext fun ω => TensorProduct.ext' fun w v => ?_)
  have hY₁ : ∀ (w : U.carrier) (v : Y.carrier), leftDiagonalValues ε Y (ω ⊗ₜ (w ⊗ₜ[ℂ] v)) =
      ((configurationSpace n 3).inclusion (diagonalLocus n 0)).invariantComap ω ⊗ₜ (ε w • v) :=
    fun w v => by simp [leftDiagonalValues]
  have h2 : ∀ (w : U.carrier) (v : Y.carrier),
      freeMap (leftTrivial_convolutionKernel hU hY) (leftTrivial_convolutionKernel hU hY')
        (kernelHom (𝟙 U) φ) (ω ⊗ₜ (w ⊗ₜ[ℂ] v)) =
      ω • freeMap (leftTrivial_convolutionKernel hU hY) (leftTrivial_convolutionKernel hU hY')
        (kernelHom (𝟙 U) φ) (1 ⊗ₜ (w ⊗ₜ[ℂ] v)) := fun w v => by
    have e1 : ∀ p : (convolutionKernel U Y).carrier, ω ⊗ₜ[ℂ] p =
        ω • ((1 : (configurationSpace n 3).InvariantForms) ⊗ₜ[ℂ] p) := fun p => by
      rw [smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg _ (e1 _)).trans ((isModuleHom_freeMap (kernelHom (𝟙 U) φ)).map_smul' ω _)
  refine ((congrArg (leftDiagonalValues ε Y') (h2 w v)).trans (hsmul ω _)).trans ?_
  refine Eq.trans ?_ (congrArg (extend (AlgHom.id ℂ _) _) (hY₁ w v)).symm
  rw [extend_tmul, AlgHom.id_apply]
  exact congrArg (((configurationSpace n 3).inclusion (diagonalLocus n 0)).invariantComap ω • ·)
    ((hcore w v).trans (map_smul ((diagonalInner n 0).invariantComap.toLinearMap.rTensor Y'.carrier
      ∘ₗ (freeMap hY hY' φ ∘ₗ TensorProduct.mk ℂ _ _ 1)) (ε w) v).symm)

/-- **Naturality of the left unit map.** -/
theorem leftUnitMap_natural {C C' : MixedFactorization (configurationSpace n 2) (potential n)}
    {e : C ≅ convolutionObj U Y} {e' : C' ≅ convolutionObj U Y'} (hC : C.LeftTrivial)
    (hC' : C'.LeftTrivial) {ε : U.carrier →ₗ[ℂ] ℂ} (hε : ε ∘ₗ U.sign = ε) {φ : Y ⟶ Y'}
    {ψ : C ⟶ C'} (hψ : ψ ≫ e'.hom = e.hom ≫ convolutionHom (𝟙 U) φ)
    (x : (configurationSpace n 2).InvariantForms ⊗[ℂ] C.carrier) :
    leftUnitMap e' hC' hU hY' ε (freeMap hC hC' ψ x) =
      freeMap hY hY' φ (leftUnitMap e hC hU hY ε x) := by
  refine (congrArg (fun y => unitRestriction Y' 0 (leftDiagonalValues ε Y' y))
    ((proj13 n).pushFree_freeMap hψ hC hC' (leftTrivial_convolutionKernel hU hY)
      (leftTrivial_convolutionKernel hU hY') x)).trans ?_
  refine (congrArg _ (LinearMap.congr_fun (leftDiagonalValues_freeMap hU hY hY' hε φ) _)).trans ?_
  refine (unitRestriction_natural _ _).trans ?_
  exact LinearMap.congr_fun (isModuleHom_freeMap φ).extend_generators _

/-- The values on the diagonal carry `φ ⊗ 1` to `φ` pulled back. -/
theorem rightDiagonalValues_freeMap (ε : U.carrier →ₗ[ℂ] ℂ) (φ : Y ⟶ Y') :
    rightDiagonalValues ε Y' ∘ₗ freeMap (leftTrivial_convolutionKernel hY hU)
        (leftTrivial_convolutionKernel hY' hU) (kernelHom φ (𝟙 U)) =
      extend (AlgHom.id ℂ _) ((diagonalInner n 1).invariantComap.toLinearMap.rTensor Y'.carrier ∘ₗ
        (freeMap hY hY' φ ∘ₗ TensorProduct.mk ℂ _ _ 1)) ∘ₗ rightDiagonalValues ε Y := by
  have hsmul : ∀ (η : (configurationSpace n 3).InvariantForms) y,
      rightDiagonalValues ε Y' (η • y) =
        ((configurationSpace n 3).inclusion (diagonalLocus n 1)).invariantComap η •
          rightDiagonalValues ε Y' y := fun η y => by
    induction y with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul r u => simp [rightDiagonalValues, smul_tmul', smul_eq_mul]
  have hcore : ∀ (w : U.carrier) (v : Y.carrier),
      rightDiagonalValues ε Y' (freeMap (leftTrivial_convolutionKernel hY hU)
        (leftTrivial_convolutionKernel hY' hU) (kernelHom φ (𝟙 U)) (1 ⊗ₜ (v ⊗ₜ[ℂ] w))) =
      ε w • (diagonalInner n 1).invariantComap.toLinearMap.rTensor Y'.carrier
        (freeMap hY hY' φ (1 ⊗ₜ v)) := fun w v => by
    refine tensorToForms_injective (funext fun T => funext fun z => ?_)
    refine (tensorToForms_rightDiagonalValues ε _ T z).trans (Eq.trans ?_ (congrFun (congrFun
      ((map_smul (tensorToForms (Root n 3) (diagonalSpace n 1).leftInvariants Y'.carrier) (ε w)
        _).trans (congrArg (ε w • ·)
          ((diagonalInner n 1).tensorToForms_rTensor_invariantComap _))) T) z).symm)
    show TensorProduct.rid ℂ _ (ε.lTensor _ ((convolutionKernel Y' U).toForms (freeMap _ _
      (kernelHom φ (𝟙 U)) (1 ⊗ₜ (v ⊗ₜ[ℂ] w))) T z.1)) = ε w • (diagonalInner n 1).comap
        (Y'.toForms (freeMap hY hY' φ (1 ⊗ₜ v))) T z
    rw [toForms_freeMap, toForms_freeMap, toForms_one_tmul]
    have htensor : (Forms.single ∅ fun _ => v ⊗ₜ[ℂ] w :
        Finset (Root n 3) → (configurationSpace n 3).Point → Y.carrier ⊗[ℂ] U.carrier) =
        Forms.tensor Y.sign (Forms.single ∅ fun _ => v) (Forms.single ∅ fun _ => w) := by
      rw [Forms.tensor, Forms.mul_single_empty]
      funext T z
      by_cases h : T = ∅
      · subst h; simp [Forms.single_apply_self]
      · simp [Forms.single_apply_ne h]
    refine (congrArg (fun m => TensorProduct.rid ℂ Y'.carrier (ε.lTensor _
      ((configurationSpace n 3).act (TensorProduct.map Y.sign U.sign)
        (TensorProduct.map Y'.sign U.sign)
        (tensorField ((proj12 n).pullbackObj Y') ((proj23 n).pullbackObj U)
          ((proj23 n).pullbackObj U) 0 ((proj12 n).pullbackMap φ).field
          ((proj23 n).pullbackMap (𝟙 U)).field) m T z.1)))
      (((convolutionKernel Y U).toForms_one_tmul (v ⊗ₜ[ℂ] w)).trans htensor)).trans ?_
    refine (congrArg (fun m => TensorProduct.rid ℂ Y'.carrier (ε.lTensor _ (m T z.1)))
      (act_tensorField (X := (proj12 n).pullbackObj Y) (X' := (proj12 n).pullbackObj Y')
        (Y := (proj23 n).pullbackObj U) (Y' := (proj23 n).pullbackObj U)
        ((proj12 n).pullbackMap φ).field ((proj23 n).pullbackMap (𝟙 U)).homogeneous.parity
        (Forms.single ∅ fun _ => v) (Forms.single ∅ fun _ => w))).trans ?_
    show TensorProduct.rid ℂ Y'.carrier (ε.lTensor _ (Forms.tensor Y'.sign (Forms.passing Y'.sign 0
      ((configurationSpace n 3).act Y.sign Y'.sign ((proj12 n).pullbackMap φ).field
        (Forms.single ∅ fun _ => v))) ((configurationSpace n 3).act U.sign U.sign
          ((proj23 n).pullbackMap (𝟙 U)).field (Forms.single ∅ fun _ => w)) T z.1)) = _
    have hid : (configurationSpace n 3).act U.sign U.sign ((proj23 n).pullbackMap (𝟙 U)).field
        (Forms.single ∅ fun _ => w) = Forms.single ∅ fun _ => w := by
      rw [← (proj23 n).comap_single_empty w]
      refine ((proj23 n).act_comap _ _ _ _).trans ?_
      rw [EquivariantFactorization.id_field, BorelSpace.act_idField U.sign_sign]
    rw [hid, Forms.passing_zero, Forms.tensor, Forms.mul_single_empty]
    refine ((TensorProduct.rid_tmul _ _).trans (congrArg (ε w • ·) ?_))
    rw [← (proj12 n).comap_single_empty v]
    refine (congrFun (congrFun ((proj12 n).act_comap _ _ _ _) T) z.1).trans ?_
    by_cases hT : ∃ V : Finset (Root n 2), T = V.map (Root.mapCopy (proj12 n).copies)
    · obtain ⟨V, rfl⟩ := hT
      exact (congrFun (Forms.comap_apply_map _ _ V) z.1).trans
        (congrFun (Forms.comap_apply_map (e := Root.mapCopy (proj12 n).copies)
          (diagonalInner n 1).toFun _ V) z).symm
    · push Not at hT
      exact (congrFun (Forms.comap_apply_of_forall_ne _ _ hT) z.1).trans
        (congrFun (Forms.comap_apply_of_forall_ne (diagonalInner n 1).toFun _ hT) z).symm
  refine TensorProduct.ext (LinearMap.ext fun ω => TensorProduct.ext' fun v w => ?_)
  have hY₁ : ∀ (w : U.carrier) (v : Y.carrier), rightDiagonalValues ε Y (ω ⊗ₜ (v ⊗ₜ[ℂ] w)) =
      ((configurationSpace n 3).inclusion (diagonalLocus n 1)).invariantComap ω ⊗ₜ (ε w • v) :=
    fun w v => by simp [rightDiagonalValues]
  have h2 : ∀ (w : U.carrier) (v : Y.carrier),
      freeMap (leftTrivial_convolutionKernel hY hU) (leftTrivial_convolutionKernel hY' hU)
        (kernelHom φ (𝟙 U)) (ω ⊗ₜ (v ⊗ₜ[ℂ] w)) =
      ω • freeMap (leftTrivial_convolutionKernel hY hU) (leftTrivial_convolutionKernel hY' hU)
        (kernelHom φ (𝟙 U)) (1 ⊗ₜ (v ⊗ₜ[ℂ] w)) := fun w v => by
    have e1 : ∀ p : (convolutionKernel Y U).carrier, ω ⊗ₜ[ℂ] p =
        ω • ((1 : (configurationSpace n 3).InvariantForms) ⊗ₜ[ℂ] p) := fun p => by
      rw [smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg _ (e1 _)).trans ((isModuleHom_freeMap (kernelHom φ (𝟙 U))).map_smul' ω _)
  refine ((congrArg (rightDiagonalValues ε Y') (h2 w v)).trans (hsmul ω _)).trans ?_
  refine Eq.trans ?_ (congrArg (extend (AlgHom.id ℂ _) _) (hY₁ w v)).symm
  rw [extend_tmul, AlgHom.id_apply]
  exact congrArg (((configurationSpace n 3).inclusion (diagonalLocus n 1)).invariantComap ω • ·)
    ((hcore w v).trans (map_smul ((diagonalInner n 1).invariantComap.toLinearMap.rTensor Y'.carrier
      ∘ₗ (freeMap hY hY' φ ∘ₗ TensorProduct.mk ℂ _ _ 1)) (ε w) v).symm)

/-- **Naturality of the right unit map.** -/
theorem rightUnitMap_natural {C C' :
    MixedFactorization (configurationSpace n 2) (potential n)}
    {e : C ≅ convolutionObj Y U} {e' : C' ≅ convolutionObj Y' U} (hC : C.LeftTrivial)
    (hC' : C'.LeftTrivial) {ε : U.carrier →ₗ[ℂ] ℂ} {φ : Y ⟶ Y'}
    {ψ : C ⟶ C'} (hψ : ψ ≫ e'.hom = e.hom ≫ convolutionHom φ (𝟙 U))
    (x : (configurationSpace n 2).InvariantForms ⊗[ℂ] C.carrier) :
    rightUnitMap e' hC' hU hY' ε (freeMap hC hC' ψ x) =
      freeMap hY hY' φ (rightUnitMap e hC hU hY ε x) := by
  refine (congrArg (fun y => unitRestriction Y' 1 (rightDiagonalValues ε Y' y))
    ((proj13 n).pushFree_freeMap hψ hC hC' (leftTrivial_convolutionKernel hY hU)
      (leftTrivial_convolutionKernel hY' hU) x)).trans ?_
  refine (congrArg _ (LinearMap.congr_fun (rightDiagonalValues_freeMap hU hY hY' ε φ) _)).trans ?_
  refine (unitRestriction_natural _ _).trans ?_
  exact LinearMap.congr_fun (isModuleHom_freeMap φ).extend_generators _

end OblomkovRozansky
