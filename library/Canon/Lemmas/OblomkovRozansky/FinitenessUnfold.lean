/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldCech
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldWindow
import Canon.Lemmas.OblomkovRozansky.FrameChange
import Canon.Lemmas.OblomkovRozansky.GaugeFactorisation
import Canon.OblomkovRozansky.BraidFactorization
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Unfolding the closure of a braid word

The middle copies of the convolutions in a braid word are pushed forward.  Pulling the
push-forwards out of the pullback to the closure and out of the tensor products identifies the Čech
homology of the closed word on the restricted space, tensored with an exterior power of the dual
tautological bundle, with that of one factorisation of zero on a chain space, whose underlying
space is a tensor product of those of the letters, hence finite-dimensional.  The matrices `Y` of
its slots, each moved by its frame, agree up to functions with a homotopy.

## Main results

* `OblomkovRozansky.exists_finite_unfold`.
* `OblomkovRozansky.finiteDimensional_of_isKoszulStabilisation`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open MatrixFactorization.EquivariantFactorization (tensorObj ofPotentialEqObj constantObj)

namespace OblomkovRozansky

variable {n l : ℕ}

/-- A stabilisation of a finite Koszul complex is finite-dimensional. -/
theorem finiteDimensional_of_isKoszulStabilisation {G : Type} [Group G] {ℓ : ℕ}
    {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {ι : Type}
    [Fintype ι] [LinearOrder ι] {row : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ} {X : MixedFactorization S F}
    (h : IsKoszulStabilisation row χ χ₀ p₀ X) : FiniteDimensional ℂ X.carrier := by
  obtain ⟨e, -⟩ := h
  exact Module.Finite.of_basis e

/-! ### The start -/

/-- The map of the restricted space to the two copies. -/
def closureMap (n : ℕ) : CopyMap (restrictedSpace n) (configurationSpace n 2) :=
  (forgetVector n 2).comp (closureFrame n)

/-- The pullback to the closure, without the twist. -/
def closurePullback {F : (configurationSpace n 2).Point → ℂ}
    (X : MixedFactorization (configurationSpace n 2) F) :
    MixedFactorization (restrictedSpace n) fun z => F ((closureMap n).toFun z) :=
  (closureMap n).pullbackObj X fun w => by
    obtain ⟨f, hf, hG, hw⟩ := exists_fixedLift (closureMap n) 0 (fun _ => rfl) X.rational w
    exact ⟨f, hf, fun r t => hG _, hw⟩

/-- The exterior power of the dual bundle with the character of the closure. -/
def twistedExterior (n k : ℕ) :
    Representation ℂ (EquivGroup Unit n 1) (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) where
  toFun h := (closureCharacter n h : ℂ) • exteriorDualRep n k h
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

theorem isRationalRep_twistedExterior (k : ℕ) :
    IsRationalRep unitFunctions (twistedExterior n k) := fun w =>
  smul_mem_regularMaps closureCharacter_mem (isRationalRep_exteriorDualRep k w)

/-- The twist of the closure with the exterior power, a factorisation of zero with the parity of
the degree zero generator of the unit. -/
def closureTwist (n k : ℕ) : MixedFactorization (restrictedSpace n) fun _ => 0 where
  carrier := ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))
  rep := twistedExterior n k
  rational := isRationalRep_twistedExterior k
  sign := (-1 : ℂ) ^ lowerCount n • LinearMap.id
  sign_sign w := by simp [smul_smul, ← mul_pow]
  sign_rep h w := (map_smul (twistedExterior n k h) _ w).symm
  diff := 0
  homogeneous := isHomogeneous_zero _
  filtered := ⟨1, fun j => if j = 0 then ⊤ else ⊥, if_pos rfl, if_neg one_ne_zero,
    fun i j h => by
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, show j ≠ 0 by omega],
    fun j h w hw => by
      by_cases hj : j = 0
      · simp [hj]
      · simp_all,
    fun j w hw => Submodule.smul_mem _ _ hw, fun T _ z j w _ => Submodule.zero_mem _⟩
  total_total m hm := by
    have h : ∀ x, (restrictedSpace n).totalOp (twistedExterior n k)
        ((-1 : ℂ) ^ lowerCount n • LinearMap.id)
        (0 : (restrictedSpace n).Field (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))
          (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))) x =
        (restrictedSpace n).ce (twistedExterior n k) x := fun x => by
      simp [BorelSpace.totalOp, BorelSpace.zero_act]
    rw [h, h, BorelSpace.ce, BorelSpace.ce, ceOn_ceOn (isRationalRep_twistedExterior k) hm]
    funext T z
    simp [potentialMul]

instance (k : ℕ) : FiniteDimensional ℂ (closureTwist n k).carrier :=
  inferInstanceAs (FiniteDimensional ℂ (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))))

/-- The restricted differential is the pulled back one. -/
theorem restrictField_eq_pull {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V]
    [Module ℂ V] (f : (configurationSpace n 2).Field W V) :
    restrictField f = (closureMap n).pull f :=
  mergeForms_eq_reindex (closureRestriction n) f

/-- The parity of a factorisation to a power passes the pulled back differential with a sign. -/
theorem sign_pow_closureDiff {F : (configurationSpace n 2).Point → ℂ}
    (X : MixedFactorization (configurationSpace n 2) F) (T : Finset (Root n 1))
    (z : (restrictedSpace n).Point) :
    ∀ (j : ℕ) (v : X.carrier), (X.sign ^ j) ((closureMap n).pull X.diff T z v) =
      ((-1 : ℂ) ^ (1 + T.card)) ^ j • (closureMap n).pull X.diff T z ((X.sign ^ j) v) := by
  have hp : ∀ u, X.sign ((closureMap n).pull X.diff T z u) =
      (-1 : ℂ) ^ (1 + T.card) • (closureMap n).pull X.diff T z (X.sign u) := fun u => by
    have h := ((closureMap n).isHomogeneous_pull X.homogeneous).parity T z u
    rwa [show (1 : ℤ) + T.card = ((1 + T.card : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h
  intro j
  induction j with
  | zero => intro v; simp
  | succ j ih =>
    intro v
    rw [pow_succ' X.sign, Module.End.mul_apply, ih, map_smul, hp, smul_smul, pow_succ,
      Module.End.mul_apply]

/-- The twisted restriction times an exterior power, with the twist moved to the left. -/
def closureTwistIso (X : MixedFactorization (configurationSpace n 2) (potential n)) (k : ℕ) :
    ConstantIso
      (tensorObj (restrictToClosureObj X)
        (constantObj (restrictedSpace n) (exteriorDualRep n k) (isRationalRep_exteriorDualRep k)))
      (tensorObj (closureTwist n k) (closurePullback X)) := by
  have hσ : ∀ v, (X.sign ^ lowerCount n) ((X.sign ^ lowerCount n) v) = v := fun v => by
    rw [← Module.End.mul_apply, ← Commute.mul_pow (Commute.refl _),
      show X.sign * X.sign = 1 from LinearMap.ext X.sign_sign, one_pow]
    rfl
  have hrep : ∀ (j : ℕ) h v, (X.sign ^ j) (X.rep h v) = X.rep h ((X.sign ^ j) v) := by
    intro j
    induction j with
    | zero => intro h v; rfl
    | succ j ih =>
      intro h v
      simp only [pow_succ', Module.End.mul_apply, ih, X.sign_rep]
  have hsign : ∀ (j : ℕ) v, (X.sign ^ j) (X.sign v) = X.sign ((X.sign ^ j) v) := fun j v => by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
  have hpow : ∀ (j : ℕ) (u : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))),
      (((-1 : ℂ) ^ lowerCount n • LinearMap.id :
        Module.End ℂ (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))) ^ j) u =
        ((-1 : ℂ) ^ lowerCount n) ^ j • u := by
    intro j
    induction j with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.smul_apply, LinearMap.id_apply,
        smul_smul, ← pow_succ']
  let L : TensorProduct ℂ X.carrier (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) ≃ₗ[ℂ]
      TensorProduct ℂ (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) X.carrier :=
    (TensorProduct.congr (LinearEquiv.ofLinearMap (X.sign ^ lowerCount n)
      (X.sign ^ lowerCount n) (LinearMap.ext hσ) (LinearMap.ext hσ))
      (LinearEquiv.refl ℂ (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))))).trans
      (TensorProduct.comm ℂ _ _)
  have hL : ∀ a u, L (a ⊗ₜ[ℂ] u) = u ⊗ₜ[ℂ] (X.sign ^ lowerCount n) a := fun a u => rfl
  refine ConstantIso.ofStrict L (fun h => LinearMap.congr_fun
      (f := L.toLinearMap ∘ₗ (closureRep X).tprod (exteriorDualRep n k) h)
      (g := (twistedExterior n k).tprod (X.rep.comp (closureMap n).groupHom) h ∘ₗ L.toLinearMap)
      (TensorProduct.ext' fun a u => ?_))
    (LinearMap.congr_fun
      (f := L.toLinearMap ∘ₗ TensorProduct.map (closureSign X)
        (LinearMap.id : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)) →ₗ[ℂ] _))
      (g := TensorProduct.map ((-1 : ℂ) ^ lowerCount n •
        (LinearMap.id : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)) →ₗ[ℂ] _)) X.sign ∘ₗ L.toLinearMap)
      (TensorProduct.ext' fun a u => ?_))
    fun T z => LinearMap.congr_fun
      (f := L.toLinearMap ∘ₗ EquivariantFactorization.tensorDiff (restrictToClosureObj X)
        (constantObj (restrictedSpace n) (exteriorDualRep n k)
          (isRationalRep_exteriorDualRep k)) T z)
      (g := EquivariantFactorization.tensorDiff (closureTwist n k) (closurePullback X) T z ∘ₗ
        L.toLinearMap)
      (TensorProduct.ext' fun (a : X.carrier) (u : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) => ?_)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      TensorProduct.map_tmul, hL, closureRep_apply, map_smul, hrep, twistedExterior,
      MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    rfl
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, hL,
      closureSign, LinearMap.smul_apply, map_smul, hsign, LinearMap.id_apply,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · show L ((restrictField X.diff T z a) ⊗ₜ[ℂ] u +
        ((closureSign X ^ ((1 : ℤ) + T.card).natAbs) a) ⊗ₜ[ℂ]
          (0 : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))) =
      (0 : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) ⊗ₜ[ℂ] (X.sign ^ lowerCount n) a +
        ((((-1 : ℂ) ^ lowerCount n • LinearMap.id) ^ ((1 : ℤ) + T.card).natAbs :
            Module.End ℂ (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))) u) ⊗ₜ[ℂ]
          (closureMap n).pull X.diff T z ((X.sign ^ lowerCount n) a)
    rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add, hL,
      restrictField_eq_pull, sign_pow_closureDiff,
      show ((1 : ℤ) + T.card).natAbs = 1 + T.card by omega]
    refine Eq.trans ?_ (congrArg (fun x => x ⊗ₜ[ℂ] (closureMap n).pull X.diff T z
      ((X.sign ^ lowerCount n) a)) (hpow (1 + T.card) u).symm)
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← pow_mul, ← pow_mul, Nat.mul_comm]

/-! ### The slots -/

/-- The matrix of a slot of a chain, moved by its frame. -/
def slotMatrix (k : Fin (l + 2)) (z : ChainPoint n l) : Matrix (Fin n) (Fin n) ℂ :=
  ((chainConfig z).g k).val * (chainConfig z).Y k * (((chainConfig z).g k)⁻¹).val

theorem slotMatrix_last (z : ChainPoint n l) :
    slotMatrix (Fin.last (l + 1)) z = z.base.triple.Y := by
  simp [slotMatrix, chainConfig_g_last, chainConfig_Y_last]

theorem slotMatrix_zero (z : ChainPoint n l) :
    slotMatrix (0 : Fin (l + 1)).castSucc z = z.base.Y' := by
  simp only [slotMatrix, chainConfig_g_zero, chainConfig_Y_zero, inv_one, Units.val_one,
    Matrix.one_mul, Matrix.mul_one]

theorem slotMatrix_succ (z : ChainPoint n l) (k : Fin l) :
    slotMatrix k.succ.castSucc z =
      ((z.flag k).1.g 0).val * (z.flag k).1.Y 0 * (((z.flag k).1.g 0)⁻¹).val := by
  simp only [slotMatrix, chainConfig_g_succ, chainConfig_Y_succ]

theorem slotMatrix_castSucc (z : ChainPoint n (l + 1)) (k : Fin (l + 1)) :
    slotMatrix k.castSucc ((chainProjection n l).toMorphism.toFun z) =
      slotMatrix k.castSucc.castSucc z := by
  obtain ⟨hg, hY⟩ := chainConfig_castSucc z k
  show slotMatrix k.castSucc (splitLast n l z).1 = _
  simp only [slotMatrix, hg, hY]

/-- Null gaps read in the frame of the second slot of a window give null differences of the two
moved matrices. -/
theorem isNullScalar_slot_sub {H : (chainSpace n l).Point → ℂ}
    {M : MixedFactorization (chainSpace n l) H} (a b : Fin (l + 2))
    (h : ∀ i j, M.IsNullScalar fun z => frameGap 1 ((chainWindow ![a, b]).toFun z) j i)
    (i j : Fin n) : M.IsNullScalar fun z => (slotMatrix a z - slotMatrix b z) i j := by
  have hinv : ∀ p q, (fun x : ConfigPoint n (l + 2) => ((x.g b)⁻¹).val p q) ∈
      configRing n (l + 2) := fun p q => by
    simpa [Matrix.coe_units_inv] using
      matrixInv_mem (g_mem_configRing b) (detInv_mem_configRing b) p q
  refine (congrArg M.IsNullScalar (funext fun z => ?_)).mp
    (EquivariantFactorization.isNullScalar_mul_mul
      (A := fun z => ((chainConfig z).g b).val) (C := fun z => (((chainConfig z).g b)⁻¹).val)
      (fun p q => (chainFrame n l).regular _ (g_mem_configRing b p q))
      (fun p q => (chainFrame n l).regular _ (hinv p q))
      (fun p q => h q p) i j)
  refine congrFun (congrFun ?_ i) j
  show ((chainConfig z).g b).val * ((((chainConfig z).g b)⁻¹).val *
      (slotMatrix a z - slotMatrix b z) * ((chainConfig z).g b).val) *
    (((chainConfig z).g b)⁻¹).val = _
  simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ### The induction -/

/-- Constants have lifts along the closing window. -/
theorem closingLift (l : ℕ) {F : (configurationSpace n 2).Point → ℂ}
    (X : MixedFactorization (configurationSpace n 2) F) (w : X.carrier) :
    ∃ f ∈ regularMaps (configurationSpace n 2).ring X.carrier,
      (∀ (r : Root n (l + 1)) t,
        (configurationSpace n 2).mapRep X.rep ((closingWindow n l).rootPart r t) f = f) ∧
        ∀ z, f ((closingWindow n l).toFun z) = w := by
  obtain ⟨f, hf, hG, hw⟩ := exists_fixedLift (closingWindow n l) 1 closingWindow_g_one X.rational w
  exact ⟨f, hf, fun r t => hG _, hw⟩

/-- Constants have lifts along the triangle window. -/
theorem triangleLift (l : ℕ) {F : (configurationSpace n 3).Point → ℂ}
    (X : MixedFactorization (configurationSpace n 3) F) (w : X.carrier) :
    ∃ f ∈ regularMaps (configurationSpace n 3).ring X.carrier,
      (∀ (r : Root n (l + 2)) t,
        (configurationSpace n 3).mapRep X.rep ((triangleWindow n l).rootPart r t) f = f) ∧
        ∀ z, f ((triangleWindow n l).toFun z) = w := by
  obtain ⟨f, hf, hG, hw⟩ :=
    exists_fixedLift (triangleWindow n l) 2 triangleWindow_g_two X.rational w
  exact ⟨f, hf, fun r t => hG _, hw⟩

/-- The pullback to a chain space along the closing window. -/
abbrev closingPullback (l : ℕ) {F : (configurationSpace n 2).Point → ℂ}
    (X : MixedFactorization (configurationSpace n 2) F) :
    MixedFactorization (chainSpace n l) fun z => F ((closingWindow n l).toFun z) :=
  (closingWindow n l).pullbackObj X (closingLift l X)

/-- The pullback to a chain space along the triangle window. -/
abbrev trianglePullback (l : ℕ) {F : (configurationSpace n 3).Point → ℂ}
    (X : MixedFactorization (configurationSpace n 3) F) :
    MixedFactorization (chainSpace n (l + 1)) fun z => F ((triangleWindow n l).toFun z) :=
  (triangleWindow n l).pullbackObj X (triangleLift l X)

theorem closingWindow_succ (z : ChainPoint n (l + 1)) :
    (closingWindow n (l + 1)).toFun z = (proj23 n).toFun ((triangleWindow n l).toFun z) := by
  refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;> rfl

theorem closingWindow_projection (z : ChainPoint n (l + 1)) :
    (closingWindow n l).toFun ((chainProjection n l).toMorphism.toFun z) =
      (proj13 n).toMorphism.toFun ((triangleWindow n l).toFun z) :=
  (congrArg Prod.fst ((chainSquare n l).equiv_total z)).symm

variable {U : MixedFactorization (configurationSpace n 2) (potential n)}
  {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}

/-- The kernel of a convolution on a chain space, over the potential of the chain without the
last copy. -/
abbrev kernelPullback (l : ℕ)
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    MixedFactorization (chainSpace n (l + 1)) fun z =>
      (fun x => potential n ((closingWindow n l).toFun x))
        ((chainProjection n l).toMorphism.toFun z) :=
  (chainSquare n l).totalPullback (convolutionKernel X Y) (triangleLift l (convolutionKernel X Y))

/-- Pulling back does not see the potential. -/
def trianglePotentialIso (l : ℕ) {F F' : (configurationSpace n 3).Point → ℂ} (h : ∀ z, F z = F' z)
    (A : MixedFactorization (configurationSpace n 3) F) :
    ConstantIso (trianglePullback l (ofPotentialEqObj h A)) (trianglePullback l A) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ A.carrier) (fun _ _ => rfl) (fun _ => rfl)
    fun _ _ _ => rfl

/-- The two factors of the kernel of a convolution on a chain space. -/
def windowTensorIso (l : ℕ)
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    ConstantIso
      (trianglePullback l (tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj Y)))
      (tensorObj (trianglePullback l ((proj12 n).pullbackObj X)) (closingPullback (l + 1) Y)) :=
  ((triangleWindow n l).pullbackTensorIso ((proj12 n).pullbackObj X)
      ((proj23 n).pullbackObj Y) (triangleLift l _) (triangleLift l _) (triangleLift l _)).trans
    ((ConstantIso.refl (trianglePullback l ((proj12 n).pullbackObj X))).tensor
      ((triangleWindow n l).pullbackMorphismIso Y (proj23 n) (closingWindow n (l + 1))
        closingWindow_succ (fun k => by fin_cases k <;> rfl) (fun _ => rfl) (triangleLift l _)
        (closingLift (l + 1) Y)))

/-- The kernel of a convolution on a chain space as the tensor product of its two factors. -/
def kernelWindowIso (l : ℕ)
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    ConstantIso (kernelPullback l X Y)
      (tensorObj (trianglePullback l ((proj12 n).pullbackObj X)) (closingPullback (l + 1) Y)) :=
  (ConstantIso.ofPotentialEq (trianglePullback l (convolutionKernel X Y))
      (chainSquare n l).potential_total).trans
    ((trianglePotentialIso l (potential_proj_add n)
      (tensorObj ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj Y))).trans
      (windowTensorIso l X Y))

/-- The kernel of a convolution on a chain space, split into the new left factor and the rest. -/
def kernelIso (l : ℕ) {G₀ : (chainSpace n l).Point → ℂ}
    (Z₀ : MixedFactorization (chainSpace n l) G₀)
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    ConstantIso
      ((chainProjection n l).pullTensor
        (F := fun x => potential n ((closingWindow n l).toFun x)) (kernelPullback l X Y) Z₀)
      (tensorObj
        (tensorObj ((chainProjection n l).toMorphism.pullbackObj Z₀)
          (trianglePullback l ((proj12 n).pullbackObj X)))
        (closingPullback (l + 1) Y)) :=
  (ConstantIso.ofPotentialEq (tensorObj ((chainProjection n l).toMorphism.pullbackObj Z₀)
      (kernelPullback l X Y)) fun _ => rfl).trans
    (((ConstantIso.refl ((chainProjection n l).toMorphism.pullbackObj Z₀)).tensor
      (kernelWindowIso l X Y)).trans
      (ConstantIso.assoc _ _ _).symm)

/-- Unfolding one convolution after the other. -/
theorem exists_unfold_aux [FiniteDimensional ℂ U.carrier]
    (hP : ∀ i, FiniteDimensional ℂ (P i).carrier) (hN : ∀ i, FiniteDimensional ℂ (N i).carrier)
    (w : List (Fin (n - 1) × Bool)) :
    ∀ {l : ℕ} {G₀ : (chainSpace n l).Point → ℂ}
      (Z₀ : MixedFactorization (chainSpace n l) G₀), FiniteDimensional ℂ Z₀.carrier →
      (∀ z, G₀ z + potential n ((closingWindow n l).toFun z) = 0) →
      (∀ s : Fin (l + 1), ∀ i j, Z₀.IsNullScalar fun z =>
        (slotMatrix s.castSucc z - slotMatrix (Fin.last l).castSucc z) i j) →
      ∀ m, m = l + w.length →
      ∃ Z : MixedFactorization (chainSpace n m) (fun _ => 0),
        FiniteDimensional ℂ Z.carrier ∧
          (∀ s : Fin (m + 1), ∀ i j, Z.IsNullScalar fun z =>
            (slotMatrix s.castSucc z - z.base.triple.Y) i j) ∧
          ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (φ : (restrictedSpace n).CoverFamily ι)
            (q t : ℤ) (ε : ZMod 2),
            Nonempty (((tensorObj Z₀ (closingPullback l (braidFactorization U P N w))).cechModule
                (chainCover φ l)).Homology Finset.univ (cochainDegree n (l + 1) q t ε) ≃ₗ[ℂ]
              (Z.cechModule (chainCover φ m)).Homology Finset.univ
                (cochainDegree n (m + 1) q t ε)) := by
  induction w with
  | nil =>
    intro l G₀ Z₀ hfin hG hnull m hm
    obtain rfl : m = l := hm
    let X := tensorObj Z₀ (closingPullback m U)
    have hX : FiniteDimensional ℂ X.carrier :=
      Module.Finite.tensorProduct ℂ Z₀.carrier U.carrier
    have hU : ∀ i j, X.IsNullScalar fun z =>
        (slotMatrix (Fin.last m).castSucc z - slotMatrix (Fin.last (m + 1)) z) i j :=
      isNullScalar_slot_sub _ _ fun i j => ((isNullScalar_frameGap_self U 1 i j).copyPullback
        (closingWindow n m) (closingLift m U)).tensor_right
    refine ⟨ofPotentialEqObj hG X, hX, fun s i j => ?_, fun {ι} _ _ φ q t ε => ?_⟩
    · refine (congrArg X.IsNullScalar (funext fun z => ?_)).mp
        ((hnull s i j).tensor_left.add (hU i j))
      simp [Matrix.sub_apply, slotMatrix_last]
    exact EquivariantFactorization.nonempty_cechHomology_constantIso
      (ConstantIso.ofPotentialEq X hG).symm _ _
  | cons a w ih =>
    intro l G₀ Z₀ hfin hG hnull m hm
    let Xa := if a.2 then P a.1 else N a.1
    let Y := braidFactorization U P N w
    have hXa : FiniteDimensional ℂ Xa.carrier := by
      have h : ∀ b : Bool, FiniteDimensional ℂ (if b then P a.1 else N a.1).carrier := fun b => by
        cases b
        · exact hN a.1
        · exact hP a.1
      exact h a.2
    let Z₁ := tensorObj ((chainProjection n l).toMorphism.pullbackObj Z₀)
      (trianglePullback l ((proj12 n).pullbackObj Xa))
    have hZ₁ : FiniteDimensional ℂ Z₁.carrier :=
      Module.Finite.tensorProduct ℂ Z₀.carrier Xa.carrier
    have hG₁ : ∀ z : ChainPoint n (l + 1), G₀ ((chainProjection n l).toMorphism.toFun z) +
        potential n ((proj12 n).toFun ((triangleWindow n l).toFun z)) +
          potential n ((closingWindow n (l + 1)).toFun z) = 0 := fun z => by
      rw [closingWindow_succ, add_assoc, potential_proj_add, ← closingWindow_projection]
      exact hG _
    have hwindow : ∀ z, (proj12 n).toFun ((triangleWindow n l).toFun z) =
        (chainWindow ![(Fin.last l).castSucc.castSucc, (Fin.last (l + 1)).castSucc]).toFun z :=
      fun z => by
      refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;> rfl
    have hXa' : ∀ i j, Z₁.IsNullScalar fun z => (slotMatrix (Fin.last l).castSucc.castSucc z -
        slotMatrix (Fin.last (l + 1)).castSucc z) i j :=
      isNullScalar_slot_sub _ _ fun i j => by
        simp only [← hwindow]
        exact (((isNullScalar_frameGap_self Xa 1 i j).pullback (proj12 n)).copyPullback
          (triangleWindow n l) (triangleLift l _)).tensor_right
    have hnull₁ : ∀ s : Fin (l + 2), ∀ i j, Z₁.IsNullScalar fun z =>
        (slotMatrix s.castSucc z - slotMatrix (Fin.last (l + 1)).castSucc z) i j := fun s i j => by
      cases s using Fin.lastCases with
      | last =>
        simp only [sub_self, Matrix.zero_apply]
        exact EquivariantFactorization.isNullScalar_zero
      | cast s =>
        refine (congrArg Z₁.IsNullScalar (funext fun z => ?_)).mp
          (((hnull s i j).pullback (chainProjection n l).toMorphism).tensor_left.add (hXa' i j))
        simp only [Pi.add_apply, slotMatrix_castSucc, Matrix.sub_apply]
        ring
    obtain ⟨Z, hZ, hsupp, h⟩ := ih Z₁ hZ₁ hG₁ hnull₁ m (by rw [hm, List.length_cons]; omega)
    refine ⟨Z, hZ, hsupp, fun {ι} _ _ φ q t ε => ?_⟩
    let K := kernelPullback l Xa Y
    obtain ⟨e₁⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
      ((((ConstantIso.refl Z₀).tensor ((chainSquare n l).constantIso (convolutionKernel Xa Y)
        (closingLift l ((proj13 n).pushObj (convolutionKernel Xa Y)))
        (triangleLift l (convolutionKernel Xa Y)))).trans
        ((chainProjection n l).pushTensorIso
          (F := fun x => potential n ((closingWindow n l).toFun x)) K Z₀)))
      (chainCover φ l) (cochainDegree n (l + 1) q t ε)
    obtain ⟨e₂⟩ := EquivariantFactorization.nonempty_cechHomology_push (chainProjection n l)
      ((chainProjection n l).pullTensor (F := fun x => potential n ((closingWindow n l).toFun x))
        K Z₀) (chainCover φ l) (chainCover φ (l + 1))
      (fun _ _ => rfl)
      (fun i s => congrArg (φ.weight i) (Prod.ext (funext fun j => congrArg s.1 (by
        simp [chainBase, chainProjection])) rfl))
      (cochainDegree n (l + 1) q t ε)
    obtain ⟨e₃⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
      (kernelIso l Z₀ Xa Y) (chainCover φ (l + 1)) (cochainDegree n (l + 1 + 1) q t ε)
    obtain ⟨e₄⟩ := h φ q t ε
    rw [cochainDegree_signedTorusMap (fun _ => rfl)] at e₂
    exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

/-- Constants lift along the map that forgets the middle copies. -/
theorem baseLift {F : (restrictedSpace n).Point → ℂ}
    (X : MixedFactorization (restrictedSpace n) F) (v : X.carrier) :
    ∃ f ∈ regularMaps (restrictedSpace n).ring X.carrier,
      (∀ (r : Root n 1) t, (restrictedSpace n).mapRep X.rep ((chainBase n 0).rootPart r t) f = f) ∧
        ∀ z, f ((chainBase n 0).toFun z) = v :=
  ⟨fun _ => v, const_mem_regularMaps v, fun r t => by
    rw [show ((chainBase n 0).rootPart r t : EquivGroup Unit n 1) = 1 from rfl, map_one,
      Module.End.one_apply], fun _ => rfl⟩

/-- The twist of the closure on the chain space with no middle copy. -/
abbrev chainTwist (n k : ℕ) : MixedFactorization (chainSpace n 0) fun _ => 0 :=
  (chainBase n 0).pullbackObj (closureTwist n k) (baseLift _)

theorem copy_zero_eq (a b : Fin (0 + 1)) : a = b :=
  Subsingleton.elim (α := Fin 1) a b

/-- With no middle copy the closing window restricts to the closure. -/
def closingZeroIso (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    ConstantIso ((chainBase n 0).pullbackObj (closurePullback X) (baseLift _))
      (closingPullback 0 X) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ X.carrier)
    (fun h v => by
      have hg : (closureMap n).groupHom ((chainBase n 0).groupHom h) =
          (closingWindow n 0).groupHom h :=
        Prod.ext rfl (Prod.ext (funext fun j => congrArg h.2.1 (copy_zero_eq _ _)) rfl)
      show X.rep ((closureMap n).groupHom ((chainBase n 0).groupHom h)) v =
        X.rep ((closingWindow n 0).groupHom h) v
      rw [hg])
    (fun _ => rfl) fun T z v => by
      show (chainBase n 0).pull ((closureMap n).pull X.diff) T z v =
        (closingWindow n 0).pull X.diff T z v
      rw [CopyMap.pull, CopyMap.pull, Forms.reindex_reindex,
        show (chainBase n 0).rootMap ∘ (closureMap n).rootMap = (closingWindow n 0).rootMap from
          funext fun a => Root.ext' (copy_zero_eq _ _) rfl rfl,
        show (closureMap n).toFun ∘ (chainBase n 0).toFun = (closingWindow n 0).toFun from
          funext fun z => (closingWindow_zero z).symm]

/-- The tensor product with the twist, pulled back to the chain space with no middle copy. -/
def chainTwistIso (B : MixedFactorization (configurationSpace n 2) (potential n)) (k : ℕ) :
    ConstantIso
      ((chainBase n 0).pullbackObj (tensorObj (closureTwist n k) (closurePullback B)) (baseLift _))
      (tensorObj (chainTwist n k) (closingPullback 0 B)) :=
  ((chainBase n 0).pullbackTensorIso (closureTwist n k) (closurePullback B) (baseLift _)
    (baseLift _) (baseLift _)).trans ((ConstantIso.refl (chainTwist n k)).tensor (closingZeroIso B))

/-- The closure pulled back to the chain space with no middle copy has the same Čech homology. -/
theorem nonempty_cechHomology_chainBase {F : (restrictedSpace n).Point → ℂ}
    (A : MixedFactorization (restrictedSpace n) F) {ι : Type} [Fintype ι] [LinearOrder ι]
    (φ : (restrictedSpace n).CoverFamily ι) (c : ScaledTorus n (0 + 1) × ℤˣ →* ℂˣ) :
    Nonempty ((A.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (((chainBase n 0).pullbackObj A (baseLift A)).cechModule (chainCover φ 0)).Homology
        Finset.univ c) :=
  EquivariantFactorization.nonempty_cechHomology_pullback A (chainBase n 0) (chainEmpty n)
    (funext fun _ => copy_zero_eq _ _) rfl
    (fun _ => ChainPoint.ext rfl (funext fun j => j.elim0)) (fun _ => rfl) (baseLift A) φ
    (chainCover φ 0) (fun _ _ => rfl)
    (fun i s => congrArg (φ.weight i)
      (Prod.ext (funext fun _ => congrArg s.1 (copy_zero_eq _ _)) rfl)) c

/-- The start: the closure as a chain with no middle copy. -/
theorem nonempty_cechHomology_chain_zero
    (B : MixedFactorization (configurationSpace n 2) (potential n)) (k : ℕ) {ι : Type}
    [Fintype ι] [LinearOrder ι] (φ : (restrictedSpace n).CoverFamily ι)
    (c : ScaledTorus n (0 + 1) × ℤˣ →* ℂˣ) :
    Nonempty (((tensorObj (restrictToClosureObj B)
        (constantObj (restrictedSpace n) (exteriorDualRep n k)
          (isRationalRep_exteriorDualRep k))).cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      ((tensorObj (chainTwist n k) (closingPullback 0 B)).cechModule (chainCover φ 0)).Homology
        Finset.univ c) :=
  (EquivariantFactorization.nonempty_cechHomology_constantIso (closureTwistIso B k) φ c).elim
    fun e₁ => (nonempty_cechHomology_chainBase (tensorObj (closureTwist n k) (closurePullback B))
      φ c).elim fun e₂ =>
      (EquivariantFactorization.nonempty_cechHomology_constantIso (chainTwistIso B k)
        (chainCover φ 0) c).elim fun e₃ => ⟨e₁.trans (e₂.trans e₃)⟩

/-- **Unfolding.** The Čech homology of a closed braid word is that of a factorisation of zero with
a finite-dimensional underlying space on the chain space of its length, on which the differences of
`Y` and the moved matrices of the other slots have homotopies. -/
theorem exists_finite_unfold
    (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (hU : FiniteDimensional ℂ U.carrier) (hP : ∀ i, FiniteDimensional ℂ (P i).carrier)
    (hN : ∀ i, FiniteDimensional ℂ (N i).carrier) (w : List (Fin (n - 1) × Bool)) (k : ℕ) :
    ∃ Z : MixedFactorization (chainSpace n w.length) (fun _ => 0),
      FiniteDimensional ℂ Z.carrier ∧
        (∀ s : Fin (w.length + 1), ∀ i j, Z.IsNullScalar fun z =>
          (slotMatrix s.castSucc z - z.base.triple.Y) i j) ∧
        ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (φ : (restrictedSpace n).CoverFamily ι)
          (q t : ℤ) (ε : ZMod 2),
          Nonempty (((tensorObj (restrictToClosureObj (braidFactorization U P N w))
              (constantObj (restrictedSpace n) (exteriorDualRep n k)
                (isRationalRep_exteriorDualRep k))).cechModule φ).Homology Finset.univ
                (cochainDegree n 1 q t ε) ≃ₗ[ℂ]
            (Z.cechModule (chainCover φ w.length)).Homology Finset.univ
              (cochainDegree n (w.length + 1) q t ε)) := by
  obtain ⟨Z, hZ, hsupp, h⟩ := exists_unfold_aux (U := U) (P := P) (N := N) hP hN w (chainTwist n k)
    (inferInstanceAs (FiniteDimensional ℂ (closureTwist n k).carrier))
    (fun z => by rw [closingWindow_zero, potential_closurePoint, add_zero])
    (fun s i j => by
      simp only [Subsingleton.elim (α := Fin 1) s (Fin.last 0), sub_self, Matrix.zero_apply]
      exact EquivariantFactorization.isNullScalar_zero) w.length
    (Nat.zero_add _).symm
  refine ⟨Z, hZ, hsupp, fun {ι} _ _ φ q t ε => ?_⟩
  obtain ⟨e₁⟩ := nonempty_cechHomology_chain_zero (braidFactorization U P N w) k φ
    (cochainDegree n (0 + 1) q t ε)
  obtain ⟨e₂⟩ := h φ q t ε
  exact ⟨e₁.trans e₂⟩

end OblomkovRozansky
