/-
The balanced element, the flipped R-matrix and the comultiplication in a leg, over a square root.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Ribbon
import Canon.Lemmas.Hadic.ModuleCompletion
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootRMatrix
import Canon.RingTheory.AdicCompletion.TensorLeg

/-!
# Elements and maps of the completed powers of `U_√ℏ`

The proofs work in the completed tensor powers `Canon.FormalQuantumGroup.RootPower` of `U_ℏ` over
the series in `√ℏ`.  The first three of them are the official quantum group at `UhSqrt.parameter`,
its completed tensor square and its completed tensor cube.  There the balanced element is `K_(-2ρ)`,
the flipped R-matrix is `R₂₁`, and the comultiplication in the first leg is `Δ ⊗̂ id`.

## Main results

* `Published3.Links.RootLegs.single_rootK_zpow`
* `Published3.Links.RootLegs.leg21_rMatrixOp`
* `Published3.Links.RootLegs.cube_completedTensorMap`
-/

noncomputable section

namespace Published3.Links.RootLegs

open PowerSeries Canon Canon.FormalQuantumGroup Bridge.UhFormal
open QuantumGroup (UhB UhSqrt)
open scoped TensorProduct

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : QuantumGroup.CartanDatum I} {w : List I}

/-! ### The balanced element -/

section Balanced

variable [Fintype I] [DecidableEq I]

variable (k C w) in
omit [DecidableEq I] in
/-- The powers of the balanced element are values of `K`. -/
theorem rootBalanced_eq_K (e : ℤ) :
    rootBalanced C.toOther (scaling k C) w e = rootLeg C.toOther.a (scaling k C) 0
      (K C.toOther.a (scaling k C) (-(e • ∑ r : Fin w.length, C.toOther.wordRoot w r))) := by
  rw [rootBalanced, K, balancedSeries]
  refine congrArg _ (congrArg _ (congrArg (expSeries (k := k)) ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.sum_apply]

variable (k C w) in
/-- The powers of the balanced element, as a homomorphism. -/
def balancedHom : Multiplicative ℤ →* Power k C 1 where
  toFun e := rootBalanced C.toOther (scaling k C) w e.toAdd
  map_one' := by rw [rootBalanced_eq_K, toAdd_one, zero_smul, neg_zero, K_zero_eq_one, map_one]
  map_mul' e f := by
    rw [rootBalanced_eq_K, rootBalanced_eq_K, rootBalanced_eq_K, ← map_mul, K_mul_K, toAdd_mul,
      add_smul, neg_add]

variable (h : IsStandardData C.toOther (scaling k C) w)

include h

/-- **The balanced element.**  The powers of the balanced element of the proofs are those of
`K_(-2ρ)`. -/
theorem single_rootK_zpow (hC : C.IsFiniteType) (e : ℤ) :
    single k C ((UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) ^ e : (U k C)ˣ) : U k C) =
      rootBalanced C.toOther (scaling k C) w e := by
  have key : ((single k C : U k C →* Power k C 1).comp (Units.coeHom (U k C))).comp
      (zpowersHom _ (UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho))) = balancedHom k C w :=
    MonoidHom.ext_mint (by simpa [balancedHom] using single_balanced h hC)
  exact DFunLike.congr_fun key (Multiplicative.ofAdd e)

end Balanced

/-! ### The flipped R-matrix -/

section Flip

/-- The exchange of the factors of a completed tensor square, in the two forms of this square. -/
theorem leg21_completionEquiv {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (z : Hadic.completedTensor k A A) :
    AdicTensor.leg21 (Ideal.span {(X : k⟦X⟧)}) A (Hadic.completionEquivAdicCompletion k _ z) =
      Hadic.completionEquivAdicCompletion k _ (Hadic.completedTensorComm k A A z) := by
  have key : AdicTensor.leg21 (Ideal.span {(X : k⟦X⟧)}) A ∘ₗ
      (Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A)).toLinearMap =
      (Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A)).toLinearMap ∘ₗ
        (Hadic.completedTensorComm k A A).toLinearMap := by
    refine Hadic.completedTensor_linearMap_ext k fun a b => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Hadic.completionEquivAdicCompletion_tmul, AlgHom.toLinearMap_apply,
      Hadic.completedTensorComm_tmul, Hadic.completionEquivAdicCompletion_tmul]
    exact AdicCompletion.map_of _ (TensorProduct.comm k⟦X⟧ A A).toLinearMap (a ⊗ₜ b)
  exact LinearMap.congr_fun key z

variable [Fintype I] [DecidableEq I] (h : IsStandardData C.toOther (scaling k C) w)

/-- **The flipped R-matrix** of the proofs is `R₂₁` for the universal R-matrix `R = D Θ⁻¹`. -/
theorem leg21_rMatrixOp (hC : C.IsFiniteType) :
    AdicTensor.leg21 (Ideal.span {(X : k⟦X⟧)}) (U k C) (Hadic.completionEquivAdicCompletion k _
        (UhB.rMatrixOp k C (UhSqrt.parameter k) hC w)) =
      Hadic.completionEquivAdicCompletion k _ ((square k C).symm (flipRMatrix h)) := by
  rw [leg21_completionEquiv]
  refine congrArg _ ((square k C).injective ?_)
  rw [square_completedTensorComm, square_rMatrixOp hC h, AlgEquiv.apply_symm_apply]
  rfl

end Flip

/-! ### The comultiplication in the first leg -/

section Lift

universe u v

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {P : Type*} [Ring P]
  [Algebra k⟦X⟧ P] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) P] {l₀ l₁ l₂ : A →ₐ[k⟦X⟧] P}
  (h₀₁ : ∀ x y, Commute (l₀ x) (l₁ y)) (h₀₂ : ∀ x y, Commute (l₀ x) (l₂ y))
  (h₁₂ : ∀ x y, Commute (l₁ x) (l₂ y))

/-- The map out of the completed tensor cube given by three maps with commuting values. -/
def cubeLift : Hadic.completedTensor k (Hadic.completedTensor k A A) A →ₐ[k⟦X⟧] P :=
  Hadic.completedTensorLift k (Hadic.completedTensorLift k l₀ l₁ h₀₁) l₂ fun z x =>
    Hadic.commute_completedTensorLift k _ _ _ _ (fun y => h₀₂ y x) (fun y => h₁₂ y x) z

/-- The value on the first two factors. -/
theorem cubeLift_tmul (z : Hadic.completedTensor k A A) (x : A) :
    cubeLift h₀₁ h₀₂ h₁₂ (Hadic.tmul k z x) = Hadic.completedTensorLift k l₀ l₁ h₀₁ z * l₂ x :=
  Hadic.completedTensorLift_tmul k _ _ _ z x

/-- The map out of the completed tensor cube is bijective if it has an inverse on the legs. -/
theorem bijective_of_inverse
    {θ : P →ₐ[k⟦X⟧] Hadic.completedTensor k (Hadic.completedTensor k A A) A}
    (h₀ : ∀ x, θ (l₀ x) = Hadic.inl k _ A (Hadic.inl k A A x))
    (h₁ : ∀ x, θ (l₁ x) = Hadic.inl k _ A (Hadic.inr k A A x))
    (h₂ : ∀ x, θ (l₂ x) = Hadic.inr k _ A x)
    (hid : ∀ f : P →ₐ[k⟦X⟧] P, (∀ x, f (l₀ x) = l₀ x) → (∀ x, f (l₁ x) = l₁ x) →
      (∀ x, f (l₂ x) = l₂ x) → f = AlgHom.id k⟦X⟧ P) :
    Function.Bijective (cubeLift h₀₁ h₀₂ h₁₂) := by
  have e0 : ∀ x, Hadic.completedTensorLift k l₀ l₁ h₀₁ (Hadic.inl k A A x) = l₀ x := fun x => by
    rw [Hadic.inl_apply, Hadic.completedTensorLift_tmul, map_one, mul_one]
  have e1 : ∀ x, Hadic.completedTensorLift k l₀ l₁ h₀₁ (Hadic.inr k A A x) = l₁ x := fun x => by
    rw [Hadic.inr_apply, Hadic.completedTensorLift_tmul, map_one, one_mul]
  have el : ∀ z, cubeLift h₀₁ h₀₂ h₁₂ (Hadic.inl k _ A z) =
      Hadic.completedTensorLift k l₀ l₁ h₀₁ z := fun z =>
    (cubeLift_tmul h₀₁ h₀₂ h₁₂ z 1).trans ((congrArg _ (map_one l₂)).trans (mul_one _))
  have er : ∀ x, cubeLift h₀₁ h₀₂ h₁₂ (Hadic.inr k _ A x) = l₂ x := fun x =>
    (cubeLift_tmul h₀₁ h₀₂ h₁₂ 1 x).trans ((congrArg (· * l₂ x)
      (map_one (Hadic.completedTensorLift k l₀ l₁ h₀₁))).trans (one_mul _))
  have hr : (cubeLift h₀₁ h₀₂ h₁₂).comp θ = AlgHom.id k⟦X⟧ P :=
    hid _ (fun x => (congrArg (cubeLift h₀₁ h₀₂ h₁₂) (h₀ x)).trans ((el _).trans (e0 x)))
      (fun x => (congrArg (cubeLift h₀₁ h₀₂ h₁₂) (h₁ x)).trans ((el _).trans (e1 x)))
      fun x => (congrArg (cubeLift h₀₁ h₀₂ h₁₂) (h₂ x)).trans (er x)
  have hf : θ.comp (Hadic.completedTensorLift k l₀ l₁ h₀₁) = Hadic.inl k _ A :=
    Hadic.completedTensor_algHom_ext k (fun x => (congrArg θ (e0 x)).trans (h₀ x))
      fun x => (congrArg θ (e1 x)).trans (h₁ x)
  have hl : θ.comp (cubeLift h₀₁ h₀₂ h₁₂) = AlgHom.id k⟦X⟧ _ :=
    Hadic.completedTensor_algHom_ext k
      (fun z => (congrArg θ (el z)).trans (DFunLike.congr_fun hf z))
      fun x => (congrArg θ (er x)).trans (h₂ x)
  exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun hl),
    Function.RightInverse.surjective (DFunLike.congr_fun hr)⟩

/-- The map out of the completed tensor cube is bijective if commuting triples of maps out of `A`
extend to `P` in one way. -/
theorem bijective_cubeLift (hP : ∀ {B : Type v} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (f₀ f₁ f₂ : A →ₐ[k⟦X⟧] B),
      (∀ x y, Commute (f₀ x) (f₁ y)) → (∀ x y, Commute (f₀ x) (f₂ y)) →
        (∀ x y, Commute (f₁ x) (f₂ y)) → ∃ θ : P →ₐ[k⟦X⟧] B,
          (∀ x, θ (l₀ x) = f₀ x) ∧ (∀ x, θ (l₁ x) = f₁ x) ∧ ∀ x, θ (l₂ x) = f₂ x)
    (hid : ∀ f : P →ₐ[k⟦X⟧] P, (∀ x, f (l₀ x) = l₀ x) → (∀ x, f (l₁ x) = l₁ x) →
      (∀ x, f (l₂ x) = l₂ x) → f = AlgHom.id k⟦X⟧ P) :
    Function.Bijective (cubeLift h₀₁ h₀₂ h₁₂) :=
  (RootRMatrix.exists_left hP).elim fun _ hθ =>
    bijective_of_inverse h₀₁ h₀₂ h₁₂ hθ.1 hθ.2.1 hθ.2.2 hid

variable {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A}

/-- A map out of the completed tensor square that has the values of `Δ ⊗̂ id` on pure tensors is
`Δ ⊗̂ id`, followed by the map out of the cube. -/
theorem cubeLift_completedTensorMap {c : Hadic.completedTensor k A A →ₗ[k⟦X⟧] P}
    (hc : ∀ x y, c (Hadic.tmul k x y) = Hadic.completedTensorLift k l₀ l₁ h₀₁ (Δ x) * l₂ y)
    (z : Hadic.completedTensor k A A) :
    cubeLift h₀₁ h₀₂ h₁₂ (Hadic.completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) z) = c z :=
  LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₁ := (cubeLift h₀₁ h₀₂ h₁₂).toLinearMap ∘ₗ
      (Hadic.completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).toLinearMap) (g₂ := c)
    fun x y => (cubeLift_tmul h₀₁ h₀₂ h₁₂ (Δ x) y).trans (hc x y).symm) z

end Lift

section Cube

/-- An endomorphism of the third completed power that fixes the legs is the identity. -/
theorem eq_id_of_legs {f : Power k C 3 →ₐ[k⟦X⟧] Power k C 3}
    (h₀ : ∀ x, f (legHom C 0 x) = legHom C 0 x) (h₁ : ∀ x, f (legHom C 1 x) = legHom C 1 x)
    (h₂ : ∀ x, f (legHom C 2 x) = legHom C 2 x) : f = AlgHom.id k⟦X⟧ (Power k C 3) := by
  have key : ∀ (i : Fin 3) (x : U k C), f (legHom C i x) = legHom C i x := fun i => by
    fin_cases i
    exacts [h₀, h₁, h₂]
  exact algHom_ext_legs fun i => AlgHom.ext (key i)

variable (k C) in
/-- The map of the completed tensor cube to the third completed power. -/
def cubeHom : Hadic.completedTensor k (Hadic.completedTensor k (U k C) (U k C)) (U k C) →ₐ[k⟦X⟧]
    Power k C 3 :=
  cubeLift (l₀ := legHom C 0) (l₁ := legHom C 1) (l₂ := legHom C 2) (commute_legHom (by decide))
    (commute_legHom (by decide)) (commute_legHom (by decide))

/-- This map is bijective. -/
theorem bijective_cubeHom : Function.Bijective (cubeHom k C) :=
  bijective_cubeLift _ _ _ RootRMatrix.exists_powerLift fun _ => eq_id_of_legs

variable (k C) in
/-- The completed tensor cube as the third completed power. -/
def cube : Hadic.completedTensor k (Hadic.completedTensor k (U k C) (U k C)) (U k C) ≃ₐ[k⟦X⟧]
    Power k C 3 :=
  AlgEquiv.ofBijective (cubeHom k C) bijective_cubeHom

variable [Fintype I] [DecidableEq I] (h : IsStandardData C.toOther (scaling k C) w)

omit [Fintype I] [DecidableEq I] in
/-- **The comultiplication in the first leg** of the proofs is the completed tensor product of the
comultiplication and the identity. -/
theorem cube_completedTensorMap (z : Hadic.completedTensor k (U k C) (U k C)) :
    cube k C (Hadic.completedTensorMap k (UhB.comul k C (UhSqrt.parameter k))
      (AlgHom.id k⟦X⟧ (U k C)) z) = h.rootComulFirst (square k C z) := by
  refine cubeLift_completedTensorMap (l₀ := legHom C 0) (l₁ := legHom C 1) (l₂ := legHom C 2)
    (commute_legHom (by decide)) (commute_legHom (by decide)) (commute_legHom (by decide))
    (c := h.rootComulFirst.toLinearMap ∘ₗ (square k C).toLinearMap) (fun x y => ?_) z
  rw [RootRMatrix.comulFirst_tmul h]
  refine congrArg (· * legHom C 2 y) ?_
  refine LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₂ := (Hadic.completedTensorLift k (legHom C 0) (legHom C 1) _).toLinearMap)
    fun a b => ?_) _
  exact (RootRMatrix.place_tmul (show (0 : Fin 3) ≠ 1 by decide) a b).trans
    (Hadic.completedTensorLift_tmul k _ _ _ a b).symm

end Cube

end Published3.Links.RootLegs
