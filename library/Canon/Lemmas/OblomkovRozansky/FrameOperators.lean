/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FrameFunctions
import Canon.Lemmas.OblomkovRozansky.RootCoefficients

/-!
# The operators on free modules over a product with a frame

Over the product of a space and `GL n` with one copy on either side, a free module on
coefficients is the tensor product of the functions on the space with the free module over
`GL n`.  An operator of the second factor becomes one of the product that is linear over the
functions on the space, and if the right copy moves no point of the space, the matrix units of the
right translation become matrix units for its roots.

## Main definitions

* `OblomkovRozansky.frameEquiv`: the free module over the product.
* `OblomkovRozansky.frameFactorHom`: the operators of the second factor on it.
* `OblomkovRozansky.frameUnit`: the matrix units.

## Main results

* `OblomkovRozansky.isMatrixUnitAction_frameUnit`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace OblomkovRozansky

variable {n ℓ : ℕ}

set_option synthInstance.maxHeartbeats 100000

/-- A linear map of functions that commutes with translations commutes with the roots. -/
theorem map_rootDerivation {S S' : BorelSpace Unit unitFunctions n ℓ} (L : S.ring →ₗ[ℂ] S'.ring)
    (hL : ∀ h f, L (S.ringRep h f) = S'.ringRep h (L f)) (r : Root n ℓ) (f : S.ring) :
    L (S.rootDerivation r f) = S'.rootDerivation r (L f) := by
  rw [rootDerivation_eq_curveDeriv, rootDerivation_eq_curveDeriv,
    ← curveDeriv_linearMap L (rootCurve_mem S.isRationalRep_ringRep r f)]
  exact congrArg curveDeriv (funext fun t => hL _ f)

/-- A homomorphism of algebras carries matrix units to matrix units. -/
theorem commutator_map {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (Θ : Module.End ℂ W →ₐ[ℂ] Module.End ℂ W') {F : Fin n → Fin n → Module.End ℂ W}
    (hF : ∀ i j p q, F i j * F p q - F p q * F i j =
      (if j = p then F i q else 0) - if q = i then F p j else 0) (i j p q : Fin n) :
    Θ (F i j) * Θ (F p q) - Θ (F p q) * Θ (F i j) =
      (if j = p then Θ (F i q) else 0) - if q = i then Θ (F p j) else 0 := by
  rw [← map_mul, ← map_mul, ← map_sub, hF, map_sub, apply_ite Θ, apply_ite Θ, map_zero]

variable (S T : BorelSpace Unit unitFunctions n ℓ)

/-- The derivative of a product of functions of the two factors. -/
theorem rootDerivation_prodRingHom (r : Root n ℓ) (f : S.ring) (g : T.ring) :
    (S.prod T).rootDerivation r (prodRingHom S.ring T.ring (f ⊗ₜ g)) =
      prodRingHom S.ring T.ring (S.rootDerivation r f ⊗ₜ g) +
        prodRingHom S.ring T.ring (f ⊗ₜ T.rootDerivation r g) := by
  let L₁ : S.ring →ₗ[ℂ] (S.prod T).ring :=
    { toFun := fun f => ⟨fun p => (f : S.Point → ℂ) p.1, fst_mem_prodRing f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L₂ : T.ring →ₗ[ℂ] (S.prod T).ring :=
    { toFun := fun g => ⟨fun p => (g : T.Point → ℂ) p.2, snd_mem_prodRing g.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  show (S.prod T).rootDerivation r (L₁ f * L₂ g) =
    L₁ (S.rootDerivation r f) * L₂ g + L₁ f * L₂ (T.rootDerivation r g)
  rw [(S.prod T).rootDerivation_mul, map_rootDerivation L₁ (fun _ _ => rfl),
    map_rootDerivation L₂ (fun _ _ => rfl)]

/-- The free module over the product as the functions on the space with values in that over
`GL n`. -/
def frameEquiv (V : Type*) [AddCommGroup V] [Module ℂ V] :
    S.ring ⊗[ℂ] (T.ring ⊗[ℂ] V) ≃ₗ[ℂ]
      (S.prod T).ring ⊗[ℂ] V :=
  (TensorProduct.assoc ℂ _ _ V).symm ≪≫ₗ
    TensorProduct.congr (prodRingEquiv S.ring T.ring).toLinearEquiv
      (LinearEquiv.refl ℂ V)

variable {S T} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem frameEquiv_tmul (f : S.ring) (g : T.ring) (v : V) :
    frameEquiv S T V (f ⊗ₜ (g ⊗ₜ v)) = prodRingHom S.ring T.ring (f ⊗ₜ g) ⊗ₜ v :=
  rfl

/-- Maps out of the free module over the product agree when they do on products. -/
theorem frame_ext {N : Type*} [AddCommGroup N] [Module ℂ N]
    {A B : (S.prod T).ring ⊗[ℂ] V →ₗ[ℂ] N}
    (h : ∀ f u, A (frameEquiv S T V (f ⊗ₜ u)) = B (frameEquiv S T V (f ⊗ₜ u))) : A = B :=
  LinearMap.ext fun z => by
    obtain ⟨y, rfl⟩ := (frameEquiv S T V).surjective z
    induction y with
    | zero => simp
    | tmul f u => exact h f u
    | add y y' hy hy' => simp only [map_add, hy, hy']

variable (S T V) in
/-- An operator of the second factor on the free module over the product. -/
def frameFactorHom : Module.End ℂ (T.ring ⊗[ℂ] V) →ₐ[ℂ]
    Module.End ℂ ((S.prod T).ring ⊗[ℂ] V) :=
  (LinearEquiv.conjAlgEquiv ℂ (frameEquiv S T V)).toAlgHom.comp
    (Module.End.lTensorAlgHom ℂ _ _)

theorem frameFactorHom_apply (X : Module.End ℂ (T.ring ⊗[ℂ] V))
    (y : S.ring ⊗[ℂ] (T.ring ⊗[ℂ] V)) :
    frameFactorHom S T V X (frameEquiv S T V y) =
      frameEquiv S T V (LinearMap.lTensor S.ring X y) := by
  show frameEquiv S T V (LinearMap.lTensor S.ring X
    ((frameEquiv S T V).symm (frameEquiv S T V y))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Functions on the space multiply in the first factor. -/
theorem smul_frameEquiv {u : (S.prod T).ring} {p : S.ring}
    (hu : ∀ z, (u : (S.prod T).Point → ℂ) z = (p : S.Point → ℂ) z.1)
    (y : S.ring ⊗[ℂ] (T.ring ⊗[ℂ] V)) :
    u • frameEquiv S T V y =
      frameEquiv S T V (LinearMap.rTensor _ (LinearMap.mulLeft ℂ p) y) := by
  induction y with
  | zero => rw [map_zero, map_zero, smul_zero, map_zero]
  | tmul f x =>
    rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
    induction x with
    | zero => rw [tmul_zero, tmul_zero, map_zero, smul_zero]
    | tmul g v =>
      rw [frameEquiv_tmul, frameEquiv_tmul, smul_tmul']
      have h : u * prodRingHom S.ring T.ring (f ⊗ₜ g) =
          prodRingHom S.ring T.ring ((p * f) ⊗ₜ g) := by
        refine Subtype.ext ?_
        funext z
        show (u : _ → ℂ) z * _ = _
        rw [hu, coe_prodRingHom_tmul, coe_prodRingHom_tmul, ← mul_assoc]
        rfl
      rw [smul_eq_mul, h]
    | add x x' hx hx' =>
      rw [tmul_add, tmul_add]
      rw [map_add (frameEquiv S T V) (f ⊗ₜ[ℂ] x) (f ⊗ₜ[ℂ] x')]
      rw [map_add (frameEquiv S T V) ((p * f) ⊗ₜ[ℂ] x) ((p * f) ⊗ₜ[ℂ] x')]
      exact (smul_add u _ _).trans (congrArg₂ (· + ·) hx hx')
  | add y y' hy hy' =>
    rw [map_add (frameEquiv S T V) y y', map_add (LinearMap.rTensor _ (LinearMap.mulLeft ℂ p)),
      map_add (frameEquiv S T V)]
    exact (smul_add u _ _).trans (congrArg₂ (· + ·) hy hy')

/-- The operators of the second factor are linear over the functions on the space. -/
theorem frameFactorHom_smul (X : Module.End ℂ (T.ring ⊗[ℂ] V))
    {u : (S.prod T).ring} {p : S.ring}
    (hu : ∀ z, (u : (S.prod T).Point → ℂ) z = (p : S.Point → ℂ) z.1)
    (z : (S.prod T).ring ⊗[ℂ] V) :
    frameFactorHom S T V X (u • z) = u • frameFactorHom S T V X z := by
  obtain ⟨y, rfl⟩ := (frameEquiv S T V).surjective z
  rw [smul_frameEquiv hu, frameFactorHom_apply, frameFactorHom_apply, smul_frameEquiv hu,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

variable (C : RootCoefficients n ℓ)

/-- The weights on the free module over the product. -/
theorem freeAction_frameEquiv (x : ScaledTorus n ℓ × ℤˣ) (f : S.ring)
    (u : T.ring ⊗[ℂ] C.carrier) :
    C.freeAction (S.prod T) x (frameEquiv S T C.carrier (f ⊗ₜ u)) =
      frameEquiv S T C.carrier (S.ringRep (torusIncl Unit n ℓ x.1) f ⊗ₜ
        C.freeAction T x u) := by
  induction u with
  | zero => simp
  | tmul g v =>
    rw [frameEquiv_tmul, C.freeAction_tmul, C.freeAction_tmul, frameEquiv_tmul]
    rfl
  | add u u' hu hu' => simp only [tmul_add, map_add, hu, hu']

/-- The roots on the free module over the product. -/
theorem freeOperator_frameEquiv (r : Root n ℓ) (f : S.ring)
    (u : T.ring ⊗[ℂ] C.carrier) :
    C.freeOperator (S.prod T) r (frameEquiv S T C.carrier (f ⊗ₜ u)) =
      frameEquiv S T C.carrier (S.rootDerivation r f ⊗ₜ u +
        f ⊗ₜ C.freeOperator T r u) := by
  induction u with
  | zero => simp
  | tmul g v =>
    rw [frameEquiv_tmul, C.freeOperator_tmul, C.freeOperator_tmul, rootDerivation_prodRingHom,
      add_tmul, tmul_add, map_add, map_add, frameEquiv_tmul, frameEquiv_tmul]
    have h : frameEquiv S T C.carrier (f ⊗ₜ (g ⊗ₜ C.operator r v)) =
        prodRingHom S.ring T.ring (f ⊗ₜ g) ⊗ₜ C.operator r v := rfl
    rw [h]
    abel
  | add u u' hu hu' =>
    simp only [tmul_add, map_add, hu, hu']
    abel

/-- Matrix units of the second factor for the roots of a copy that moves no point of the space
are matrix units of the product. -/
theorem isMatrixUnitAction_frameFactorHom {b : Fin ℓ} {F : Fin n → Fin n → Module.End ℂ T.ring}
    (hF : IsMatrixUnitAction T.rootDerivation b F)
    (hb : ∀ r : Root n ℓ, r.copy = b → S.rootDerivation r = 0) (hop : ∀ r, C.operator r = 0) :
    IsMatrixUnitAction (W := (S.prod T).ring ⊗[ℂ] C.carrier) (C.freeOperator (S.prod T)) b
      fun i j => frameFactorHom S T C.carrier (Module.End.rTensorAlgHom ℂ _ C.carrier (F i j)) := by
  have hT : ∀ r, C.freeOperator T r =
      Module.End.rTensorAlgHom ℂ _ C.carrier (T.rootDerivation r) :=
    fun r => by
      rw [RootCoefficients.freeOperator, hop, LinearMap.lTensor_zero, add_zero]
      rfl
  refine ⟨fun r hr => ?_, fun r hr i j => ?_, fun i j p q => ?_⟩
  · refine frame_ext (S := S) (T := T) (V := C.carrier)
      (N := (S.prod T).ring ⊗[ℂ] C.carrier) fun f u => ?_
    rw [freeOperator_frameEquiv, hb r hr, LinearMap.zero_apply, zero_tmul, zero_add, hT,
      hF.operator_eq r hr, frameFactorHom_apply, LinearMap.lTensor_tmul]
  · refine frame_ext (S := S) (T := T) (V := C.carrier)
      (N := (S.prod T).ring ⊗[ℂ] C.carrier) fun f u => ?_
    have hc : Commute (C.freeOperator T r) (Module.End.rTensorAlgHom ℂ _ C.carrier (F i j)) := by
      rw [hT]
      exact (hF.commute r hr i j).map _
    rw [Module.End.mul_apply, Module.End.mul_apply, frameFactorHom_apply,
      freeOperator_frameEquiv, LinearMap.lTensor_tmul, freeOperator_frameEquiv,
      frameFactorHom_apply]
    simp only [map_add, LinearMap.lTensor_tmul]
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply]
  · have h₁ := commutator_map (W := T.ring) (W' := T.ring ⊗[ℂ] C.carrier)
      (Module.End.rTensorAlgHom ℂ T.ring C.carrier) (F := F) hF.commutator
    have h₂ := commutator_map (W := T.ring ⊗[ℂ] C.carrier)
      (W' := (S.prod T).ring ⊗[ℂ] C.carrier) (frameFactorHom S T C.carrier) h₁ i j p q
    exact h₂

variable (S)

/-- The matrix units of the right copy on the free module over the product. -/
def frameUnit (a b : Fin ℓ) (i j : Fin n) :
    Module.End ℂ ((S.prod (translationSpace n a b)).ring ⊗[ℂ] C.carrier) :=
  frameFactorHom S (translationSpace n a b) C.carrier
    (Module.End.rTensorAlgHom ℂ _ C.carrier (flagUnit i j))

/-- The Casimir operator of the matrix units. -/
theorem casimirOperator_frameUnit (a b : Fin ℓ) :
    casimirOperator (W := (S.prod (translationSpace n a b)).ring ⊗[ℂ] C.carrier)
        (frameUnit S C a b) =
      frameFactorHom S (translationSpace n a b) C.carrier
        (Module.End.rTensorAlgHom ℂ _ C.carrier (casimirOperator flagUnit)) := by
  simp [casimirOperator, frameUnit, map_sum, map_mul]

variable {S C} {a b : Fin ℓ}

/-- The matrix units are those of the roots of the right copy when it moves no point of the
space and the coefficients have no operators. -/
theorem isMatrixUnitAction_frameUnit (hab : a ≠ b)
    (hb : ∀ r : Root n ℓ, r.copy = b → S.rootDerivation r = 0) (hop : ∀ r, C.operator r = 0) :
    IsMatrixUnitAction (W := (S.prod (translationSpace n a b)).ring ⊗[ℂ] C.carrier)
      (C.freeOperator (S.prod (translationSpace n a b))) b (frameUnit S C a b) :=
  isMatrixUnitAction_frameFactorHom C (isMatrixUnitAction_flagUnit hab) hb hop

/-- The torus rescales the matrix units. -/
theorem frameUnit_freeAction (i j : Fin n) (x : ScaledTorus n ℓ × ℤˣ)
    (z : (S.prod (translationSpace n a b)).ring ⊗[ℂ] C.carrier) :
    frameUnit S C a b i j (C.freeAction (S.prod (translationSpace n a b)) x z) =
      ((x.1.1 b j * (x.1.1 b i)⁻¹ : ℂˣ) : ℂ) •
        C.freeAction (S.prod (translationSpace n a b)) x (frameUnit S C a b i j z) := by
  suffices h : (frameUnit S C a b i j).comp (C.freeAction (S.prod (translationSpace n a b)) x) =
      ((x.1.1 b j * (x.1.1 b i)⁻¹ : ℂˣ) : ℂ) •
        (C.freeAction (S.prod (translationSpace n a b)) x).comp (frameUnit S C a b i j) from
    LinearMap.congr_fun h z
  refine frame_ext (S := S) (T := translationSpace n a b) (V := C.carrier)
    (N := (S.prod (translationSpace n a b)).ring ⊗[ℂ] C.carrier) fun f u => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [freeAction_frameEquiv, frameUnit, frameFactorHom_apply, frameFactorHom_apply,
    LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, freeAction_frameEquiv,
    ← map_smul (frameEquiv S (translationSpace n a b) C.carrier),
    ← tmul_smul]
  congr 2
  induction u with
  | zero => simp
  | tmul g v =>
    rw [C.freeAction_tmul]
    show flagUnit i j _ ⊗ₜ C.action x v =
      _ • C.freeAction (translationSpace n a b) x (flagUnit i j g ⊗ₜ v)
    rw [C.freeAction_tmul, flagUnit_ringRep_torus a b i j x.1 g, smul_tmul']
  | add u u' hu hu' => simp only [map_add, hu, hu', smul_add]

end OblomkovRozansky
