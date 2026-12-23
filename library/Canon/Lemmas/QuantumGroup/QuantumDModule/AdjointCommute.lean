/-
The adjoint action in Jordan's algebra of differential operators.
-/
import Canon.Lemmas.Supplements.QuantumDModule.RightTranslationValues

/-!
# The adjoint action of `U'` and the canonical matrices

Let `E : U' → D_U` be the right translations, so that `ad(y) = y₍₁₎ E(y₍₂₎)` is the adjoint action.
A right translation passes the functions by the coproduct, `E(y) F_V = F_V (y₍₁₎ ⊗ E(y₍₂₎))`
(`DiffOp.translation_mul_functionMatrix`).  Hence the diagonal adjoint action `y₍₁₎ ⊗ ad(y₍₂₎)` of
`U'` on `V` and `D_U` commutes with the matrices `A_V` and `B_V` (`DiffOp.commute_adjoint`).
-/

open TensorProduct WithConv Coalgebra QuantumGroup.QuiverFrobenius FurtherTheory QuantumDModule

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators] (V : FDRep k U) (hV : 𝓡.category V)

/-- If `c b = b a c` then `b⁻¹ c = a c b⁻¹`. -/
private theorem inv_mul_eq_of_mul_eq {R : Type*} [Monoid R] (a b : Rˣ) {c : R}
    (h : c * b = b * a * c) : ↑b⁻¹ * c = a * c * ↑b⁻¹ := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← h, Units.mul_inv_cancel_right]

/-- `S(u) F_V = ρ(u₍₁₎) F_V S(u₍₂₎)`. -/
theorem antipode_mul_functionMatrix (u : U) :
    ((1 : Module.End k V.V) ⊗ₜ[k] ofU 𝓡 (HopfAlgebra.antipode k u)) * functionMatrix 𝓡 V hV =
      ∑ i ∈ (ℛ k u).index, (V.ρ ((ℛ k u).left i) ⊗ₜ[k] 1) * functionMatrix 𝓡 V hV *
        ((1 : Module.End k V.V) ⊗ₜ[k] ofU 𝓡 (HopfAlgebra.antipode k ((ℛ k u).right i))) := by
  let a : (WithConv (U →ₗ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp))ˣ :=
    convUnit ((Algebra.TensorProduct.includeLeft :
      Module.End k V.V →ₐ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp).comp V.ρ)
  let b : (WithConv (U →ₗ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp))ˣ :=
    convUnit ((Algebra.TensorProduct.includeRight :
      𝓡.DiffOp →ₐ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp).comp (ofU 𝓡))
  let c : WithConv (U →ₗ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp) := constHom (functionMatrix 𝓡 V hV)
  have h : c * b.val = b.val * a.val * c := WithConv.ext <| LinearMap.ext fun x => by
    refine (constHom_mul_apply _ _ x).trans ((functionMatrix_mul 𝓡 V hV x).trans
      (Eq.trans ?_ (mul_constHom_apply _ _ x).symm))
    refine congrArg (· * _) ?_
    rw [(ℛ k x).convMul_apply]
    conv_lhs => rw [← (ℛ k x).eq]
    simp [a, b, convUnit]
  have e := congrArg (fun f : WithConv (U →ₗ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp) => f.ofConv u)
    (inv_mul_eq_of_mul_eq a b h)
  refine ((mul_constHom_apply _ _ u).symm.trans e).trans ?_
  rw [(ℛ k u).convMul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (mul_constHom_apply _ _ _)

variable {X : Type*} [Ring X] [Algebra k X]

/-- A matrix on `V` over `U ⊗ X` as a matrix on `V ⊗ Z` over `X`. -/
private noncomputable def onPair (X : Type*) [Ring X] [Algebra k X] (V Z : FDRep k U) :
    Module.End k V.V ⊗[k] (U ⊗[k] X) →ₐ[k] Module.End k (V.V ⊗[k] Z.V) ⊗[k] X :=
  (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
    (AlgHom.id k X)).comp ((Algebra.TensorProduct.assoc k k k _ _ X).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.TensorProduct.map Z.ρ (AlgHom.id k X))))

private theorem onPair_tmul (Z : FDRep k U) (φ : Module.End k V.V) (u : U) (x : X) :
    onPair X V Z (φ ⊗ₜ[k] (u ⊗ₜ[k] x)) = TensorProduct.map φ (Z.ρ u) ⊗ₜ[k] x := rfl

/-- A matrix over `U ⊗ X` is determined by its actions on the modules. -/
private theorem ext_of_onPair {s t : Module.End k V.V ⊗[k] (U ⊗[k] X)}
    (h : ∀ Z, 𝓡.category Z → onPair X V Z s = onPair X V Z t) : s = t := by
  refine (TensorProduct.leftComm k (Module.End k V.V) U X).injective (ext_of_map 𝓡 fun Z hZ => ?_)
  let J := TensorProduct.leftComm k (Module.End k Z.V) (Module.End k V.V) X ≪≫ₗ
    (TensorProduct.assoc k _ _ X).symm ≪≫ₗ
      LinearEquiv.rTensor X (homTensorHomEquiv k V.V Z.V V.V Z.V)
  have e : ∀ s, J (Algebra.TensorProduct.map Z.ρ (AlgHom.id k (Module.End k V.V ⊗[k] X))
      (TensorProduct.leftComm k (Module.End k V.V) U X s)) = onPair X V Z s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul φ r =>
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
      | tmul u x => simp [J, onPair_tmul, homTensorHomEquiv_apply]
  exact J.injective ((e s).trans ((h Z hZ).trans (e t).symm))

/-- The coproduct on the first leg of `U ⊗ X`, its first part on `V`. -/
private noncomputable def comulOn (X : Type*) [Ring X] [Algebra k X] (V : FDRep k U) :
    U ⊗[k] X →ₐ[k] Module.End k V.V ⊗[k] (U ⊗[k] X) :=
  (Algebra.TensorProduct.assoc k k k _ _ X).toAlgHom.comp (Algebra.TensorProduct.map
    ((Algebra.TensorProduct.map V.ρ (AlgHom.id k U)).comp (Bialgebra.comulAlgHom k U))
      (AlgHom.id k X))

private theorem comulOn_tmul (u : U) (x : X) : comulOn X V (u ⊗ₜ[k] x) =
    ∑ i ∈ (ℛ k u).index, V.ρ ((ℛ k u).left i) ⊗ₜ[k] ((ℛ k u).right i ⊗ₜ[k] x) := by
  change Algebra.TensorProduct.assoc k k k _ _ X
    (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (comul u) ⊗ₜ[k] x) = _
  conv_lhs => rw [← (ℛ k u).eq]
  simp [sum_tmul]

/-- The coproduct on `V` and `Z` is the action on `V ⊗ Z`. -/
private theorem onPair_comulOn (Z : FDRep k U) (t : U ⊗[k] X) : onPair X V Z (comulOn X V t) =
    Algebra.TensorProduct.map (V.tensor Z).ρ (AlgHom.id k X) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul u x =>
    rw [comulOn_tmul, map_sum, Algebra.TensorProduct.map_tmul]
    simp only [onPair_tmul, ← sum_tmul]
    exact congrArg (· ⊗ₜ[k] x) (tensorRep_eq_sum V.ρ Z.ρ u).symm

variable {𝓡} {δ : (locallyFinitePart k U).1 →ₐ[k] U ⊗[k] 𝓡.DiffOp}

/-- The coproduct of the first leg of the coaction: `y₍₀₎₍₁₎ ⊗ y₍₀₎₍₂₎ ⊗ y₍₁₎`, on `V`, is conjugate
by `F_V` to the coaction of the second leg of the coproduct. -/
private theorem comulOn_functionCoaction
    (hδ : ∀ y Z hZ, Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) (δ y) * functionMatrix 𝓡 Z hZ =
      functionMatrix 𝓡 Z hZ * Z.ρ (y : U) ⊗ₜ[k] 1) (y : (locallyFinitePart k U).1) :
    comulOn 𝓡.DiffOp V (δ y) * Algebra.TensorProduct.map (AlgHom.id k _)
        Algebra.TensorProduct.includeRight (functionMatrix 𝓡 V hV) =
      Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeRight
        (functionMatrix 𝓡 V hV) *
          Algebra.TensorProduct.map V.ρ δ ((locallyFinitePart k U).2.1.coact y) := by
  refine ext_of_onPair 𝓡 V fun Z hZ => ?_
  have h₂ : ∀ T : Module.End k V.V ⊗[k] 𝓡.DiffOp, onPair 𝓡.DiffOp V Z
      (Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeRight T) =
        firstLeg k V.V Z.V _ T := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul φ d =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply, onPair_tmul,
        map_one, firstLeg_tmul]
      rfl
  have h₃ : ∀ s, onPair 𝓡.DiffOp V Z (Algebra.TensorProduct.map V.ρ δ s) *
      secondLeg k V.V Z.V _ (functionMatrix 𝓡 Z hZ) =
      secondLeg k V.V Z.V _ (functionMatrix 𝓡 Z hZ) *
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map V.ρ
          (Z.ρ.comp (locallyFinitePart k U).1.val) s)) ⊗ₜ[k] 1 := fun s => by
    have h₄ : ∀ (φ : Module.End k V.V) (t : U ⊗[k] 𝓡.DiffOp), onPair 𝓡.DiffOp V Z (φ ⊗ₜ[k] t) =
        firstLeg k V.V Z.V _ (φ ⊗ₜ[k] 1) *
          secondLeg k V.V Z.V _ (Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) t) := fun φ t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [tmul_add, map_add, mul_add, hp, hq]
      | tmul u d =>
        rw [onPair_tmul, Algebra.TensorProduct.map_tmul, firstLeg_tmul, secondLeg_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact congrArg (· ⊗ₜ[k] d) (TensorProduct.ext' fun v z => rfl)
    have h₅ : ∀ (φ : Module.End k V.V) (T : Module.End k Z.V ⊗[k] 𝓡.DiffOp),
        firstLeg k V.V Z.V _ (φ ⊗ₜ[k] 1) * secondLeg k V.V Z.V _ T =
          secondLeg k V.V Z.V _ T * firstLeg k V.V Z.V _ (φ ⊗ₜ[k] 1) := fun φ T => by
      induction T using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
      | tmul ψ d =>
        rw [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        exact congrArg (· ⊗ₜ[k] d) (TensorProduct.ext' fun v z => rfl)
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, add_tmul, mul_add, hp, hq]
    | tmul a y =>
      rw [Algebra.TensorProduct.map_tmul, h₄, mul_assoc, ← map_mul, hδ, map_mul, ← mul_assoc, h₅,
        mul_assoc]
      refine congrArg (_ * ·) ?_
      rw [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (· ⊗ₜ[k] (1 : 𝓡.DiffOp)) (TensorProduct.ext' fun v z => rfl)
  refine ((functionUnit 𝓡 Z hZ).isUnit.map (secondLeg k V.V Z.V 𝓡.DiffOp)).mul_right_cancel ?_
  rw [val_functionUnit, map_mul, map_mul, onPair_comulOn, h₂, mul_assoc,
    ← functionMatrix_tensor 𝓡 V Z hV hZ, hδ y (V.tensor Z) (𝓡.tensor_mem V Z hV hZ),
    functionMatrix_tensor 𝓡 V Z hV hZ, mul_assoc, mul_assoc, h₃]
  have h₆ : ∀ s : U ⊗[k] (locallyFinitePart k U).1, Algebra.TensorProduct.map V.ρ
      (Z.ρ.comp (locallyFinitePart k U).1.val) s = Algebra.TensorProduct.map V.ρ Z.ρ
        (Algebra.TensorProduct.map (AlgHom.id k U) (locallyFinitePart k U).1.val s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a y => rfl
  rw [h₆, show Algebra.TensorProduct.map (AlgHom.id k U) (locallyFinitePart k U).1.val
    ((locallyFinitePart k U).2.1.coact y) = comul (y : U) from
      CoidealSubalgebra.map_coact CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite y]
  rfl

variable {E : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp}

/-- **A right translation passes `F_V` by the coproduct**, `E(y) F_V = F_V (y₍₁₎ ⊗ E(y₍₂₎))`. -/
theorem translation_mul_functionMatrix
    (hδ : ∀ y Z hZ, Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) (δ y) * functionMatrix 𝓡 Z hZ =
      functionMatrix 𝓡 Z hZ * Z.ρ (y : U) ⊗ₜ[k] 1)
    (hE : ∀ y, E y = contract 𝓡 LinearMap.id (δ y)) (y : (locallyFinitePart k U).1) :
    ((1 : Module.End k V.V) ⊗ₜ[k] E y) * functionMatrix 𝓡 V hV = functionMatrix 𝓡 V hV *
      Algebra.TensorProduct.map V.ρ E ((locallyFinitePart k U).2.1.coact y) := by
  have h := congrArg ((contract 𝓡 LinearMap.id).lTensor (Module.End k V.V))
    (comulOn_functionCoaction V hV hδ y)
  have g₀ : ∀ (T : Module.End k V.V ⊗[k] 𝓡.DiffOp) (φ : Module.End k V.V) (u : U) (d : 𝓡.DiffOp),
      (contract 𝓡 LinearMap.id).lTensor (Module.End k V.V) (φ ⊗ₜ[k] (u ⊗ₜ[k] d) *
        Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeRight T) =
          ((1 : Module.End k V.V) ⊗ₜ[k] d) * ((φ ⊗ₜ[k] 1) * T *
            ((1 : Module.End k V.V) ⊗ₜ[k] ofU 𝓡 (HopfAlgebra.antipode k u))) := fun T φ u d => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | tmul ψ e => simp [contract_id_tmul, mul_assoc]
  have g₁ : ∀ t : U ⊗[k] 𝓡.DiffOp, (contract 𝓡 LinearMap.id).lTensor (Module.End k V.V)
      (comulOn 𝓡.DiffOp V t * Algebra.TensorProduct.map (AlgHom.id k _)
        Algebra.TensorProduct.includeRight (functionMatrix 𝓡 V hV)) =
          ((1 : Module.End k V.V) ⊗ₜ[k] contract 𝓡 LinearMap.id t) * functionMatrix 𝓡 V hV :=
    fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, tmul_add, hp, hq]
    | tmul u d =>
      rw [comulOn_tmul, Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ => g₀ _ _ _ _,
        ← Finset.mul_sum, ← antipode_mul_functionMatrix, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, contract_id_tmul]
  have g₂ : ∀ (T : Module.End k V.V ⊗[k] 𝓡.DiffOp) s,
      (contract 𝓡 LinearMap.id).lTensor (Module.End k V.V) (Algebra.TensorProduct.map
        (AlgHom.id k _) Algebra.TensorProduct.includeRight T * Algebra.TensorProduct.map V.ρ δ s) =
          T * Algebra.TensorProduct.map V.ρ E s := fun T s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul a y =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, hE]
      induction T using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]
      | tmul ψ e =>
        generalize δ y = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, tmul_add, mul_add, hp, hq]
        | tmul u d => simp [contract_id_tmul, mul_assoc]
  rw [g₁, g₂, ← hE] at h
  exact h

private theorem commute_lift_coact
    (hδ : ∀ y Z hZ, Algebra.TensorProduct.map Z.ρ (AlgHom.id k _) (δ y) * functionMatrix 𝓡 Z hZ =
      functionMatrix 𝓡 Z hZ * Z.ρ (y : U) ⊗ₜ[k] 1)
    (hE : ∀ y, E y = contract 𝓡 LinearMap.id (δ y)) (hc : ∀ x y, Commute (ofU 𝓡 x) (E y))
    (y : (locallyFinitePart k U).1) :
    Commute (Algebra.TensorProduct.map V.ρ ((Algebra.TensorProduct.lift (ofU 𝓡) E hc).comp
        (locallyFinitePart k U).2.1.coact) ((locallyFinitePart k U).2.1.coact y)) (matA 𝓡 V hV) ∧
      Commute (Algebra.TensorProduct.map V.ρ ((Algebra.TensorProduct.lift (ofU 𝓡) E hc).comp
        (locallyFinitePart k U).2.1.coact) ((locallyFinitePart k U).2.1.coact y))
          (matB 𝓡 V hV) := by
  let c := (locallyFinitePart k U).2.1.coact
  let Ψ := Algebra.TensorProduct.map V.ρ (Algebra.TensorProduct.lift (ofU 𝓡) E hc)
  let G : U ⊗[k] (locallyFinitePart k U).1 →ₗ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp := Ψ.toLinearMap ∘ₗ
    (TensorProduct.assoc k U U _).toLinearMap ∘ₗ (comul (R := k) (A := U)).rTensor _
  let G' : U ⊗[k] (locallyFinitePart k U).1 →ₗ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp := Ψ.toLinearMap ∘ₗ
    (TensorProduct.leftComm k U U _).toLinearMap ∘ₗ (TensorProduct.assoc k U U _).toLinearMap ∘ₗ
      (comul (R := k) (A := U)).rTensor _
  let H : U ⊗[k] (locallyFinitePart k U).1 →ₗ[k] Module.End k V.V ⊗[k] 𝓡.DiffOp := Ψ.toLinearMap ∘ₗ
    (TensorProduct.leftComm k U U _).toLinearMap ∘ₗ c.toLinearMap.lTensor U
  have hco : TensorProduct.assoc k U U _ ((comul (R := k) (A := U)).rTensor _ (c y)) =
      c.toLinearMap.lTensor U (c y) :=
    LinearMap.congr_fun (locallyFinitePart k U).2.1.coassoc y
  have hG : ∀ x u, G (x ⊗ₜ[k] u) = Algebra.TensorProduct.map V.ρ (ofU 𝓡) (comul x) *
      ((1 : Module.End k V.V) ⊗ₜ[k] E u) := fun x u => by
    change Ψ (TensorProduct.assoc k U U _ (comul x ⊗ₜ[k] u)) = _
    induction (comul x : U ⊗[k] U) using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_tmul, add_mul, hp, hq]
    | tmul a b => simp [Ψ]
  have hG' : ∀ x u, G' (x ⊗ₜ[k] u) = Algebra.TensorProduct.map V.ρ (ofU 𝓡)
      (TensorProduct.comm k U U (comul x)) * ((1 : Module.End k V.V) ⊗ₜ[k] E u) := fun x u => by
    change Ψ (TensorProduct.leftComm k U U _
      (TensorProduct.assoc k U U _ (comul x ⊗ₜ[k] u))) = _
    induction (comul x : U ⊗[k] U) using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_tmul, add_mul, hp, hq]
    | tmul a b => simp [Ψ]
  have hH : ∀ x u, H (x ⊗ₜ[k] u) = ((1 : Module.End k V.V) ⊗ₜ[k] ofU 𝓡 x) *
      Algebra.TensorProduct.map V.ρ E (c u) := fun x u => by
    change Ψ (TensorProduct.leftComm k U U _ (x ⊗ₜ[k] c u)) = _
    induction c u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, tmul_add, mul_add, hp, hq]
    | tmul a b => simp [Ψ]
  have hL : ∀ (t : Module.End k V.V ⊗[k] U) u, ((1 : Module.End k V.V) ⊗ₜ[k] E u) * overU 𝓡 V t =
      overU 𝓡 V t * ((1 : Module.End k V.V) ⊗ₜ[k] E u) := fun t u => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | tmul φ x => simp [(hc x u).eq]
  have hj : ∀ t : U ⊗[k] U, Algebra.TensorProduct.map V.ρ (ofU 𝓡) t =
      overU 𝓡 V (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have h₁ : ∀ s, G s * overU 𝓡 V (𝓡.lMinus V hV).val = overU 𝓡 V (𝓡.lMinus V hV).val * G' s :=
    fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | tmul x u =>
      rw [hG, hG', mul_assoc, hL, ← mul_assoc, ← mul_assoc, hj, hj, ← map_mul, ← map_mul,
        𝓡.lMinus_comul]
  have h₂ : ∀ s, G' s * overU 𝓡 V (𝓡.lPlus V hV).val = overU 𝓡 V (𝓡.lPlus V hV).val * G s :=
    fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | tmul x u =>
      rw [hG, hG', mul_assoc, hL, ← mul_assoc, ← mul_assoc, hj, hj, ← map_mul, ← map_mul,
        𝓡.lPlus_comul]
  have h₃ : ∀ s, G' s * functionMatrix 𝓡 V hV = functionMatrix 𝓡 V hV * H s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | tmul x u =>
      rw [hH, hG', mul_assoc, translation_mul_functionMatrix V hV hδ hE, ← mul_assoc,
        ← functionMatrix_mul, mul_assoc]
  have hK : Algebra.TensorProduct.map V.ρ ((Algebra.TensorProduct.lift (ofU 𝓡) E hc).comp c) (c y) =
      G (c y) := by
    have e : ∀ s, Algebra.TensorProduct.map V.ρ
        ((Algebra.TensorProduct.lift (ofU 𝓡) E hc).comp c) s = Ψ (c.toLinearMap.lTensor U s) :=
      fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul x u => rfl
    exact (e _).trans (congrArg Ψ hco.symm)
  have hH' : H (c y) = G' (c y) :=
    congrArg (fun t => Ψ (TensorProduct.leftComm k U U _ t)) hco.symm
  have hA : matA 𝓡 V hV = overU 𝓡 V (𝓡.lMinus V hV).val * functionMatrix 𝓡 V hV *
      overU 𝓡 V (𝓡.lPlus V hV).val := by
    have e₁ : overU 𝓡 V (𝓡.lMinus V hV).val * overU 𝓡 V ((𝓡.lMinus V hV)⁻¹).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have e₂ : overU 𝓡 V ((𝓡.lPlus V hV)⁻¹).val * overU 𝓡 V (𝓡.lPlus V hV).val = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    change _ = _ * (overU 𝓡 V ((𝓡.lMinus V hV)⁻¹).val * matA 𝓡 V hV *
      overU 𝓡 V ((𝓡.lPlus V hV)⁻¹).val) * _
    rw [mul_assoc, mul_assoc _ _ (overU 𝓡 V (𝓡.lPlus V hV).val), e₂, mul_one, ← mul_assoc, e₁,
      one_mul]
  have hB : matB 𝓡 V hV = overU 𝓡 V (𝓡.lMinus V hV).val * overU 𝓡 V (𝓡.lPlus V hV).val :=
    (matB_eq 𝓡 V hV).trans (map_mul (overU 𝓡 V) _ _)
  refine ⟨?_, ?_⟩
  · change _ * _ = _ * _
    rw [hK, hA, ← mul_assoc, ← mul_assoc, h₁, mul_assoc _ (G' _), h₃, hH', mul_assoc,
      mul_assoc _ (G' _), h₂]
    simp only [mul_assoc]
  · change _ * _ = _ * _
    rw [hK, hB, ← mul_assoc, h₁, mul_assoc, h₂, mul_assoc]

/-- **The diagonal adjoint action commutes with `A_V` and `B_V`.** -/
theorem commute_adjoint (y : (locallyFinitePart k U).1) :
    Commute (Algebra.TensorProduct.map V.ρ (adjoint 𝓡) ((locallyFinitePart k U).2.1.coact y))
        (matA 𝓡 V hV) ∧
      Commute (Algebra.TensorProduct.map V.ρ (adjoint 𝓡) ((locallyFinitePart k U).2.1.coact y))
        (matB 𝓡 V hV) := by
  obtain ⟨δ, hδ, hδf⟩ := exists_functionCoaction 𝓡
  exact commute_lift_coact V hV hδ
    (eq_contract (Supplements.QuantumDModule.rightTranslation_apply 𝓡) hδf)
    (Supplements.QuantumDModule.commute_rightTranslation 𝓡) y

end Hopf.RibbonCompletion.DiffOp
