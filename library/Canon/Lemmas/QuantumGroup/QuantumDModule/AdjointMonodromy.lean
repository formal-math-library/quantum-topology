/-
The adjoint action of the monodromy in Jordan's algebra of differential operators.
-/
import Canon.Lemmas.Supplements.QuantumDModule.RightTranslationValues
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentOperator
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyTwist

/-!
# The adjoint action of the monodromy

In Jordan's algebra `D_U` the locally finite part `U'` acts by `x ↦ x₍₁₎ E(x₍₂₎)`, where `E` are the
right translations.  The matrix `(ρ_W ⊗ id)(R₂₁ R)` over `U'` goes to the matrix `ν² B A⁻¹ B⁻¹ A` of
the quantum moment map (`DiffOp.adjoint_monodromy`): the coaction of the functions conjugates the
monodromy by `F_W` (`DiffOp.functionMatrix_mul_coaction`), so that `E` takes it to
`F_W⁻¹ (R₂₁)⁻¹ ν² R⁻¹ F_W`.
-/

open TensorProduct QuantumDModule

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

section OnModule

variable (W Z : FDRep k U) (X : Type*) [Ring X] [Algebra k X]

/-- An element of `End W ⊗ (U ⊗ X)` with its leg in `U` on the module `Z`. -/
noncomputable def onModule :
    Module.End k W.V ⊗[k] (U ⊗[k] X) →ₐ[k] Module.End k (W.V ⊗[k] Z.V) ⊗[k] X :=
  (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
      (AlgHom.id k X)).comp
    ((Algebra.TensorProduct.assoc k k k (Module.End k W.V) (Module.End k Z.V) X).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.TensorProduct.map Z.ρ (AlgHom.id k X))))

variable {X}

/-- `onModule` on a matrix with entries in `X`. -/
theorem onModule_includeRight (s : Module.End k W.V ⊗[k] X) :
    onModule W Z X (Algebra.TensorProduct.map (AlgHom.id k _)
      Algebra.TensorProduct.includeRight s) = firstLeg k W.V Z.V X s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f x =>
    change Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (f ⊗ₜ[k] Z.ρ 1) ⊗ₜ[k] x = _
    rw [map_one]
    rfl

/-- `onModule` on a matrix with entries in `U`. -/
theorem onModule_includeLeft (s : Module.End k W.V ⊗[k] U) :
    onModule W Z X (Algebra.TensorProduct.map (AlgHom.id k _)
      Algebra.TensorProduct.includeLeft s) = actOn k W.V U Z.ρ s ⊗ₜ[k] 1 := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  | tmul f u => rfl

/-- `onModule` on a pure tensor. -/
theorem onModule_tmul (f : Module.End k W.V) (z : U ⊗[k] X) :
    onModule W Z X (f ⊗ₜ[k] z) = firstLeg k W.V Z.V X (f ⊗ₜ[k] 1) *
      secondLeg k W.V Z.V X (Algebra.TensorProduct.map Z.ρ (AlgHom.id k X) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [tmul_add, map_add, mul_add, hp, hq]
  | tmul u x =>
    rw [Algebra.TensorProduct.map_tmul, firstLeg_tmul, secondLeg_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => rfl)

variable {W} {𝓡 : RibbonCompletion k U}

/-- If the class has enough modules, an element of `End W ⊗ (U ⊗ X)` is determined by its values on
them. -/
theorem HasEnoughModules.ext_of_onModule (h : 𝓡.HasEnoughModules)
    {s t : Module.End k W.V ⊗[k] (U ⊗[k] X)}
    (hst : ∀ Z, 𝓡.category Z → onModule W Z X s = onModule W Z X t) : s = t := by
  let e : Module.End k W.V ⊗[k] (U ⊗[k] X) ≃ₗ[k] (Module.End k W.V ⊗[k] X) ⊗[k] U :=
    LinearEquiv.lTensor _ (TensorProduct.comm k U X) ≪≫ₗ (TensorProduct.assoc k _ X U).symm
  refine e.injective (h.ext_of_lTensor fun Z hZ => ?_)
  let φ : (Module.End k W.V ⊗[k] X) ⊗[k] Module.End k Z.V ≃ₗ[k]
      Module.End k (W.V ⊗[k] Z.V) ⊗[k] X :=
    TensorProduct.rightComm k _ X _ ≪≫ₗ
      LinearEquiv.rTensor X (homTensorHomEquiv k W.V Z.V W.V Z.V)
  have e' : ∀ s, φ (Z.ρ.toLinearMap.lTensor _ (e s)) = onModule W Z X s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul f z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
      | tmul u x =>
        change homTensorHomEquiv k W.V Z.V W.V Z.V (f ⊗ₜ[k] Z.ρ u) ⊗ₜ[k] x = _
        rw [homTensorHomEquiv_apply]
        rfl
  exact φ.injective ((e' s).trans ((hst Z hZ).trans (e' t).symm))

end OnModule

namespace DiffOp

variable {𝓡 : RibbonCompletion k U} [𝓡.LOperators]

/-- Entries of the first factor commute with matrices of the second. -/
private theorem commute_firstLeg_secondLeg (V W : FDRep k U) (f : Module.End k V.V)
    (s : Module.End k W.V ⊗[k] 𝓡.DiffOp) :
    Commute (firstLeg k V.V W.V 𝓡.DiffOp (f ⊗ₜ[k] 1)) (secondLeg k V.V W.V 𝓡.DiffOp s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | tmul g x =>
    rw [firstLeg_tmul, secondLeg_tmul, commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => rfl)

variable {Y : Type*} [Ring Y] [Algebra k Y] {v : Y →ₐ[k] U} {δ : Y →ₐ[k] U ⊗[k] 𝓡.DiffOp}

/-- The coaction of the functions on the monodromy: `F₁₃ (id ⊗ δ)(M) = M₁₂ F₁₃`. -/
theorem functionMatrix_mul_coaction
    (hδ : ∀ (y : Y) (Z : FDRep k U) (hZ : 𝓡.category Z),
      Algebra.TensorProduct.map Z.ρ (AlgHom.id k 𝓡.DiffOp) (δ y) * functionMatrix 𝓡 Z hZ =
        functionMatrix 𝓡 Z hZ * Z.ρ (v y) ⊗ₜ[k] 1)
    (W : FDRep k U) (hW : 𝓡.category W) {t : Module.End k W.V ⊗[k] Y}
    (ht : Algebra.TensorProduct.map (AlgHom.id k _) v t = 𝓡.monodromy W hW) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
          (Algebra.TensorProduct.includeRight : 𝓡.DiffOp →ₐ[k] U ⊗[k] 𝓡.DiffOp)
          (functionMatrix 𝓡 W hW) *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) δ t =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] 𝓡.DiffOp) (𝓡.monodromy W hW) *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
          (Algebra.TensorProduct.includeRight : 𝓡.DiffOp →ₐ[k] U ⊗[k] 𝓡.DiffOp)
          (functionMatrix 𝓡 W hW) := by
  refine LOperators.hasEnoughModules.ext_of_onModule (𝓡 := 𝓡) fun Z hZ => ?_
  rw [map_mul, map_mul, onModule_includeRight, onModule_includeLeft]
  set Q := 𝓡.rMatrixSwap W Z hW hZ * 𝓡.rMatrix W Z hW hZ
  have hQ : actOn k W.V U Z.ρ (𝓡.monodromy W hW) = Q.val := by
    rw [monodromy, map_mul, ← rMatrix_eq 𝓡 W Z hW hZ, ← rMatrixSwap_eq 𝓡 W Z hW hZ]
    rfl
  have h₁ : onModule W Z 𝓡.DiffOp (Algebra.TensorProduct.map (AlgHom.id k _) δ t) *
      secondLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 Z hZ) =
        secondLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 Z hZ) * Q.val ⊗ₜ[k] 1 := by
    rw [← hQ, ← ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, mul_add, add_tmul, hp, hq]
    | tmul f y =>
      rw [Algebra.TensorProduct.map_tmul, onModule_tmul, mul_assoc, ← map_mul, hδ, map_mul,
        ← mul_assoc, (commute_firstLeg_secondLeg W Z _ _).eq, mul_assoc]
      refine congrArg (_ * ·) ?_
      rw [AlgHom.id_apply, firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
      exact congrArg (· ⊗ₜ[k] (1 : 𝓡.DiffOp)) (TensorProduct.ext' fun v w => rfl)
  have h₂ : Q.val ⊗ₜ[k] (1 : 𝓡.DiffOp) * (firstLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 W hW) *
      secondLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 Z hZ)) =
        firstLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 W hW) *
          secondLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 Z hZ) * Q.val ⊗ₜ[k] 1 := by
    have hT := 𝓡.tensor_mem W Z hW hZ
    have h := functionMatrix_natural 𝓡 _ _ hT hT _ (𝓡.monodromy_isRepHom W Z hW hZ)
    rw [functionMatrix_tensor 𝓡 W Z hW hZ, llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul] at h
    exact h
  refine (Units.map (secondLeg k W.V Z.V 𝓡.DiffOp).toMonoidHom
    (functionUnit 𝓡 Z hZ)).isUnit.mul_right_cancel ?_
  rw [hQ]
  change _ * _ * secondLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 Z hZ) =
    _ * _ * secondLeg k W.V Z.V 𝓡.DiffOp (functionMatrix 𝓡 Z hZ)
  rw [mul_assoc, h₁, mul_assoc, h₂, mul_assoc]

/-- The monodromy of `W` passes `F_W` by the antipode. -/
theorem functionMatrix_mul_contract
    (hδ : ∀ (y : Y) (Z : FDRep k U) (hZ : 𝓡.category Z),
      Algebra.TensorProduct.map Z.ρ (AlgHom.id k 𝓡.DiffOp) (δ y) * functionMatrix 𝓡 Z hZ =
        functionMatrix 𝓡 Z hZ * Z.ρ (v y) ⊗ₜ[k] 1)
    (W : FDRep k U) (hW : 𝓡.category W) {t : Module.End k W.V ⊗[k] Y}
    (ht : Algebra.TensorProduct.map (AlgHom.id k _) v t = 𝓡.monodromy W hW) :
    functionMatrix 𝓡 W hW * (contract 𝓡 LinearMap.id ∘ₗ δ.toLinearMap).lTensor _ t =
      overU 𝓡 W (antipodeTwist W (𝓡.monodromy W hW)) * functionMatrix 𝓡 W hW := by
  let c := (contract 𝓡 (LinearMap.id (R := k) (M := U))).lTensor (Module.End k W.V)
  have e₁ : ∀ s x, c (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (Algebra.TensorProduct.includeRight : 𝓡.DiffOp →ₐ[k] U ⊗[k] 𝓡.DiffOp) s * x) = s * c x :=
    fun s x => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]
      | tmul f d =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, mul_add, hp, hq]
        | tmul g z =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [tmul_add, map_add, mul_add, hp, hq]
          | tmul u e => simp [c, contract, mul_assoc]
  have e₂ : ∀ r, c (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] 𝓡.DiffOp) r *
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
        (Algebra.TensorProduct.includeRight : 𝓡.DiffOp →ₐ[k] U ⊗[k] 𝓡.DiffOp)
          (functionMatrix 𝓡 W hW)) =
      overU 𝓡 W (antipodeTwist W r) * functionMatrix 𝓡 W hW := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul m q =>
      have ej : ∀ t : U ⊗[k] U, overU 𝓡 W (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) t) =
          Algebra.TensorProduct.map W.ρ (ofU 𝓡) t := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add p q hp hq => simp only [map_add, hp, hq]
      have e₃ : ∀ s, c (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
            (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] 𝓡.DiffOp) (m ⊗ₜ[k] q) *
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
            (Algebra.TensorProduct.includeRight : 𝓡.DiffOp →ₐ[k] U ⊗[k] 𝓡.DiffOp) s) =
          m ⊗ₜ[k] 1 * (s * 1 ⊗ₜ[k] ofU 𝓡 (HopfAlgebra.antipode k q)) := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
        | tmul f d => simp [c, contract]
      rw [e₃, functionMatrix_mul, antipodeTwist_tmul, map_mul, ej, Algebra.TensorProduct.map_tmul,
        map_one, mul_assoc]
      rfl
  rw [← e₂, ← functionMatrix_mul_coaction hδ W hW ht, e₁]
  exact congrArg (functionMatrix 𝓡 W hW * ·) (LinearMap.lTensor_comp_apply _ _ _ _)

/-- The computation in a group behind `adjoint_monodromy`. -/
private theorem moment_word {G : Type*} [Group G] {a l p n e : G} (hna : Commute n a)
    (hnb : Commute n (l * p)) (h : l⁻¹ * a * p⁻¹ * e = l⁻¹ * n * p⁻¹ * (l⁻¹ * a * p⁻¹)) :
    l * e * p = n * (l * p * a⁻¹ * (l * p)⁻¹ * a) := by
  have he : e = (l⁻¹ * a * p⁻¹)⁻¹ * (l⁻¹ * n * p⁻¹ * (l⁻¹ * a * p⁻¹)) := by
    rw [← h, inv_mul_cancel_left]
  calc l * e * p = l * p * a⁻¹ * n * (l * p)⁻¹ * a := by rw [he]; group
    _ = l * p * (n * a⁻¹) * (l * p)⁻¹ * a := by rw [hna.inv_right.eq]; group
    _ = n * (l * p) * a⁻¹ * (l * p)⁻¹ * a := by rw [hnb.eq]; group
    _ = _ := by group

/-- **The adjoint action of the monodromy is the moment map** `ν² B A⁻¹ B⁻¹ A`. -/
theorem adjoint_monodromy (W : FDRep k U) (hW : 𝓡.category W)
    {t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1}
    (ht : (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW) :
    (adjoint 𝓡).toLinearMap.lTensor _ t = 𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW) := by
  let E := rightTranslation 𝓡
  have hE := Supplements.QuantumDModule.rightTranslation_apply 𝓡
  have hc := Supplements.QuantumDModule.commute_rightTranslation 𝓡
  obtain ⟨δ, hδ, hδ'⟩ := exists_functionCoaction 𝓡
  have ha := isFusionFamily_matA 𝓡
  have hb := isFusionFamily_matB 𝓡
  let i := Units.map (overU 𝓡 W).toMonoidHom
  let a := ha.unit W hW
  let l := i (𝓡.lMinus W hW)
  let p := i (𝓡.lPlus W hW)
  let n := ribbonSq 𝓡 𝓡.DiffOp W hW
  let e := (functionUnit 𝓡 W hW)⁻¹ * (l⁻¹ * n * p⁻¹ * functionUnit 𝓡 W hW)
  have he : Algebra.TensorProduct.map (AlgHom.id k _) E t = e.val := by
    have h := functionMatrix_mul_contract hδ W hW ht
    rw [antipodeTwist_monodromy, map_mul, map_mul, overU, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply] at h
    have hE' : contract 𝓡 LinearMap.id ∘ₗ δ.toLinearMap = E.toLinearMap :=
      LinearMap.ext fun y => (eq_contract hE hδ' y).symm
    rw [hE'] at h
    exact (Units.eq_inv_mul_iff_mul_eq _).2 h
  have hν : IsRepHom W.ρ W.ρ (𝓡.ribbon W hW * 𝓡.ribbon W hW).val :=
    (𝓡.ribbon_isRepHom W hW).comp (𝓡.ribbon_isRepHom W hW)
  have hna : Commute n a := Units.ext <| by
    have h := ha.natural W W hW hW _ hν
    rwa [llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul] at h
  have hnb : Commute n (l * p) := Units.ext <| by
    have h := hb.natural W W hW hW _ hν
    rw [llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul, matB_eq, monodromy, map_mul] at h
    exact h
  have key := moment_word hna hnb (e := e) (mul_inv_cancel_left _ _)
  have hB : hb.unit W hW = l * p := Units.ext (map_mul (overU 𝓡 W) _ _)
  rw [momentMatrix_eq ha hb W hW, hB]
  refine Eq.trans ?_ (congrArg Units.val key)
  let L := Algebra.TensorProduct.lift (ofU 𝓡) E hc
  have h₁ : L.comp Algebra.TensorProduct.includeLeft = ofU 𝓡 :=
    Algebra.TensorProduct.lift_comp_includeLeft (ofU 𝓡) E hc
  have h₂ : L.comp Algebra.TensorProduct.includeRight = E :=
    Algebra.TensorProduct.lift_comp_includeRight (ofU 𝓡) E hc
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) L)
    (coact_monodromy W hW ht)
  rw [map_mul, map_mul] at h
  simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp, h₁, h₂] at h
  rw [he] at h
  exact h

end DiffOp

end Hopf.RibbonCompletion
