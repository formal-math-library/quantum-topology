import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepRegular
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepTensor

/-!
# Orbit maps into functions with values in a representation

Functions on an affine group with values in a representation `P` of it form a representation of
two copies of the group. A map to `P` from the diagonal restriction of a representation `W` of the
two copies gives the map of representations which sends `w` to the function `x ↦ φ ((1, x) w)`;
evaluation at the neutral point recovers it.
-/

open CategoryTheory TensorProduct WithConv
open TensorProduct.AlgebraTensorModule (distribBaseChange)

noncomputable section

namespace Canon.AlgebraicRep

universe u

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]

variable {R : CommAlgCat.{u} k}

/-- Evaluation of functions over `R` at a point over `R`. -/
def evalAt (x : (affineGroupPoints k O).obj R) : R ⊗[k] O →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) x.ofConv fun _ _ ↦ Commute.all _ _

@[simp]
theorem evalAt_tmul (x : (affineGroupPoints k O).obj R) (r : R) (o : O) :
    evalAt x (r ⊗ₜ o) = r * x.ofConv o :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- Evaluating a translated function is evaluating at the translated point. -/
theorem evalAt_translate (x a b : (affineGroupPoints k O).obj R) (f : R ⊗[k] O) :
    evalAt x (translate a b f) = evalAt (a⁻¹ * x * b) f := by
  let φ : ∀ y : (affineGroupPoints k O).obj R, extendedRing k O R ⟶ R := fun y ↦
    CommAlgCat.ofHom ((evalAt y).restrictScalars k)
  have hs : ∀ y, toExtendedRing k O R ≫ φ y = 𝟙 R := fun y ↦
    CommAlgCat.hom_ext <| AlgHom.ext fun r ↦ (evalAt y).commutes r
  have hu : ∀ y, (affineGroupPoints k O).map (φ y) (universalPoint k O R) = y := fun y ↦
    WithConv.ofConv_injective (A := O →ₐ[k] R) <| AlgHom.ext fun c ↦ by
      show evalAt y (1 ⊗ₜ c) = _
      simp
  have h : CommAlgCat.ofHom ((translate a b).restrictScalars k) ≫ φ x = φ (a⁻¹ * x * b) := by
    refine endo_ext ?_ ?_
    · rw [reassoc_of% (toExtendedRing_translate a b), hs, hs]
    · rw [Functor.map_comp, ConcreteCategory.comp_apply, map_translate_universalPoint, hu,
        map_mul, map_mul, map_inv, hu, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, hs]
      simp
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) f

section Action

variable {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α β : H ⟶ affineGroupPoints k O) (V : AlgebraicRep H)

/-- The action on functions with values, on the extension of the module `O ⊗ V`. -/
abbrev functionsAction (g : H.obj R) :
    R ⊗[k] (O ⊗[k] V.module) ≃ₗ[R] R ⊗[k] (O ⊗[k] V.module) :=
  (tensor (regular O α β) V).action R g

theorem functionsAction_symm_tmul (g : H.obj R) (x : R ⊗[k] O) (y : R ⊗[k] V.module) :
    functionsAction α β V g ((distribBaseChange k R O V.module).symm (x ⊗ₜ y)) =
      (distribBaseChange k R O V.module).symm
        (translate (α.app R g) (β.app R g) x ⊗ₜ V.action R g y) :=
  tensorAction_symm_tmul (regular O α β) V R g x y

end Action

section EvalOne

variable {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ affineGroupPoints k O) (V : AlgebraicRep H)

variable (O) in
/-- Evaluation at the neutral point, on the module of functions. -/
def evalOneLinear : O ⊗[k] V.module →ₗ[k] V.module :=
  (TensorProduct.lid k V.module).toLinearMap ∘ₗ
    (Bialgebra.counitAlgHom k O).toLinearMap.rTensor V.module

@[simp]
theorem evalOneLinear_tmul (o : O) (v : V.module) :
    evalOneLinear O V (o ⊗ₜ v) = Coalgebra.counit (R := k) o • v := by
  simp [evalOneLinear]

/-- Evaluation at the neutral point of a product of a function and a value. -/
theorem evalOneLinear_distrib (x : R ⊗[k] O) (y : R ⊗[k] V.module) :
    (evalOneLinear O V).lTensor R ((distribBaseChange k R O V.module).symm (x ⊗ₜ y)) =
      evalAt (1 : (affineGroupPoints k O).obj R) x • y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_tmul, map_add, add_smul, hx, hx']
  | tmul a o =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, smul_add, hy, hy']
    | tmul b v =>
      rw [AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.lTensor_tmul,
        evalOneLinear_tmul, evalAt_tmul, smul_tmul', smul_eq_mul]
      rw [show (1 : (affineGroupPoints k O).obj R).ofConv o =
        algebraMap k R (Coalgebra.counit o) from rfl]
      rw [mul_right_comm, ← Algebra.commutes, ← Algebra.smul_def, smul_tmul]

/-- Evaluation at the neutral point commutes with the action, as conjugation fixes this point. -/
def evalOne : tensor (regular O α α) V ⟶ V :=
  ⟨evalOneLinear O V, fun R g z ↦ by
    suffices ∀ z : R ⊗[k] (O ⊗[k] V.module),
        (evalOneLinear O V).lTensor R (functionsAction α α V g z) =
          V.action R g ((evalOneLinear O V).lTensor R z) from this z
    intro z
    induction z using distribBaseChange_induction with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [functionsAction_symm_tmul, evalOneLinear_distrib, evalOneLinear_distrib,
        evalAt_translate, mul_one, inv_mul_cancel, map_smul]⟩

/-- A translation followed by evaluation at the neutral point is evaluation at the point by which
the function is moved. -/
theorem evalOneLinear_action (β : H ⟶ affineGroupPoints k O) (g : H.obj R)
    (hg : α.app R g = 1) (x : R ⊗[k] O) (y : R ⊗[k] V.module) :
    (evalOneLinear O V).lTensor R
        (functionsAction α β V g ((distribBaseChange k R O V.module).symm (x ⊗ₜ y))) =
      evalAt (β.app R g) x • V.action R g y := by
  rw [functionsAction_symm_tmul, evalOneLinear_distrib, evalAt_translate, hg, inv_one, one_mul,
    one_mul]

variable (O) in
/-- Multiplication of two functions moved alike, on modules. -/
def mulFunctionsLinear : O ⊗[k] (O ⊗[k] V.module) →ₗ[k] O ⊗[k] V.module :=
  (LinearMap.mul' k O).rTensor V.module ∘ₗ (TensorProduct.assoc k O O V.module).symm.toLinearMap

@[simp]
theorem mulFunctionsLinear_tmul (o o' : O) (v : V.module) :
    mulFunctionsLinear O V (o ⊗ₜ (o' ⊗ₜ v)) = (o * o') ⊗ₜ v :=
  rfl

variable (β : H ⟶ affineGroupPoints k O)

/-- Multiplication of two functions moved alike is a map of representations. -/
def mulFunctions :
    tensor (regular O α β) (tensor (regular O α β) V) ⟶ tensor (regular O α β) V :=
  ⟨mulFunctionsLinear O V, fun R g z ↦ by
    suffices ∀ z : R ⊗[k] (O ⊗[k] (O ⊗[k] V.module)),
        (mulFunctionsLinear O V).lTensor R (functionsAction α β (tensor (regular O α β) V) g z) =
          functionsAction α β V g ((mulFunctionsLinear O V).lTensor R z) from this z
    have key : ∀ (x x' : R ⊗[k] O) (y : R ⊗[k] V.module), (mulFunctionsLinear O V).lTensor R
        ((distribBaseChange k R O (O ⊗[k] V.module)).symm
          (x ⊗ₜ (distribBaseChange k R O V.module).symm (x' ⊗ₜ y))) =
        (distribBaseChange k R O V.module).symm ((x * x') ⊗ₜ y) := by
      intro x x' y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x₁ hx hx₁ => simp only [add_tmul, map_add, add_mul, hx, hx₁]
      | tmul a o =>
        induction x' using TensorProduct.induction_on with
        | zero => simp
        | add x x₁ hx hx₁ => simp only [add_tmul, tmul_add, map_add, mul_add, hx, hx₁]
        | tmul b o' =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
          | tmul c v => simp [mul_assoc]
    let A : R ⊗[k] (O ⊗[k] (O ⊗[k] V.module)) ≃ₗ[R] R ⊗[k] (O ⊗[k] (O ⊗[k] V.module)) :=
      functionsAction α β (tensor (regular O α β) V) g
    have hA : ∀ (x : R ⊗[k] O) (y : R ⊗[k] (O ⊗[k] V.module)),
        A ((distribBaseChange k R O (O ⊗[k] V.module)).symm (x ⊗ₜ y)) =
          (distribBaseChange k R O (O ⊗[k] V.module)).symm
            (translate (α.app R g) (β.app R g) x ⊗ₜ functionsAction α β V g y) := fun x y ↦
      functionsAction_symm_tmul α β (tensor (regular O α β) V) g x y
    intro z
    change (mulFunctionsLinear O V).lTensor R (A z) = _
    induction z using distribBaseChange_induction with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [hA]
      induction y using distribBaseChange_induction with
      | zero => simp only [map_zero, tmul_zero]
      | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
      | tmul x' y =>
        rw [functionsAction_symm_tmul, key, key, functionsAction_symm_tmul, map_mul]⟩

@[simp]
theorem mulFunctions_hom : (mulFunctions α V β).hom = mulFunctionsLinear O V := rfl

/-- Two factors of functions change places. -/
def swapFunctions (X X' : AlgebraicRep H) : tensor X (tensor X' V) ≅ tensor X' (tensor X V) :=
  (tensorAssoc X' V X).symm ≪≫ ((tensorFunctor H).mapIso (tensorComm X X')).app V ≪≫
    tensorAssoc X V X'

@[simp]
theorem evalOne_hom : (evalOne α V).hom = evalOneLinear O V := rfl

end EvalOne

section Orbit

/-- The index type of two copies: a fixed one and a moving one. -/
abbrev Pair : Type u := Option PUnit.{u + 1}

variable (O) in
/-- The point of two copies over the coordinate ring: the neutral and the tautological one. -/
def orbitPoint : (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).obj (CommAlgCat.of k O) :=
  fun i ↦ i.elim 1 fun _ ↦ toConv (AlgHom.id k O)

variable (P : AlgebraicRep (affineGroupPoints k O))

/-- Functions on the group with values in `P`, as a representation of two copies: translated on
both sides, the values moved by the fixed copy. -/
abbrev functions : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) Pair.{u}) :=
  tensor (regularPi O none (some PUnit.unit)) ((restrict (powerEval _ _ none)).obj P)

variable {P} {W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) Pair.{u})}

omit [CommRing O] [HopfAlgebra k O] in
/-- A change of algebra commutes with a map of modules. -/
theorem rTensor_lTensor {A B V V' : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] (i : A →ₗ[k] B)
    (f : V →ₗ[k] V') (t : A ⊗[k] V) :
    i.rTensor V' (f.lTensor A t) = f.lTensor B (i.rTensor V t) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply]

/-- A map out of the diagonal restriction as a map of modules. -/
abbrev diagLinear (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ P) : W.module →ₗ[k] P.module :=
  φ.hom

/-- The orbit map on modules. -/
def orbitLinear (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ P) :
    W.module →ₗ[k] O ⊗[k] P.module :=
  (diagLinear φ).lTensor O ∘ₗ (W.action (CommAlgCat.of k O)
      (orbitPoint O)).toLinearMap.restrictScalars k ∘ₗ
    TensorProduct.mk k O W.module 1

theorem orbitLinear_apply (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ P) (w : W.module) :
    orbitLinear φ w =
      (diagLinear φ).lTensor O (W.action (CommAlgCat.of k O) (orbitPoint O) (1 ⊗ₜ w)) :=
  rfl

section Flatten

variable (O R) {V : Type u} [AddCommGroup V] [Module k V]

/-- Functions over `R` with values in a module, as elements of the extension to functions. -/
def flatten : R ⊗[k] (O ⊗[k] V) ≃ₗ[k] (R ⊗[k] O) ⊗[k] V :=
  (TensorProduct.assoc k R O V).symm

variable {O R}

theorem flatten_tmul (r : R) (t : O ⊗[k] V) :
    flatten O R (r ⊗ₜ t) = (r ⊗ₜ[k] (1 : O)) •
      (Algebra.TensorProduct.includeRight : O →ₐ[k] R ⊗[k] O).toLinearMap.rTensor V t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [tmul_add, map_add, smul_add, ht, ht']
  | tmul o v => simp [flatten, smul_tmul']

theorem flatten_distrib (x : R ⊗[k] O) (y : R ⊗[k] V) :
    flatten O R ((distribBaseChange k R O V).symm (x ⊗ₜ y)) =
      x • (toExtendedRing k O R).hom.toLinearMap.rTensor V y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_tmul, map_add, add_smul, hx, hx']
  | tmul a o =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, smul_add, hy, hy']
    | tmul b v => simp [flatten, smul_tmul']

end Flatten

/-- The action on functions with values, on the flattened extension: translate the functions and
act on the values. -/
theorem flatten_tensor_action {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (α β : H ⟶ affineGroupPoints k O) (V : AlgebraicRep H) (g : H.obj R)
    (z : R ⊗[k] (O ⊗[k] V.module)) :
    flatten O R (functionsAction α β V g z) =
      V.action (extendedRing k O R) (H.map (toExtendedRing k O R) g)
        (((translate (α.app R g) (β.app R g)).restrictScalars k).toLinearMap.rTensor V.module
          (flatten O R z)) := by
  induction z using distribBaseChange_induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [functionsAction_symm_tmul, flatten_distrib, flatten_distrib]
    have hι : ((translate (α.app R g) (β.app R g)).restrictScalars k).toLinearMap ∘ₗ
        (toExtendedRing k O R).hom.toLinearMap = (toExtendedRing k O R).hom.toLinearMap :=
      LinearMap.ext fun r ↦ (translate (α.app R g) (β.app R g)).commutes r
    have hσ : ∀ t, ((translate (α.app R g) (β.app R g)).restrictScalars k).toLinearMap.rTensor
        V.module (x • t) = translate (α.app R g) (β.app R g) x •
          ((translate (α.app R g) (β.app R g)).restrictScalars k).toLinearMap.rTensor
              V.module t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']
      | tmul s v => simp [smul_tmul']
    rw [hσ, ← LinearMap.rTensor_comp_apply, hι, map_smul, ← V.natural]

variable (O) in
/-- The neutral and the tautological point over the extended coordinate ring. -/
abbrev orbitPointOver (R : CommAlgCat.{u} k) :
    (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).obj (extendedRing k O R) :=
  (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).map
    (CommAlgCat.ofHom Algebra.TensorProduct.includeRight : CommAlgCat.of k O ⟶ extendedRing k O R)
    (orbitPoint O)

/-- The orbit map, flattened: act by the neutral and the tautological point. -/
theorem flatten_orbitLinear (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ P)
    (y : R ⊗[k] W.module) :
    flatten O R ((orbitLinear φ).lTensor R y) =
      (diagLinear φ).baseChange (extendedRing k O R) (W.action (extendedRing k O R)
          (orbitPointOver O R)
        ((toExtendedRing k O R).hom.toLinearMap.rTensor W.module y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r w =>
    have e : (toExtendedRing k O R).hom.toLinearMap.rTensor W.module (r ⊗ₜ w) =
        (r ⊗ₜ[k] (1 : O) : extendedRing k O R) • ((1 : extendedRing k O R) ⊗ₜ[k] w) := by
      simp [smul_tmul']
    rw [LinearMap.lTensor_tmul, orbitLinear_apply, flatten_tmul, e, map_smul, map_smul]
    congr 1
    let i : CommAlgCat.of k O ⟶ extendedRing k O R :=
      CommAlgCat.ofHom Algebra.TensorProduct.includeRight
    have hnat := W.natural i (orbitPoint O) (1 ⊗ₜ w)
    have hone : i.hom.toLinearMap.rTensor W.module (1 ⊗ₜ w) = 1 ⊗ₜ w :=
      congrArg (fun a ↦ a ⊗ₜ[k] w) (map_one i.hom)
    rw [hone] at hnat
    change i.hom.toLinearMap.rTensor P.module _ = _
    refine (rTensor_lTensor i.hom.toLinearMap (diagLinear φ) _).trans ?_
    refine (congrArg _ hnat).trans ?_
    rw [LinearMap.baseChange_eq_ltensor]

theorem flatten_functions_action (g : (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).obj R)
    (z : R ⊗[k] (O ⊗[k] P.module)) :
    flatten O R ((functions P).action R g z) =
      P.action (extendedRing k O R)
        ((affineGroupPoints k O).map (toExtendedRing k O R) (g none))
        (((translate (g none) (g (some PUnit.unit))).restrictScalars k).toLinearMap.rTensor
          P.module (flatten O R z)) :=
  flatten_tensor_action (powerEval _ _ none) (powerEval _ _ (some PUnit.unit))
    ((restrict (powerEval _ _ none)).obj P) g z

theorem orbit_comm (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ P)
    (g : (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).obj R) (z : R ⊗[k] W.module) :
    (orbitLinear φ).lTensor R (W.action R g z) =
      (functions P).action R g ((orbitLinear φ).lTensor R z) := by
  apply (flatten O R (V := P.module)).injective
  refine (flatten_orbitLinear φ _).trans (Eq.trans ?_ (flatten_functions_action g _).symm)
  rw [flatten_orbitLinear, W.natural]
  let S := extendedRing k O R
  let ι : R ⟶ S := toExtendedRing k O R
  let σ : S ⟶ S := CommAlgCat.ofHom ((translate (g none) (g (some PUnit.unit))).restrictScalars k)
  let w : S ⊗[k] W.module := ι.hom.toLinearMap.rTensor W.module z
  -- translate the functions: this moves the tautological point
  have h₁ : σ.hom.toLinearMap.rTensor P.module
      ((diagLinear φ).baseChange S (W.action S (orbitPointOver O R) w)) =
      (diagLinear φ).baseChange S (W.action S
        ((groupFunctorPi k (affineGroupPoints k O) Pair.{u}).map σ (orbitPointOver O R)) w) := by
    have hw : σ.hom.toLinearMap.rTensor W.module w = w := by
      show σ.hom.toLinearMap.rTensor W.module (ι.hom.toLinearMap.rTensor W.module z) = _
      rw [← LinearMap.rTensor_comp_apply]
      exact congrArg (fun f : R →ₗ[k] S ↦ f.rTensor W.module z)
        (LinearMap.ext fun r ↦ (translate (g none) (g (some PUnit.unit))).commutes r)
    rw [LinearMap.baseChange_eq_ltensor]
    refine (rTensor_lTensor σ.hom.toLinearMap (diagLinear φ) _).trans (congrArg _ ?_)
    rw [W.natural, hw]
  -- act on the values: this is the action by a constant family
  let c : (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).obj S :=
    fun _ ↦ (affineGroupPoints k O).map ι (g none)
  have h₂ : ∀ v : S ⊗[k] W.module, P.action S ((affineGroupPoints k O).map ι (g none))
      ((diagLinear φ).baseChange S v) = (diagLinear φ).baseChange S (W.action S c v) := fun v ↦ by
    rw [LinearMap.baseChange_eq_ltensor]
    exact (φ.comm S ((affineGroupPoints k O).map ι (g none)) v).symm
  refine Eq.trans ?_ (congrArg (P.action S ((affineGroupPoints k O).map ι (g none))) h₁).symm
  rw [h₂]
  refine congrArg _ ?_
  rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul]
  refine congrArg (fun p ↦ W.action S p w) (funext fun i ↦ ?_)
  let u : (affineGroupPoints k O).obj S := universalPoint k O R
  have hu : (affineGroupPoints k O).map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight :
      CommAlgCat.of k O ⟶ S) (toConv (AlgHom.id k O)) = u := rfl
  match i with
  | none =>
    show (affineGroupPoints k O).map _ 1 * _ = _ * (affineGroupPoints k O).map σ
      ((affineGroupPoints k O).map _ 1)
    rw [map_one, map_one, one_mul, mul_one]
    rfl
  | some _ =>
    have hid : ∀ a u b : (affineGroupPoints k O).obj S, u * b = a * (a⁻¹ * u * b) :=
      fun a u b ↦ by group
    exact (hid ((affineGroupPoints k O).map ι (g none)) u
      ((affineGroupPoints k O).map ι (g (some PUnit.unit)))).trans (congrArg
        ((affineGroupPoints k O).map ι (g none) * ·)
        (map_translate_universalPoint (g none) (g (some PUnit.unit))).symm)

/-- The orbit map: `w ↦ (x ↦ φ ((1, x) w))`. -/
def orbit (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ P) : W ⟶ functions P :=
  ⟨orbitLinear φ, fun _ g z ↦ orbit_comm φ g z⟩

variable (P) in
/-- Evaluation at the neutral point of functions with values in `P`. -/
def evalBase : (restrict (powerDiag _ Pair.{u})).obj (functions P) ⟶ P :=
  evalOne (𝟙 (affineGroupPoints k O)) P

/-- Evaluation recovers the map from its orbit map. -/
theorem orbit_evalBase (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ P) :
    (restrict (powerDiag _ Pair.{u})).map (orbit φ) ≫ evalBase P = φ := by
  refine hom_ext (LinearMap.ext fun w ↦ ?_)
  let ev : CommAlgCat.of k O ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (Bialgebra.counitAlgHom k O)
  have hu : (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).map ev (orbitPoint O) = 1 :=
    funext fun i ↦ match i with
      | none => map_one ((affineGroupPoints k O).map ev).hom
      | some _ => WithConv.ofConv_injective (A := O →ₐ[k] k) (AlgHom.ext fun o ↦ by
          show Coalgebra.counit (R := k) o = algebraMap k k (Coalgebra.counit o)
          simp)
  show evalOneLinear O P ((diagLinear φ).lTensor O (W.action _ (orbitPoint O) (1 ⊗ₜ w))) = φ.hom w
  rw [evalOneLinear, LinearMap.comp_apply]
  erw [rTensor_lTensor ev.hom.toLinearMap (diagLinear φ), W.natural ev (orbitPoint O) (1 ⊗ₜ w)]
  rw [hu, map_one]
  simp only [ev, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply]
  change TensorProduct.lid k P.module (Bialgebra.counitAlgHom k O 1 ⊗ₜ diagLinear φ w) = φ.hom w
  rw [TensorProduct.lid_tmul, map_one, one_smul]
  rfl

end Orbit

end Canon.AlgebraicRep

end
