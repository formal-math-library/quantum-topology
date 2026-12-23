import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantModules
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.Points
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.ModuleLift

/-!
# Moving maps into equivariant modules

A finite family of elements of `Γ` moves a map from a diagonal restriction into an equivariant
module: act by the universal images of the family, then let the algebra of homomorphisms act. For
one moving point this is the orbit map followed by the action of the coordinates, and on the
modules of monodromy data it is the movement by the data.
-/

open CategoryTheory TensorProduct WithConv

noncomputable section

namespace Canon.EquivariantModule

universe v w u

open AlgebraicRep HomAlgebra

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {Γ : Type u} [Group Γ] (N : EquivariantModule k O Γ)

/-- The action of the algebra, as a map out of the tensor product. -/
def collapse : HomAlgebra k O Γ ⊗[k] N.rep.module →ₗ[k] N.rep.module :=
  TensorProduct.lift N.smul.toLinearMap

@[simp]
theorem collapse_tmul (a : HomAlgebra k O Γ) (v : N.rep.module) :
    N.collapse (a ⊗ₜ v) = N.smul a v :=
  rfl

/-- The action of the extended algebra, applied to a vector. -/
def collapseOver (R : CommAlgCat.{u} k) :
    baseChange R O Γ ⊗[k] N.rep.module →ₗ[k] R ⊗[k] N.rep.module :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun (s : R ⊗[k] HomAlgebra k O Γ) v ↦ baseChangeAction N.smul R s (1 ⊗ₜ v))
    (fun s t v ↦ by rw [map_add, LinearMap.add_apply])
    (fun c s v ↦ by rw [← IsScalarTower.algebraMap_smul R c s, map_smul, LinearMap.smul_apply,
      IsScalarTower.algebraMap_smul])
    (fun s v v' ↦ by rw [tmul_add, map_add])
    (fun c s v ↦ by rw [tmul_smul, LinearMap.map_smul_of_tower]))

@[simp]
theorem collapseOver_tmul (R : CommAlgCat.{u} k) (s : R ⊗[k] HomAlgebra k O Γ)
    (v : N.rep.module) :
    N.collapseOver R (s ⊗ₜ v) = baseChangeAction N.smul R s (1 ⊗ₜ v) :=
  rfl

theorem collapseOver_smul (R : CommAlgCat.{u} k) (s : baseChange R O Γ) (x : R ⊗[k] N.rep.module) :
    N.collapseOver R (s • (scalars (O := O) (Γ := Γ) R).hom.toLinearMap.rTensor _ x) =
      baseChangeAction N.smul R s x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul r v =>
    show N.collapseOver R ((s * (r ⊗ₜ[k] (1 : HomAlgebra k O Γ))) ⊗ₜ[k] v) = _
    rw [collapseOver_tmul, map_mul, Module.End.mul_apply, baseChangeAction_tmul, map_one,
      Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.id_apply, smul_tmul', smul_eq_mul,
      mul_one]

/-- A point of the group carries the extended action into that at the conjugate. -/
theorem action_collapseOver {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R)
    (y : baseChange R O Γ ⊗[k] N.rep.module) :
    N.rep.action R g (N.collapseOver R y) = N.collapseOver R
      (N.rep.action (baseChange R O Γ) ((affineGroupPoints k O).map (scalars R) g)
        ((conjSelf g).ringHom.hom.toLinearMap.rTensor N.rep.module y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s v =>
    let σ : baseChange R O Γ ⟶ baseChange R O Γ := (conjSelf g).ringHom
    let ι : R ⟶ baseChange R O Γ := scalars R
    have hv : (σ.hom s) ⊗ₜ[k] v =
        σ.hom s • ι.hom.toLinearMap.rTensor N.rep.module ((1 : R) ⊗ₜ[k] v) := by
      show _ = (σ.hom s * ι.hom 1) ⊗ₜ[k] v
      rw [map_one, mul_one]
    show N.rep.action R g (baseChangeAction N.smul R s (1 ⊗ₜ v)) =
      N.collapseOver R (N.rep.action _ ((affineGroupPoints k O).map ι g) (σ.hom s ⊗ₜ[k] v))
    rw [hv, map_smul, ← N.rep.natural, collapseOver_smul]
    clear hv
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul r a =>
      rw [baseChangeAction_tmul, LinearMap.baseChange_tmul, map_smul, N.equivariant,
        ← LinearMap.smul_apply, ← map_smul]
      refine congrArg (fun t ↦ baseChangeAction N.smul R t (N.rep.action R g (1 ⊗ₜ v))) ?_
      show r • conjMap g a = Algebra.TensorProduct.lift _ (conjMap g) (fun _ _ ↦ .all _ _) (r ⊗ₜ a)
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
        Algebra.smul_def]
      rfl

section MoveMap

variable {I : Type u} {W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)}

variable (O) in
/-- The universal images of a family of elements. -/
abbrev universalFamily (γ : I → Γ) :
    (groupFunctorPi k (affineGroupPoints k O) I).obj (alg k O Γ) :=
  universal ∘ γ

/-- A map out of a diagonal restriction, as a map of modules. -/
abbrev moduleLinear (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) :
    W.module →ₗ[k] N.rep.module :=
  ψ.hom

/-- Moving a map, on modules. -/
def moveLinear (γ : I → Γ) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) :
    W.module →ₗ[k] N.rep.module :=
  N.collapse ∘ₗ (N.moduleLinear ψ).lTensor _ ∘ₗ
    (W.action (alg k O Γ) (universalFamily O γ)).toLinearMap.restrictScalars k ∘ₗ
      TensorProduct.mk k (HomAlgebra k O Γ) W.module 1

theorem moveLinear_apply (γ : I → Γ) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep)
    (w : W.module) :
    N.moveLinear γ ψ w = N.collapse ((N.moduleLinear ψ).lTensor _
      (W.action (alg k O Γ) (universalFamily O γ) (1 ⊗ₜ w))) :=
  rfl

/-- The moved map over an algebra: act by the family extended to it. -/
theorem lTensor_moveLinear (γ : I → Γ) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep)
    {R : CommAlgCat.{u} k} (z : R ⊗[k] W.module) :
    (N.moveLinear γ ψ).lTensor R z = N.collapseOver R
      ((N.moduleLinear ψ).baseChange (baseChange R O Γ) (W.action (baseChange R O Γ)
        ((groupFunctorPi k (affineGroupPoints k O) I).map (inclusion R) (universalFamily O γ))
        ((scalars (O := O) (Γ := Γ) R).hom.toLinearMap.rTensor W.module z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r w =>
    let S : CommAlgCat.{u} k := baseChange R O Γ
    let i : alg k O Γ ⟶ S := inclusion R
    have e : (scalars (O := O) (Γ := Γ) R).hom.toLinearMap.rTensor W.module (r ⊗ₜ w) =
        (r ⊗ₜ[k] (1 : HomAlgebra k O Γ) : S) • ((1 : S) ⊗ₜ[k] w) := by
      simp [smul_tmul']
    have hnat := W.natural i (universalFamily O γ) (1 ⊗ₜ w)
    have hone : i.hom.toLinearMap.rTensor W.module (1 ⊗ₜ w) = 1 ⊗ₜ w :=
      congrArg (fun a ↦ a ⊗ₜ[k] w) (map_one i.hom)
    rw [hone] at hnat
    rw [LinearMap.lTensor_tmul, moveLinear_apply, e, map_smul, map_smul, ← hnat,
      LinearMap.baseChange_eq_ltensor, ← rTensor_lTensor]
    induction (N.moduleLinear ψ).lTensor (alg k O Γ)
        (W.action (alg k O Γ) (universalFamily O γ) (1 ⊗ₜ w)) using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, smul_add, hx, hy]
    | tmul a v =>
      show r ⊗ₜ[k] N.smul a v = N.collapseOver R (((r ⊗ₜ[k] (1 : HomAlgebra k O Γ)) *
        ((1 : R) ⊗ₜ[k] a)) ⊗ₜ[k] v)
      rw [collapseOver_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        baseChangeAction_tmul, LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul, mul_one]

theorem move_comm (γ : I → Γ) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep)
    {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R) (z : R ⊗[k] W.module) :
    (N.moveLinear γ ψ).lTensor R (W.action R (fun _ ↦ g) z) =
      N.rep.action R g ((N.moveLinear γ ψ).lTensor R z) := by
  rw [lTensor_moveLinear, lTensor_moveLinear, action_collapseOver]
  refine congrArg (N.collapseOver R) ?_
  let S : CommAlgCat.{u} k := baseChange R O Γ
  let ι : R ⟶ S := scalars R
  let σ : S ⟶ S := (conjSelf g).ringHom
  let p : (groupFunctorPi k (affineGroupPoints k O) I).obj S :=
    (groupFunctorPi k (affineGroupPoints k O) I).map (inclusion R) (universalFamily O γ)
  let w : S ⊗[k] W.module := ι.hom.toLinearMap.rTensor W.module z
  have h₁ : σ.hom.toLinearMap.rTensor N.rep.module
      ((N.moduleLinear ψ).baseChange S (W.action S p w)) =
      (N.moduleLinear ψ).baseChange S
        (W.action S ((groupFunctorPi k (affineGroupPoints k O) I).map σ p) w) := by
    have hw : σ.hom.toLinearMap.rTensor W.module w = w := by
      show σ.hom.toLinearMap.rTensor W.module (ι.hom.toLinearMap.rTensor W.module z) = _
      rw [← LinearMap.rTensor_comp_apply]
      exact congrArg (fun f : R →ₗ[k] S ↦ f.rTensor W.module z)
        (LinearMap.ext fun r ↦ AlgHom.congr_fun
          (congrArg CommAlgCat.Hom.hom (scalars_conjSelf (Γ := Γ) g)) r)
    rw [LinearMap.baseChange_eq_ltensor]
    refine (rTensor_lTensor σ.hom.toLinearMap (N.moduleLinear ψ) _).trans (congrArg _ ?_)
    rw [W.natural, hw]
  let c : (groupFunctorPi k (affineGroupPoints k O) I).obj S :=
    fun _ ↦ (affineGroupPoints k O).map ι g
  have h₂ : ∀ v : S ⊗[k] W.module, N.rep.action S ((affineGroupPoints k O).map ι g)
      ((N.moduleLinear ψ).baseChange S v) = (N.moduleLinear ψ).baseChange S (W.action S c v) :=
    fun v ↦ by
      rw [LinearMap.baseChange_eq_ltensor]
      exact (ψ.comm S ((affineGroupPoints k O).map ι g) v).symm
  refine Eq.trans ?_ (congrArg (N.rep.action S ((affineGroupPoints k O).map ι g)) h₁).symm
  rw [h₂]
  refine congrArg ((N.moduleLinear ψ).baseChange S) ?_
  refine (congrArg (W.action S p) (W.natural ι (fun _ ↦ g) z)).trans ?_
  show W.action S p (W.action S c w) = _
  rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul]
  refine congrArg (fun q ↦ W.action S q w) (funext fun i ↦ ?_)
  exact (mul_inv_eq_iff_eq_mul.mp ((conjSelf (Γ := Γ) g).conj_hom (γ i))).symm

/-- A map out of a diagonal restriction, moved along a family of elements. -/
def move (γ : I → Γ) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) :
    (restrict (powerDiag _ I)).obj W ⟶ N.rep :=
  ⟨N.moveLinear γ ψ, fun _ g z ↦ N.move_comm γ ψ g z⟩

theorem move_apply (γ : I → Γ) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) (w : W.module) :
    (N.move γ ψ).hom w = N.moveLinear γ ψ w :=
  rfl

/-- Moving twice is moving by the product. -/
theorem move_mul (γ δ : I → Γ) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) :
    N.move (γ * δ) ψ = N.move δ (N.move γ ψ) := by
  refine AlgebraicRep.hom_ext (LinearMap.ext fun (w : W.module) ↦ ?_)
  show N.moveLinear (γ * δ) ψ w = N.collapse ((N.moveLinear γ ψ).lTensor _
    (W.action (alg k O Γ) (universalFamily O δ) (1 ⊗ₜ w)))
  have h : ∀ y : alg k O Γ ⊗[k] W.module, N.collapse ((N.moveLinear γ ψ).lTensor _ y) =
      N.collapse ((N.moduleLinear ψ).lTensor _
        (W.action (alg k O Γ) (universalFamily O γ) y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      have hv : a ⊗ₜ[k] v = a • ((1 : alg k O Γ) ⊗ₜ[k] v) := by simp [smul_tmul']
      rw [LinearMap.lTensor_tmul, collapse_tmul, moveLinear_apply, hv, map_smul]
      induction W.action (alg k O Γ) (universalFamily O γ) (1 ⊗ₜ v) using
          TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]
      | tmul b x =>
        show N.smul a (N.smul b (N.moduleLinear ψ x)) = N.smul (a * b) (N.moduleLinear ψ x)
        rw [map_mul]
        rfl
  rw [h, moveLinear_apply, ← LinearEquiv.mul_apply, ← map_mul]
  congr 4
  exact funext fun i ↦ map_mul universal (γ i) (δ i)

theorem move_one (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) : N.move (1 : I → Γ) ψ = ψ := by
  refine AlgebraicRep.hom_ext (LinearMap.ext fun (w : W.module) ↦ ?_)
  show N.moveLinear (1 : I → Γ) ψ w = N.moduleLinear ψ w
  rw [moveLinear_apply, show universalFamily O (1 : I → Γ) = 1 from funext fun _ ↦ map_one _,
    map_one, LinearEquiv.one_eq_refl, LinearEquiv.refl_apply, LinearMap.lTensor_tmul,
    collapse_tmul, map_one]
  rfl

/-- Moving is natural in the representation. -/
theorem move_natural (γ : I → Γ) {W' : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)}
    (h : W' ⟶ W) (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) :
    N.move γ ((restrict (powerDiag _ I)).map h ≫ ψ) =
      (restrict (powerDiag _ I)).map h ≫ N.move γ ψ := by
  refine AlgebraicRep.hom_ext (LinearMap.ext fun (w : W'.module) ↦ ?_)
  show N.collapse (((N.moduleLinear ψ) ∘ₗ h.hom).lTensor _
    (W'.action (alg k O Γ) (universalFamily O γ) (1 ⊗ₜ w))) = N.moveLinear γ ψ (h.hom w)
  rw [LinearMap.lTensor_comp_apply]
  refine (congrArg (fun t ↦ N.collapse ((N.moduleLinear ψ).lTensor _ t))
    (h.comm (alg k O Γ) (universalFamily O γ) (1 ⊗ₜ w))).trans ?_
  rw [LinearMap.lTensor_tmul, moveLinear_apply]

/-- Moving is natural in the module. -/
theorem move_comp_map {N' : EquivariantModule k O Γ} (f : N ⟶ N') (γ : I → Γ)
    (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) :
    N'.move γ (ψ ≫ f.hom) = N.move γ ψ ≫ f.hom := by
  refine AlgebraicRep.hom_ext (LinearMap.ext fun (w : W.module) ↦ ?_)
  show N'.collapse ((f.hom.hom ∘ₗ N.moduleLinear ψ).lTensor _
    (W.action (alg k O Γ) (universalFamily O γ) (1 ⊗ₜ w))) = f.hom.hom (N.moveLinear γ ψ w)
  rw [LinearMap.lTensor_comp_apply, moveLinear_apply]
  induction (N.moduleLinear ψ).lTensor (alg k O Γ)
      (W.action (alg k O Γ) (universalFamily O γ) (1 ⊗ₜ w)) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => exact (f.map_smul a v).symm

/-- Moving commutes with pulling back along a map of index types. -/
theorem move_comp {J : Type u} (f : I → J) (δ : J → Γ)
    (ψ : (restrict (powerDiag _ I)).obj W ⟶ N.rep) :
    N.move (δ ∘ f) ψ = N.move (W := (restrict (groupFunctorPiMap _ f)).obj W) δ ψ :=
  rfl

end MoveMap

/-- Maps of representations into a module, moved along one element: the orbit map followed by the
action of the coordinates. -/
theorem move_single (γ : Γ)
    {W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) Pair.{u})}
    (ψ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ N.rep) (w : W.module) :
    (N.move (RepMonodromy.single γ) ψ).hom w =
      N.collapse ((coordHom γ).toLinearMap.rTensor N.rep.module ((orbit ψ).hom w)) := by
  let i : CommAlgCat.of k O ⟶ alg k O Γ := CommAlgCat.ofHom (coordHom γ)
  have hp : (groupFunctorPi k (affineGroupPoints k O) Pair.{u}).map i (orbitPoint O) =
      universalFamily O (RepMonodromy.single γ) := funext fun j ↦ match j with
    | none => (map_one ((affineGroupPoints k O).map i).hom).trans (map_one universal).symm
    | some _ => rfl
  have hone : i.hom.toLinearMap.rTensor W.module (1 ⊗ₜ w) = 1 ⊗ₜ w :=
    congrArg (fun a ↦ a ⊗ₜ[k] w) (map_one i.hom)
  have hnat := W.natural i (orbitPoint O) (1 ⊗ₜ w)
  rw [hp, hone] at hnat
  show N.collapse ((N.moduleLinear ψ).lTensor _
    (W.action (alg k O Γ) (universalFamily O (RepMonodromy.single γ)) (1 ⊗ₜ w))) = _
  rw [← hnat]
  exact congrArg N.collapse (rTensor_lTensor i.hom.toLinearMap (N.moduleLinear ψ) _).symm

/-- The orbit map of evaluation followed by a map is that map on the values. -/
theorem orbit_evalBase_comp {P Q : AlgebraicRep (affineGroupPoints k O)} (f : P ⟶ Q) (o : O)
    (v : P.module) :
    (orbit (evalBase P ≫ f)).hom (o ⊗ₜ[k] v) = o ⊗ₜ[k] f.hom v := by
  let S : CommAlgCat.{u} k := CommAlgCat.of k O
  show (f.hom ∘ₗ evalOneLinear O P).lTensor O
    ((functions P).action S (orbitPoint O) (1 ⊗ₜ[k] (o ⊗ₜ[k] v))) = _
  have h : (evalOneLinear O P).lTensor O
      ((functions P).action S (orbitPoint O) (1 ⊗ₜ[k] (o ⊗ₜ[k] v))) = o ⊗ₜ[k] v := by
    refine (congrArg (fun t ↦ (evalOneLinear O P).lTensor O
      ((functions P).action S (orbitPoint O) t)) (show (1 : S) ⊗ₜ[k] (o ⊗ₜ[k] v) =
      (AlgebraTensorModule.distribBaseChange k S O P.module).symm
        (((1 : S) ⊗ₜ o) ⊗ₜ (1 ⊗ₜ[k] v)) by simp)).trans ?_
    refine (evalOneLinear_action (powerEval _ _ none) ((restrict (powerEval _ _ none)).obj P)
      (powerEval _ _ (some PUnit.unit)) (orbitPoint O) rfl _ _).trans ?_
    show evalAt (toConv (AlgHom.id k O) : (affineGroupPoints k O).obj S) (1 ⊗ₜ o) •
      P.action S 1 (1 ⊗ₜ v) = _
    rw [map_one]
    erw [evalAt_tmul]
    simp [LinearEquiv.one_eq_refl, smul_tmul']
  refine (LinearMap.lTensor_comp_apply O f.hom (evalOneLinear O P) _).trans ?_
  exact (congrArg _ h).trans rfl

end Canon.EquivariantModule

namespace Canon.RepMonodromy

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {E : Type w} [Category.{v} E] {Γ : Type u} [Group Γ]
  {O : Type u} [CommRing O] [HopfAlgebra k O] {F : AlgebraicRep (affineGroupPoints k O) ⥤ E}
  (θ : RepMonodromy Γ F) {R : E ⥤ AlgebraicRep (affineGroupPoints k O)} (adj : F ⊣ R)

/-- On the modules of monodromy data the movement is that by the data. -/
theorem moduleObj_move_single (γ : Γ) {e : E}
    {W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) Pair.{u})}
    (ψ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ R.obj e) :
    (θ.moduleObj adj e).move (single γ) ψ = θ.move adj (single γ) ψ := by
  refine AlgebraicRep.hom_ext (LinearMap.ext fun (w : W.module) ↦ ?_)
  refine ((θ.moduleObj adj e).move_single γ ψ w).trans ?_
  rw [θ.move_single adj γ ψ]
  show _ = (θ.step adj γ e).hom ((orbit ψ).hom w)
  let f : O ⊗[k] (R.obj e).module →ₗ[k] (R.obj e).module := (θ.step adj γ e).hom
  suffices ∀ y : O ⊗[k] (R.obj e).module, (θ.moduleObj adj e).collapse
      ((HomAlgebra.coordHom γ).toLinearMap.rTensor (R.obj e).module y) = f y from this _
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact map_zero _
  | add x y hx hy =>
    exact ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add f x y).symm)
  | tmul o v => exact LinearMap.congr_fun (θ.homAlgebraAction_coord adj γ e o) v

end Canon.RepMonodromy

end
