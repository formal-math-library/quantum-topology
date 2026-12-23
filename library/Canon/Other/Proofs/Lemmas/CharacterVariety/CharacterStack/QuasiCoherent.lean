import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantSheaf

/-!
# Quasi-coherent sheaves on the character stack as equivariant modules

For an affine group and any group `Γ`, the quasi-coherent sheaves on the character stack are
equivalent to the equivariant modules over the algebra representing the homomorphisms of `Γ`: a
sheaf goes to its module at the universal point, on which the group acts through the maps of
points that conjugate the universal homomorphism.
-/

noncomputable section

open CategoryTheory Opposite TensorProduct WithConv

namespace Canon

universe u

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {Γ : Type u} [Group Γ]

open CharacterStackPoint HomAlgebra

namespace EquivariantModule

section FromSheaf

instance (M : PresheafOfModules.{u} (structurePresheaf (affineGroupPoints k O) Γ)) :
    Module (HomAlgebra k O Γ) (Stalk M (point k O Γ)) :=
  stalkModule M (point k O Γ)

instance (M : PresheafOfModules.{u} (structurePresheaf (affineGroupPoints k O) Γ)) :
    IsScalarTower k (HomAlgebra k O Γ) (Stalk M (point k O Γ)) :=
  stalkTower M (point k O Γ)

instance (M : PresheafOfModules.{u} (structurePresheaf (affineGroupPoints k O) Γ))
    (R : CommAlgCat.{u} k) : Module (R ⊗[k] HomAlgebra k O Γ) (Stalk M (pointOver R)) :=
  stalkModule M (pointOver R)

instance (M : PresheafOfModules.{u} (structurePresheaf (affineGroupPoints k O) Γ))
    (R : CommAlgCat.{u} k) : IsScalarTower k (R ⊗[k] HomAlgebra k O Γ) (Stalk M (pointOver R)) :=
  stalkTower M (pointOver R)

variable (M : CharacterStackQCoh (affineGroupPoints k O) Γ)

/-- The module of a sheaf at the universal point. -/
abbrev universalFiber : ModuleCat.{u} k :=
  ModuleCat.of k (Stalk M.obj (point k O Γ))

/-- The module of a sheaf at the extended universal point, as the extended universal module. -/
def pointOverLinear (R : CommAlgCat.{u} k) :
    R ⊗[k] universalFiber M →ₗ[k] Stalk M.obj (pointOver R) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun (r : R) v ↦ (r ⊗ₜ[k] (1 : HomAlgebra k O Γ) : baseChange R O Γ) •
      transport M.obj (fromUniversal (pointOver R)) v)
    (fun r s v ↦ by rw [add_tmul, add_smul])
    (fun c r v ↦ by
      rw [← TensorProduct.smul_tmul']
      exact smul_assoc c (r ⊗ₜ[k] (1 : HomAlgebra k O Γ) : baseChange R O Γ) _)
    (fun r v w ↦ by rw [map_add, smul_add])
    (fun c r v ↦ by rw [map_smul]; exact smul_comm _ c _))

theorem pointOverLinear_tmul (R : CommAlgCat.{u} k) (r : R) (v : universalFiber M) :
    pointOverLinear M R (r ⊗ₜ v) = (r ⊗ₜ[k] (1 : HomAlgebra k O Γ) : baseChange R O Γ) •
      transport M.obj (fromUniversal (pointOver R)) v :=
  rfl

/-- The action of the algebra on the module at the universal point. -/
def universalSMul : HomAlgebra k O Γ →ₐ[k] Module.End k (universalFiber M) :=
  Algebra.lsmul k k (A := HomAlgebra k O Γ) (Stalk M.obj (point k O Γ))

theorem pointOverLinear_action (R : CommAlgCat.{u} k) (z : baseChange R O Γ)
    (x : R ⊗[k] universalFiber M) :
    pointOverLinear M R (baseChangeAction (universalSMul M) R z x) =
      z • pointOverLinear M R x := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [zero_smul (baseChange R O Γ)]
    simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
  | tmul r a =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul s v =>
      rw [baseChangeAction_tmul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
        pointOverLinear_tmul, pointOverLinear_tmul, smul_eq_mul, smul_smul]
      have h : transport M.obj (fromUniversal (pointOver R)) (universalSMul M a v) =
          ((1 : R) ⊗ₜ[k] a : baseChange R O Γ) •
            transport M.obj (fromUniversal (pointOver R)) v :=
        (transport_smul M.obj _ a v).trans (by
          rw [show (fromUniversal (pointOver (O := O) (Γ := Γ) R)).ringHom.hom a =
            (1 : R) ⊗ₜ[k] a from AlgHom.congr_fun (lift_pointOver R) a])
      rw [h, smul_smul]
      congr 1
      simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem pointOverLinear_smul (R : CommAlgCat.{u} k) (r : R) (x : R ⊗[k] universalFiber M) :
    pointOverLinear M R (r • x) =
      (r ⊗ₜ[k] (1 : HomAlgebra k O Γ) : baseChange R O Γ) • pointOverLinear M R x := by
  rw [← pointOverLinear_action, baseChangeAction_tmul]
  simp [LinearMap.baseChange_one]

theorem pointOverLinear_bijective (R : CommAlgCat.{u} k) :
    Function.Bijective (pointOverLinear M R) := by
  let : Module (baseChange R O Γ) (R ⊗[k] universalFiber M) :=
    Module.compHom _ (baseChangeAction (universalSMul M) R).toRingHom
  let e := fromUniversal (pointOver (O := O) (Γ := Γ) R)
  let φ : HomAlgebra k O Γ →+* baseChange R O Γ := e.ringHom.hom.toRingHom
  let A : ModuleCat.{u} (HomAlgebra k O Γ) := M.obj.obj (op (op (point k O Γ)))
  let g : A →ₛₗ[φ] R ⊗[k] universalFiber M :=
    { toFun := fun v ↦ (1 : R) ⊗ₜ[k] (v : universalFiber M)
      map_add' := fun v w ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun a v ↦ by
        change (1 : R) ⊗ₜ[k] (universalSMul M a v) =
          baseChangeAction (universalSMul M) R (HomAlgebra.lift (pointOver (O := O) (Γ :=
              Γ) R).hom a) _
        rw [lift_pointOver]
        simp only [Algebra.TensorProduct.includeRight_apply, baseChangeAction_tmul, one_smul]
        exact (LinearMap.baseChange_tmul ..).symm }
  let g' : A →ₛₗ[φ] Stalk M.obj (pointOver R) :=
    { toFun := fun v ↦ transport M.obj e v
      map_add' := map_add _
      map_smul' := fun a v ↦ transport_smul M.obj e a v }
  obtain ⟨h, hh, -⟩ := existsUnique_extension (φ := φ)
    (B := M.obj.obj (op (op (pointOver R)))) (M.obj.map e.op.op) (M.property e) g
  obtain ⟨u₀, -, hu⟩ := existsUnique_extension (φ := φ)
    (B := M.obj.obj (op (op (pointOver R)))) (M.obj.map e.op.op) (M.property e) g'
  let h' : Stalk M.obj (pointOver R) →ₗ[baseChange R O Γ] R ⊗[k] universalFiber M := h
  let θ : (R ⊗[k] universalFiber M) →ₗ[baseChange R O Γ] Stalk M.obj (pointOver R) :=
    { toFun := pointOverLinear M R
      map_add' := map_add _
      map_smul' := fun z x ↦ pointOverLinear_action M R z x }
  have h₁ : ∀ x, h' (θ x) = x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r v =>
      change h' (pointOverLinear M R (r ⊗ₜ v)) = _
      rw [pointOverLinear_tmul, map_smul]
      refine (congrArg ((r ⊗ₜ[k] (1 : HomAlgebra k O Γ) : baseChange R O Γ) • ·) (hh v)).trans ?_
      change baseChangeAction (universalSMul M) R (r ⊗ₜ 1) ((1 : R) ⊗ₜ v) = _
      simp [TensorProduct.smul_tmul']
  have h₂ : ∀ y, θ (h' y) = y := by
    have e₁ := hu (θ ∘ₗ h') fun v ↦ (congrArg θ (hh v)).trans (by
      change pointOverLinear M R ((1 : R) ⊗ₜ (v : universalFiber M)) = _
      exact (pointOverLinear_tmul M R 1 v).trans (one_smul (baseChange R O Γ) _))
    let i : Stalk M.obj (pointOver R) →ₗ[baseChange R O Γ] Stalk M.obj (pointOver R) :=
      LinearMap.id
    have e₂ := hu i fun _ ↦ rfl
    intro y
    exact DFunLike.congr_fun (e₁.trans e₂.symm) y
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

/-- The extended universal module, identified with the module at the extended universal point. -/
def pointOverEquiv (R : CommAlgCat.{u} k) :
    R ⊗[k] universalFiber M ≃ₗ[k] Stalk M.obj (pointOver R) :=
  LinearEquiv.ofBijective (pointOverLinear M R) (pointOverLinear_bijective M R)

/-- The map of the extended universal module given by a point of the group. -/
def fiberActionMap (R : CommAlgCat.{u} k) (g : (affineGroupPoints k O).obj R) :
    R ⊗[k] universalFiber M →ₗ[R] R ⊗[k] universalFiber M :=
  ((pointOverEquiv M R).symm.toLinearMap ∘ₗ
    (transport M.obj (conjArrow g) : universalFiber M →ₗ[k] _)).liftBaseChange R

theorem pointOverLinear_fiberActionMap (R : CommAlgCat.{u} k)
    (g : (affineGroupPoints k O).obj R) (x : R ⊗[k] universalFiber M) :
    pointOverLinear M R (fiberActionMap M R g x) =
      transport M.obj (conjSelf g) (pointOverLinear M R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    rw [fiberActionMap, LinearMap.liftBaseChange_tmul, pointOverLinear_smul,
      pointOverLinear_tmul, transport_smul, ← transport_comp]
    congr 1
    · simp [conjSelf]
    · refine ((pointOverEquiv M R).apply_symm_apply _).trans ?_
      exact congrArg (fun f ↦ transport M.obj f v) (fromPoint_ext (by simp [conjArrow, conjSelf,
        fromUniversal]))

theorem fiberActionMap_mul (R : CommAlgCat.{u} k) (g g' : (affineGroupPoints k O).obj R)
    (x : R ⊗[k] universalFiber M) :
    fiberActionMap M R (g * g') x = fiberActionMap M R g (fiberActionMap M R g' x) := by
  apply (pointOverLinear_bijective M R).1
  rw [pointOverLinear_fiberActionMap, pointOverLinear_fiberActionMap,
    pointOverLinear_fiberActionMap, ← transport_comp]
  exact congrArg (fun f ↦ transport M.obj f _) (conjSelf_mul g g')

theorem fiberActionMap_one (R : CommAlgCat.{u} k) (x : R ⊗[k] universalFiber M) :
    fiberActionMap M R 1 x = x := by
  apply (pointOverLinear_bijective M R).1
  rw [pointOverLinear_fiberActionMap]
  exact (congrArg (fun f ↦ transport M.obj f _) conjSelf_one).trans (transport_id M.obj _ _)

/-- The action of the points of the group on the extended universal module. -/
def universalAction (R : CommAlgCat.{u} k) :
    (affineGroupPoints k O).obj R →*
      (R ⊗[k] universalFiber M ≃ₗ[R] R ⊗[k] universalFiber M) where
  toFun g := LinearEquiv.ofLinearMap (fiberActionMap M R g) (fiberActionMap M R g⁻¹)
    (LinearMap.ext fun x ↦ (fiberActionMap_mul M R g g⁻¹ x).symm.trans
      ((congrArg (fiberActionMap M R · x) (mul_inv_cancel g)).trans (fiberActionMap_one M R x)))
    (LinearMap.ext fun x ↦ (fiberActionMap_mul M R g⁻¹ g x).symm.trans
      ((congrArg (fiberActionMap M R · x) (inv_mul_cancel g)).trans (fiberActionMap_one M R x)))
  map_one' := LinearEquiv.ext fun x ↦ fiberActionMap_one M R x
  map_mul' g g' := LinearEquiv.ext fun x ↦ fiberActionMap_mul M R g g' x

theorem pointOverLinear_rTensor {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : R ⊗[k] universalFiber M) :
    pointOverLinear M S (f.hom.toLinearMap.rTensor _ x) =
      transport M.obj (pointOverMap f) (pointOverLinear M R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    rw [LinearMap.rTensor_tmul, pointOverLinear_tmul, pointOverLinear_tmul, transport_smul,
      ← transport_comp]
    congr 1
    exact congrArg (fun f ↦ transport M.obj f v)
        (fromPoint_ext (by simp [pointOverMap, fromUniversal]))

theorem universalAction_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (affineGroupPoints k O).obj R) (x : R ⊗[k] universalFiber M) :
    f.hom.toLinearMap.rTensor (universalFiber M) (universalAction M R g x) =
      universalAction M S ((affineGroupPoints k O).map f g)
        (f.hom.toLinearMap.rTensor (universalFiber M) x) := by
  apply (pointOverLinear_bijective M S).1
  refine (pointOverLinear_rTensor M f (fiberActionMap M R g x)).trans ?_
  refine Eq.trans ?_ (pointOverLinear_fiberActionMap M S ((affineGroupPoints k O).map f g)
    (f.hom.toLinearMap.rTensor (universalFiber M) x)).symm
  rw [pointOverLinear_fiberActionMap, pointOverLinear_rTensor, ← transport_comp, ← transport_comp,
    pointOverMap_conjSelf]

theorem universalAction_equivariant (R : CommAlgCat.{u} k) (g : (affineGroupPoints k O).obj R)
    (a : HomAlgebra k O Γ) (v : universalFiber M) :
    universalAction M R g (1 ⊗ₜ universalSMul M a v) =
      baseChangeAction (universalSMul M) R (conjMap g a) (universalAction M R g (1 ⊗ₜ v)) := by
  have h : ∀ w, pointOverLinear M R (fiberActionMap M R g (1 ⊗ₜ w)) =
      transport M.obj (conjArrow g) w := fun w ↦ by
    rw [fiberActionMap, LinearMap.liftBaseChange_tmul, one_smul]
    exact (pointOverEquiv M R).apply_symm_apply _
  apply (pointOverLinear_bijective M R).1
  refine (h _).trans ?_
  refine Eq.trans ?_
    (pointOverLinear_action M R (conjMap g a) (fiberActionMap M R g (1 ⊗ₜ v))).symm
  rw [h]
  exact transport_smul M.obj (conjArrow g) a v

/-- The equivariant module of a sheaf: its module at the universal point. -/
abbrev ofSheaf : EquivariantModule k O Γ where
  rep :=
    { module := universalFiber M
      action := universalAction M
      natural := fun f g x ↦ universalAction_natural M f g x }
  smul := universalSMul M
  equivariant := universalAction_equivariant M

/-- The module of the sheaf rebuilt from its equivariant module, at a point. -/
def counitMap (p : CharacterStackPoint (affineGroupPoints k O) Γ) :
    Fiber (ofSheaf M) p →ₗ[p.ring] Stalk M.obj p :=
  (relations _ p).liftQ ((transport M.obj (fromUniversal p)).liftBaseChange p.ring) (by
    rw [relations, Submodule.span_le]
    rintro _ ⟨⟨a, v⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero,
      LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]
    exact (transport_smul M.obj (fromUniversal p) a v).symm)

theorem counitMap_mk (p : CharacterStackPoint (affineGroupPoints k O) Γ) (r : p.ring)
    (v : universalFiber M) :
    counitMap M p (Submodule.Quotient.mk (r ⊗ₜ v)) = r • transport M.obj (fromUniversal p) v :=
  LinearMap.liftBaseChange_tmul ..

theorem counitMap_bijective (p : CharacterStackPoint (affineGroupPoints k O) Γ) :
    Function.Bijective (counitMap M p) := by
  let e := fromUniversal p
  let φ : HomAlgebra k O Γ →+* p.ring := e.ringHom.hom.toRingHom
  let A : ModuleCat.{u} (HomAlgebra k O Γ) := M.obj.obj (op (op (point k O Γ)))
  have hg : ∀ (a : HomAlgebra k O Γ) (v : universalFiber M),
      (Submodule.Quotient.mk ((1 : p.ring) ⊗ₜ[k] universalSMul M a v) : Fiber (ofSheaf M) p) =
        φ a • Submodule.Quotient.mk ((1 : p.ring) ⊗ₜ[k] v) := fun a v ↦ by
    refine (mk_lift_tmul (ofSheaf M) p a v).symm.trans ?_
    rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  let g : A →ₛₗ[φ] Fiber (ofSheaf M) p :=
    { toFun := fun v ↦ Submodule.Quotient.mk ((1 : p.ring) ⊗ₜ[k] (v : universalFiber M))
      map_add' := fun v w ↦
        congrArg Submodule.Quotient.mk (TensorProduct.tmul_add (1 : p.ring)
          (show universalFiber M from v) (show universalFiber M from w))
      map_smul' := fun a v ↦ hg a v }
  let g' : A →ₛₗ[φ] Stalk M.obj p :=
    { toFun := fun v ↦ transport M.obj e v
      map_add' := map_add _
      map_smul' := fun a v ↦ transport_smul M.obj e a v }
  obtain ⟨h, hh, -⟩ := existsUnique_extension (φ := φ)
    (B := M.obj.obj (op (op p))) (M.obj.map e.op.op) (M.property e) g
  obtain ⟨u₀, -, hu⟩ := existsUnique_extension (φ := φ)
    (B := M.obj.obj (op (op p))) (M.obj.map e.op.op) (M.property e) g'
  let h' : Stalk M.obj p →ₗ[p.ring] Fiber (ofSheaf M) p := h
  have h₁ : ∀ x, h' (counitMap M p x) = x := fun x ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [Submodule.Quotient.mk_add, map_add, hx, hy]
    | tmul r v =>
      rw [counitMap_mk, map_smul]
      refine (congrArg (r • ·) (hh v)).trans ?_
      change r • (Submodule.Quotient.mk ((1 : p.ring) ⊗ₜ[k] (v : universalFiber M)) : Fiber _ p) = _
      rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h₂ : ∀ y, counitMap M p (h' y) = y := by
    have e₁ := hu (counitMap M p ∘ₗ h') fun v ↦ (congrArg (counitMap M p) (hh v)).trans
      ((counitMap_mk M p 1 v).trans (one_smul p.ring _))
    let i : Stalk M.obj p →ₗ[p.ring] Stalk M.obj p := LinearMap.id
    have e₂ := hu i fun _ ↦ rfl
    intro y
    exact DFunLike.congr_fun (e₁.trans e₂.symm) y
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

theorem transport_evalArrow (q : CharacterStackPoint (affineGroupPoints k O) Γ)
    (x : q.ring ⊗[k] universalFiber M) :
    transport M.obj (evalArrow q) (pointOverLinear M q.ring x) =
      counitMap M q (Submodule.Quotient.mk x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.Quotient.mk_add, hx, hy]
  | tmul r v =>
    rw [pointOverLinear_tmul, transport_smul, ← transport_comp, counitMap_mk]
    congr 1
    · simp [evalArrow]
    · exact congrArg (fun f ↦ transport M.obj f v)
        (fromPoint_ext (by simp [evalArrow, fromUniversal]))

/-- A transition out of the universal point is the action of its conjugating element followed by
the evaluation at the target. -/
theorem transport_fromPoint {q : CharacterStackPoint (affineGroupPoints k O) Γ}
    (w : point k O Γ ⟶ q) (v : universalFiber M) :
    transport M.obj w v =
      counitMap M q (Submodule.Quotient.mk ((ofSheaf M).rep.action q.ring w.conj (1 ⊗ₜ v))) := by
  rw [← transport_evalArrow]
  change _ = transport M.obj _ (pointOverLinear M _ (fiberActionMap M _ _ _))
  rw [fiberActionMap, LinearMap.liftBaseChange_tmul, one_smul]
  refine Eq.trans ?_
    (congrArg (transport M.obj (evalArrow q)) ((pointOverEquiv M q.ring).apply_symm_apply _).symm)
  refine Eq.trans ?_ (transport_comp M.obj (conjArrow w.conj) (evalArrow q) v)
  refine congrArg (fun f ↦ transport M.obj f v) (fromPoint_ext ?_)
  have h : scalars q.ring ≫ (evalArrow q).ringHom = 𝟙 q.ring := by
    ext r
    simp [evalArrow]
  simp only [comp_conj, conjArrow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h]
  simp [evalArrow]

theorem counitMap_fiberMap {p q : CharacterStackPoint (affineGroupPoints k O) Γ} (f : p ⟶ q)
    (x : Fiber (ofSheaf M) p) :
    counitMap M q (fiberMap (ofSheaf M) f x) = transport M.obj f (counitMap M p x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [Submodule.Quotient.mk_add, map_add, hx, hy]
  | tmul r v =>
    rw [show r ⊗ₜ[k] v = r • ((1 : p.ring) ⊗ₜ[k] v) by simp [TensorProduct.smul_tmul'],
      Submodule.Quotient.mk_smul, map_smulₛₗ, map_smul, map_smul, transport_smul, fiberMap_mk,
      counitMap_mk, one_smul, ← transport_comp, transport_fromPoint]
    simp [repMap, fromUniversal]

/-- A sheaf is the sheaf of its equivariant module. -/
def counitIso : (toSheaf k O Γ).obj (ofSheaf M) ≅ M :=
  (isQuasicoherentOnCharacterStack (affineGroupPoints k O) Γ).isoMk
    (PresheafOfModules.isoMk
      (fun X ↦ (LinearEquiv.ofBijective (counitMap M X.unop.unop)
        (counitMap_bijective M X.unop.unop)).toModuleIso)
      fun X Y f ↦ by
        ext x
        exact counitMap_fiberMap M f.unop.unop x)

instance : (toSheaf k O Γ).EssSurj where
  mem_essImage M := ⟨ofSheaf M, ⟨counitIso M⟩⟩

instance : (toSheaf k O Γ).IsEquivalence where

variable (k O Γ)

/-- Quasi-coherent sheaves on the character stack are the equivariant modules over the algebra of
homomorphisms. -/
def equivalenceQCoh :
    EquivariantModule k O Γ ≌ CharacterStackQCoh (affineGroupPoints k O) Γ :=
  (toSheaf k O Γ).asEquivalence

end FromSheaf

end EquivariantModule

end Canon

end
