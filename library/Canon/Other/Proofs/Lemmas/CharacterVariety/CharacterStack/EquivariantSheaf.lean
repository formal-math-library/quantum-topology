import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantModules
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.Points
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The sheaf of an equivariant module

An equivariant module over the algebra of homomorphisms gives at each point of the character stack
its tensor product over that algebra, a quasi-coherent sheaf, and this is fully faithful.
-/

noncomputable section

open CategoryTheory Opposite TensorProduct WithConv

namespace Canon

universe u

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {Γ : Type u} [Group Γ]

open CharacterStackPoint HomAlgebra

namespace EquivariantModule

section ToSheaf

variable (V W : EquivariantModule k O Γ) (p q : CharacterStackPoint (affineGroupPoints k O) Γ)

/-- The relations that tensor over the algebra of homomorphisms at a point. -/
def relations : Submodule p.ring (p.ring ⊗[k] V.rep.module) :=
  Submodule.span p.ring (Set.range fun x : HomAlgebra k O Γ × V.rep.module ↦
    HomAlgebra.lift p.hom x.1 ⊗ₜ[k] x.2 - 1 ⊗ₜ[k] V.smul x.1 x.2)

theorem action_sub_eval_mem (z : p.ring ⊗[k] HomAlgebra k O Γ) (y : p.ring ⊗[k] V.rep.module) :
    baseChangeAction V.smul p.ring z y - HomAlgebra.eval p.hom z • y ∈ relations V p := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, add_smul]
    rw [add_sub_add_comm]
    exact add_mem ha hb
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, smul_add]
      rw [add_sub_add_comm]
      exact add_mem hx hy
    | tmul s v =>
      have h : baseChangeAction V.smul p.ring (r ⊗ₜ a) (s ⊗ₜ v) -
          HomAlgebra.eval p.hom (r ⊗ₜ a) • (s ⊗ₜ v) =
            -((r * s) • (HomAlgebra.lift p.hom a ⊗ₜ[k] v - 1 ⊗ₜ[k] V.smul a v)) := by
        simp only [baseChangeAction_tmul, LinearMap.baseChange_tmul, eval_tmul, smul_sub,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, neg_sub]
        rw [show r * HomAlgebra.lift p.hom a * s = r * s * HomAlgebra.lift p.hom a by ring]
      rw [h]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, v), rfl⟩))

/-- The module of the sheaf at a point. -/
abbrev Fiber : Type u :=
  (p.ring ⊗[k] V.rep.module) ⧸ relations V p

theorem mk_lift_tmul (a : HomAlgebra k O Γ) (v : V.rep.module) :
    (Submodule.Quotient.mk (HomAlgebra.lift p.hom a ⊗ₜ[k] v) : Fiber V p) =
      Submodule.Quotient.mk (1 ⊗ₜ[k] V.smul a v) :=
  (Submodule.Quotient.eq (relations V p)).2 (Submodule.subset_span ⟨(a, v), rfl⟩)

/-- Maps out of the module at a point are given by actions of its algebra that agree with that of
the algebra of homomorphisms along a linear map. -/
def ofFiber {N : Type u} [AddCommGroup N] [Module k N] (L : p.ring →ₗ[k] N →ₗ[k] N)
    (j : V.rep.module →ₗ[k] N) (hmul : ∀ r s x, L (r * s) x = L r (L s x))
    (hj : ∀ a v, L (HomAlgebra.lift p.hom a) (j v) = L 1 (j (V.smul a v))) :
    Fiber V p →+ N :=
  let f := TensorProduct.lift (L.compl₂ j)
  have hf : ∀ (r : p.ring) (x : p.ring ⊗[k] V.rep.module), f (r • x) = L r (f x) := fun r x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul s v => simp [f, TensorProduct.smul_tmul', hmul]
  QuotientAddGroup.lift (relations V p).toAddSubgroup f.toAddMonoidHom fun x hx ↦ by
    change x ∈ relations V p at hx
    change f x = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, v⟩, rfl⟩ := hx
      simp [f, hj]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hf, hx]

theorem ofFiber_mk {N : Type u} [AddCommGroup N] [Module k N] (L : p.ring →ₗ[k] N →ₗ[k] N)
    (j : V.rep.module →ₗ[k] N) (hmul : ∀ r s x, L (r * s) x = L r (L s x))
    (hj : ∀ a v, L (HomAlgebra.lift p.hom a) (j v) = L 1 (j (V.smul a v)))
    (r : p.ring) (v : V.rep.module) :
    ofFiber V p L j hmul hj (Submodule.Quotient.mk (r ⊗ₜ v)) = L r (j v) :=
  rfl

variable {p q}

/-- The transition of the sheaf of the underlying representation, semilinear. -/
def repMapLinear (f : p ⟶ q) :
    p.ring ⊗[k] V.rep.module →ₛₗ[(f.ringHom.hom : p.ring →+* q.ring)] q.ring ⊗[k] V.rep.module where
  toFun := repMap V.rep f
  map_add' x y := by simp [repMap]
  map_smul' r x := repMap_smul V.rep f r x

theorem repMapLinear_apply (f : p ⟶ q) (x : p.ring ⊗[k] V.rep.module) :
    repMapLinear V f x = repMap V.rep f x :=
  rfl

theorem eval_conjMap_hom (f : p ⟶ q) (a : HomAlgebra k O Γ) :
    HomAlgebra.eval q.hom (conjMap f.conj a) = f.ringHom.hom (HomAlgebra.lift p.hom a) := by
  have h := eval_conjMap (𝟙 q.ring) f.conj q.hom
    (((affineGroupPoints k O).map f.ringHom).hom.comp p.hom) (fun γ ↦ by
      simpa using f.conj_hom γ) a
  rw [lift_map] at h
  simpa [Algebra.TensorProduct.map_id] using h

theorem relations_le_comap (f : p ⟶ q) :
    relations V p ≤ (relations V q).comap (repMapLinear V f) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨a, v⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
  have h₁ : repMapLinear V f (HomAlgebra.lift p.hom a ⊗ₜ[k] v) =
      f.ringHom.hom (HomAlgebra.lift p.hom a) • V.rep.action q.ring f.conj (1 ⊗ₜ v) := by
    rw [show HomAlgebra.lift p.hom a ⊗ₜ[k] v = HomAlgebra.lift p.hom a • ((1 : p.ring) ⊗ₜ[k] v) by
      simp [TensorProduct.smul_tmul'], map_smulₛₗ]
    simp [repMapLinear_apply, repMap]
  have h₂ : repMapLinear V f (1 ⊗ₜ[k] V.smul a v) =
      baseChangeAction V.smul q.ring (conjMap f.conj a)
        (V.rep.action q.ring f.conj (1 ⊗ₜ v)) := by
    rw [← V.equivariant]
    simp [repMapLinear_apply, repMap]
  rw [h₁, h₂, ← eval_conjMap_hom f, ← neg_sub]
  exact neg_mem (action_sub_eval_mem V q _ _)

/-- The transition map of the sheaf. -/
def fiberMap (f : p ⟶ q) : Fiber V p →ₛₗ[(f.ringHom.hom : p.ring →+* q.ring)] Fiber V q :=
  Submodule.mapQ _ _ (repMapLinear V f) (relations_le_comap V f)

theorem fiberMap_mk (f : p ⟶ q) (x : p.ring ⊗[k] V.rep.module) :
    fiberMap V f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (repMap V.rep f x) :=
  rfl

/-- The presheaf of an equivariant module. -/
def presheaf : PresheafOfModules.{u} (structurePresheaf (affineGroupPoints k O) Γ) where
  obj X := ModuleCat.of X.unop.unop.ring (Fiber V X.unop.unop)
  map {X Y} f := ModuleCat.semilinearMapAddEquiv f.unop.unop.ringHom.hom.toRingHom
    (ModuleCat.of X.unop.unop.ring (Fiber V X.unop.unop))
    (ModuleCat.of Y.unop.unop.ring (Fiber V Y.unop.unop)) (fiberMap V f.unop.unop)
  map_id X := by
    ext x
    exact (fiberMap_mk V _ x).trans (congrArg _ (repMap_id V.rep X.unop.unop x))
  map_comp f g := by
    ext x
    exact (fiberMap_mk V _ x).trans (congrArg _ (repMap_comp V.rep f.unop.unop g.unop.unop x))

/-- The presheaf of an equivariant module is quasi-coherent. -/
theorem isQuasicoherent_presheaf :
    isQuasicoherentOnCharacterStack (affineGroupPoints k O) Γ (presheaf V) := by
  intro p q f
  let φ : p.ring →+* q.ring := f.ringHom.hom.toRingHom
  let : Algebra p.ring q.ring := φ.toAlgebra
  have : IsScalarTower k p.ring q.ring :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.ringHom.hom.commutes c).symm
  let mkp : V.rep.module →ₗ[k] q.ring ⊗[p.ring] Fiber V p :=
    ((TensorProduct.mk p.ring q.ring (Fiber V p) 1).restrictScalars k) ∘ₗ
      ((relations V p).mkQ.restrictScalars k) ∘ₗ TensorProduct.mk k p.ring V.rep.module 1
  let Φ : q.ring ⊗[k] V.rep.module →ₗ[q.ring] q.ring ⊗[p.ring] Fiber V p :=
    mkp.liftBaseChange q.ring
  let ρ' := ((affineGroupPoints k O).map f.ringHom).hom.comp p.hom
  have hΦ : ∀ z y, Φ (baseChangeAction V.smul q.ring z y) = HomAlgebra.eval ρ' z • Φ y := by
    intro z y
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
    | tmul r a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      | tmul s v =>
        have h₁ : mkp (V.smul a v) = φ (HomAlgebra.lift p.hom a) • mkp v := by
          have e : (Submodule.Quotient.mk ((1 : p.ring) ⊗ₜ[k] V.smul a v) : Fiber V p) =
              HomAlgebra.lift p.hom a • Submodule.Quotient.mk ((1 : p.ring) ⊗ₜ[k] v) := by
            rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            exact (mk_lift_tmul V p a v).symm
          change (1 : q.ring) ⊗ₜ[p.ring] (Submodule.Quotient.mk (1 ⊗ₜ[k] V.smul a v) : Fiber V p) =
            φ (HomAlgebra.lift p.hom a) • ((1 : q.ring) ⊗ₜ[p.ring] _)
          rw [e, TensorProduct.tmul_smul]
          exact (algebraMap_smul q.ring (HomAlgebra.lift p.hom a) _).symm
        simp only [baseChangeAction_tmul, LinearMap.baseChange_tmul, map_smul, eval_tmul, Φ,
          LinearMap.liftBaseChange_tmul, h₁, ρ', lift_map, AlgHom.comp_apply]
        simp only [smul_smul]
        congr 1
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
  let Ψ : q.ring ⊗[k] V.rep.module →ₗ[q.ring] q.ring ⊗[p.ring] Fiber V p :=
    Φ ∘ₗ (V.rep.action q.ring f.conj⁻¹).toLinearMap
  have hΨ : relations V q ≤ LinearMap.ker Ψ := by
    rw [relations, Submodule.span_le]
    rintro _ ⟨⟨a, v⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    have h : HomAlgebra.lift q.hom a ⊗ₜ[k] v = HomAlgebra.lift q.hom a • ((1 : q.ring) ⊗ₜ[k] v) :=
        by
      simp [TensorProduct.smul_tmul']
    rw [h, map_smul]
    change HomAlgebra.lift q.hom a • Φ _ = Φ (V.rep.action q.ring f.conj⁻¹ (1 ⊗ₜ V.smul a v))
    rw [V.equivariant, hΦ]
    congr 1
    have h := eval_conjMap (𝟙 q.ring) f.conj⁻¹ ρ' q.hom (fun γ ↦ by
      rw [← f.conj_hom γ]
      simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, ρ',
        MonoidHom.comp_apply]
      group) a
    simpa [Algebra.TensorProduct.map_id] using h.symm
  let inv := (relations V q).liftQ Ψ hΨ
  let T := ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv
    (ModuleCat.of p.ring (Fiber V p)) (ModuleCat.of q.ring (Fiber V q))).symm
      ((presheaf V).map f.op.op)
  let T' : q.ring ⊗[p.ring] Fiber V p → Fiber V q := fun z ↦ T z
  have hT : ∀ (s : q.ring) (x : Fiber V p), T' (s ⊗ₜ[p.ring] x) = s • fiberMap V f x :=
    fun _ _ ↦ rfl
  have hT₀ : T' 0 = 0 := map_zero T.hom
  have hT₁ : ∀ a b, T' (a + b) = T' a + T' b := map_add T.hom
  have h₁ : ∀ z, inv (T' z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [hT₀, map_zero]
    | add a b ha hb => rw [hT₁, map_add, ha, hb]
    | tmul s x =>
      rw [hT, map_smul]
      induction x using Submodule.Quotient.induction_on with | H y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [Submodule.Quotient.mk_add, map_add, smul_add, tmul_add, ha, hb]
      | tmul r v =>
        rw [show r ⊗ₜ[k] v = r • ((1 : p.ring) ⊗ₜ[k] v) by simp [TensorProduct.smul_tmul'],
          Submodule.Quotient.mk_smul, map_smulₛₗ, map_smul, TensorProduct.tmul_smul,
          ← algebraMap_smul q.ring r (s ⊗ₜ[p.ring] _), fiberMap_mk]
        rw [Submodule.liftQ_apply]
        simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, repMap]
        rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        simp [Φ, mkp, TensorProduct.smul_tmul', φ, RingHom.algebraMap_toAlgebra, mul_comm]
  have h₂ : ∀ y, T' (inv y) = y := by
    have h : ∀ x, T' (Φ x) = Submodule.Quotient.mk (V.rep.action q.ring f.conj x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp [hT₀]
      | add a b ha hb => rw [map_add, hT₁, ha, hb, map_add, Submodule.Quotient.mk_add]
      | tmul s v =>
        have e : Φ (s ⊗ₜ v) = s ⊗ₜ[p.ring] (Submodule.Quotient.mk (1 ⊗ₜ v) : Fiber V p) := by
          simp [Φ, mkp, TensorProduct.smul_tmul']
        rw [e, hT, fiberMap_mk, ← Submodule.Quotient.mk_smul]
        simp [repMap, ← map_smul, TensorProduct.smul_tmul']
    intro y
    induction y using Submodule.Quotient.induction_on with | H y =>
    refine (h _).trans ?_
    simp
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

variable {V W}

/-- A map of equivariant modules on the modules at a point. -/
def fiberHom (h : V ⟶ W) (p : CharacterStackPoint (affineGroupPoints k O) Γ) :
    Fiber V p →ₗ[p.ring] Fiber W p :=
  Submodule.mapQ _ _ (h.hom.hom.baseChange p.ring) <| by
    rw [relations, Submodule.span_le]
    rintro _ ⟨⟨a, v⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, h.map_smul]
    exact Submodule.subset_span ⟨(a, h.hom.hom v), rfl⟩

theorem fiberHom_mk (h : V ⟶ W) (p : CharacterStackPoint (affineGroupPoints k O) Γ)
    (x : p.ring ⊗[k] V.rep.module) :
    fiberHom h p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (h.hom.hom.baseChange p.ring x) :=
  rfl

theorem fiberHom_fiberMap (h : V ⟶ W) {p q : CharacterStackPoint (affineGroupPoints k O) Γ}
    (f : p ⟶ q) (x : Fiber V p) :
    fiberHom h q (fiberMap V f x) = fiberMap W f (fiberHom h p x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [fiberMap_mk, fiberHom_mk, fiberHom_mk, fiberMap_mk, repMap_baseChange]

theorem fiberHom_id (p : CharacterStackPoint (affineGroupPoints k O) Γ) :
    fiberHom (𝟙 V) p = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y ↦ ?_)
  simp [fiberHom, LinearMap.baseChange_id]

theorem fiberHom_comp {U : EquivariantModule k O Γ} (g : U ⟶ V) (h : V ⟶ W)
    (p : CharacterStackPoint (affineGroupPoints k O) Γ) :
    fiberHom (g ≫ h) p = fiberHom h p ∘ₗ fiberHom g p := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y ↦ ?_)
  simp [fiberHom, LinearMap.baseChange_comp]

variable (k O Γ)

/-- The sheaf of an equivariant module. -/
def toSheaf : EquivariantModule k O Γ ⥤ CharacterStackQCoh (affineGroupPoints k O) Γ where
  obj V := ⟨presheaf V, isQuasicoherent_presheaf V⟩
  map {V W} h := ⟨{
    app := fun X ↦ ModuleCat.ofHom (X := Fiber V X.unop.unop) (Y := Fiber W X.unop.unop)
      (fiberHom h X.unop.unop)
    naturality := fun {_ _} f ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ fiberHom_fiberMap h f.unop.unop x) }⟩
  map_id _ := qcoh_hom_ext fun X ↦ ModuleCat.hom_ext (fiberHom_id X.unop.unop)
  map_comp g h := qcoh_hom_ext fun X ↦ ModuleCat.hom_ext (fiberHom_comp g h X.unop.unop)

variable {k O Γ}

/-- The module at the universal point, mapped back to the equivariant module. -/
def ofUniversalFiber (V : EquivariantModule k O Γ) :
    Fiber V (point k O Γ) →+ V.rep.module :=
  ofFiber V (point k O Γ) V.smul.toLinearMap LinearMap.id (fun r s x ↦ by simp) fun a v ↦ by
    simp [lift_universal]

theorem ofUniversalFiber_mk (V : EquivariantModule k O Γ) (a : HomAlgebra k O Γ)
    (v : V.rep.module) :
    ofUniversalFiber V (Submodule.Quotient.mk (a ⊗ₜ v)) = V.smul a v :=
  rfl

theorem ofUniversalFiber_one_tmul (V : EquivariantModule k O Γ) (v : V.rep.module) :
    ofUniversalFiber V (Submodule.Quotient.mk (1 ⊗ₜ v)) = v :=
  (ofUniversalFiber_mk V 1 v).trans (by simp)

theorem mk_tmul_eq (V : EquivariantModule k O Γ) (a : HomAlgebra k O Γ) (v : V.rep.module) :
    (Submodule.Quotient.mk (a ⊗ₜ[k] v) : Fiber V (point k O Γ)) =
      Submodule.Quotient.mk (1 ⊗ₜ[k] V.smul a v) := by
  simpa [lift_universal] using mk_lift_tmul V (point k O Γ) a v

theorem one_tmul_ofUniversalFiber (V : EquivariantModule k O Γ) (x : Fiber V (point k O Γ)) :
    Submodule.Quotient.mk (1 ⊗ₜ ofUniversalFiber V x) = x := by
  induction x using Submodule.Quotient.induction_on with | H y =>
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [Submodule.Quotient.mk_add, map_add, tmul_add, ha, hb]
  | tmul a v => exact ((mk_tmul_eq V a v).trans (by rw [ofUniversalFiber_mk])).symm

/-- The module of the sheaf at an extended universal point, mapped back to the extended module. -/
def ofPointOverFiber (V : EquivariantModule k O Γ) (R : CommAlgCat.{u} k) :
    Fiber V (pointOver R) →+ R ⊗[k] V.rep.module :=
  ofFiber V (pointOver R)
    ((LinearMap.restrictScalarsₗ k R (R ⊗[k] V.rep.module) (R ⊗[k] V.rep.module) k) ∘ₗ
      ((baseChangeAction V.smul R).restrictScalars k).toLinearMap)
    (TensorProduct.mk k R V.rep.module 1) (fun r s x ↦ by simp) fun a v ↦ by
      rw [lift_pointOver]
      simp

theorem ofPointOverFiber_rTensor (V : EquivariantModule k O Γ) (R : CommAlgCat.{u} k)
    (x : R ⊗[k] V.rep.module) :
    ofPointOverFiber V R
      (Submodule.Quotient.mk ((scalars R).hom.toLinearMap.rTensor V.rep.module x)) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Submodule.Quotient.mk_add, ha, hb]
  | tmul r v =>
    rw [LinearMap.rTensor_tmul]
    refine (ofFiber_mk ..).trans ?_
    simp [TensorProduct.smul_tmul']

theorem fiberMap_fromUniversal (V : EquivariantModule k O Γ)
    (p : CharacterStackPoint (affineGroupPoints k O) Γ) (v : V.rep.module) :
    fiberMap V (fromUniversal p) (Submodule.Quotient.mk (1 ⊗ₜ v)) =
      Submodule.Quotient.mk (1 ⊗ₜ v) := by
  rw [fiberMap_mk]
  simp [repMap, fromUniversal]

instance : (toSheaf k O Γ).Faithful where
  map_injective {V W f g} h := by
    refine hom_ext (LinearMap.ext fun v ↦ ?_)
    have e : fiberHom f (point k O Γ) (Submodule.Quotient.mk (1 ⊗ₜ v)) =
        fiberHom g (point k O Γ) (Submodule.Quotient.mk (1 ⊗ₜ v)) :=
      congrArg (fun h : (toSheaf k O Γ).obj V ⟶ (toSheaf k O Γ).obj W ↦
        (h.hom.app (op (op (point k O Γ)))).hom (Submodule.Quotient.mk (1 ⊗ₜ v))) h
    rw [fiberHom_mk, fiberHom_mk, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at e
    exact (ofUniversalFiber_one_tmul W _).symm.trans
      ((congrArg (ofUniversalFiber W) e).trans (ofUniversalFiber_one_tmul W _))

instance : (toSheaf k O Γ).Full where
  map_surjective {V W} h := by
    let hp (p : CharacterStackPoint (affineGroupPoints k O) Γ) :
        Fiber V p →ₗ[p.ring] Fiber W p := (h.hom.app (op (op p))).hom
    have nat : ∀ {p q} (f : p ⟶ q) x, hp q (fiberMap V f x) = fiberMap W f (hp p x) :=
      fun f x ↦ PresheafOfModules.naturality_apply h.hom f.op.op x
    let f₀ : V.rep.module →ₗ[k] W.rep.module :=
      { toFun := fun v ↦ ofUniversalFiber W (hp _ (Submodule.Quotient.mk (1 ⊗ₜ v)))
        map_add' := fun v w ↦ by simp only [tmul_add, Submodule.Quotient.mk_add, map_add]
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply, TensorProduct.tmul_smul,
            ← algebraMap_smul (HomAlgebra k O Γ) c ((1 : HomAlgebra k O Γ) ⊗ₜ[k] v),
            Submodule.Quotient.mk_smul]
          erw [map_smul]
          generalize hp _ _ = x
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [Submodule.Quotient.mk_add, smul_add, map_add, ha, hb]
          | tmul a w =>
            rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul,
              ofUniversalFiber_mk, ofUniversalFiber_mk]
            simp }
    have hone : ∀ p v, hp p (Submodule.Quotient.mk (1 ⊗ₜ v)) =
        Submodule.Quotient.mk (1 ⊗ₜ f₀ v) := fun p v ↦ by
      rw [← fiberMap_fromUniversal V p v, nat, ← fiberMap_fromUniversal W p (f₀ v)]
      exact congrArg _ (one_tmul_ofUniversalFiber W _).symm
    have hall : ∀ p x, hp p (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (f₀.baseChange p.ring x) := fun p x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [Submodule.Quotient.mk_add, map_add, ha, hb]
      | tmul r v =>
        rw [show r ⊗ₜ[k] v = r • ((1 : p.ring) ⊗ₜ[k] v) by simp [TensorProduct.smul_tmul'],
          Submodule.Quotient.mk_smul, map_smul, hone, map_smul, LinearMap.baseChange_tmul,
          Submodule.Quotient.mk_smul]
    have hsmul : ∀ a v, f₀ (V.smul a v) = W.smul a (f₀ v) := fun a v ↦ by
      have e := hall (point k O Γ) (a ⊗ₜ v)
      rw [mk_tmul_eq, hone, LinearMap.baseChange_tmul] at e
      exact (ofUniversalFiber_one_tmul W _).symm.trans
        ((congrArg (ofUniversalFiber W) e).trans (ofUniversalFiber_mk W a _))
    have hcomm : ∀ (R : CommAlgCat.{u} k) (g : (affineGroupPoints k O).obj R)
        (x : R ⊗[k] V.rep.module),
        f₀.lTensor R (V.rep.action R g x) = W.rep.action R g (f₀.lTensor R x) := fun R g x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul r v =>
        have key : ∀ (U : EquivariantModule k O Γ) (w : U.rep.module),
            fiberMap U (conjArrow g) (Submodule.Quotient.mk (1 ⊗ₜ w)) = Submodule.Quotient.mk
              ((scalars R).hom.toLinearMap.rTensor U.rep.module (U.rep.action R g (1 ⊗ₜ w))) := by
          intro U w
          rw [fiberMap_mk, U.rep.natural]
          simp [repMap, conjArrow]
          rfl
        have e := nat (conjArrow g) (Submodule.Quotient.mk (1 ⊗ₜ v))
        rw [hone, key, key, hall] at e
        replace e := congrArg (ofPointOverFiber W R) e
        rw [LinearMap.baseChange_eq_ltensor, ← LinearMap.comp_apply,
          LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
          ofPointOverFiber_rTensor, ofPointOverFiber_rTensor] at e
        rw [show r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) by simp [TensorProduct.smul_tmul']]
        have hs : ∀ y : R ⊗[k] V.rep.module,
            f₀.lTensor R (r • y) = r • f₀.lTensor R y := fun y ↦ by
          rw [← LinearMap.baseChange_eq_ltensor, map_smul]
        rw [map_smul, hs, hs, map_smul, e, LinearMap.lTensor_tmul]
    refine ⟨⟨⟨f₀, hcomm⟩, hsmul⟩, qcoh_hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (hall X.unop.unop y).symm

end ToSheaf

end EquivariantModule

end Canon

end
