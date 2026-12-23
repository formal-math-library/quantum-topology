import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.CharacterVariety.CharacterStack
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Sheaves of representations on the character stack

An algebraic representation of `G` gives a quasi-coherent sheaf on the character stack of every
group. For the trivial group, where the stack is the classifying stack of `G`, this is an
equivalence: a sheaf is recovered from its module at the point over the base ring, on which the
automorphisms of the points act.
-/

noncomputable section

namespace Canon.CharacterStackPoint

open CategoryTheory Opposite TensorProduct

universe u

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {Γ : Type u} [Group Γ]

/-- The transition map of the sheaf of a representation at a map of points. -/
def repMap (V : AlgebraicRep G) {p q : CharacterStackPoint G Γ} (f : p ⟶ q) :
    p.ring ⊗[k] V.module → q.ring ⊗[k] V.module :=
  fun x ↦ V.action q.ring f.conj (f.ringHom.hom.toLinearMap.rTensor V.module x)

theorem repMap_smul (V : AlgebraicRep G) {p q : CharacterStackPoint G Γ} (f : p ⟶ q) (r : p.ring)
    (x : p.ring ⊗[k] V.module) : repMap V f (r • x) = f.ringHom.hom r • repMap V f x := by
  have h : f.ringHom.hom.toLinearMap.rTensor V.module (r • x) =
      f.ringHom.hom r • f.ringHom.hom.toLinearMap.rTensor V.module x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [TensorProduct.smul_tmul']
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  simp [repMap, h]

theorem repMap_id (V : AlgebraicRep G) (p : CharacterStackPoint G Γ) (x : p.ring ⊗[k] V.module) :
    repMap V (𝟙 p) x = x := by
  simp [repMap]

theorem repMap_comp (V : AlgebraicRep G) {p q r : CharacterStackPoint G Γ} (f : p ⟶ q) (g : q ⟶ r)
    (x : p.ring ⊗[k] V.module) : repMap V (f ≫ g) x = repMap V g (repMap V f x) := by
  have h : (f ≫ g).ringHom.hom.toLinearMap.rTensor V.module x =
      g.ringHom.hom.toLinearMap.rTensor V.module (f.ringHom.hom.toLinearMap.rTensor V.module x) :=
          by
    rw [← LinearMap.rTensor_comp_apply]
    rfl
  show V.action r.ring (g.conj * G.map g.ringHom f.conj) _ = _
  rw [h, map_mul, LinearEquiv.mul_apply, repMap, repMap, V.natural]

/-- The presheaf on the points of the character stack given by a representation of `G`. -/
def repPresheaf (V : AlgebraicRep G) :
    PresheafOfModules.{u} (structurePresheaf G Γ) where
  obj X := ModuleCat.of X.unop.unop.ring (X.unop.unop.ring ⊗[k] V.module)
  map {X Y} f := ModuleCat.semilinearMapAddEquiv f.unop.unop.ringHom.hom.toRingHom
      (ModuleCat.of X.unop.unop.ring (X.unop.unop.ring ⊗[k] V.module))
      (ModuleCat.of Y.unop.unop.ring (Y.unop.unop.ring ⊗[k] V.module))
    { toFun := repMap V f.unop.unop
      map_add' := fun x y ↦ by simp [repMap]
      map_smul' := fun r x ↦ repMap_smul V f.unop.unop r x }
  map_id X := by
    ext x
    exact repMap_id V X.unop.unop x
  map_comp f g := by
    ext x
    exact repMap_comp V f.unop.unop g.unop.unop x

open ModuleCat in
/-- The sheaf of a representation is quasi-coherent. -/
theorem isQuasicoherent_repPresheaf (V : AlgebraicRep G) :
    isQuasicoherentOnCharacterStack G Γ (repPresheaf V) := by
  intro p q f
  let φ : p.ring →+* q.ring := f.ringHom.hom.toRingHom
  let : Algebra p.ring q.ring := φ.toAlgebra
  have : IsScalarTower k p.ring q.ring :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.ringHom.hom.commutes c).symm
  let e := (AlgebraTensorModule.cancelBaseChange k p.ring q.ring q.ring V.module).trans
    (V.action q.ring f.conj)
  rw [ConcreteCategory.isIso_iff_bijective]
  let T := ((extendRestrictScalarsAdj φ).homEquiv
    (ModuleCat.of p.ring (p.ring ⊗[k] V.module))
    (ModuleCat.of q.ring (q.ring ⊗[k] V.module))).symm ((repPresheaf V).map f.op.op)
  suffices H : ∀ z : q.ring ⊗[p.ring] (p.ring ⊗[k] V.module), T z = e z from
    ⟨fun a b h ↦ e.injective ((H a).symm.trans (h.trans (H b))),
      fun y ↦ ⟨e.symm y, (H _).trans (e.apply_symm_apply y)⟩⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero T.hom).trans (map_zero e).symm
  | add a b ha hb =>
    exact (map_add T.hom a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add e a b).symm)
  | tmul s x =>
    show s • repMap V f x = e (s ⊗ₜ x)
    induction x using TensorProduct.induction_on with
    | zero => simp [repMap]
    | add a b ha hb => simp only [tmul_add, map_add, ← ha, ← hb, repMap, smul_add]
    | tmul a v =>
      simp [e, repMap, AlgebraTensorModule.cancelBaseChange_tmul, ← map_smul,
        TensorProduct.smul_tmul', RingHom.algebraMap_toAlgebra, φ, Algebra.smul_def, mul_comm]

/-- When the transpose of `m` is an isomorphism, semilinear maps out of its source extend uniquely
to linear maps out of its target; so it is along every map of points for a quasi-coherent sheaf. -/
theorem existsUnique_extension {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    {A : ModuleCat.{u} R} {B : ModuleCat.{u} S} (m : A ⟶ (ModuleCat.restrictScalars φ).obj B)
    (hm : IsIso (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv A B).symm m))
    {N : Type u} [AddCommGroup N] [Module S N] (g : A →ₛₗ[φ] N) :
    ∃! h : B →ₗ[S] N, ∀ x : A, h (m x) = g x := by
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let T := (adj.homEquiv A B).symm m
  let g' := ModuleCat.semilinearMapAddEquiv φ A (ModuleCat.of S N) g
  have key : ∀ h : B ⟶ ModuleCat.of S N,
      (adj.homEquiv _ _).symm (m ≫ (ModuleCat.restrictScalars φ).map h) = T ≫ h := fun h ↦
    adj.homEquiv_naturality_right_symm _ _
  have : IsIso T := hm
  refine ⟨(inv T ≫ (adj.homEquiv _ _).symm g').hom, fun x ↦ ?_, fun h hh ↦ ?_⟩
  · have h := key (inv T ≫ (adj.homEquiv _ _).symm g')
    rw [IsIso.hom_inv_id_assoc] at h
    exact ConcreteCategory.congr_hom ((adj.homEquiv _ _).symm.injective h) x
  · have h' : m ≫ (ModuleCat.restrictScalars φ).map (ModuleCat.ofHom h) = g' := by
      ext x
      exact hh x
    rw [← h', key, IsIso.inv_hom_id_assoc]
    rfl

/-! ### Sheaves on the stack of homomorphisms out of the trivial group -/

/-- A map of representations commutes with the transition maps of their sheaves. -/
theorem repMap_baseChange {V W : AlgebraicRep G} (h : V ⟶ W) {p q : CharacterStackPoint G Γ}
    (f : p ⟶ q) (x : p.ring ⊗[k] V.module) :
    h.hom.baseChange q.ring (repMap V f x) = repMap W f (h.hom.baseChange p.ring x) := by
  rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor, repMap, repMap, h.comm,
    ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply]

/-- Maps of sheaves on the stack are equal when their components are. -/
theorem qcoh_hom_ext {M N : CharacterStackQCoh G Γ} {f g : M ⟶ N}
    (h : ∀ X, f.hom.app X = g.hom.app X) : f = g :=
  InducedCategory.hom_ext (PresheafOfModules.hom_ext h)

variable (Γ) in
/-- The sheaf of a representation, as a functor. -/
def repSheaf : AlgebraicRep G ⥤ CharacterStackQCoh G Γ where
  obj V := ⟨repPresheaf V, isQuasicoherent_repPresheaf V⟩
  map {V W} h := ⟨{
    app := fun X ↦ ModuleCat.ofHom (X := X.unop.unop.ring ⊗[k] V.module)
      (Y := X.unop.unop.ring ⊗[k] W.module) (h.hom.baseChange X.unop.unop.ring)
    naturality := fun {X Y} f ↦ by
      ext x
      exact repMap_baseChange h f.unop.unop x }⟩
  map_id V := by
    refine qcoh_hom_ext fun X ↦ ModuleCat.hom_ext ?_
    exact LinearMap.baseChange_id
  map_comp f g := by
    refine qcoh_hom_ext fun X ↦ ModuleCat.hom_ext ?_
    exact LinearMap.baseChange_comp _ _

/-- The module of a presheaf at a point. -/
def Stalk (M : PresheafOfModules.{u} (structurePresheaf G Γ)) (p : CharacterStackPoint G Γ) :
    Type u :=
  M.obj (op (op p))

section Stalk

variable (M : PresheafOfModules.{u} (structurePresheaf G Γ))

instance (p : CharacterStackPoint G Γ) : AddCommGroup (Stalk M p) :=
  inferInstanceAs (AddCommGroup (M.obj (op (op p))))

instance stalkModule (p : CharacterStackPoint G Γ) : Module p.ring (Stalk M p) :=
  inferInstanceAs (Module ((structurePresheaf G Γ).obj (op (op p))) (M.obj (op (op p))))

instance (p : CharacterStackPoint G Γ) : Module k (Stalk M p) :=
  Module.compHom _ (algebraMap k p.ring)

instance stalkTower (p : CharacterStackPoint G Γ) : IsScalarTower k p.ring (Stalk M p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The underlying function of a transition map. -/
def transition {p q : CharacterStackPoint G Γ} (f : p ⟶ q) (x : Stalk M p) : Stalk M q :=
  M.map f.op.op x

theorem transition_smul {p q : CharacterStackPoint G Γ} (f : p ⟶ q) (r : p.ring) (x : Stalk M p) :
    transition M f (r • x) = f.ringHom.hom r • transition M f x :=
  M.map_smul f.op.op r x

/-- The transition map at a map of points, linear over the base ring. -/
def transport {p q : CharacterStackPoint G Γ} (f : p ⟶ q) :
    Stalk M p →ₗ[k] Stalk M q where
  toFun := transition M f
  map_add' x y := map_add (M.map f.op.op).hom x y
  map_smul' c x := by
    change transition M f (algebraMap k p.ring c • x) =
      algebraMap k q.ring c • transition M f x
    rw [transition_smul, AlgHom.commutes]

theorem transport_smul {p q : CharacterStackPoint G Γ} (f : p ⟶ q) (r : p.ring) (x : Stalk M p) :
    transport M f (r • x) = f.ringHom.hom r • transport M f x :=
  transition_smul M f r x

theorem transport_comp {p q r : CharacterStackPoint G Γ} (f : p ⟶ q) (g : q ⟶ r) (x : Stalk M p) :
    transport M (f ≫ g) x = transport M g (transport M f x) :=
  M.map_comp_apply f.op.op g.op.op x

theorem transport_id (p : CharacterStackPoint G Γ) (x : Stalk M p) :
    transport M (𝟙 p) x = x := by
  change M.map (𝟙 (op (op p))) x = x
  rw [M.map_id]
  rfl

end Stalk

section Trivial

/-- The point over an algebra of the stack for the trivial group. -/
abbrev trivialPoint (R : CommAlgCat.{u} k) : CharacterStackPoint G PUnit.{u + 1} :=
  ⟨R, 1⟩

/-- The map of points over a map of algebras with a given conjugating element. -/
def pointHom {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : G.obj S) :
    trivialPoint (G := G) R ⟶ trivialPoint S :=
  ⟨f, g, fun _ ↦ by simp⟩

theorem pointHom_comp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (f' : S ⟶ T) (g : G.obj S)
    (g' : G.obj T) :
    pointHom f g ≫ pointHom f' g' = pointHom (f ≫ f') (g' * G.map f' g) :=
  rfl

/-- The map from the point over the base ring. -/
def fromBase (R : CommAlgCat.{u} k) :
    trivialPoint (G := G) (CommAlgCat.of k k) ⟶ trivialPoint R :=
  pointHom (CommAlgCat.ofHom (Algebra.ofId k R)) 1

instance (M : PresheafOfModules.{u} (structurePresheaf G PUnit.{u + 1})) (R : CommAlgCat.{u} k) :
    Module R (Stalk M (trivialPoint R)) :=
  stalkModule M (trivialPoint R)

instance (M : PresheafOfModules.{u} (structurePresheaf G PUnit.{u + 1})) (R : CommAlgCat.{u} k) :
    IsScalarTower k R (Stalk M (trivialPoint R)) :=
  stalkTower M (trivialPoint R)

theorem ringHom_base {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k k ⟶ R) : f = g :=
  CommAlgCat.hom_ext (Subsingleton.elim (f.hom : k →ₐ[k] R) g.hom)

variable (M : CharacterStackQCoh G PUnit.{u + 1})

/-- The module at the point over the base ring. -/
abbrev fibre : ModuleCat.{u} k :=
  ModuleCat.of k (Stalk M.obj (trivialPoint (CommAlgCat.of k k)))

/-- The extension of the fibre to an algebra, mapped to the module at its point. -/
def fromFibre (R : CommAlgCat.{u} k) :
    R ⊗[k] fibre M →ₗ[R] Stalk M.obj (trivialPoint R) :=
  (transport M.obj (fromBase R)).liftBaseChange R

theorem fromFibre_one_tmul (R : CommAlgCat.{u} k) (v : fibre M) :
    fromFibre M R (1 ⊗ₜ v) = transport M.obj (fromBase R) v := by
  simp [fromFibre]

theorem fromFibre_tmul (R : CommAlgCat.{u} k) (a : R) (v : fibre M) :
    fromFibre M R (a ⊗ₜ v) = a • transport M.obj (fromBase R) v := by
  simp [fromFibre]

theorem fromFibre_bijective (R : CommAlgCat.{u} k) : Function.Bijective (fromFibre M R) := by
  let e := fromBase (G := G) R
  let φ : k →+* R := e.ringHom.hom.toRingHom
  let A : ModuleCat.{u} k := M.obj.obj (op (op (trivialPoint (CommAlgCat.of k k))))
  let g : A →ₛₗ[φ] R ⊗[k] fibre M :=
    { toFun := fun v ↦ (1 : R) ⊗ₜ[k] (v : fibre M)
      map_add' := fun v w ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun c v ↦ by
        change (1 : R) ⊗ₜ[k] (c • (v : fibre M)) = algebraMap k R c • ((1 : R) ⊗ₜ[k] (v : fibre M))
        rw [TensorProduct.tmul_smul, algebraMap_smul] }
  let g' : A →ₛₗ[φ] Stalk M.obj (trivialPoint R) :=
    { toFun := fun v ↦ transport M.obj e v
      map_add' := map_add _
      map_smul' := fun c v ↦ transport_smul M.obj e c v }
  obtain ⟨h, hh, -⟩ := existsUnique_extension (φ := φ)
    (B := M.obj.obj (op (op (trivialPoint R)))) (M.obj.map e.op.op) (M.property e) g
  obtain ⟨u₀, -, hu⟩ := existsUnique_extension (φ := φ)
    (B := M.obj.obj (op (op (trivialPoint R)))) (M.obj.map e.op.op) (M.property e) g'
  let h' : Stalk M.obj (trivialPoint R) →ₗ[R] R ⊗[k] fibre M := h
  have h₁ : ∀ x, h' (fromFibre M R x) = x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul,
        fromFibre_one_tmul]
      exact congrArg (a • ·) (hh v)
  have h₂ : ∀ y, fromFibre M R (h' y) = y := by
    have e₁ := hu ((fromFibre M R) ∘ₗ h') fun v ↦
      (congrArg (fromFibre M R) (hh v)).trans (fromFibre_one_tmul M R v)
    let i : Stalk M.obj (trivialPoint R) →ₗ[R] Stalk M.obj (trivialPoint R) := LinearMap.id
    have e₂ := hu i fun _ ↦ rfl
    intro y
    exact DFunLike.congr_fun (e₁.trans e₂.symm) y
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

/-- The isomorphism of the extended fibre with the module at the point of an algebra. -/
def fibreEquiv (R : CommAlgCat.{u} k) :
    R ⊗[k] fibre M ≃ₗ[R] Stalk M.obj (trivialPoint R) :=
  LinearEquiv.ofBijective (fromFibre M R) (fromFibre_bijective M R)

theorem fibreEquiv_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : R ⊗[k] fibre M) :
    fibreEquiv M S (f.hom.toLinearMap.rTensor (fibre M) x) =
      transport M.obj (pointHom f 1) (fibreEquiv M R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    have he : fromBase (G := G) R ≫ pointHom f 1 = fromBase S :=
      Hom.ext (ringHom_base _ _) (by simp [fromBase, pointHom])
    change fromFibre M S (f.hom a ⊗ₜ v) = transport M.obj (pointHom f 1) (fromFibre M R (a ⊗ₜ v))
    rw [fromFibre_tmul, fromFibre_tmul, ← he, transport_comp, transport_smul]
    rfl

/-- The transition map of a point with itself by a group element. -/
def pointAction (R : CommAlgCat.{u} k) (g : G.obj R) :
    Stalk M.obj (trivialPoint R) →ₗ[R] Stalk M.obj (trivialPoint R) :=
  { transport M.obj (pointHom (𝟙 R) g) with
    map_smul' := fun r x ↦ transport_smul M.obj (pointHom (𝟙 R) g) r x }

theorem pointAction_mul (R : CommAlgCat.{u} k) (g g' : G.obj R) (x : Stalk M.obj (trivialPoint R)) :
    pointAction M R (g * g') x = pointAction M R g (pointAction M R g' x) := by
  change transport M.obj (pointHom (𝟙 R) (g * g')) x =
    transport M.obj (pointHom (𝟙 R) g) (transport M.obj (pointHom (𝟙 R) g') x)
  rw [← transport_comp, pointHom_comp]
  simp

theorem pointAction_one (R : CommAlgCat.{u} k) (x : Stalk M.obj (trivialPoint R)) :
    pointAction M R 1 x = x :=
  transport_id M.obj (trivialPoint R) x

/-- A group element as an automorphism of the module at a point. -/
def pointEquiv (R : CommAlgCat.{u} k) (g : G.obj R) :
    Stalk M.obj (trivialPoint R) ≃ₗ[R] Stalk M.obj (trivialPoint R) :=
  LinearEquiv.ofLinearMap (pointAction M R g) (pointAction M R g⁻¹)
    (LinearMap.ext fun x ↦ by simp [← pointAction_mul, pointAction_one])
    (LinearMap.ext fun x ↦ by simp [← pointAction_mul, pointAction_one])

/-- A group element as an automorphism of the extended fibre. -/
def fibreAction (R : CommAlgCat.{u} k) : G.obj R →* (R ⊗[k] fibre M ≃ₗ[R] R ⊗[k] fibre M) where
  toFun g := (fibreEquiv M R).trans ((pointEquiv M R g).trans (fibreEquiv M R).symm)
  map_one' := LinearEquiv.ext fun x ↦ by simp [pointEquiv, pointAction_one]
  map_mul' g g' := LinearEquiv.ext fun x ↦ by simp [pointEquiv, pointAction_mul]

theorem fibreEquiv_fibreAction (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] fibre M) :
    fibreEquiv M R (fibreAction M R g x) = pointAction M R g (fibreEquiv M R x) :=
  (fibreEquiv M R).apply_symm_apply _

/-- The representation given by a sheaf on the stack for the trivial group. -/
def toRep : AlgebraicRep G where
  module := fibre M
  action := fibreAction M
  natural {R S} f g x := (fibreEquiv M S).injective (by
    rw [fibreEquiv_natural, fibreEquiv_fibreAction, fibreEquiv_fibreAction, fibreEquiv_natural]
    change transport M.obj _ (transport M.obj _ _) = transport M.obj _ (transport M.obj _ _)
    rw [← transport_comp, ← transport_comp, pointHom_comp, pointHom_comp]
    simp)

theorem hom_eq_one (p : CharacterStackPoint G PUnit.{u + 1}) (γ : PUnit.{u + 1}) : p.hom γ = 1 := by
  cases γ
  exact map_one p.hom

/-- The map from the trivial point over the same algebra. -/
def toPoint (p : CharacterStackPoint G PUnit.{u + 1}) : trivialPoint p.ring ⟶ p :=
  ⟨𝟙 p.ring, 1, fun γ ↦ by simp [hom_eq_one]⟩

/-- The map to the trivial point over the same algebra. -/
def ofPoint (p : CharacterStackPoint G PUnit.{u + 1}) : p ⟶ trivialPoint p.ring :=
  ⟨𝟙 p.ring, 1, fun γ ↦ by simp [hom_eq_one]⟩

/-- Every point has the module of the trivial point over its algebra. -/
def pointTransport (p : CharacterStackPoint G PUnit.{u + 1}) :
    Stalk M.obj (trivialPoint p.ring) ≃ₗ[p.ring] Stalk M.obj p where
  toFun := transport M.obj (toPoint p)
  invFun := transport M.obj (ofPoint p)
  map_add' := map_add _
  map_smul' r x := transport_smul M.obj (toPoint p) r x
  left_inv x := by
    rw [← transport_comp]
    refine (congrArg (fun e ↦ transport M.obj e x) ?_).trans (transport_id M.obj _ x)
    exact Hom.ext (by simp [toPoint, ofPoint]) (by simp [toPoint, ofPoint])
  right_inv x := by
    rw [← transport_comp]
    refine (congrArg (fun e ↦ transport M.obj e x) ?_).trans (transport_id M.obj _ x)
    exact Hom.ext (by simp [toPoint, ofPoint]) (by simp [toPoint, ofPoint])

theorem fibreEquiv_repMap {p q : CharacterStackPoint G PUnit.{u + 1}} (f : p ⟶ q)
    (x : p.ring ⊗[k] (toRep M).module) :
    fibreEquiv M q.ring (repMap (toRep M) f x) =
      transport M.obj (pointHom f.ringHom f.conj) (fibreEquiv M p.ring x) := by
  refine (fibreEquiv_fibreAction M q.ring f.conj _).trans ?_
  refine (congrArg (pointAction M q.ring f.conj) (fibreEquiv_natural M f.ringHom x)).trans ?_
  change transport M.obj _ (transport M.obj _ _) = _
  rw [← transport_comp, pointHom_comp]
  simp

/-- The sheaf of the representation of a sheaf is that sheaf. -/
def repSheafToRepIso : (repSheaf PUnit.{u + 1}).obj (toRep M) ≅ M :=
  ObjectProperty.isoMk _ (PresheafOfModules.isoMk
    (fun X ↦ LinearEquiv.toModuleIso
      (X₁ := ((repSheaf PUnit.{u + 1}).obj (toRep M)).obj.obj X) (X₂ := M.obj.obj X)
      ((fibreEquiv M X.unop.unop.ring).trans (pointTransport M X.unop.unop)))
    fun X Y f ↦ by
      ext x
      refine (congrArg (transport M.obj (toPoint Y.unop.unop))
        (fibreEquiv_repMap M f.unop.unop x)).trans ?_
      change _ = transport M.obj f.unop.unop (transport M.obj (toPoint X.unop.unop) _)
      rw [← transport_comp, ← transport_comp]
      refine congrArg (fun e ↦ transport M.obj e (fibreEquiv M X.unop.unop.ring x)) (Hom.ext ?_ ?_)
      · simp [toPoint, pointHom]
      · simp [toPoint, pointHom])

theorem exists_repSheaf_map_eq {V W : AlgebraicRep G}
    (φ : (repSheaf PUnit.{u + 1}).obj V ⟶ (repSheaf PUnit.{u + 1}).obj W) :
    ∃ h : V ⟶ W, (repSheaf PUnit.{u + 1}).map h = φ := by
  let comp : ∀ p : CharacterStackPoint G PUnit.{u + 1},
      p.ring ⊗[k] V.module →ₗ[p.ring] p.ring ⊗[k] W.module := fun p ↦
    (φ.hom.app (op (op p))).hom
  have nat : ∀ {p q : CharacterStackPoint G PUnit.{u + 1}} (f : p ⟶ q) (x),
      comp q (repMap V f x) = repMap W f (comp p x) := fun f x ↦
    PresheafOfModules.naturality_apply φ.hom f.op.op x
  let b : CharacterStackPoint G PUnit.{u + 1} := trivialPoint (CommAlgCat.of k k)
  let h : V.module →ₗ[k] W.module :=
    (TensorProduct.lid k W.module).toLinearMap ∘ₗ (comp b).restrictScalars k ∘ₗ
      TensorProduct.mk k k V.module 1
  have key : ∀ (p : CharacterStackPoint G PUnit.{u + 1}) x,
      comp p x = h.baseChange p.ring x := fun p x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
      refine congrArg (a • ·) ?_
      let e : b ⟶ p := fromBase p.ring ≫ toPoint p
      have he : e.conj = 1 := by simp [e, fromBase, pointHom, toPoint]
      have hrep : ∀ (U : AlgebraicRep G) (y : k ⊗[k] U.module),
          repMap U e y = e.ringHom.hom.toLinearMap.rTensor U.module y := fun U y ↦ by
        rw [repMap, he, map_one]
        rfl
      have h₁ := nat e ((1 : k) ⊗ₜ[k] v)
      rw [hrep, hrep] at h₁
      rw [LinearMap.rTensor_tmul] at h₁
      refine ((congrArg (comp p) (congrArg (· ⊗ₜ[k] v) (map_one e.ringHom.hom).symm)).trans
          h₁).trans ?_
      obtain ⟨w, hw⟩ : ∃ w, comp b ((1 : k) ⊗ₜ[k] v) = (1 : k) ⊗ₜ[k] w :=
        ⟨_, ((TensorProduct.lid k W.module).symm_apply_apply _).symm.trans
          (TensorProduct.lid_symm_apply _)⟩
      have hv : h v = w :=
        (congrArg (TensorProduct.lid k W.module) hw).trans ((TensorProduct.lid_tmul _ _).trans
          (one_smul k w))
      rw [hw, LinearMap.rTensor_tmul, LinearMap.baseChange_tmul, hv]
      exact congrArg (· ⊗ₜ[k] w) (map_one e.ringHom.hom)
  refine ⟨⟨h, fun R g x ↦ ?_⟩, ?_⟩
  · have h₁ := nat (pointHom (𝟙 R) g) x
    rw [key, key] at h₁
    simpa [repMap, pointHom, LinearMap.baseChange_eq_ltensor] using h₁
  · refine qcoh_hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact (key X.unop.unop x).symm

variable (G) in
/-- The sheaf functor of the trivial group is an equivalence. -/
theorem isEquivalence_repSheaf :
    (repSheaf (G := G) PUnit.{u + 1}).IsEquivalence where
  faithful := ⟨fun {V W} f g hfg ↦ AlgebraicRep.hom_ext (LinearMap.ext fun v ↦ by
    have h₁ := congrArg (fun φ ↦ TensorProduct.lid k W.module
      ((φ.hom.app (op (op (trivialPoint (CommAlgCat.of k k))))).hom ((1 : k) ⊗ₜ[k] v))) hfg
    exact (one_smul k _).symm.trans (((TensorProduct.lid_tmul _ _).symm.trans h₁).trans
      ((TensorProduct.lid_tmul _ _).trans (one_smul k _))))⟩
  full := ⟨fun {V W} φ ↦ exists_repSheaf_map_eq φ⟩
  essSurj := ⟨fun M ↦ ⟨toRep M, ⟨repSheafToRepIso M⟩⟩⟩

end Trivial

end Canon.CharacterStackPoint

end
