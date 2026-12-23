import Canon.ClassicalLanglands.ConnectionModuli
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianCommutative
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionFunctor
import Canon.Lemmas.ClassicalLanglands.Connection.PicZero
import Canon.Lemmas.ClassicalLanglands.Connection.RigidifiedFamily
import Canon.Lemmas.ClassicalLanglands.Connection.RigidifiedUniqueness

/-!
# The universal line bundle with connection over the dual

Let `(B, Q)` be dual to the abelian variety `A` and let `V` over `B` represent the commuting
derivatives along the invariant frame on the pullbacks of `Q`. The pullback of `Q` to `A × V` with
the connection of the universal derivatives is a universal rigidified line bundle with
integrable connection, and `V ⟶ B` forgets the connection.

## Main results

* `ClassicalLanglands.exists_isUniversal_of_representableBy`: the universal family.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

variable {X₁ X₂ X₃ S₁ S₂ S₃ : Scheme.{u}} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {c : X₁ ⟶ X₃}
  {M : X₃.Modules} {N : X₂.Modules} {N' : X₁.Modules}

/-- A map to a direct image between two maps, on sections. -/
theorem pushApp_comp_comp {P : X₂.Modules} {P' : X₁.Modules} (α : N ⟶ P)
    (t : P ⟶ (pushforward a).obj P') (β : P' ⟶ N') (W : X₂.Opens) (s : Γ(N, W)) :
    pushApp a (α ≫ t ≫ (pushforward a).map β) W s =
      (β.app _).hom (pushApp a t W ((α.app W).hom s)) :=
  rfl

/-- The adjoint of a map out of a pullback through the canonical isomorphism, on sections. -/
theorem pushApp_homEquiv_map_pullbackPullbackIso (h : a ≫ b = c) (α : N ⟶ (pullback b).obj M)
    (β : (pullback c).obj M ⟶ N') (W : X₂.Opens) (s : Γ(N, W)) :
    pushApp a ((pullbackPushforwardAdjunction a).homEquiv _ _
        ((pullback a).map α ≫ (pullbackPullbackIso h M).hom ≫ β)) W s =
      (β.app _).hom (pushApp a (transitionHom h M) W ((α.app W).hom s)) := by
  rw [transitionHom, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  exact pushApp_comp_comp α _ β W s

/-- The canonical isomorphism of iterated pullbacks respects pulled back trivialisations. -/
theorem pullback_map_comp_pullbackTrivialisation {s₁ : S₁ ⟶ X₁} {s₂ : S₂ ⟶ X₂} {s₃ : S₃ ⟶ X₃}
    {p : S₁ ⟶ S₂} {q : S₂ ⟶ S₃} {r : S₁ ⟶ S₃} (h : a ≫ b = c) (hr : r = p ≫ q)
    (e₂ : s₂ ≫ b = q ≫ s₃) (e₁ : s₁ ≫ a = p ≫ s₂) (e₃ : s₁ ≫ c = r ≫ s₃)
    {τ : (pullback s₃).obj M ≅ SheafOfModules.unit S₃.ringCatSheaf}
    {τ₂ : (pullback s₂).obj N ≅ SheafOfModules.unit S₂.ringCatSheaf}
    {τ₁ : (pullback s₁).obj N' ≅ SheafOfModules.unit S₁.ringCatSheaf}
    {φ₀ : (pullback b).obj M ≅ N} {φ : (pullback c).obj M ≅ N'}
    (hφ₀ : (pullback s₂).map φ₀.hom ≫ τ₂.hom = (pullbackTrivialisation e₂ τ).hom)
    (hφ : (pullback s₁).map φ.hom ≫ τ₁.hom = (pullbackTrivialisation e₃ τ).hom) :
    (pullback s₁).map ((pullback a).map φ₀.inv ≫ (pullbackPullbackIso h M).hom ≫ φ.hom) ≫
        τ₁.hom = (pullbackTrivialisation e₁ τ₂).hom := by
  have h₁ := pullback_map_pullbackTrivialisation e₁ φ₀.hom hφ₀
  have h₂ := pullbackTrivialisation_comp h hr e₂ e₁ e₃ τ
  have h₃ : (pullbackPullbackIso h M).hom =
      (pullbackComp a b).hom.app M ≫ (pullbackCongr h).hom.app M := by
    simp -implicitDefEqProofs only [pullbackPullbackIso, Iso.trans_hom, Iso.app_hom]
  rw [← h₃] at h₂
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hφ).trans (h₂.trans h₁.symm)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B T : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {F : InvariantFrame A}

namespace FrameDerivative

variable {N N' : (A ⊗ T).left.Modules}

/-- The operators along the frame of a connection. -/
def ofConnection [IsCommMonObj A] (C : ConnectionAlong (fst A T) (snd A T) N) :
    FrameDerivative F N :=
  ⟨F.frameAct C, F.isDerivativeAlong_frameAct C, F.frameAct_comm C⟩

/-- Derivatives carried along an isomorphism of modules. -/
def congrIso (φ : N ≅ N') (a : FrameDerivative F N') : FrameDerivative F N where
  op i W := ((φ.inv.app W).hom : Γ(N', W) →+ Γ(N, W)).comp
    ((a.op i W).comp ((φ.hom.app W).hom : Γ(N, W) →+ Γ(N', W)))
  isDerivativeAlong i := by
    have hres : ∀ {N N' : (A ⊗ T).left.Modules} (ψ : N ⟶ N') {W W' : (A ⊗ T).left.Opens}
        (h : W' ≤ W) (s : Γ(N, W)), N'.res h ((ψ.app W).hom s) = (ψ.app W').hom (N.res h s) :=
      fun ψ W W' h s =>
        (ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality (homOfLE h).op) s).symm
    refine ⟨fun {W W'} h s => ?_, fun W r s => ?_⟩
    · simp only [AddMonoidHom.comp_apply]
      rw [hres, (a.isDerivativeAlong i).res, hres]
    · simp only [AddMonoidHom.comp_apply]
      rw [Scheme.Modules.Hom.app_smul, (a.isDerivativeAlong i).smul, map_add,
        Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
      congr 2
      exact congrArg (fun q => ((Scheme.Modules.Hom.app q W).hom s : Γ(N, W))) φ.hom_inv_id
  comm i j W s := by
    have h : ∀ t : Γ(N', W), (φ.hom.app W).hom ((φ.inv.app W).hom t) = t := fun t =>
      congrArg (fun q => ((Scheme.Modules.Hom.app q W).hom t : Γ(N', W))) φ.inv_hom_id
    simp only [AddMonoidHom.comp_apply, h, a.comm]

/-- The carried derivatives correspond under the isomorphism. -/
theorem app_congrIso_op (φ : N ≅ N') (a : FrameDerivative F N') (i : Fin F.rank)
    (W : (A ⊗ T).left.Opens) (s : Γ(N, W)) :
    (φ.hom.app W).hom ((a.congrIso φ).op i W s) = a.op i W ((φ.hom.app W).hom s) :=
  congrArg (fun q => ((Scheme.Modules.Hom.app q W).hom (a.op i W ((φ.hom.app W).hom s)) :
    Γ(N', W))) φ.inv_hom_id

end FrameDerivative

/-- Every map to `B` is the point of a scheme over `B`. -/
theorem exists_point_eq (f : T ⟶ B) :
    ∃ (Y : Over B.left) (h : (Over.map B.hom).obj Y = T), eqToHom h ≫ f = point Y := by
  refine ⟨Over.mk f.left, ?_, ?_⟩
  · change Over.mk (f.left ≫ B.hom) = T
    rw [Over.w f]
    rfl
  · ext
    simp [point]

section

variable [IsCommMonObj A] {T' : Over (Spec (CommRingCat.of k))} {Q : RigidifiedLineBundle η[A] B}
  {y : T ⟶ B} {y' : T' ⟶ B} {f : T' ⟶ T} {L : ConnectionLineBundle A T}
  {L' : ConnectionLineBundle A T'}
  {φ₀ : (Scheme.Modules.pullback (A ◁ y).left).obj Q.bundle.1 ≅ L.obj}
  {φ : (Scheme.Modules.pullback (A ◁ y').left).obj Q.bundle.1 ≅ L'.obj}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
omit [IsCommMonObj A] in
/-- The isomorphism from the pullback of a family isomorphic to a pulled back bundle respects the
rigidifications. -/
theorem rigidification_pullbackPullbackIso (hf : f ≫ y = y')
    (hφ₀ : (Scheme.Modules.pullback (sectionAlong η[A] T).left).map φ₀.hom ≫
      L.toRigidified.rigidification.hom = (Q.pullback y).rigidification.hom)
    (hφ : (Scheme.Modules.pullback (sectionAlong η[A] T').left).map φ.hom ≫
      L'.toRigidified.rigidification.hom = (Q.pullback y').rigidification.hom) :
    (Scheme.Modules.pullback (sectionAlong η[A] T').left).map
        ((Scheme.Modules.pullback (A ◁ f).left).map φ₀.inv ≫
          (Scheme.Modules.pullbackPullbackIso (whiskerLeft_comp_left hf) Q.bundle.1).hom ≫
            φ.hom) ≫ L'.toRigidified.rigidification.hom =
      (L.toRigidified.pullback f).rigidification.hom := by
  exact AlgebraicGeometry.Scheme.Modules.pullback_map_comp_pullbackTrivialisation
    (whiskerLeft_comp_left hf)
    (congrArg CommaMorphism.left hf.symm) (sectionAlong_naturality η[A] y)
    (sectionAlong_naturality η[A] f) (sectionAlong_naturality η[A] y') hφ₀ hφ

omit [IsCommMonObj A] in
/-- The adjoint of that isomorphism on sections. -/
theorem pushApp_homEquiv_pullbackPullbackIso (hf : f ≫ y = y') (W : (A ⊗ T).left.Opens)
    (s : Γ(L.obj, W)) :
    Scheme.Modules.pushApp (A ◁ f).left
        ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ f).left).homEquiv _ _
          ((Scheme.Modules.pullback (A ◁ f).left).map φ₀.inv ≫
            (Scheme.Modules.pullbackPullbackIso (whiskerLeft_comp_left hf) Q.bundle.1).hom ≫
              φ.hom)) W s =
      (φ.hom.app _).hom (Scheme.Modules.pushApp (A ◁ f).left
        (Scheme.Modules.transitionHom (whiskerLeft_comp_left hf) Q.bundle.1) W
          ((φ₀.inv.app W).hom s)) := by
  exact AlgebraicGeometry.Scheme.Modules.pushApp_homEquiv_map_pullbackPullbackIso
    (whiskerLeft_comp_left hf) φ₀.inv
    φ.hom W s

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- If the derivatives of a family pull back to those of another, a map of families follows. -/
theorem nonempty_hom_of_isPullbackDerivative (hf : f ≫ y = y')
    (hφ₀ : (Scheme.Modules.pullback (sectionAlong η[A] T).left).map φ₀.hom ≫
      L.toRigidified.rigidification.hom = (Q.pullback y).rigidification.hom)
    (hφ : (Scheme.Modules.pullback (sectionAlong η[A] T').left).map φ.hom ≫
      L'.toRigidified.rigidification.hom = (Q.pullback y').rigidification.hom)
    (h : IsPullbackDerivative f hf
      ((FrameDerivative.ofConnection (F := F) L.connection).congrIso φ₀)
      ((FrameDerivative.ofConnection L'.connection).congrIso φ)) :
    Nonempty (ConnectionLineBundle.Hom f L L') := by
  obtain ⟨b, hb, hh⟩ := FrameDerivative.exists_isPullbackDerivative Q.bundle.2 f hf
    ((FrameDerivative.ofConnection (F := F) L.connection).congrIso φ₀)
  obtain rfl := hb.unique Q.bundle.2 h
  refine ConnectionLineBundle.nonempty_hom_of_iso F
    ((Scheme.Modules.pullback (A ◁ f).left).mapIso φ₀.symm ≪≫
      Scheme.Modules.pullbackPullbackIso (whiskerLeft_comp_left hf) Q.bundle.1 ≪≫ φ)
    ?_ fun i W s => ?_
  · rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    exact rigidification_pullbackPullbackIso hf hφ₀ hφ
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  refine (pushApp_homEquiv_pullbackPullbackIso hf W _).trans ?_
  refine Eq.trans ?_ (congrArg (F.frameAct L'.connection i _)
    (pushApp_homEquiv_pullbackPullbackIso hf W s).symm)
  have e₀ : (φ₀.inv.app W).hom (F.frameAct L.connection i W s) =
      ((FrameDerivative.ofConnection (F := F) L.connection).congrIso φ₀).op i W
        ((φ₀.inv.app W).hom s) :=
    congrArg (fun x => (φ₀.inv.app W).hom (F.frameAct L.connection i W x))
      (congrArg (fun q => ((Scheme.Modules.Hom.app q W).hom s : Γ(L.obj, W))) φ₀.inv_hom_id).symm
  rw [e₀, hh i W]
  exact FrameDerivative.app_congrIso_op φ _ i _ _

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A map of families makes the derivatives of one pull back to those of the other. -/
theorem isPullbackDerivative_of_hom [IsAlgClosed k] [IsAbelianVariety A] (hf : f ≫ y = y')
    (hφ₀ : (Scheme.Modules.pullback (sectionAlong η[A] T).left).map φ₀.hom ≫
      L.toRigidified.rigidification.hom = (Q.pullback y).rigidification.hom)
    (hφ : (Scheme.Modules.pullback (sectionAlong η[A] T').left).map φ.hom ≫
      L'.toRigidified.rigidification.hom = (Q.pullback y').rigidification.hom)
    (h : ConnectionLineBundle.Hom f L L') :
    IsPullbackDerivative f hf
      ((FrameDerivative.ofConnection (F := F) L.connection).congrIso φ₀)
      ((FrameDerivative.ofConnection L'.connection).congrIso φ) := by
  obtain ⟨b, hb, hh⟩ := FrameDerivative.exists_isPullbackDerivative Q.bundle.2 f hf
    ((FrameDerivative.ofConnection (F := F) L.connection).congrIso φ₀)
  suffices e : b = (FrameDerivative.ofConnection L'.connection).congrIso φ by rwa [← e]
  let G := (A ◁ f).left
  let t := Scheme.Modules.transitionHom (whiskerLeft_comp_left hf) Q.bundle.1
  let x := (Scheme.Modules.pullback G).map φ₀.inv ≫
    (Scheme.Modules.pullbackPullbackIso (whiskerLeft_comp_left hf) Q.bundle.1).hom ≫ φ.hom
  let u := ((Scheme.Modules.pullbackPushforwardAdjunction G).homEquiv L.obj L'.obj).symm h.map
  have : IsIso u := h.isIso_map
  have hu : u = x := by
    have e : @asIso _ _ _ _ u this = @asIso _ _ _ _ x inferInstance :=
      iso_eq_of_pullback_map_eq (L.isInvertible.pullback _) (sectionAlong η[A] T') (lift_snd _ _)
        ((cancel_mono L'.toRigidified.rigidification.hom).1
          (((ConnectionLineBundle.map_atZero_iff L L' f u).2 fun W s =>
            (congrArg (fun ψ => L'.atZero (G ⁻¹ᵁ W) (Scheme.Modules.pushApp G ψ W s))
              (Equiv.apply_symm_apply _ h.map)).trans (h.map_atZero W s)).trans
            (rigidification_pullbackPullbackIso hf hφ₀ hφ).symm))
    exact congrArg Iso.hom e
  have hmap : ∀ (W : (A ⊗ T).left.Opens) (s : Γ(L.obj, W)),
      Scheme.Modules.pushApp G h.map W s =
        (φ.hom.app _).hom (Scheme.Modules.pushApp G t W ((φ₀.inv.app W).hom s)) := fun W s => by
    have e := pushApp_homEquiv_pullbackPullbackIso (φ₀ := φ₀) (φ := φ) hf W s
    rw [show (Scheme.Modules.pullback (A ◁ f).left).map φ₀.inv ≫
      (Scheme.Modules.pullbackPullbackIso (whiskerLeft_comp_left hf) Q.bundle.1).hom ≫ φ.hom =
        u from hu.symm] at e
    rw [← e, Equiv.apply_symm_apply]
  refine FrameDerivative.ext (funext fun i => ?_)
  have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction G).homEquiv _ _).symm t) :=
    Scheme.Modules.isIso_transitionHom (whiskerLeft_comp_left hf) Q.bundle.1
  refine (Scheme.Modules.existsUnique_derivative_pullback (g := G) (φ := t)
    (Q.bundle.2.pullback _) (isSheafDerivation_globalDerivation (F.lift _ i))
    ((F.isLiftedField_lift _ i).app_whiskerLeft (F.isLiftedField_lift _ i) _)
    (((FrameDerivative.ofConnection (F := F) L.connection).congrIso φ₀).isDerivativeAlong i)).unique
    ⟨b.isDerivativeAlong i, hh i⟩
    ⟨((FrameDerivative.ofConnection L'.connection).congrIso φ).isDerivativeAlong i,
      fun W s => ?_⟩
  have hφ₁ : ∀ z, (φ₀.inv.app W).hom ((φ₀.hom.app W).hom z) = z := fun z =>
    congrArg (fun q => (Scheme.Modules.Hom.app q W).hom z) φ₀.hom_inv_id
  have hinj : Function.Injective (φ.hom.app (G ⁻¹ᵁ W)).hom := fun x y hxy => by
    have e : ∀ z, (φ.inv.app (G ⁻¹ᵁ W)).hom ((φ.hom.app (G ⁻¹ᵁ W)).hom z) = z := fun z =>
      congrArg (fun q => (Scheme.Modules.Hom.app q (G ⁻¹ᵁ W)).hom z) φ.hom_inv_id
    exact (e x).symm.trans ((congrArg _ hxy).trans (e y))
  refine hinj ?_
  rw [FrameDerivative.app_congrIso_op]
  have hop : ((FrameDerivative.ofConnection (F := F) L.connection).congrIso φ₀).op i W s =
      (φ₀.inv.app W).hom (F.frameAct L.connection i W ((φ₀.hom.app W).hom s)) := rfl
  have hof : ∀ (V : (A ⊗ T').left.Opens) (z : Γ(L'.obj, V)),
      (FrameDerivative.ofConnection (F := F) L'.connection).op i V z =
        F.frameAct L'.connection i V z := fun V z => rfl
  have hhor : ∀ z : Γ(L.obj, W), Scheme.Modules.pushApp G h.map W (F.frameAct L.connection i W z) =
      F.frameAct L'.connection i (G ⁻¹ᵁ W) (Scheme.Modules.pushApp G h.map W z) := fun z =>
    h.isHorizontal.2 ⊤ W _ (F.field i) z
  rw [hop, ← hmap W _, hhor, hmap W _, hφ₁, hof]

end

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- The pullback of the Poincaré bundle to an object representing the derivatives along the frame,
with the universal connection, is universal, and the projection forgets the connection; its
derivatives along the frame are the universal ones. -/
theorem exists_isUniversal_of_representableBy [IsAlgClosed k] [CharZero k] [IsAbelianVariety A]
    [IsCommMonObj A] (F : InvariantFrame A) {Q : RigidifiedLineBundle η[A] B}
    (hQ : IsDualAbelianVariety A B Q) {V : Over B.left}
    (e : (connectionFunctor F Q.bundle.2).RepresentableBy V) :
    ∃ (P : ConnectionLineBundle A ((Over.map B.hom).obj V))
      (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj Q.bundle.1 ≅ P.obj),
      P.IsUniversal ∧ P.IsForgetfulMap Q (point V) ∧
        (Scheme.Modules.pullback (sectionAlong η[A] ((Over.map B.hom).obj V)).left).map φ₀.hom ≫
          P.toRigidified.rigidification.hom = (Q.pullback (point V)).rigidification.hom ∧
        (FrameDerivative.ofConnection P.connection).congrIso φ₀ = e.homEquiv (𝟙 V) := by
  let a₀ : FrameDerivative F ((Scheme.Modules.pullback (A ◁ point V).left).obj Q.bundle.1) :=
    e.homEquiv (𝟙 V)
  obtain ⟨C₀, hC₀, -⟩ := F.existsUnique_connection a₀.op a₀.isDerivativeAlong a₀.comm
  let P := ConnectionLineBundle.ofRigidified (Q.pullback (point V)) C₀
  let φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj Q.bundle.1 ≅ P.obj := Iso.refl _
  have hφ₀ : (Scheme.Modules.pullback (sectionAlong η[A] ((Over.map B.hom).obj V)).left).map
      φ₀.hom ≫ P.toRigidified.rigidification.hom = (Q.pullback (point V)).rigidification.hom :=
    ((congrArg (· ≫ P.toRigidified.rigidification.hom)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).trans
      (Equiv.symm_apply_apply _ _)
  have ha₀ : (FrameDerivative.ofConnection (F := F) P.connection).congrIso φ₀ = a₀ :=
    FrameDerivative.ext (funext fun i => funext fun W => AddMonoidHom.ext fun s =>
      DFunLike.congr_fun (congrFun (hC₀ i) W) s)
  have hrig : ∀ {T : Over (Spec (CommRingCat.of k))} {g : T ⟶ (Over.map B.hom).obj V}
      {L : ConnectionLineBundle A T}, ConnectionLineBundle.Hom g P L →
        (Q.pullback (g ≫ point V)).Isomorphic L.toRigidified := fun {T g L} h => by
    have h' : (Q.pullback (point V)).Isomorphic P.toRigidified := ⟨φ₀, hφ₀⟩
    exact ((RigidifiedLineBundle.pullback_comp Q (point V) g).symm.trans (h'.pullback g)).trans
      h.isomorphic
  refine ⟨P, φ₀, fun T L => ?_, fun T g L ⟨h⟩ => ?_, hφ₀, ha₀⟩
  · obtain ⟨f, hf, hfu⟩ := hQ.universal T L.toRigidified L.hasPicZeroFibres
    obtain ⟨Y, rfl, hY⟩ := exists_point_eq f
    rw [eqToHom_refl, Category.id_comp] at hY
    subst hY
    obtain ⟨φ, hφ⟩ := hf
    let b : FrameDerivative F ((Scheme.Modules.pullback (A ◁ point Y).left).obj Q.bundle.1) :=
      (FrameDerivative.ofConnection L.connection).congrIso φ
    have hb : ∀ g : Y ⟶ V, e.homEquiv g = restrictDerivatives F Q.bundle.2 g a₀ := fun g =>
      e.homEquiv_eq g
    refine ⟨(Over.map B.hom).map (e.homEquiv.symm b),
      nonempty_hom_of_isPullbackDerivative (F := F) (map_comp_point _) hφ₀ hφ ?_,
      fun g ⟨h⟩ => ?_⟩
    · rw [ha₀]
      have hg := isPullbackDerivative_restrictDerivatives F Q.bundle.2 (e.homEquiv.symm b) a₀
      rwa [← hb, Equiv.apply_symm_apply] at hg
    · have hg : g ≫ point V = point Y := hfu _ (hrig h)
      obtain ⟨g₀, rfl⟩ : ∃ g₀ : Y ⟶ V, (Over.map B.hom).map g₀ = g :=
        ⟨Over.homMk g.left (congrArg CommaMorphism.left hg), Over.OverMorphism.ext rfl⟩
      refine congrArg _ (e.homEquiv.eq_symm_apply.2 ?_)
      rw [hb]
      refine restrictDerivatives_eq F Q.bundle.2 g₀ ?_
      have hg₀ := isPullbackDerivative_of_hom (F := F) (map_comp_point g₀) hφ₀ hφ h
      rwa [ha₀] at hg₀
  · obtain ⟨φ, -⟩ := hrig h
    exact ⟨φ.symm⟩

end SatakeTheory.RankOne.ClassicalLanglands

end
