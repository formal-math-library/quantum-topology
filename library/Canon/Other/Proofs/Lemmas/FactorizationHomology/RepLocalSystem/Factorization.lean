import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepFinite
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepPresentable
import Canon.Other.Proofs.Lemmas.Category.FreeObjectExtension
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantColimits
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantFree
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.Cocones
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.ModuleMonodromy

/-!
# The universal monodromy datum

A finite family of elements of `Γ` moves the generators of a free equivariant module over the
algebra of homomorphisms of `Γ` into the group, a monodromy datum on free modules. It is universal:
a colimit preserving functor out of the representations with monodromy data is an action of the
monad of free modules, hence extends to the equivariant modules, and maps of extensions are the
intertwining maps.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace Canon

universe v w w' u

namespace FreeAction

variable {A : Type*} [Category A] {D : Type*} [Category D] {E : Type*} [Category E] {L : A ⥤ D}
  {U : D ⥤ A} {adj : L ⊣ U}

/-- An action carried along an isomorphism of functors. -/
def transport {F F' : A ⥤ E} (a : FreeAction adj F') (e : F ≅ F') : FreeAction adj F where
  act := Functor.whiskerLeft (L ⋙ U) e.hom ≫ a.act ≫ e.inv
  unit X := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj]
    erw [← Category.assoc, e.hom.naturality, Category.assoc, ← Category.assoc (F'.map _), a.unit,
      Category.id_comp, Iso.hom_inv_id_app]
  assoc X := by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj]
    erw [← Category.assoc, e.hom.naturality, Category.assoc, ← Category.assoc (F'.map _), a.assoc]
    simp

/-- The map adjoint to an action. -/
def mate {F : A ⥤ E} {R : E ⥤ A} (adjF : F ⊣ R) (a : FreeAction adj F) (X : A) :
    U.obj (L.obj X) ⟶ R.obj (F.obj X) :=
  adjF.homEquiv _ _ (a.act.app X)

/-- The map adjoint to an action is natural. -/
theorem mate_naturality {F : A ⥤ E} {R : E ⥤ A} (adjF : F ⊣ R) (a : FreeAction adj F) {X Y : A}
    (f : X ⟶ Y) : U.map (L.map f) ≫ a.mate adjF Y = a.mate adjF X ≫ R.map (F.map f) := by
  rw [mate, mate, ← adjF.homEquiv_naturality_left, ← adjF.homEquiv_naturality_right]
  exact congrArg _ (a.act.naturality f)

/-- Multiplication followed by the map adjoint to an action is that map taken twice. -/
theorem map_counit_mate {F : A ⥤ E} {R : E ⥤ A} (adjF : F ⊣ R) (a : FreeAction adj F) (X : A) :
    U.map (adj.counit.app (L.obj X)) ≫ a.mate adjF X =
      U.map (L.map (a.mate adjF X)) ≫ a.mate adjF (R.obj (F.obj X)) ≫
        R.map (adjF.counit.app (F.obj X)) := by
  have h : F.map (a.mate adjF X) ≫ adjF.counit.app (F.obj X) = a.act.app X :=
    (adjF.homEquiv_counit _ _ _).symm.trans ((adjF.homEquiv _ _).symm_apply_apply _)
  rw [← Category.assoc, mate_naturality, Category.assoc, ← R.map_comp]
  erw [h]
  exact (adjF.homEquiv_naturality_left _ _).symm.trans
    ((congrArg _ (a.assoc X)).trans (adjF.homEquiv_naturality_right _ _))

/-- A map followed by an action, carried by a commuting transformation. -/
theorem Commutes.map_act {F F' : A ⥤ E} {a : FreeAction adj F} {a' : FreeAction adj F'}
    {η : F ⟶ F'} (h : a.Commutes a' η) {X Y : A} (m : Y ⟶ U.obj (L.obj X)) :
    (F.map m ≫ a.act.app X) ≫ η.app X = η.app Y ≫ F'.map m ≫ a'.act.app X := by
  rw [Category.assoc, h X, η.naturality_assoc]

/-- A map followed by a transported action. -/
theorem map_transport_act {F F' : A ⥤ E} (a : FreeAction adj F') (e : F ≅ F') {X Y : A}
    (m : Y ⟶ U.obj (L.obj X)) : F.map m ≫ (a.transport e).act.app X =
      e.hom.app Y ≫ (F'.map m ≫ a.act.app X) ≫ e.inv.app X := by
  simp [transport]

/-- A transformation commutes with an action and the one transported along it. -/
theorem transport_commutes {F F' : A ⥤ E} (a : FreeAction adj F') (e : F ≅ F') :
    (a.transport e).Commutes a e.hom := fun X ↦ by
  simp [transport]

end FreeAction

namespace RepMonodromy

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {E : Type w}
  [Category.{v} E] {Γ : Type u} [Group Γ] {F F' : AlgebraicRep G ⥤ E} {θ : RepMonodromy Γ F}
  {θ' : RepMonodromy Γ F'}

/-- Intertwining the data of one moving point is intertwining all the data. -/
theorem intertwines_of_single (e : F ⟶ F')
    (h : ∀ (γ : Γ) (W : AlgebraicRep (groupFunctorPi k G Pair.{u})),
      (θ.hom Pair (single γ)).hom.app W ≫ e.app ((restrict (powerDiag G Pair)).obj W) =
        e.app ((restrict (powerDiag G Pair)).obj W) ≫ (θ'.hom Pair (single γ)).hom.app W) :
    θ.Intertwines θ' e := by
  classical
  intro I _ γ
  have := Fintype.ofFinite I
  -- the families for which this holds form a submonoid containing those supported at one index
  let S : Submonoid (I → Γ) :=
    { carrier := {γ | ∀ W : AlgebraicRep (groupFunctorPi k G I),
        (θ.hom I γ).hom.app W ≫ e.app ((restrict (powerDiag G I)).obj W) =
          e.app ((restrict (powerDiag G I)).obj W) ≫ (θ'.hom I γ).hom.app W}
      one_mem' := fun W ↦ by
        rw [map_one, map_one]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      mul_mem' := fun {γ δ} hγ hδ W ↦ by
        rw [map_mul, map_mul]
        show ((θ.hom I δ).hom.app W ≫ (θ.hom I γ).hom.app W) ≫ _ =
          _ ≫ (θ'.hom I δ).hom.app W ≫ (θ'.hom I γ).hom.app W
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hγ W)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hδ W)).trans
            (Category.assoc _ _ _)))) }
  suffices ∀ s : Finset I, (fun i ↦ if i ∈ s then γ i else 1) ∈ S by
    have := this Finset.univ
    simp only [Finset.mem_univ, if_true] at this
    exact this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h₀ : (fun i ↦ if i ∈ (∅ : Finset I) then γ i else 1) = 1 := funext fun j ↦ by simp
    rw [h₀]
    exact S.one_mem
  | insert i s hi ih =>
    let f : I → Pair.{u} := fun j ↦ if j = i then some PUnit.unit else none
    have hmul : (fun j ↦ if j ∈ insert i s then γ j else 1) =
        single (γ i) ∘ f * fun j ↦ if j ∈ s then γ j else 1 := funext fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp [single, f, hi]
      · simp [single, f, hj]
    rw [hmul]
    refine S.mul_mem (fun W ↦ ?_) ih
    rw [θ.hom_comp, θ'.hom_comp]
    exact h (γ i) _

end RepMonodromy

namespace EquivariantModule

open AlgebraicRep

section CommRing

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O] {Γ : Type u}
  [Group Γ] {X : AlgebraicRep (affineGroupPoints k O)} {N : EquivariantModule k O Γ}

instance : (free k O Γ).Linear k where
  map_smul _ c := EquivariantModule.hom_ext (TensorProduct.map_smul_right c _ _)

/-- Generators are sent as prescribed. -/
theorem freeUnit_freeLift (φ : X ⟶ N.rep) : freeUnit Γ X ≫ (freeLift φ).hom = φ :=
  AlgebraicRep.hom_ext <| LinearMap.ext fun x ↦ by
    refine (freeLift_tmul φ 1 x).trans ?_
    rw [map_one]
    rfl

/-- Maps out of free modules agree if they agree on generators. -/
theorem free_hom_ext {f g : (free k O Γ).obj X ⟶ N}
    (h : freeUnit Γ X ≫ f.hom = freeUnit Γ X ≫ g.hom) : f = g := by
  refine EquivariantModule.hom_ext (TensorProduct.ext' fun a x ↦ ?_)
  have e : ∀ l : (free k O Γ).obj X ⟶ N,
      l.hom.hom (a ⊗ₜ x) = N.smul a ((freeUnit Γ X ≫ l.hom).hom x) := fun l ↦ by
    refine Eq.trans (congrArg l.hom.hom ?_) (l.map_smul a _)
    show a ⊗ₜ[k] x = a • ((1 : HomAlgebra k O Γ) ⊗ₜ[k] x)
    simp [TensorProduct.smul_tmul']
  exact (e f).trans ((congrArg (fun l : X ⟶ N.rep ↦ N.smul a (l.hom x)) h).trans (e g).symm)

theorem freeAdjunction_unit_app (X : AlgebraicRep (affineGroupPoints k O)) :
    (freeAdjunction k O Γ).unit.app X = freeUnit Γ X :=
  AlgebraicRep.hom_ext <| LinearMap.ext fun x ↦ freeAdjunction_unit _ x

theorem map_freeAdjunction_counit (φ : X ⟶ N.rep) :
    (free k O Γ).map φ ≫ (freeAdjunction k O Γ).counit.app N = freeLift φ :=
  EquivariantModule.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

variable {I : Type u}

/-- The generators of a free module on a diagonal restriction, moved along a family. -/
def movedGenerators (γ : I → Γ) (W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)) :
    (restrict (powerDiag _ I)).obj W ⟶
      (forget k O Γ).obj ((free k O Γ).obj ((restrict (powerDiag _ I)).obj W)) :=
  EquivariantModule.move _ γ (freeUnit Γ _)

/-- The map of free modules which moves the generators along a family. -/
def moveFree (γ : I → Γ) (W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)) :
    (free k O Γ).obj ((restrict (powerDiag _ I)).obj W) ⟶
      (free k O Γ).obj ((restrict (powerDiag _ I)).obj W) :=
  freeLift (EquivariantModule.move _ γ (freeUnit Γ _))

theorem moveFree_mul (γ δ : I → Γ)
    (W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)) :
    moveFree (γ * δ) W = moveFree δ W ≫ moveFree γ W := by
  refine free_hom_ext ?_
  rw [moveFree, moveFree, moveFree, comp_hom, ← Category.assoc, freeUnit_freeLift,
    freeUnit_freeLift]
  erw [← move_comp_map, freeUnit_freeLift]
  exact move_mul _ γ δ _

theorem moveFree_one (W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)) :
    moveFree (1 : I → Γ) W = 𝟙 _ := by
  refine free_hom_ext ?_
  rw [moveFree, freeUnit_freeLift, move_one, id_hom]
  exact (Category.comp_id _).symm

theorem moveFree_natural (γ : I → Γ)
    {W W' : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)} (h : W ⟶ W') :
    (free k O Γ).map ((restrict (powerDiag _ I)).map h) ≫ moveFree γ W' =
      moveFree γ W ≫ (free k O Γ).map ((restrict (powerDiag _ I)).map h) := by
  have e : freeUnit Γ _ ≫ ((free k O Γ).map ((restrict (powerDiag _ I)).map h)).hom =
      (restrict (powerDiag _ I)).map h ≫ freeUnit Γ _ :=
    AlgebraicRep.hom_ext (LinearMap.ext fun _ ↦ rfl)
  refine free_hom_ext ?_
  rw [moveFree, moveFree, comp_hom, comp_hom, ← Category.assoc, e, Category.assoc,
    freeUnit_freeLift, ← Category.assoc (freeUnit _ _), freeUnit_freeLift]
  exact ((move_natural _ γ h _).symm.trans (congrArg _ e.symm)).trans (move_comp_map _ _ γ _)

variable (k O Γ) in
/-- Moving the generators is a monodromy datum on free equivariant modules. -/
def freeMonodromy : RepMonodromy Γ (free k O Γ) where
  hom I _ := MonoidHom.mk' (fun γ ↦ NatIso.ofComponents
      (fun W ↦
        { hom := moveFree γ W
          inv := moveFree γ⁻¹ W
          hom_inv_id := by rw [← moveFree_mul, inv_mul_cancel, moveFree_one]; rfl
          inv_hom_id := by rw [← moveFree_mul, mul_inv_cancel, moveFree_one]; rfl })
      fun h ↦ moveFree_natural γ h)
    fun γ δ ↦ Iso.ext <| NatTrans.ext <| funext fun W ↦ moveFree_mul γ δ W
  hom_comp f δ W := rfl

variable {E : Type w} [Category.{v} E]

/-- A functor sends the moved generators, followed by the counit, to the movement of free
modules. -/
theorem ofFunctor_movedGenerators (Φ : EquivariantModule k O Γ ⥤ E) (γ : I → Γ)
    (W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) I)) :
    (free k O Γ ⋙ Φ).map (movedGenerators γ W) ≫
      (FreeAction.ofFunctor (adj := freeAdjunction k O Γ) Φ).act.app _ = Φ.map (moveFree γ W) :=
  (Φ.map_comp _ _).symm.trans (congrArg Φ.map (map_freeAdjunction_counit _))

variable {F : AlgebraicRep (affineGroupPoints k O) ⥤ E}
  {R : E ⥤ AlgebraicRep (affineGroupPoints k O)} (adjF : F ⊣ R)

/-- The maps adjoint to two actions agree on the generators. -/
theorem mate_one (a : FreeAction (freeAdjunction k O Γ) F) (x : X.module) :
    (a.mate adjF X).hom ((1 : HomAlgebra k O Γ) ⊗ₜ[k] x) = (adjF.unit.app X).hom x := by
  have h := congrArg (adjF.homEquiv _ _) (a.unit X)
  rw [adjF.homEquiv_naturality_left] at h
  erw [adjF.homEquiv_id, freeAdjunction_unit_app] at h
  exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom h) x

/-- The map adjoint to an action on a product. -/
theorem mate_mul (a : FreeAction (freeAdjunction k O Γ) F) (c d : HomAlgebra k O Γ) (x : X.module) :
    (a.mate adjF X).hom ((c * d) ⊗ₜ[k] x) = (R.map (adjF.counit.app (F.obj X))).hom
      ((a.mate adjF (R.obj (F.obj X))).hom (c ⊗ₜ[k] (a.mate adjF X).hom (d ⊗ₜ[k] x))) :=
  LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom (a.map_counit_mate adjF X))
    (c ⊗ₜ[k] (d ⊗ₜ[k] x))

include adjF in
/-- An action on a left adjoint is determined by its values on the generators moved along single
elements. -/
theorem act_ext {a b : FreeAction (freeAdjunction k O Γ) F}
    (h : ∀ (γ : Γ) (W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) Pair.{u})),
      F.map (movedGenerators (RepMonodromy.single γ) W) ≫ a.act.app _ =
        F.map (movedGenerators (RepMonodromy.single γ) W) ≫ b.act.app _) :
    a.act = b.act := by
  refine NatTrans.ext (funext fun X ↦ (adjF.homEquiv _ _).injective ?_)
  show a.mate adjF X = b.mate adjF X
  refine AlgebraicRep.hom_ext (TensorProduct.ext' fun c x ↦ ?_)
  have hc : c ∈ Algebra.adjoin k (Set.range fun i : Γ × O ↦ HomAlgebra.coord (k := k) i.1 i.2) := by
    rw [HomAlgebra.adjoin_range_coord]
    trivial
  induction hc using Algebra.adjoin_induction generalizing X with
  | mem c hc =>
    obtain ⟨⟨γ, o⟩, rfl⟩ := hc
    let m : (restrict (powerDiag _ Pair.{u})).obj (functions X) ⟶ ((free k O Γ).obj X).rep :=
      EquivariantModule.move _ (RepMonodromy.single γ) (evalBase X ≫ freeUnit Γ X)
    have hm : m.hom (o ⊗ₜ[k] x) = HomAlgebra.coord γ o ⊗ₜ[k] x := by
      refine (move_single _ γ (evalBase X ≫ freeUnit Γ X) _).trans ?_
      rw [orbit_evalBase_comp]
      show (HomAlgebra.coord (k := k) γ o) • ((1 : HomAlgebra k O Γ) ⊗ₜ[k] x) = _
      simp [TensorProduct.smul_tmul']
    have key : m ≫ a.mate adjF X = m ≫ b.mate adjF X := by
      have e : movedGenerators (RepMonodromy.single γ) (functions X) ≫
          ((free k O Γ).map (evalBase X)).hom = m :=
        (move_comp_map _ _ _ _).symm.trans
          (congrArg _ (AlgebraicRep.hom_ext (LinearMap.ext fun _ ↦ rfl)))
      have hh := congrArg (adjF.homEquiv _ _) (h γ (functions X))
      erw [adjF.homEquiv_naturality_left, adjF.homEquiv_naturality_left] at hh
      rw [← e]
      refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (a.mate_naturality adjF (evalBase X))).trans ?_)
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (b.mate_naturality adjF (evalBase X))).symm.trans
        (Category.assoc _ _ _).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hh).trans (Category.assoc _ _ _))
    rw [← hm]
    exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom key) (o ⊗ₜ[k] x)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    exact (mate_one adjF a _).trans (mate_one adjF b _).symm
  | add c d _ _ hc hd =>
    rw [TensorProduct.add_tmul]
    exact (map_add (a.mate adjF X).hom _ _).trans ((congrArg₂ (· + ·) (hc X x) (hd X x)).trans
      (map_add (b.mate adjF X).hom _ _).symm)
  | mul c d _ _ hc hd =>
    refine (mate_mul adjF a c d x).trans (Eq.trans ?_ (mate_mul adjF b c d x).symm)
    refine congrArg _ ?_
    exact (congrArg (fun t ↦ (a.mate adjF _).hom (c ⊗ₜ[k] t)) (hd X x)).trans (hc _ _)

/-- An isomorphism on free modules which intertwines the movements of the generators commutes with
the actions of the monad. -/
theorem commutes_of_intertwines {Φ Φ' : EquivariantModule k O Γ ⥤ E}
    [(free k O Γ ⋙ Φ).IsLeftAdjoint] (e : free k O Γ ⋙ Φ ≅ free k O Γ ⋙ Φ')
    (he : ((freeMonodromy k O Γ).map Φ).Intertwines ((freeMonodromy k O Γ).map Φ') e.hom) :
    (FreeAction.ofFunctor (adj := freeAdjunction k O Γ) Φ).Commutes (FreeAction.ofFunctor Φ')
      e.hom := by
  have h := act_ext (Adjunction.ofIsLeftAdjoint (free k O Γ ⋙ Φ))
    (a := FreeAction.ofFunctor Φ) (b := (FreeAction.ofFunctor Φ').transport e) fun γ W ↦ by
      refine (ofFunctor_movedGenerators Φ _ W).trans ?_
      rw [FreeAction.map_transport_act, ofFunctor_movedGenerators Φ']
      refine Eq.trans ?_ ((congrArg (· ≫ _) (he Pair (RepMonodromy.single γ) W)).trans
        (Category.assoc _ _ _))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.hom_inv_id_app _)).trans
        (Category.comp_id _))).symm
  intro X
  rw [h]
  exact (FreeAction.ofFunctor Φ').transport_commutes e X

variable [HasCoequalizers E]

/-- The functor of monodromy data, extended to the equivariant modules, carries the movement of
free modules to the data. -/
theorem intertwines_extendFreeIso (θ : RepMonodromy Γ F) :
    let a := FreeAction.ofLift (adj := freeAdjunction k O Γ) (θ.moduleFunctor adjF) adjF
    ((freeMonodromy k O Γ).map a.extend).Intertwines θ a.extendFreeIso.hom := by
  intro a
  refine RepMonodromy.intertwines_of_single _ fun γ W ↦ ?_
  refine ((congrArg (· ≫ _) (ofFunctor_movedGenerators a.extend _ W).symm).trans
    (a.extendFreeIso_commutes.map_act _)).trans ?_
  refine congrArg (_ ≫ ·) ((adjF.homEquiv _ _).injective ?_)
  rw [adjF.homEquiv_naturality_left]
  erw [FreeAction.ofLift_act, Equiv.apply_symm_apply]
  refine (move_comp_map _ (FreeAction.liftMap (adj := freeAdjunction k O Γ) (θ.moduleFunctor adjF)
    adjF ((restrict (powerDiag _ Pair.{u})).obj W)) _ _).symm.trans ?_
  have hu := FreeAction.unit_liftMap (adj := freeAdjunction k O Γ) (θ.moduleFunctor adjF) adjF
    ((restrict (powerDiag _ Pair.{u})).obj W)
  rw [freeAdjunction_unit_app] at hu
  erw [hu, θ.moduleObj_move_single adjF]
  show adjF.homEquiv _ _ (_ ≫ (adjF.homEquiv _ _).symm (adjF.unit.app _)) = _
  refine congrArg _ ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  exact (Equiv.symm_apply_eq _).2 (adjF.homEquiv_id _).symm

end CommRing

section Field

variable {k : Type u} [Field k] {O : Type u} [CommRing O] [HopfAlgebra k O] {Γ : Type u} [Group Γ]

variable (k O Γ) in
/-- Every equivariant module is the coequalizer of free modules over it. -/
def counitCoequalizers : FreeAction.CounitCoequalizers (freeAdjunction k O Γ) :=
  FreeAction.counitCoequalizers

variable (k O Γ) in
/-- The equivariant modules as a presentable linear category. -/
abbrev presentableModules : PresentableLinearCategory.{u, u, u + 1} k :=
  { carrier := EquivariantModule k O Γ
    isLocallyPresentable := isLocallyPresentable k O Γ }

variable (E : PresentableLinearCategory.{u, u, u + 1} k)

/-- A colimit preserving linear functor with monodromy data factors through the free equivariant
modules. -/
theorem exists_factor (F : AlgebraicRep (affineGroupPoints k O) ⥤ E) [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{u, u} F] (θ : RepMonodromy Γ F) :
    ∃ (Φ : presentableModules k O Γ ⟶ E) (e : free k O Γ ⋙ Φ.functor ≅ F),
      ((freeMonodromy k O Γ).map Φ.functor).Intertwines θ e.hom := by
  have := AlgebraicRep.isLeftAdjoint_of_preservesColimits
    (AlgebraicRep.isUniversalPoint_id (k := k) O) F
  have := E.isLocallyPresentable
  obtain ⟨c, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} E.carrier
  have : HasColimitsOfSize.{u, u} E.carrier := IsCardinalLocallyPresentable.toHasColimitsOfSize c
  let adjF := Adjunction.ofIsLeftAdjoint F
  let a := FreeAction.ofLift (adj := freeAdjunction k O Γ) (θ.moduleFunctor adjF) adjF
  exact ⟨{ functor := a.extend
           preservesColimits := ⟨a.preservesColimitsOfShape_extend⟩ },
    a.extendFreeIso, intertwines_extendFreeIso adjF θ⟩

/-- An isomorphism on free modules which intertwines the movements of the generators extends. -/
theorem exists_lift (Φ Φ' : presentableModules k O Γ ⟶ E)
    (e : free k O Γ ⋙ Φ.functor ≅ free k O Γ ⋙ Φ'.functor)
    (he : ((freeMonodromy k O Γ).map Φ.functor).Intertwines
      ((freeMonodromy k O Γ).map Φ'.functor) e.hom) :
    ∃ η : Φ.functor ≅ Φ'.functor, ∀ X, η.hom.app ((free k O Γ).obj X) = e.hom.app X := by
  have := Φ.preservesColimits
  have := Φ'.preservesColimits
  have := AlgebraicRep.isLeftAdjoint_of_preservesColimits
    (AlgebraicRep.isUniversalPoint_id (k := k) O) (free k O Γ ⋙ Φ.functor)
  exact FreeAction.exists_iso_lift (counitCoequalizers k O Γ) e (commutes_of_intertwines e he)

/-- Isomorphisms which agree on free modules are equal. -/
theorem iso_ext (Φ Φ' : presentableModules k O Γ ⟶ E) (η η' : Φ.functor ≅ Φ'.functor)
    (h : ∀ X, η.hom.app ((free k O Γ).obj X) = η'.hom.app ((free k O Γ).obj X)) : η = η' := by
  have := Φ.preservesColimits
  exact Iso.ext (FreeAction.natTrans_ext (counitCoequalizers k O Γ) h)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [IsHausdorffLocallyEuclidean n M] {x₀ : M}
  {hobj : ∀ U : DiscOpens n M,
    IsLocallyPresentable.{u} (AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) U.components))}
  {hmap : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V),
    PreservesColimitsOfSize.{u, u} (discRestrict (affineGroupPoints k O) n M h)}
  (sp : ∀ y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y)

include sp in
/-- The equivariant modules over the algebra of homomorphisms of the fundamental group are the
bicolimit of the disc algebra of representations. -/
theorem isBicolimit_freeMonodromy (hsp : sp x₀ = 𝟙 _) :
    IsBicolimit (monodromyCocone (hobj := hobj) (hmap := hmap) sp
      (D := presentableModules k O (FundamentalGroup M x₀)) (free k O (FundamentalGroup M x₀))
      (freeMonodromy k O (FundamentalGroup M x₀))) :=
  isBicolimit_monodromyCocone sp _ _ hsp exists_factor exists_lift iso_ext

end Field

end EquivariantModule

end Canon

end
