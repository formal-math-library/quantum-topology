/-
The boundary excitations with fusion are the dual category with the opposite composition.
-/
import Canon.Lemmas.TensorCat.BoundaryStrip.Excitations
import Canon.TensorCat.GappedBoundary.Excitation

/-!
# Boundary excitations and module endofunctors

A module endofunctor `F` of `M` is the boundary excitation with spaces `Hom(a, F b)`, on which a
string `x` acts by `g ↦ (x ⊴ₗ g) ≫ μ`.

* `TensorCat.BoundaryStrip.excitation`: this excitation, and `excitationFunctor` the functor it
  gives on the dual category with the opposite composition.
* `TensorCat.BoundaryStrip.excitationFusion`: composing exhibits the excitation of `F ⊗ G` as the
  fusion of those of `F` and of `G`.
* `TensorCat.BoundaryStrip.nonempty_fusionEquivalence`: over a finite semisimple category the
  functor is an equivalence carrying composition to fusion.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Opposite
open Functor.LaxLeftLinear

noncomputable section

namespace TensorCat.BoundaryStrip

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

section Profunctor

open BoundaryExcitation

variable (E : BoundaryExcitation k C M)

/-- The profunctor underlying a boundary excitation. -/
def excitationProfunctor : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k where
  obj b :=
    { obj := fun a => E.obj a.unop b
      map := fun f => ModuleCat.ofHom (E.mapLeft b f.unop)
      map_id := fun _ => ModuleCat.hom_ext (LinearMap.ext fun e => E.mapLeft_id _ _ e)
      map_comp := fun f g => ModuleCat.hom_ext
        (LinearMap.ext fun e => E.mapLeft_comp b g.unop f.unop e) }
  map g :=
    { app := fun a => ModuleCat.ofHom (E.mapRight a.unop g)
      naturality := fun _ _ f => ModuleCat.hom_ext
        (LinearMap.ext fun e => E.mapRight_mapLeft f.unop g e) }
  map_id _ := NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun e => E.mapRight_id _ _ e))
  map_comp f g := NatTrans.ext (funext fun a =>
    ModuleCat.hom_ext (LinearMap.ext fun e => E.mapRight_comp a.unop f g e))

instance excitationProfunctor_obj_additive (b : M) :
    ((excitationProfunctor E).obj b).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext ((E.mapLeft b).map_add f.unop g.unop)

instance excitationProfunctor_additive : (excitationProfunctor E).Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun a =>
    ModuleCat.hom_ext ((E.mapRight a.unop).map_add f g))

instance excitationProfunctor_finite (b : M) (a : Mᵒᵖ) :
    Module.Finite k (((excitationProfunctor E).obj b).obj a) :=
  E.finite a.unop b

/-- The strips of a boundary excitation act on its profunctor. -/
def excitationStripAction : StripAction k C (excitationProfunctor E) where
  σ X a b := E.strip X b a
  σ_left X _ _ f b y := E.strip_mapRight X b f y
  σ_right X a _ _ f y := E.strip_mapLeft X a f y
  σ_slide φ a b y := E.strip_slide φ b a y
  σ_tensor X Y a b := fun (y : E.obj b a) => by
    change E.mapRight _ (αₗ X Y a).hom (E.strip (X ⊗ Y) b a y) =
      E.mapLeft _ (αₗ X Y b).hom (E.strip X _ _ (E.strip Y b a y))
    rw [E.strip_tensor, E.mapRight_mapLeft, ← E.mapRight_comp, Iso.inv_hom_id, E.mapRight_id]
  σ_unit a b := fun (y : E.obj b a) => by
    change E.mapRight _ (λₗ[C] a).hom (E.strip (𝟙_ C) b a y) = E.mapLeft _ (λₗ[C] b).hom y
    rw [E.strip_unit, E.mapRight_mapLeft, ← E.mapRight_comp, Iso.inv_hom_id, E.mapRight_id]

end Profunctor

variable [Preadditive C] [Linear k C] [ActionLinear k C M]

section Functor

variable [IsLocallyFinite k M]

/-- The boundary excitation of a module endofunctor `F`: the spaces `Hom(a, F b)`. -/
def excitation (F : ModuleEnd k C M) : BoundaryExcitation k C M where
  obj a b := ModuleCat.of k (a ⟶ F.toFunctor.obj b)
  finite _ _ := IsLocallyFinite.finite_hom _ _
  mapLeft {a a'} b :=
    LinearMap.mk₂ k (fun (f : a' ⟶ a) (e : a ⟶ F.toFunctor.obj b) => f ≫ e) (by simp) (by simp)
      (by simp) (by simp)
  mapRight a {b b'} :=
    LinearMap.mk₂ k (fun (g : b ⟶ b') (e : a ⟶ F.toFunctor.obj b) => e ≫ F.toFunctor.map g)
      (by simp) (by simp) (by simp) (by simp)
  strip x a b := lineatorMap F.toFunctor x b a
  mapLeft_id _ _ e := Category.id_comp e
  mapLeft_comp _ f g e := Category.assoc f g e
  mapRight_id _ _ e := (congrArg (e ≫ ·) (F.toFunctor.map_id _)).trans (Category.comp_id e)
  mapRight_comp _ {_ _ _} f g e :=
    (congrArg (e ≫ ·) (F.toFunctor.map_comp f g)).trans (Category.assoc e _ _).symm
  mapRight_mapLeft f g e := Category.assoc f e (F.toFunctor.map g)
  strip_mapLeft x _ _ b f e := (homAction F.toFunctor).σ_right x b f e
  strip_mapRight x a _ _ f e := (homAction F.toFunctor).σ_left x f a e
  strip_slide φ a b e := (homAction F.toFunctor).σ_slide φ b a e
  strip_tensor x y a b e := by
    have h := (homAction F.toFunctor).σ_tensor x y b a e
    change ((x ⊗ y) ⊴ₗ e ≫ μₗ F.toFunctor (x ⊗ y) b) ≫ F.toFunctor.map (αₗ x y b).hom =
      (αₗ x y a).hom ≫ x ⊴ₗ (y ⊴ₗ e ≫ μₗ F.toFunctor y b) ≫ μₗ F.toFunctor x (y ⊙ₗ b) at h
    change (x ⊗ y) ⊴ₗ e ≫ μₗ F.toFunctor (x ⊗ y) b = (αₗ x y a).hom ≫
      (x ⊴ₗ (y ⊴ₗ e ≫ μₗ F.toFunctor y b) ≫ μₗ F.toFunctor x (y ⊙ₗ b)) ≫
        F.toFunctor.map (αₗ x y b).inv
    rw [← cancel_mono (F.toFunctor.map (αₗ x y b).hom), h]
    simp
  strip_unit a b e := by
    have h := (homAction F.toFunctor).σ_unit (C := C) b a e
    change ((𝟙_ C) ⊴ₗ e ≫ μₗ F.toFunctor (𝟙_ C) b) ≫ F.toFunctor.map (λₗ[C] b).hom =
      (λₗ[C] a).hom ≫ e at h
    change (𝟙_ C) ⊴ₗ e ≫ μₗ F.toFunctor (𝟙_ C) b =
      (λₗ[C] a).hom ≫ e ≫ F.toFunctor.map (λₗ[C] b).inv
    rw [← cancel_mono (F.toFunctor.map (λₗ[C] b).hom), h]
    simp [← Functor.map_comp]

variable (k C M) in
/-- A module endofunctor, with the opposite composition, read as a boundary excitation. -/
def excitationFunctor : oppositeDualCat k C M ⥤ BoundaryExcitation k C M where
  obj F := excitation F.unmop
  map {F _} ν :=
    { app := fun a b =>
        { toFun := fun e : a ⟶ F.unmop.toFunctor.obj b =>
            e ≫ (ModuleEnd.natTrans ν.unmop).app b
          map_add' := fun e e' => Preadditive.add_comp _ _ _ e e' _
          map_smul' := fun r e => Linear.smul_comp _ _ _ r e _ }
      mapLeft_app := fun _ f e => Category.assoc f e _
      mapRight_app := fun _ _ _ f e =>
        ((Category.assoc e (F.unmop.toFunctor.map f) _).trans (congrArg (e ≫ ·)
          ((ModuleEnd.natTrans ν.unmop).naturality f))).trans (Category.assoc e _ _).symm
      strip_app := fun x a b e => isStripHom_natOfHom ν.unmop x b a e }
  map_id _ := BoundaryExcitation.Hom.ext (funext₂ fun _ _ => LinearMap.ext fun e =>
    Category.comp_id e)
  map_comp _ _ := BoundaryExcitation.Hom.ext (funext₂ fun _ _ => LinearMap.ext fun e =>
    (Category.assoc e _ _).symm)

/-- The functor to boundary excitations is faithful. -/
instance excitationFunctor_faithful : (excitationFunctor k C M).Faithful where
  map_injective {F G} f g h := by
    refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun b => ?_)
    have h' := congrArg
      (fun t => BoundaryExcitation.Hom.app t _ b (𝟙 (F.unmop.toFunctor.obj b))) h
    change 𝟙 _ ≫ _ = 𝟙 _ ≫ _ at h'
    simpa using h'

/-- The functor to boundary excitations is full. -/
instance excitationFunctor_full : (excitationFunctor k C M).Full where
  map_surjective {F G} η := by
    let τ : F.unmop.toFunctor ⋙ linearYoneda k M ⟶ G.unmop.toFunctor ⋙ linearYoneda k M :=
      { app := fun b =>
          { app := fun a => ModuleCat.ofHom (η.app a.unop b)
            naturality := fun _ _ f => ModuleCat.hom_ext
              (LinearMap.ext fun e => η.mapLeft_app b f.unop e) }
        naturality := fun b b' g => NatTrans.ext (funext fun a =>
          ModuleCat.hom_ext (LinearMap.ext fun e => η.mapRight_app a.unop g e)) }
    obtain ⟨ν, hν⟩ := (oppositeDualHomStripEquiv k C M F G).surjective
      ⟨τ, fun X b a e => η.strip_app X a b e⟩
    refine ⟨ν, BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun e => ?_)⟩
    exact congrArg (fun t => ((t.1.app b).app (op a)) e) hν

/-- The pairing `x, y ↦ y ≫ G x` exhibits the excitation of `F ⊗ G = G ∘ F` as the fusion of
those of `F` and of `G`. -/
def excitationFusion (F G : oppositeDualCat k C M) :
    BoundaryExcitation.Fusion ((excitationFunctor k C M).obj F)
      ((excitationFunctor k C M).obj G) ((excitationFunctor k C M).obj (F ⊗ G)) where
  pairing a b c := fuse k F.unmop G.unmop c b a
  pairing_mapLeft b c f e e' := Category.assoc f e' _
  pairing_mapRight a b {_ _} f e e' :=
    (congrArg (e' ≫ ·) (G.unmop.toFunctor.map_comp e _)).trans (Category.assoc e' _ _).symm
  balanced a {b b'} c f e e' := fuse_balanced F.unmop G.unmop e f e'
  pairing_strip x a b c e e' := (fuse_strip F.unmop G.unmop x e e').symm
  universal a c N ν hν := existsUnique_fuse_desc F.unmop G.unmop (V := N) ν
    fun b b' f u g => hν u f g

end Functor

variable [IsAlgClosed k] [RightRigidCategory C] [IsFiniteAbelian k M] [IsSemisimple M]

/-- Over a finite semisimple category every boundary excitation is that of a module
endofunctor. -/
instance excitationFunctor_essSurj : (excitationFunctor k C M).EssSurj where
  mem_essImage E := by
    obtain ⟨F, e, he⟩ := exists_oppositeDualCat (excitationStripAction E)
      (fun b _ _ r f => ModuleCat.hom_ext ((E.mapLeft b).map_smul r f))
      (fun r f a => ModuleCat.hom_ext ((E.mapRight a.unop).map_smul r f))
    refine ⟨F, ⟨{
      hom :=
        { app := fun a b => ((e.hom.app b).app (op a)).hom
          mapLeft_app := fun b f y => obj_map_apply e.hom b f.op y
          mapRight_app := fun a _ _ f y => map_apply e.hom f (op a) y
          strip_app := fun x a b y => he x b a y }
      inv :=
        { app := fun a b => ((e.inv.app b).app (op a)).hom
          mapLeft_app := fun b f y => obj_map_apply e.inv b f.op y
          mapRight_app := fun a _ _ f y => map_apply e.inv f (op a) y
          strip_app := fun x a b y => ?_ }
      hom_inv_id := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun y =>
        hom_inv_apply e b (op a) y)
      inv_hom_id := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun y =>
        hom_inv_apply e.symm b (op a) y) }⟩⟩
    obtain ⟨z, rfl⟩ : ∃ z, (e.hom.app b).app (op a) z = y :=
      ⟨_, hom_inv_apply e.symm b (op a) y⟩
    refine (congrArg ((e.inv.app _).app _) (he x b a z)).symm.trans ?_
    refine (hom_inv_apply e _ _ _).trans ?_
    exact (congrArg (fun t => x ⊴ₗ t ≫ μₗ F.unmop.toFunctor x b) (hom_inv_apply e b (op a) z)).symm

/-- **The boundary excitations with fusion are the module endofunctors with the opposite
composition.** -/
theorem nonempty_fusionEquivalence :
    Nonempty (BoundaryExcitation.FusionEquivalence (k := k) (C := C) (M := M)
      (oppositeDualCat k C M)) := by
  have : (excitationFunctor k C M).IsEquivalence := { }
  refine ⟨{
    equiv := (excitationFunctor k C M).asEquivalence
    fusion := excitationFusion
    unitIso :=
      { hom :=
          { app := fun a b => LinearMap.id
            mapLeft_app := fun _ _ _ => rfl
            mapRight_app := fun _ _ _ _ _ => rfl
            strip_app := fun x a b (e : a ⟶ b) => Category.comp_id (x ⊴ₗ e) }
        inv :=
          { app := fun a b => LinearMap.id
            mapLeft_app := fun _ _ _ => rfl
            mapRight_app := fun _ _ _ _ _ => rfl
            strip_app := fun x a b (e : a ⟶ b) => (Category.comp_id (x ⊴ₗ e)).symm }
        hom_inv_id := rfl
        inv_hom_id := rfl }
    map_add_smul := fun {F G} f g r a b x => ?_
    fusion_natural := fun f g a b c x y => (fuse_natTrans f.unmop g.unmop x y).symm
    fusion_assoc := fun F G H a b c d x y z => ?_
    unit_fusion := fun G a b c x y => ?_
    fusion_unit := fun F a b c x y => ?_ }⟩
  · exact (Preadditive.comp_add _ _ _ x _ _).trans
      (congrArg (· + _) (Linear.comp_smul _ _ _ x r _))
  · change (z ≫ H.unmop.toFunctor.map (y ≫ G.unmop.toFunctor.map x)) ≫
        𝟙 (H.unmop.toFunctor.obj (G.unmop.toFunctor.obj (F.unmop.toFunctor.obj d))) =
      (z ≫ H.unmop.toFunctor.map y) ≫ H.unmop.toFunctor.map (G.unmop.toFunctor.map x)
    exact (Category.comp_id _).trans ((congrArg (z ≫ ·) (H.unmop.toFunctor.map_comp y _)).trans
      (Category.assoc _ _ _).symm)
  · exact fuse_unit_left (k := k) G.unmop x y
  · exact fuse_unit_right (k := k) F.unmop x y

end TensorCat.BoundaryStrip
