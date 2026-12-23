/-
Evaluation detects the identity, and crossed pairings with the regular category.
-/
import Canon.Lemmas.TensorCat.Suspension.DualCategory
import Canon.Lemmas.TensorCat.Suspension.RegularHom
import Canon.Lemmas.TensorCat.Suspension.Unitors

/-!
# Evaluation of module functors, and pairings with the regular category

An endofunctor of the category of module functors `X ⟶ T` that does not change evaluation is
isomorphic to the identity. A crossed pairing of the regular module category with `X` whose slice
at the unit is the identity is the action.

## Main results

* `TensorCat.Suspension.HomAt.nonempty_iso_id`: evaluation detects the identity.
* `TensorCat.Suspension.Multi.boxLeaf`: a box of identities in a pairing is the pairing.
* `TensorCat.Suspension.rightActIso`, `TensorCat.Suspension.leftActIso`: recognition of the
  action.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

section Detect

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  {X T : SemisimpleModuleCat.{v, max u v} k A} {x₀ : X.carrier}
  {hx : IsGenerator x₀} {hs : Linear.IsFiniteSemisimple k (X ⟶ T)}

/-- **Evaluation detects the identity.** -/
theorem HomAt.nonempty_iso_id (G : HomAt.module X T x₀ hx hs ⟶ HomAt.module X T x₀ hx hs)
    (e : (HomAt.eval hx hs).reindex ((ShapeMap.ofHom (𝟙 X)).prodMap (ShapeMap.ofHom G)) ≅
      HomAt.eval hx hs) :
    Nonempty (G ≅ 𝟙 (HomAt.module X T x₀ hx hs)) := by
  let φ (F : (HomAt.module X T x₀ hx hs).carrier) :
      HomAt.fn hx hs (G.functor.obj F) ≅ HomAt.fn hx hs F :=
    homIsoMk (NatIso.ofComponents (fun x => Multi.appIso e (x, F)) fun {x y} f => by
      have h := e.hom.nat.naturality (X := (x, F)) (Y := (y, F)) (f, 𝟙 F)
      change ((HomAt.fn hx hs _).functor.map f ≫ (HomAt.lift (G.functor.map (𝟙 F))).1.app y) ≫ _ =
        _ ≫ (HomAt.fn hx hs F).functor.map f ≫ (HomAt.lift (𝟙 F)).1.app y at h
      rw [G.functor.map_id] at h
      rw [show HomAt.lift (𝟙 F) = 𝟙 (HomAt.fn hx hs F) from (HomAt.evalData hx hs).map_id F,
        show HomAt.lift (𝟙 (G.functor.obj F)) = 𝟙 _ from
          (HomAt.evalData hx hs).map_id (G.functor.obj F)] at h
      exact ((congrArg (· ≫ _) (Category.comp_id _).symm).trans h).trans
        (congrArg (_ ≫ ·) (Category.comp_id _))) fun x c => by
      have h := e.hom.comm (.inl ()) (x, F) c
      refine h.trans ?_
      change ((HomAt.eval hx hs).functor.map (𝟙 (x ⊙ᵣ c, G.functor.obj F)) ≫
        δᵣ (HomAt.fn hx hs (G.functor.obj F)).functor x c) ≫ _ = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
  refine ⟨homIsoMk (NatIso.ofComponents (fun F => HomAt.isoMk (φ F)) fun {F F'} b => ?_)
    fun F c => ?_⟩
  · refine Subtype.ext ?_
    have h := e.hom.nat.naturality (X := (x₀, F)) (Y := (x₀, F')) (𝟙 x₀, b)
    change ((HomAt.fn hx hs (G.functor.obj F)).functor.map (𝟙 x₀) ≫
        (HomAt.lift (G.functor.map b)).1.app x₀) ≫ _ =
      _ ≫ (HomAt.fn hx hs F).functor.map (𝟙 x₀) ≫ (HomAt.lift b).1.app x₀ at h
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, HomAt.lift_app,
      HomAt.lift_app] at h
    exact ((congrArg (· ≫ _) (Category.id_comp _).symm).trans h).trans
      (congrArg (_ ≫ ·) (Category.id_comp _))
  · refine Subtype.ext ?_
    have h := e.hom.comm (.inr ()) (x₀, F) c
    change _ ≫ 𝟙 _ = (((HomAt.fn hx hs _).functor.map (𝟙 x₀) ≫
      (HomAt.lift (δᵣ G.functor F c)).1.app x₀) ≫ 𝟙 _) ≫ _ at h
    rw [CategoryTheory.Functor.map_id, HomAt.lift_app, Category.id_comp, Category.comp_id,
      Category.comp_id] at h
    exact (Category.comp_id _).trans h

end Detect

section Regular

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {X Y T : SemisimpleModuleCat.{v, u} k A}

/-- A box of identities in a pairing is the pairing. -/
def Multi.boxLeaf (q : Pairing X Y T) : q.box (leafProbe X) (leafProbe Y) ≅ q :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t
    · change 𝟙 _ ≫ (q.lin (.inl ()) i c).hom = (q.functor.map (𝟙 (i.1 ⊙ᵣ c, i.2)) ≫
        (q.lin (.inl ()) i c).hom) ≫ 𝟙 _ ⊵ᵣ c
      simp
    · change 𝟙 _ ≫ (q.lin (.inr ()) i c).hom = (q.functor.map (𝟙 (i.1, i.2 ⊙ᵣ c)) ≫
        (q.lin (.inr ()) i c).hom) ≫ 𝟙 _ ⊵ᵣ c
      simp

/-- A slice of a one-variable functor along an identity is the functor. -/
def Multi.leafReindexId (Θ : Multi (ActionShape.leaf X) T) :
    Θ.reindex (ShapeMap.ofHom (𝟙 X)) ≅ Θ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s x c => by
    change 𝟙 _ ≫ (Θ.lin () x c).hom =
      (Θ.functor.map (𝟙 _) ≫ (Θ.lin () x c).hom) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- Isomorphic functors of one variable give isomorphic module functors. -/
def Multi.toHomMapIso {Θ Θ' : Multi (ActionShape.leaf X) T} (e : Θ ≅ Θ') : toHom Θ ≅ toHom Θ' :=
  isDense_leafProbe.liftIso (toHomIso Θ ≪≫ e ≪≫ (toHomIso Θ').symm)

variable [IsFiniteAbelian k A] [IsSemisimple A] [BraidedCategory A]

/-- A crossed pairing with the regular category whose slice at the unit is the identity is the
action. -/
def rightActIso {q : Pairing X (regular k A) X} (hq : q.Crossed)
    (e : q.left (𝟙_ A) ≅ Multi.leafProbe X) : q ≅ rightAct X :=
  let i : Multi.toHom (q.left (𝟙_ A)) ≅ 𝟙 X := Multi.isDense_leafProbe.liftIso
    (Multi.toHomIso _ ≪≫ e ≪≫ (Multi.pushId _).symm)
  (regularLift hq).symm ≪≫ ((rightAct X).restrict X).mapIso i ≪≫ Multi.pushId _

/-- The same with the regular category first. -/
def leftActIso {q : Pairing (regular k A) X X} (hq : q.Crossed)
    (e : q.right (𝟙_ A) ≅ Multi.leafProbe X) : q ≅ leftAct X :=
  have h := hq.flip
  let e' : q.flip.left (𝟙_ A) ≅ Multi.leafProbe X :=
    Multi.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) (fun s x c => by
        change 𝟙 _ ≫ (q.lin (.inr ()) (𝟙_ A, x) c).hom =
          (q.lin (.inr ()) (𝟙_ A, x) c).hom ≫ 𝟙 _ ⊵ᵣ c
        simp) ≪≫ e
  let i := letI := reverseBraiding A
    rightActIso h e'
  (Multi.flipFlip q).symm ≪≫ Multi.flipIso i

end Regular

end TensorCat.Suspension

end
