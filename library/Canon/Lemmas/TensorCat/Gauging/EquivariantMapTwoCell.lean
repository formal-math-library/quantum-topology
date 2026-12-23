/-
Transformations between equivariantized functors come from equivariant transformations.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap
import Canon.Lemmas.TensorCat.EquivariantFusion.InducedFunctor
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding

/-!
# The equivariantization is fully faithful on transformations

Let `(F, e)` and `(F', e')` be equivariant monoidal functors between actions of a finite group on
`C` and `D`.  Every object of `C` is a retract of the underlying object of its induced object, so
a transformation `F ⟶ F'` is determined by the transformation of the equivariantizations.
Conversely a monoidal transformation `β` of the equivariantizations that fixes the points of the
induced object of the unit object commutes with the projections of the induced objects onto their
summands, hence is the transformation of one monoidal transformation compatible with `e` and
`e'`.

* `TensorCat.Equivariant.natTrans_ext_of_underlying`: uniqueness.
* `TensorCat.Equivariant.existsUnique_mapNatTrans`: existence and uniqueness.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] [Fintype G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {a : GroupAction G C} {a' : GroupAction G D}

variable (a) in
/-- An object is a summand of its induced object: the inclusion. -/
noncomputable def toInd (X : C) : X ⟶ ⨁ indFamily a X :=
  a.unitIso.inv.app X ≫ biproduct.ι (indFamily a X) 1

variable (a) in
/-- An object is a summand of its induced object: the projection. -/
noncomputable def ofInd (X : C) : ⨁ indFamily a X ⟶ X :=
  biproduct.π (indFamily a X) 1 ≫ a.unitIso.hom.app X

/-- The inclusion followed by the projection. -/
@[reassoc]
theorem toInd_ofInd (X : C) : toInd a X ≫ ofInd a X = 𝟙 X := by
  rw [toInd, ofInd, Category.assoc, biproduct.ι_π_self_assoc, Iso.inv_hom_id_app]
  rfl

/-- The inclusion is natural. -/
theorem toInd_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ toInd a Y = toInd a X ≫ biproduct.map fun g => (a.F g).map f := by
  have n := a.unitIso.inv.naturality f
  simp only [Functor.id_map] at n
  rw [toInd, toInd, Category.assoc, biproduct.ι_map, reassoc_of% n]

/-- The projection is natural. -/
theorem ofInd_naturality {X Y : C} (f : X ⟶ Y) :
    (biproduct.map fun g => (a.F g).map f) ≫ ofInd a Y = ofInd a X ≫ f := by
  rw [ofInd, ofInd, biproduct.map_π_assoc, Category.assoc, a.unitIso.hom.naturality]
  rfl

variable {F F' : C ⥤ D}

variable (a) in
omit [MonoidalCategory D] in
/-- Two transformations that agree on the underlying objects of the equivariant objects are
equal. -/
theorem natTrans_ext_of_underlying [∀ g, (a.F g).Additive] {α α' : F ⟶ F'}
    (h : ∀ Y : Equivariant a, α.app Y.obj = α'.app Y.obj) : α = α' := by
  ext X
  rw [← Category.id_comp (α.app X), ← Category.id_comp (α'.app X), ← F.map_id,
    ← toInd_ofInd (a := a), F.map_comp, Category.assoc, Category.assoc, α.naturality,
    α'.naturality]
  exact congrArg (fun t => F.map (toInd a X) ≫ t ≫ F'.map (ofInd a X)) (h (ind a X))

variable [∀ g, (a.F g).Additive] [MonoidalPreadditive C]
  {e : ∀ g : G, a.F g ⋙ F ≅ F ⋙ a'.F g} {e' : ∀ g : G, a.F g ⋙ F' ≅ F' ⋙ a'.F g}
  [F.Monoidal] [F'.Monoidal] [∀ g, NatTrans.IsMonoidal (e g).hom]
  [∀ g, NatTrans.IsMonoidal (e' g).hom]
  {hγ : CompatibleWithγ F e} {hγ' : CompatibleWithγ F' e'}
  {β : mapFunctor hγ ⟶ mapFunctor hγ'}

variable (β) in
/-- The component on `X` induced by a transformation between the equivariantizations. -/
noncomputable def underlyingApp (X : C) : F.obj X ⟶ F'.obj X :=
  F.map (toInd a X) ≫ (β.app (ind a X)).1 ≫ F'.map (ofInd a X)

omit [MonoidalPreadditive C] [∀ g, NatTrans.IsMonoidal (e g).hom]
  [∀ g, NatTrans.IsMonoidal (e' g).hom] [F.Monoidal] [F'.Monoidal] in
/-- The induced components are natural. -/
theorem underlyingApp_naturality {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ underlyingApp β Y = underlyingApp β X ≫ F'.map f := by
  have h := congrArg Subtype.val (β.naturality (indMap a f))
  change F.map (indMap a f).1 ≫ (β.app (ind a Y)).1 =
    (β.app (ind a X)).1 ≫ F'.map (indMap a f).1 at h
  have key : ∀ (b : F.obj (⨁ indFamily a X) ⟶ F'.obj (⨁ indFamily a X))
      (b' : F.obj (⨁ indFamily a Y) ⟶ F'.obj (⨁ indFamily a Y)),
      F.map (biproduct.map fun g => (a.F g).map f) ≫ b' =
        b ≫ F'.map (biproduct.map fun g => (a.F g).map f) →
      F.map f ≫ F.map (toInd a Y) ≫ b' ≫ F'.map (ofInd a Y) =
        (F.map (toInd a X) ≫ b ≫ F'.map (ofInd a X)) ≫ F'.map f := fun b b' hb => by
    rw [← F.map_comp_assoc, toInd_naturality, F.map_comp, Category.assoc, reassoc_of% hb,
      ← F'.map_comp, ofInd_naturality, F'.map_comp, Category.assoc, Category.assoc]
  exact key _ _ h

/-- A point acting on an induced object, as a morphism of equivariant objects. -/
noncomputable def indActMor (X : C) : ind a (𝟙_ C) ⊗ ind a X ⟶ ind a X :=
  μ (indFunctor a) (𝟙_ C) X ≫ indMap a (λ_ X).hom

variable [NatTrans.IsMonoidal β]
  (hA : ∀ g, ε F ≫ F.map (indPoint a g) ≫ (β.app (ind a (𝟙_ C))).1 =
    ε F' ≫ F'.map (indPoint a g))

include hA in
/-- A transformation that fixes the points commutes with the projections onto the summands. -/
theorem map_π_ι_comp_app (X : C) (g : G) :
    F.map (biproduct.π (indFamily a X) g ≫ biproduct.ι (indFamily a X) g) ≫
        (β.app (ind a X)).1 =
      (β.app (ind a X)).1 ≫
        F'.map (biproduct.π (indFamily a X) g ≫ biproduct.ι (indFamily a X) g) := by
  have hm : (indActMor X : ind a (𝟙_ C) ⊗ ind a X ⟶ _).1 =
      indMulHom a (𝟙_ C) X ≫ biproduct.map fun x => (a.F x).map (λ_ X).hom := rfl
  have hp : biproduct.π (indFamily a X) g ≫ biproduct.ι (indFamily a X) g =
      (λ_ (⨁ indFamily a X)).inv ≫ indPoint a g ▷ (⨁ indFamily a X) ≫
        (indActMor X : ind a (𝟙_ C) ⊗ ind a X ⟶ _).1 := by
    rw [hm]
    exact (((λ_ _).inv ≫= indPoint_whiskerRight_comp a X g).trans
      (Iso.inv_hom_id_assoc _ _)).symm
  have hn := congrArg Subtype.val (β.naturality (indActMor X))
  have ht := congrArg Subtype.val
    (NatTrans.IsMonoidal.tensor (τ := β) (ind a (𝟙_ C)) (ind a X))
  rw [comp_val, comp_val, tensorHom_val] at ht
  change μ F (⨁ indFamily a (𝟙_ C)) (⨁ indFamily a X) ≫ _ =
    ((β.app (ind a (𝟙_ C))).1 ⊗ₘ (β.app (ind a X)).1) ≫
      μ F' (⨁ indFamily a (𝟙_ C)) (⨁ indFamily a X) at ht
  have key : ∀ (m : (⨁ indFamily a (𝟙_ C)) ⊗ (⨁ indFamily a X) ⟶ ⨁ indFamily a X)
      (b : F.obj ((⨁ indFamily a (𝟙_ C)) ⊗ (⨁ indFamily a X)) ⟶
        F'.obj ((⨁ indFamily a (𝟙_ C)) ⊗ (⨁ indFamily a X)))
      (b₀ : F.obj (⨁ indFamily a (𝟙_ C)) ⟶ F'.obj (⨁ indFamily a (𝟙_ C)))
      (b₁ : F.obj (⨁ indFamily a X) ⟶ F'.obj (⨁ indFamily a X)),
      F.map m ≫ b₁ = b ≫ F'.map m →
      μ F _ _ ≫ b = (b₀ ⊗ₘ b₁) ≫ μ F' _ _ →
      ε F ≫ F.map (indPoint a g) ≫ b₀ = ε F' ≫ F'.map (indPoint a g) →
      F.map ((λ_ _).inv ≫ indPoint a g ▷ _ ≫ m) ≫ b₁ =
        b₁ ≫ F'.map ((λ_ _).inv ≫ indPoint a g ▷ _ ≫ m) := fun m b b₀ b₁ h₁ h₂ h₃ => by
    rw [F.map_comp, F.map_comp, F'.map_comp, F'.map_comp, Category.assoc, Category.assoc, h₁,
      ← Functor.LaxMonoidal.left_unitality_inv, ← Functor.LaxMonoidal.left_unitality_inv]
    simp only [Category.assoc]
    rw [← μ_natural_left_assoc, reassoc_of% h₂, ← μ_natural_left_assoc, tensorHom_def_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h₃, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, comp_whiskerRight_assoc]
  exact ((congrArg (fun t => F.map t ≫ (β.app (ind a X)).1) hp).trans
    (key _ _ _ _ hn ht (hA g))).trans
      (congrArg (fun t => (β.app (ind a X)).1 ≫ F'.map t) hp.symm)

include hA in
/-- At the underlying object of an equivariant object the induced component is the
transformation. -/
theorem underlyingApp_obj (Y : Equivariant a) : underlyingApp β Y.obj = (β.app Y).1 := by
  let q : ind a Y.obj ⟶ Y := indLift (𝟙 Y.obj)
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ⨁ indFamily a Y.obj ⟶ Y.obj, q₁ = q.1 := ⟨_, rfl⟩
  have hι : biproduct.ι (indFamily a Y.obj) 1 ≫ q₁ = a.unitIso.hom.app Y.obj := by
    rw [hq₁]
    refine (ι_indLift (𝟙 Y.obj) 1).trans ?_
    rw [CategoryTheory.Functor.map_id, Category.id_comp, u_one_hom]
  have hq : biproduct.π (indFamily a Y.obj) 1 ≫ biproduct.ι (indFamily a Y.obj) 1 ≫ q₁ =
      ofInd a Y.obj := congrArg (biproduct.π (indFamily a Y.obj) 1 ≫ ·) hι
  have hiq : toInd a Y.obj ≫ q₁ = 𝟙 Y.obj :=
    (Category.assoc _ _ _).trans ((congrArg (a.unitIso.inv.app Y.obj ≫ ·) hι).trans
      (a.unitIso.inv_hom_id_app Y.obj))
  have hi : toInd a Y.obj ≫ biproduct.π (indFamily a Y.obj) 1 ≫ biproduct.ι (indFamily a Y.obj) 1 =
      toInd a Y.obj := by
    rw [toInd, Category.assoc, biproduct.ι_π_self_assoc]
  have hn := congrArg Subtype.val (β.naturality q)
  change F.map q.1 ≫ _ = _ ≫ F'.map q.1 at hn
  have hd := map_π_ι_comp_app hA Y.obj 1
  have key : ∀ (q₀ : ⨁ indFamily a Y.obj ⟶ Y.obj)
      (b : F.obj (⨁ indFamily a Y.obj) ⟶ F'.obj (⨁ indFamily a Y.obj))
      (b₀ : F.obj Y.obj ⟶ F'.obj Y.obj),
      biproduct.π (indFamily a Y.obj) 1 ≫ biproduct.ι (indFamily a Y.obj) 1 ≫ q₀ =
        ofInd a Y.obj →
      toInd a Y.obj ≫ q₀ = 𝟙 Y.obj →
      F.map q₀ ≫ b₀ = b ≫ F'.map q₀ →
      F.map (biproduct.π (indFamily a Y.obj) 1 ≫ biproduct.ι (indFamily a Y.obj) 1) ≫ b =
        b ≫ F'.map (biproduct.π (indFamily a Y.obj) 1 ≫ biproduct.ι (indFamily a Y.obj) 1) →
      F.map (toInd a Y.obj) ≫ b ≫ F'.map (ofInd a Y.obj) = b₀ := fun q₀ b b₀ h₁ h₂ h₃ h₄ => by
    rw [← h₁, ← Category.assoc (biproduct.π _ 1), F'.map_comp, ← reassoc_of% h₄, ← h₃,
      ← F.map_comp_assoc, hi, ← F.map_comp_assoc, h₂, F.map_id, Category.id_comp]
  exact key q₁ _ _ hq hiq (by rw [hq₁]; exact hn) hd

include hA in
/-- A monoidal transformation between the equivariantizations that fixes the points is that of
exactly one monoidal transformation compatible with the isomorphisms of the two equivariant
functors. -/
theorem existsUnique_mapNatTrans :
    ∃! α : F ⟶ F', NatTrans.IsMonoidal α ∧
      ∃ hα : CompatibleWithAction e e' α, mapNatTrans hγ hγ' hα = β := by
  let α : F ⟶ F' :=
    { app := underlyingApp β
      naturality := fun _ _ f => underlyingApp_naturality f }
  have hαβ : ∀ Y : Equivariant a, α.app Y.obj = (β.app Y).1 := underlyingApp_obj hA
  have hαind : ∀ X, α.app (⨁ indFamily a X) = (β.app (ind a X)).1 := fun X => hαβ (ind a X)
  have hret : ∀ (G' : C ⥤ D) {X : C} {Z : D} {f f' : Z ⟶ G'.obj X},
      f ≫ G'.map (toInd a X) = f' ≫ G'.map (toInd a X) → f = f' := fun G' X Z f f' h => by
    have h' := h =≫ G'.map (ofInd a X)
    simpa only [Category.assoc, ← G'.map_comp, toInd_ofInd, G'.map_id, Category.comp_id] using h'
  have hequiv : ∀ (g : G) (Y : Equivariant a),
      α.app ((a.F g).obj Y.obj) ≫ (e' g).hom.app Y.obj =
        (e g).hom.app Y.obj ≫ (a'.F g).map (α.app Y.obj) := fun g Y => by
    have h := (β.app Y).2 g
    rw [← hαβ] at h
    change (a'.F g).map (α.app Y.obj) ≫ (e' g).inv.app Y.obj ≫ F'.map (Y.u g).hom =
      ((e g).inv.app Y.obj ≫ F.map (Y.u g).hom) ≫ α.app Y.obj at h
    rw [Category.assoc, α.naturality, ← Category.assoc, ← Category.assoc, cancel_mono] at h
    rw [← cancel_mono ((e' g).inv.app Y.obj), Category.assoc, Category.assoc, h,
      Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  have hcompat : CompatibleWithAction e e' α := fun g X => by
    refine hret (F' ⋙ a'.F g) ?_
    have h := hequiv g (ind a X)
    change α.app ((a.F g).obj (⨁ indFamily a X)) ≫ (e' g).hom.app (⨁ indFamily a X) =
      (e g).hom.app (⨁ indFamily a X) ≫ (a'.F g).map (α.app (⨁ indFamily a X)) at h
    have n₁ := (e' g).hom.naturality (toInd a X)
    have n₂ := (e g).hom.naturality (toInd a X)
    simp only [Functor.comp_obj, Functor.comp_map] at n₁ n₂ ⊢
    rw [Category.assoc, Category.assoc, ← n₁, ← Functor.map_comp, ← α.naturality,
      Functor.map_comp, ← reassoc_of% n₂, ← α.naturality_assoc, h]
  have hunit : ε F ≫ α.app (𝟙_ C) = ε F' := by
    have h := congrArg Subtype.val (NatTrans.IsMonoidal.unit (τ := β))
    exact (congrArg (ε F ≫ ·) (hαβ (𝟙_ (Equivariant a)))).trans h
  have htensor : ∀ X Y : C, μ F X Y ≫ α.app (X ⊗ Y) = (α.app X ⊗ₘ α.app Y) ≫ μ F' X Y :=
    fun X Y => by
      have h := congrArg Subtype.val
        (NatTrans.IsMonoidal.tensor (τ := β) (ind a X) (ind a Y))
      rw [comp_val, comp_val, tensorHom_val, ← hαβ, ← hαβ, ← hαβ] at h
      change μ F (⨁ indFamily a X) (⨁ indFamily a Y) ≫
          α.app ((⨁ indFamily a X) ⊗ (⨁ indFamily a Y)) =
        (α.app (⨁ indFamily a X) ⊗ₘ α.app (⨁ indFamily a Y)) ≫
          μ F' (⨁ indFamily a X) (⨁ indFamily a Y) at h
      have hcancel : ∀ {Z : D} {f f' : Z ⟶ F'.obj (X ⊗ Y)},
          f ≫ F'.map (toInd a X ⊗ₘ toInd a Y) = f' ≫ F'.map (toInd a X ⊗ₘ toInd a Y) → f = f' :=
        fun {Z f f'} hf => by
          have h' := hf =≫ F'.map (ofInd a X ⊗ₘ ofInd a Y)
          simpa only [Category.assoc, ← F'.map_comp, tensorHom_comp_tensorHom, toInd_ofInd,
            id_tensorHom_id, F'.map_id, Category.comp_id] using h'
      refine hcancel ?_
      rw [Category.assoc, Category.assoc, ← α.naturality, ← μ_natural, ← μ_natural_assoc, h,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, α.naturality,
        α.naturality]
  refine ⟨α, ⟨⟨hunit, htensor⟩, hcompat, ?_⟩, fun α' hα' => ?_⟩
  · refine NatTrans.ext (funext fun Y => hom_ext ?_)
    exact hαβ Y
  · obtain ⟨-, h', hmap⟩ := hα'
    refine natTrans_ext_of_underlying a fun Y => ?_
    rw [hαβ, ← hmap]
    rfl

end Equivariant

end TensorCat
