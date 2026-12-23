import Canon.Other.Proofs.Category.Fusion.DualCategory
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso

/-!
# Module categories with a free generator

Let acting on an object `m` of a module category `M` over `C` be an equivalence of `C` with `M`.
Then module endofunctors of `M` are determined by their values at `m`, and every object of `M` is
the value at `m` of a module endofunctor.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

namespace Canon

universe w v u v' u'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u'} [Category.{v'} M]

section Action

variable [MonoidalLeftAction C M]

/-- Acting on a fixed object is linear over the regular action. -/
@[instance_reducible]
def actionRightLeftLinear (a : M) : (actionRight C a).LeftLinear C :=
  leftLinearOfIso (fun c x => (αₗ c x a).symm)
    (fun {c c'} f x => by
      show f ⊵ₗ (x ⊙ₗ a : M) ≫ (αₗ c' x a).inv = (αₗ c x a).inv ≫ (f ▷ x) ⊵ₗ a
      simp [MonoidalLeftAction.whiskerRight_actionHomLeft, -actionHomLeft_action])
    (fun c {x x'} f => by
      show c ⊴ₗ f ⊵ₗ a ≫ (αₗ c x' a).inv = (αₗ c x a).inv ≫ (c ◁ f) ⊵ₗ a
      simp)
    (fun c c' x => by
      show (αₗ (c ⊗ c') x a).inv ≫ (α_ c c' x).hom ⊵ₗ a =
        (αₗ c c' (x ⊙ₗ a)).hom ≫ c ⊴ₗ (αₗ c' x a).inv ≫ (αₗ c (c' ⊗ x) a).inv
      rw [← cancel_epi (αₗ (c ⊗ c') x a).hom, ← cancel_mono (αₗ c (c' ⊗ x) a).hom,
        ← cancel_mono (c ⊴ₗ (αₗ c' x a).hom)]
      simp [MonoidalLeftAction.associator_actionHom])
    (fun x => by
      show (λₗ (x ⊙ₗ a : M)).hom = (αₗ (𝟙_ C) x a).inv ≫ (λ_ x).hom ⊵ₗ a
      simp)

variable (C) (m : M) [(actionRight C m).IsEquivalence]

/-- The inverse of acting on `m`, at the object `x`. -/
noncomputable def coordIso (x : M) : (actionRight C m).inv.obj x ⊙ₗ m ≅ x :=
  (actionRight C m).asEquivalence.counitIso.app x

theorem coordIso_naturality {x y : M} (f : x ⟶ y) :
    ((actionRight C m).inv.map f) ⊵ₗ m ≫ (coordIso C m y).hom = (coordIso C m x).hom ≫ f :=
  (actionRight C m).asEquivalence.counitIso.hom.naturality f

variable {C}

/-- The compatibility of the inverse of acting on `m` with the action. -/
noncomputable def coordμ (c : C) (x : M) :
    c ⊗ (actionRight C m).inv.obj x ≅ (actionRight C m).inv.obj (c ⊙ₗ x) :=
  (actionRight C m).preimageIso
    (αₗ c _ m ≪≫ (actionLeft M c).mapIso (coordIso C m x) ≪≫ (coordIso C m (c ⊙ₗ x)).symm)

theorem coordμ_hom_comp (c : C) (x : M) :
    (coordμ m c x).hom ⊵ₗ m ≫ (coordIso C m (c ⊙ₗ x)).hom =
      (αₗ c ((actionRight C m).inv.obj x) m).hom ≫ c ⊴ₗ (coordIso C m x).hom := by
  have h : (coordμ m c x).hom ⊵ₗ m = (αₗ c ((actionRight C m).inv.obj x) m).hom ≫
      c ⊴ₗ (coordIso C m x).hom ≫ (coordIso C m (c ⊙ₗ x)).inv :=
    (actionRight C m).map_preimage _
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse of acting on `m` is linear over the action. -/
@[instance_reducible]
noncomputable def coordLeftLinear : (actionRight C m).inv.LeftLinear C :=
  leftLinearOfIso (coordμ m)
    (fun {c c'} f x => (actionRight C m).map_injective (by
      show (f ▷ _ ≫ (coordμ m c' x).hom) ⊵ₗ m = ((coordμ m c x).hom ≫ _) ⊵ₗ m
      rw [← cancel_mono (coordIso C m (c' ⊙ₗ x)).hom]
      simp only [comp_actionHomLeft, Category.assoc, coordIso_naturality, coordμ_hom_comp,
        reassoc_of% coordμ_hom_comp]
      rw [action_exchange]
      simp [MonoidalLeftAction.whiskerRight_actionHomLeft, -actionHomLeft_action]))
    (fun c {x y} f => (actionRight C m).map_injective (by
      show (c ◁ (actionRight C m).inv.map f ≫ (coordμ m c y).hom) ⊵ₗ m =
        ((coordμ m c x).hom ≫ _) ⊵ₗ m
      rw [← cancel_mono (coordIso C m (c ⊙ₗ y)).hom]
      simp [coordIso_naturality, coordμ_hom_comp, reassoc_of% coordμ_hom_comp,
        ← actionHomRight_comp]))
    (fun c c' x => (actionRight C m).map_injective (by
      show ((coordμ m (c ⊗ c') x).hom ≫ (actionRight C m).inv.map (αₗ c c' x).hom) ⊵ₗ m =
        ((α_ c c' _).hom ≫ c ◁ (coordμ m c' x).hom ≫ (coordμ m c (c' ⊙ₗ x)).hom) ⊵ₗ m
      rw [← cancel_mono (coordIso C m (c ⊙ₗ c' ⊙ₗ x)).hom]
      simp only [comp_actionHomLeft, Category.assoc, coordIso_naturality,
        reassoc_of% coordμ_hom_comp, coordμ_hom_comp, whiskerLeft_actionHomLeft,
        Iso.inv_hom_id_assoc]
      rw [← actionHomRight_comp, coordμ_hom_comp, actionHomRight_comp,
        reassoc_of% associator_actionHom]
      simp))
    (fun x => (actionRight C m).map_injective (by
      show (λ_ ((actionRight C m).inv.obj x)).hom ⊵ₗ m =
        ((coordμ m (𝟙_ C) x).hom ≫ (actionRight C m).inv.map (λₗ x).hom) ⊵ₗ m
      rw [← cancel_mono (coordIso C m x).hom]
      simp only [comp_actionHomLeft, Category.assoc, coordIso_naturality,
        reassoc_of% coordμ_hom_comp]
      rw [← actionUnitIso_hom_naturality, leftUnitor_actionHom, Category.assoc]))

variable [Preadditive M] [Linear k M]

/-- The value of a module endofunctor, computed from its value at `m`. -/
noncomputable def valueIso (G : ModuleFunctor k C M M) (x : M) :
    (actionRight C m).inv.obj x ⊙ₗ G.functor.obj m ≅ G.functor.obj x :=
  Functor.LeftLinear.μₗIso G.functor ((actionRight C m).inv.obj x) m ≪≫
    G.functor.mapIso (coordIso C m x)

theorem valueIso_naturality (G : ModuleFunctor k C M M) {x y : M} (f : x ⟶ y) :
    (actionRight C m).inv.map f ⊵ₗ G.functor.obj m ≫ (valueIso m G y).hom =
      (valueIso m G x).hom ≫ G.functor.map f := by
  show _ ≫ μₗ G.functor _ m ≫ G.functor.map _ = (μₗ G.functor _ m ≫ G.functor.map _) ≫ _
  rw [μₗ_naturality_left_assoc, Category.assoc, ← G.functor.map_comp, ← G.functor.map_comp,
    coordIso_naturality]

theorem valueIso_compatible (G : ModuleFunctor k C M M) (c : C) (x : M) :
    (coordμ m c x).hom ⊵ₗ G.functor.obj m ≫ (valueIso m G (c ⊙ₗ x)).hom =
      (αₗ c ((actionRight C m).inv.obj x) (G.functor.obj m)).hom ≫
        c ⊴ₗ (valueIso m G x).hom ≫ μₗ G.functor c x := by
  show _ ≫ μₗ G.functor _ m ≫ G.functor.map _ =
    _ ≫ c ⊴ₗ (μₗ G.functor _ m ≫ G.functor.map _) ≫ _
  rw [μₗ_naturality_left_assoc, ← G.functor.map_comp, coordμ_hom_comp, G.functor.map_comp,
    reassoc_of% μₗ_associativity, ← μₗ_naturality_right]
  simp

theorem valueIso_compatible_inv (G : ModuleFunctor k C M M) (c : C) (x : M) :
    (valueIso m G (c ⊙ₗ x)).inv ≫ (coordμ m c x).inv ⊵ₗ G.functor.obj m =
      δₗ G.functor c x ≫ c ⊴ₗ (valueIso m G x).inv ≫
        (αₗ c ((actionRight C m).inv.obj x) (G.functor.obj m)).inv := by
  rw [← cancel_epi (valueIso m G (c ⊙ₗ x)).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi ((coordμ m c x).hom ⊵ₗ G.functor.obj m), reassoc_of% valueIso_compatible,
    hom_inv_actionHomLeft]
  simp

/-- Module endofunctors with isomorphic values at the generator are isomorphic. -/
theorem nonempty_iso_of_value (F G : ModuleFunctor k C M M)
    (e : F.functor.obj m ≅ G.functor.obj m) : Nonempty (F ≅ G) := by
  refine ⟨ModuleFunctor.isoMk (NatIso.ofComponents (fun x => (valueIso m F x).symm ≪≫
    (actionLeft M ((actionRight C m).inv.obj x)).mapIso e ≪≫ valueIso m G x)
    fun {x y} f => ?_) fun c x => ?_⟩
  · show F.functor.map f ≫ (valueIso m F y).inv ≫ _ ⊴ₗ e.hom ≫ (valueIso m G y).hom =
      ((valueIso m F x).inv ≫ _ ⊴ₗ e.hom ≫ (valueIso m G x).hom) ≫ G.functor.map f
    rw [← cancel_epi (valueIso m F x).hom, ← reassoc_of% valueIso_naturality]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← valueIso_naturality]
    rw [action_exchange_assoc]
  · show ((valueIso m F (c ⊙ₗ x)).inv ≫ _ ⊴ₗ e.hom ≫ (valueIso m G (c ⊙ₗ x)).hom) ≫
      δₗ G.functor c x = δₗ F.functor c x ≫
        c ⊴ₗ ((valueIso m F x).inv ≫ _ ⊴ₗ e.hom ≫ (valueIso m G x).hom)
    have h := valueIso_compatible_inv m F c x
    have h' := valueIso_compatible m G c x
    calc _ = ((valueIso m F (c ⊙ₗ x)).inv ≫ (coordμ m c x).inv ⊵ₗ F.functor.obj m) ≫
          (c ⊗ (actionRight C m).inv.obj x) ⊴ₗ e.hom ≫
            ((coordμ m c x).hom ⊵ₗ G.functor.obj m ≫ (valueIso m G (c ⊙ₗ x)).hom) ≫
              δₗ G.functor c x := by
          simp only [Category.assoc]
          rw [← action_exchange_assoc, inv_hom_actionHomLeft_assoc]
      _ = _ := by
          rw [h, h']
          simp

variable [Preadditive C] [Linear k C] [(actionRight C m).Additive]
  [Functor.Linear k (actionRight C m)]

/-- The module endofunctor with value `a` at the generator. -/
noncomputable def translation (a : M) [(actionRight C a).Additive]
    [Functor.Linear k (actionRight C a)] [PreservesFiniteColimits (actionRight C a)] :
    ModuleFunctor k C M M :=
  haveI : (actionRight C m).asEquivalence.functor.Additive := ‹(actionRight C m).Additive›
  haveI : (actionRight C m).inv.Additive := (actionRight C m).asEquivalence.inverse_additive
  haveI : Functor.Linear k (actionRight C m).asEquivalence.functor :=
    ‹Functor.Linear k (actionRight C m)›
  haveI : Functor.Linear k (actionRight C m).inv :=
    inferInstanceAs (Functor.Linear k (actionRight C m).asEquivalence.inverse)
  { functor := (actionRight C m).inv ⋙ actionRight C a
    leftLinear :=
      letI := coordLeftLinear (C := C) m
      letI := actionRightLeftLinear (C := C) a
      ModuleFunctor.compLeftLinear _ _
    rightExact := Limits.comp_preservesFiniteColimits _ _ }

end Action

end Canon
