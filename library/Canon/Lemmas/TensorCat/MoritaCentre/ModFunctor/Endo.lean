/-
Precomposition as a monoidal functor to the dual category of functors over the Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Precomp
import Canon.Lemmas.TensorCat.CenterAction

/-!
# The functor to the dual category

The functor `d ↦ (G ↦ G (d ⊗ -))` is monoidal from `D` to the module endofunctors of the functors
over the centre with the reversed tensor product, and the value at a central object `Y` is the
action of the central object `P Y`.

* `TensorCat.ModFunctor.precompEnd d`: precomposition as a module endofunctor;
* `TensorCat.ModFunctor.dualFunctor k P`: the monoidal functor `D ⥤ (ModuleEnd k C _)ᴹᵒᵖ`;
* `TensorCat.ModFunctor.dualFunctorCenterIso`: its values at central objects;
* `TensorCat.ModFunctor.app_comp_map_loop`: a morphism `G ⟶ G (d ⊗ -)` that is natural for the
  inclusion of the unit into a central object `Y` absorbs the loop of `Y` around `d`.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory DrinfeldCenter
open MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  {k : Type w} [Ring k] [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C}

section Dual

variable [P.Monoidal]
  [∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k P ⥤ ModFunctor k P)]

/-- Precomposition with `d ⊗ -` as a module endofunctor. -/
def precompEnd (d : D) : ModuleEnd k C (ModFunctor k P) where
  toFunctor := precomp d
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := inferInstance
  leftLinear := precompLeftLinear d

/-- A morphism of `D` gives a morphism of the module endofunctors. -/
def precompEndMap {d d' : D} (f : d ⟶ d') :
    (precompEnd d : ModuleEnd k C (ModFunctor k P)) ⟶ precompEnd d' :=
  ⟨precompMap f, fun c G => hom_ext fun x => by
    change 𝟙 _ ≫ c ◁ G.toFunctor.map (f ▷ x) = c ◁ G.toFunctor.map (f ▷ x) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]⟩

/-- Precomposition with the unit is the identity module endofunctor. -/
def precompEndUnit : 𝟙_ (ModuleEnd k C (ModFunctor k P)) ≅ precompEnd (𝟙_ D) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun G => (precompUnit G).symm) (fun {G G'} f =>
      hom_ext fun x => (app_naturality f (λ_ x).inv).symm))
    (fun c G => hom_ext fun x => by
      change 𝟙 _ ≫ c ◁ G.toFunctor.map (λ_ x).inv = c ◁ G.toFunctor.map (λ_ x).inv ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

/-- Composites of precompositions are precompositions with tensor products, in the reversed
order. -/
def precompEndTensor (d d' : D) :
    (precompEnd d' ⊗ precompEnd d : ModuleEnd k C (ModFunctor k P)) ≅ precompEnd (d ⊗ d') :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun G => precompTensor d d' G) (fun {G G'} f =>
      hom_ext fun x => (app_naturality f (α_ d d' x).inv).symm))
    (fun c G => hom_ext fun x => by
      change (𝟙 _ ≫ 𝟙 _) ≫ c ◁ G.toFunctor.map (α_ d d' x).inv =
        c ◁ G.toFunctor.map (α_ d d' x).inv ≫ 𝟙 _
      rw [Category.id_comp, Category.id_comp, Category.comp_id])

variable (k P) in
/-- The functor `d ↦ (G ↦ G (d ⊗ -))` to the dual category with the reversed tensor product. -/
def dualFunctor : D ⥤ (ModuleEnd k C (ModFunctor k P))ᴹᵒᵖ where
  obj d := mop (precompEnd d)
  map f := (precompEndMap f).mop
  map_id d := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun G => hom_ext fun x => by
    change G.toFunctor.map (𝟙 d ▷ x) = 𝟙 _
    rw [id_whiskerRight, CategoryTheory.Functor.map_id])
  map_comp f g := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun G => hom_ext fun x => by
    change G.toFunctor.map ((f ≫ g) ▷ x) = G.toFunctor.map (f ▷ x) ≫ G.toFunctor.map (g ▷ x)
    rw [comp_whiskerRight, Functor.map_comp])

instance : (dualFunctor k P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (precompEndUnit (k := k) (P := P)).mop
      μIso := fun d d' => (precompEndTensor d d').mop
      μIso_hom_natural_left := fun {d d'} f e => Quiver.Hom.unmop_inj
        (ModuleEnd.hom_ext fun G => hom_ext fun x => by
          change G.toFunctor.map (f ▷ (e ⊗ x)) ≫ G.toFunctor.map (α_ d' e x).inv =
            G.toFunctor.map (α_ d e x).inv ≫ G.toFunctor.map ((f ▷ e) ▷ x)
          rw [← Functor.map_comp, ← Functor.map_comp, associator_inv_naturality_left])
      μIso_hom_natural_right := fun {d d'} e f => Quiver.Hom.unmop_inj
        (ModuleEnd.hom_ext fun G => hom_ext fun x => by
          change G.toFunctor.map (e ◁ f ▷ x) ≫ G.toFunctor.map (α_ e d' x).inv =
            G.toFunctor.map (α_ e d x).inv ≫ G.toFunctor.map ((e ◁ f) ▷ x)
          rw [← Functor.map_comp, ← Functor.map_comp, associator_inv_naturality_middle])
      associativity := fun a b c => Quiver.Hom.unmop_inj
        (ModuleEnd.hom_ext fun G => hom_ext fun x => by
          change G.toFunctor.map (α_ a b (c ⊗ x)).inv ≫
              G.toFunctor.map (α_ (a ⊗ b) c x).inv ≫
                G.toFunctor.map ((α_ a b c).hom ▷ x) =
            𝟙 _ ≫ G.toFunctor.map (a ◁ (α_ b c x).inv) ≫
              G.toFunctor.map (α_ a (b ⊗ c) x).inv
          simp only [Category.id_comp, ← Functor.map_comp]
          congr 1
          monoidal)
      left_unitality := fun d => Quiver.Hom.unmop_inj
        (ModuleEnd.hom_ext fun G => hom_ext fun x => by
          change 𝟙 _ = G.toFunctor.map (λ_ (d ⊗ x)).inv ≫
            G.toFunctor.map (α_ (𝟙_ D) d x).inv ≫ G.toFunctor.map ((λ_ d).hom ▷ x)
          simp only [← Functor.map_comp]
          refine (G.toFunctor.map_id (d ⊗ x)).symm.trans ?_
          congr 1
          monoidal)
      right_unitality := fun d => Quiver.Hom.unmop_inj
        (ModuleEnd.hom_ext fun G => hom_ext fun x => by
          change 𝟙 _ = G.toFunctor.map (d ◁ (λ_ x).inv) ≫
            G.toFunctor.map (α_ d (𝟙_ D) x).inv ≫ G.toFunctor.map ((ρ_ d).hom ▷ x)
          simp only [← Functor.map_comp]
          refine (G.toFunctor.map_id (d ⊗ x)).symm.trans ?_
          congr 1
          monoidal) }

instance : (dualFunctor k P).Additive where
  map_add {d d' f g} := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun G => hom_ext fun x => by
    change G.toFunctor.map ((f + g) ▷ x) =
      G.toFunctor.map (f ▷ x) + G.toFunctor.map (g ▷ x)
    rw [MonoidalPreadditive.add_whiskerRight, Functor.map_add])

instance : (dualFunctor k P).Linear k where
  map_smul {d d'} f r := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun G => hom_ext fun x => by
    change G.toFunctor.map ((r • f) ▷ x) = r • G.toFunctor.map (f ▷ x)
    rw [MonoidalLinear.smul_whiskerRight, Functor.map_smul])

end Dual

section Central

/-- An object of the Drinfeld centre as an object of Mathlib's centre. -/
abbrev toCenter (Z : DrinfeldCenter C) : Center C := Z

variable [P.Braided]

omit [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D] in
/-- The two ways of moving a central object past a value agree. -/
theorem iso_comp_cross (G : ModFunctor k P) (Z Y : DrinfeldCenter D) (x : D) :
    (value P).obj Z ◁ (G.iso Y x).hom ≫ (G.iso Z ((forget D).obj Y ⊗ x)).hom ≫
        G.toFunctor.map (crossIso Z ((forget D).obj Y) x).hom =
      ((α_ _ _ _).inv ≫ (swap P Z ((value P).obj Y)).hom ▷ G.toFunctor.obj x ≫ (α_ _ _ _).hom) ≫
        (value P).obj Y ◁ (G.iso Z x).hom ≫ (G.iso Y ((forget D).obj Z ⊗ x)).hom := by
  have hcross : (forgetAssoc Z Y x).hom ≫ (crossIso Z ((forget D).obj Y) x).hom =
      (forget D).map (β_ Z Y).hom ▷ x ≫ (forgetAssoc Y Z x).hom := by
    rw [forget_map_braiding_hom, crossIso_hom]
    change (α_ ((forget D).obj Z) ((forget D).obj Y) x).hom ≫ (α_ _ _ _).inv ≫
      (halfBraiding Z ((forget D).obj Y)).hom ▷ x ≫ (α_ _ _ _).hom = _
    rw [Iso.hom_inv_id_assoc]
    rfl
  calc _ = (α_ _ _ _).inv ≫ (μ (value P) Z Y ▷ G.toFunctor.obj x ≫ (G.iso (Z ⊗ Y) x).hom ≫
          G.toFunctor.map (forgetAssoc Z Y x).hom) ≫
            G.toFunctor.map (crossIso Z ((forget D).obj Y) x).hom := by
        rw [G.iso_assoc Z Y x]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (α_ _ _ _).inv ≫ (μ (value P) Z Y ≫ (value P).map (β_ Z Y).hom) ▷ G.toFunctor.obj x ≫
          (G.iso (Y ⊗ Z) x).hom ≫ G.toFunctor.map (forgetAssoc Y Z x).hom := by
        simp only [Category.assoc, comp_whiskerRight, ← G.toFunctor.map_comp, hcross]
        rw [G.toFunctor.map_comp, ← reassoc_of% G.iso_naturality_left (β_ Z Y).hom x]
    _ = _ := by
        rw [μ_map_braiding (P := P) Z Y, comp_whiskerRight]
        simp only [Category.assoc]
        rw [G.iso_assoc Y Z x]

variable [∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k P ⥤ ModFunctor k P)]
  [∀ X : C, PreservesFiniteColimits (actionLeft (ModFunctor k P) X)]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with a central object `Y` is the action of the central object `P Y`. -/
def precompCenterApp (Y : DrinfeldCenter D) (G : ModFunctor k P) :
    (value P).obj Y ⊙ₗ G ≅ (precomp ((forget D).obj Y)).obj G :=
  isoMk (fun x => G.iso Y x) (fun g => G.iso_naturality_right Y g)
    (fun Z x => by
      rw [action_iso_hom]
      simp only [precomp_obj, precompObj_iso_hom, Category.assoc]
      refine (iso_comp_cross G Z Y x).trans ?_
      simp only [Category.assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The value at a central object `Y` of the functor to the dual category is the action of the
central object `P Y`. -/
def dualFunctorCenterIso (Y : DrinfeldCenter D) :
    centerObj k (ModFunctor k P) (toCenter (P.obj Y)) ≅ precompEnd ((forget D).obj Y) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun G => precompCenterApp Y G) (fun {G G'} f =>
      hom_ext fun x => app_comm f Y x))
    (fun c G => hom_ext fun x => by
      change ((α_ ((value P).obj Y) c (G.toFunctor.obj x)).inv ≫
          (swap P Y c).hom ▷ G.toFunctor.obj x ≫ (α_ c _ _).hom) ≫ c ◁ (G.iso Y x).hom =
        ((c ⊙ₗ G).iso Y x).hom ≫ 𝟙 (c ⊗ G.toFunctor.obj ((forget D).obj Y ⊗ x))
      rw [action_iso_hom]
      exact (Category.comp_id _).symm.trans (by simp only [Category.assoc]))

end Central

section Loop

variable [P.Monoidal]

/-- The loop of a central object around `d` built from `s : 𝟙 ⟶ Y` and `φ : Y ⟶ 𝟙`. -/
def loop (Y : DrinfeldCenter D) (s : 𝟙_ D ⟶ (forget D).obj Y) (φ : (forget D).obj Y ⟶ 𝟙_ D)
    (d : D) : d ⟶ d :=
  (λ_ d).inv ≫ s ▷ d ≫ (halfBraiding Y d).hom ≫ d ◁ φ ≫ (ρ_ d).hom

/-- The morphism `G ⟶ G (Y ⊗ -)` given by a morphism `𝟙 ⟶ Y`. -/
def insertApp (G : ModFunctor k P) (Y : DrinfeldCenter D) (s : 𝟙_ D ⟶ (forget D).obj Y) :
    G ⟶ (precomp ((forget D).obj Y)).obj G :=
  (precompUnit G).inv ≫ (precompMap s).app G

set_option backward.isDefEq.respectTransparency false in
/-- A morphism `a : G ⟶ G (d ⊗ -)` that is natural for the inclusion of the unit into a central
object `Y` absorbs the loop of `Y` around `d`. -/
theorem app_comp_map_loop (G : ModFunctor k P) (Y : DrinfeldCenter D) (d : D)
    (s : 𝟙_ D ⟶ (forget D).obj Y) (φ : (forget D).obj Y ⟶ 𝟙_ D) (hsφ : s ≫ φ = 𝟙 _)
    (a : G ⟶ (precomp d).obj G)
    (a' : (precomp ((forget D).obj Y)).obj G ⟶
      (precomp d).obj ((precomp ((forget D).obj Y)).obj G))
    (hnat : insertApp G Y s ≫ a' = a ≫ (precomp d).map (insertApp G Y s))
    (hlin : ∀ x : D, (G.iso Y x).hom ≫ app a' x =
      (value P).obj Y ◁ app a x ≫ (G.iso Y (d ⊗ x)).hom) (x : D) :
    app a x ≫ G.toFunctor.map (loop Y s φ d ▷ x) = app a x := by
  have ha' : app a' x ≫ G.toFunctor.map (crossIso Y d x).hom =
      app a ((forget D).obj Y ⊗ x) := by
    refine (cancel_epi (G.iso Y x).hom).1 ?_
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hlin x)).trans
      (Category.assoc _ _ _))).trans ?_
    exact app_comm a Y x
  have h0 : G.toFunctor.map ((λ_ x).inv ≫ s ▷ x) ≫ app a' x =
      app a x ≫ G.toFunctor.map ((λ_ (d ⊗ x)).inv ≫ s ▷ (d ⊗ x)) := by
    rw [G.toFunctor.map_comp, G.toFunctor.map_comp]
    exact congrArg (fun t => app t x) hnat
  have h1 : app a x ≫
        G.toFunctor.map (((λ_ (d ⊗ x)).inv ≫ s ▷ (d ⊗ x)) ≫ (crossIso Y d x).hom) =
      app a x ≫ G.toFunctor.map (d ◁ ((λ_ x).inv ≫ s ▷ x)) := by
    rw [G.toFunctor.map_comp, ← reassoc_of% h0, ha']
    exact app_naturality a ((λ_ x).inv ≫ s ▷ x)
  have h2 : loop Y s φ d ▷ x = (((λ_ (d ⊗ x)).inv ≫ s ▷ (d ⊗ x)) ≫ (crossIso Y d x).hom) ≫
      d ◁ (φ ▷ x ≫ (λ_ x).hom) := by
    rw [loop, crossIso_hom]
    monoidal
  have h3 : d ◁ ((λ_ x).inv ≫ s ▷ x) ≫ d ◁ (φ ▷ x ≫ (λ_ x).hom) = 𝟙 (d ⊗ x) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, ← comp_whiskerRight_assoc, hsφ,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  rw [h2, G.toFunctor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  rw [Category.assoc, ← G.toFunctor.map_comp, h3]
  exact (congrArg (app a x ≫ ·) (G.toFunctor.map_id _)).trans (Category.comp_id _)

end Loop

end ModFunctor

end TensorCat
