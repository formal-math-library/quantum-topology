/-
Restricting functors to a dual category to a block.
-/
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Block

/-!
# Restriction to a block

A functor `F` to the dual category of `M` whose values preserve the objects fixed by an
endomorphism `z` of the identity module endofunctor restricts to the dual category of the full
subcategory of these objects, if this is semisimple and locally finite.

* `TensorCat.ModuleEnd.restrictObj`: the restriction of a module endofunctor;
* `TensorCat.ModuleEnd.restrictFixed`: the restriction of a functor; it is monoidal, additive
  and linear when the functor is.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorCat.ModuleEnd

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (z : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M))
  [IsLocallyFinite k (fixedBy z).FullSubcategory] [IsSemisimple (fixedBy z).FullSubcategory]

/-- The underlying functor of the restriction of a module endofunctor to the fixed objects. -/
def restrictFunctor (X : ModuleEnd k C M)
    (hX : ∀ m, fixedBy z m → fixedBy z (X.toFunctor.obj m)) :
    (fixedBy z).FullSubcategory ⥤ (fixedBy z).FullSubcategory :=
  (fixedBy z).lift ((fixedBy z).ι ⋙ X.toFunctor) fun n => hX n.obj n.property

variable (X : ModuleEnd k C M) (hX : ∀ m, fixedBy z m → fixedBy z (X.toFunctor.obj m))

omit [IsLocallyFinite k (fixedBy z).FullSubcategory] [IsSemisimple (fixedBy z).FullSubcategory] in
/-- The restricted functor is additive. -/
theorem restrictFunctor_additive : (restrictFunctor z X hX).Additive :=
  ⟨fun {_ _ f g} => (fixedBy z).hom_ext (X.toFunctor.map_add (f := f.hom) (g := g.hom))⟩

/-- The module structure of the restricted functor. -/
@[instance_reducible]
def restrictLeftLinear : (restrictFunctor z X hX).LeftLinear C where
  μₗ c n := ObjectProperty.homMk (μₗ X.toFunctor c n.obj)
  δₗ c n := ObjectProperty.homMk (δₗ X.toFunctor c n.obj)
  μₗ_naturality_left f n := (fixedBy z).hom_ext (μₗ_naturality_left X.toFunctor f n.obj)
  μₗ_naturality_right c _ _ g :=
    (fixedBy z).hom_ext (μₗ_naturality_right X.toFunctor c g.hom)
  μₗ_associativity c c' n := (fixedBy z).hom_ext (μₗ_associativity X.toFunctor c c' n.obj)
  μₗ_unitality n := (fixedBy z).hom_ext (μₗ_unitality X.toFunctor n.obj)
  δₗ_naturality_left f n := (fixedBy z).hom_ext (δₗ_naturality_left X.toFunctor f n.obj)
  δₗ_naturality_right c _ _ g :=
    (fixedBy z).hom_ext (δₗ_naturality_right X.toFunctor c g.hom)
  δₗ_associativity c c' n := (fixedBy z).hom_ext (δₗ_associativity X.toFunctor c c' n.obj)
  δₗ_unitality_inv n := (fixedBy z).hom_ext (δₗ_unitality_inv X.toFunctor n.obj)
  μₗ_comp_δₗ c n := (fixedBy z).hom_ext (μₗ_comp_δₗ (F := X.toFunctor) c n.obj)
  δₗ_comp_μₗ c n := (fixedBy z).hom_ext (δₗ_comp_μₗ (F := X.toFunctor) c n.obj)

/-- The restriction of a module endofunctor to the fixed objects. -/
def restrictObj : ModuleEnd k C (fixedBy z).FullSubcategory where
  toFunctor := restrictFunctor z X hX
  additive := restrictFunctor_additive z X hX
  linear :=
    { map_smul := fun f r =>
        (fixedBy z).hom_ext (Functor.Linear.map_smul (F := X.toFunctor) f.hom r) }
  preservesFiniteColimits :=
    have := restrictFunctor_additive z X hX
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k (restrictFunctor z X hX)
  leftLinear := restrictLeftLinear z X hX

variable {X} in
/-- The restriction of a morphism of module endofunctors to the fixed objects. -/
def restrictMap {Y : ModuleEnd k C M}
    (hY : ∀ m, fixedBy z m → fixedBy z (Y.toFunctor.obj m)) (ν : X ⟶ Y) :
    restrictObj z X hX ⟶ restrictObj z Y hY :=
  ⟨{ app := fun n => ObjectProperty.homMk ((natTrans ν).app n.obj)
     naturality := fun _ _ f => (fixedBy z).hom_ext ((natTrans ν).naturality f.hom) },
    fun c n => (fixedBy z).hom_ext (δₗ_natTrans ν c n.obj)⟩

variable {D : Type u₃} [Category.{v₃} D] (F : D ⥤ (ModuleEnd k C M)ᴹᵒᵖ)
  (hF : ∀ d m, fixedBy z m → fixedBy z ((F.obj d).unmop.toFunctor.obj m))

/-- The restriction to the fixed objects of a functor to the dual category whose values preserve
them. -/
def restrictFixed : D ⥤ (ModuleEnd k C (fixedBy z).FullSubcategory)ᴹᵒᵖ where
  obj d := mop (restrictObj z (F.obj d).unmop (hF d))
  map {d d'} f := (restrictMap z (hF d) (hF d') (F.map f).unmop).mop
  map_id d := Quiver.Hom.unmop_inj (hom_ext fun n => (fixedBy z).hom_ext
    (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj) (F.map_id d)))
  map_comp f g := Quiver.Hom.unmop_inj (hom_ext fun n => (fixedBy z).hom_ext
    (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj) (F.map_comp f g)))

section Monoidal

variable [MonoidalCategory D] [F.Monoidal]

/-- The restricted functor preserves the unit. -/
def restrictUnitIso :
    𝟙_ (ModuleEnd k C (fixedBy z).FullSubcategory) ≅
      restrictObj z (F.obj (𝟙_ D)).unmop (hF _) :=
  isoMk (NatIso.ofComponents (fun n => (fixedBy z).isoMk
    { hom := (natTrans (ε F).unmop).app n.obj
      inv := (natTrans (η F).unmop).app n.obj
      hom_inv_id := congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
        (Functor.Monoidal.ε_η F)
      inv_hom_id := congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
        (Functor.Monoidal.η_ε F) })
    fun {_ _} f => (fixedBy z).hom_ext ((natTrans (ε F).unmop).naturality f.hom))
    fun c n => (fixedBy z).hom_ext (δₗ_natTrans (ε F).unmop c n.obj)

/-- The restricted functor preserves tensor products. -/
def restrictTensorIso (d d' : D) :
    restrictObj z (F.obj d').unmop (hF d') ⊗ restrictObj z (F.obj d).unmop (hF d) ≅
      restrictObj z (F.obj (d ⊗ d')).unmop (hF _) :=
  isoMk (NatIso.ofComponents (fun n => (fixedBy z).isoMk
    { hom := (natTrans (μ F d d').unmop).app n.obj
      inv := (natTrans (δ F d d').unmop).app n.obj
      hom_inv_id := congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
        (Functor.Monoidal.μ_δ F d d')
      inv_hom_id := congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
        (Functor.Monoidal.δ_μ F d d') })
    fun {_ _} f => (fixedBy z).hom_ext ((natTrans (μ F d d').unmop).naturality f.hom))
    fun c n => (fixedBy z).hom_ext (δₗ_natTrans (μ F d d').unmop c n.obj)

instance : (restrictFixed z F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (restrictUnitIso z F hF).mop
      μIso := fun d d' => (restrictTensorIso z F hF d d').mop
      μIso_hom_natural_left := fun f e => Quiver.Hom.unmop_inj (hom_ext fun n =>
        (fixedBy z).hom_ext (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
          (μ_natural_left F f e)))
      μIso_hom_natural_right := fun e f => Quiver.Hom.unmop_inj (hom_ext fun n =>
        (fixedBy z).hom_ext (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
          (μ_natural_right F e f)))
      associativity := fun a b c => Quiver.Hom.unmop_inj (hom_ext fun n =>
        (fixedBy z).hom_ext (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
          (Functor.LaxMonoidal.associativity F a b c)))
      left_unitality := fun d => Quiver.Hom.unmop_inj (hom_ext fun n =>
        (fixedBy z).hom_ext (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
          (Functor.LaxMonoidal.left_unitality F d)))
      right_unitality := fun d => Quiver.Hom.unmop_inj (hom_ext fun n =>
        (fixedBy z).hom_ext (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
          (Functor.LaxMonoidal.right_unitality F d))) }

end Monoidal

variable [Preadditive C] [Linear k C] [ActionLinear k C M] [Preadditive D]

instance [F.Additive] : (restrictFixed z F hF).Additive where
  map_add {_ _ f g} := Quiver.Hom.unmop_inj (hom_ext fun n => (fixedBy z).hom_ext
    (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj) (F.map_add (f := f) (g := g))))

instance [Linear k D] [F.Linear k] : (restrictFixed z F hF).Linear k where
  map_smul f r := Quiver.Hom.unmop_inj (hom_ext fun n => (fixedBy z).hom_ext
    (congrArg (fun g => (natTrans (Quiver.Hom.unmop g)).app n.obj)
      (Functor.Linear.map_smul (F := F) f r)))

end TensorCat.ModuleEnd
