/-
The two alpha-induction functors of a module category over a braided category.
-/
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.RevBraided
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Picard.BraidedAutGroup
import Canon.TensorCat.Picard.ModuleCat
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The two alpha-induction functors

A module category `M` over a braided category `C` has two monoidal functors from `C` to its dual
category of module endofunctors: both send `x` to `x ⊙ₗ -`, with the lineator given by the
braiding, respectively by the reversed braiding.

* `TensorCat.SemisimpleModuleCat.alphaPlus M`, `TensorCat.SemisimpleModuleCat.alphaMinus M`:
  the functors.
* `TensorCat.SemisimpleModuleCat.TransportIso M L`: the monoidal isomorphisms of the first with
  the second after `L : C ⥤ C`; the components are `θ x m : x ⊙ₗ m ≅ L x ⊙ₗ m`.
* `TensorCat.SemisimpleModuleCat.exists_transportIso`: one exists when the second is an
  equivalence; `TensorCat.SemisimpleModuleCat.TransportIso.toBraidedAut`: it is braided.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} (M : SemisimpleModuleCat k C)

instance instActionLinear : ActionLinear k C.carrier M.carrier :=
  actionLinear_of_isRightExactBilinear M.leftAction_bilinear

instance instPreservesFiniteColimitsActionLeft (x : C.carrier) :
    PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.carrier x) :=
  (M.leftAction_bilinear.1 x).2.2

variable [BraidedCategory C.carrier]

/-- Alpha-induction of `M` by the braiding. -/
def alphaPlus : C.carrier ⥤ ModuleEnd k C.carrier M.carrier :=
  alphaInduction k C.carrier M.carrier ⋙ Center.forget _

instance : M.alphaPlus.Monoidal :=
  inferInstanceAs (alphaInduction k C.carrier M.carrier ⋙ Center.forget _).Monoidal

instance : M.alphaPlus.Additive :=
  inferInstanceAs (alphaInduction k C.carrier M.carrier ⋙ Center.forget _).Additive

instance : M.alphaPlus.Linear k :=
  inferInstanceAs ((alphaInduction k C.carrier M.carrier ⋙ Center.forget _).Linear k)

/-- Alpha-induction of `M` by the reversed braiding. -/
def alphaMinus : C.carrier ⥤ ModuleEnd k C.carrier M.carrier :=
  @alphaPlus k _ C M (reverseBraiding C.carrier)

instance : M.alphaMinus.Monoidal :=
  inferInstanceAs (@alphaPlus k _ C M (reverseBraiding C.carrier)).Monoidal

instance : M.alphaMinus.Additive :=
  inferInstanceAs (@alphaPlus k _ C M (reverseBraiding C.carrier)).Additive

instance : M.alphaMinus.Linear k :=
  inferInstanceAs ((@alphaPlus k _ C M (reverseBraiding C.carrier)).Linear k)

/-- A **transport** of `L : C ⥤ C` on `M`: a monoidal isomorphism of the alpha-induction by the
braiding with that by the reversed braiding after `L`. -/
structure TransportIso (L : C.carrier ⥤ C.carrier) [L.LaxMonoidal] where
  /-- The isomorphism. -/
  iso : M.alphaPlus ≅ L ⋙ M.alphaMinus
  /-- It is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal iso.hom

variable {M} {L : C.carrier ⥤ C.carrier} [L.LaxMonoidal]

/-- The component `x ⊙ₗ m ≅ L x ⊙ₗ m` of a transport. -/
def TransportIso.θ (e : M.TransportIso L) (x : C.carrier) (m : M.carrier) :
    x ⊙ₗ m ≅ L.obj x ⊙ₗ m where
  hom := (ModuleEnd.natTrans (e.iso.hom.app x)).app m
  inv := (ModuleEnd.natTrans (e.iso.inv.app x)).app m
  hom_inv_id := congrArg (fun f => (ModuleEnd.natTrans f).app m) (e.iso.hom_inv_id_app x)
  inv_hom_id := congrArg (fun f => (ModuleEnd.natTrans f).app m) (e.iso.inv_hom_id_app x)

/-- The components are natural in the object of the module category. -/
@[reassoc]
theorem TransportIso.θ_naturality_right (e : M.TransportIso L) (x : C.carrier) {m m' : M.carrier}
    (f : m ⟶ m') : x ⊴ₗ f ≫ (e.θ x m').hom = (e.θ x m).hom ≫ L.obj x ⊴ₗ f :=
  (ModuleEnd.natTrans (e.iso.hom.app x)).naturality f

/-- The components are natural in the acting object. -/
@[reassoc]
theorem TransportIso.θ_naturality_left (e : M.TransportIso L) {x y : C.carrier} (f : x ⟶ y)
    (m : M.carrier) : f ⊵ₗ m ≫ (e.θ y m).hom = (e.θ x m).hom ≫ L.map f ⊵ₗ m :=
  congrArg (fun f => (ModuleEnd.natTrans f).app m) (e.iso.hom.naturality f)

/-- On `a ⊙ₗ m` the component is that at `m`, between the braidings of `x` and `L x` with `a`. -/
theorem TransportIso.θ_action (e : M.TransportIso L) (x a : C.carrier) (m : M.carrier) :
    (e.θ x (a ⊙ₗ m)).hom =
      (αₗ x a m).inv ≫ (β_ a x).inv ⊵ₗ m ≫ (αₗ a x m).hom ≫ a ⊴ₗ (e.θ x m).hom ≫
        (αₗ a (L.obj x) m).inv ≫ (β_ (L.obj x) a).inv ⊵ₗ m ≫ (αₗ (L.obj x) a m).hom := by
  have h := (e.iso.hom.app x).2 a m
  change ((αₗ x a m).inv ≫ (β_ a x).inv ⊵ₗ m ≫ (αₗ a x m).hom) ≫ a ⊴ₗ (e.θ x m).hom =
    (e.θ x (a ⊙ₗ m)).hom ≫
      (αₗ (L.obj x) a m).inv ≫ (β_ (L.obj x) a).hom ⊵ₗ m ≫ (αₗ a (L.obj x) m).hom at h
  simp only [Category.assoc] at h
  rw [reassoc_of% h]
  simp

/-- At `x ⊗ y` the component is made from those at `x` and `y`. -/
theorem TransportIso.θ_tensor (e : M.TransportIso L) (x y : C.carrier) (m : M.carrier) :
    (αₗ x y m).inv ≫ (e.θ (x ⊗ y) m).hom =
      (e.θ x (y ⊙ₗ m)).hom ≫ L.obj x ⊴ₗ (e.θ y m).hom ≫
        (αₗ (L.obj x) (L.obj y) m).inv ≫ μ L x y ⊵ₗ m := by
  have := e.isMonoidal
  have h := congrArg (fun f => (ModuleEnd.natTrans f).app m)
    (NatTrans.IsMonoidal.tensor (τ := e.iso.hom) x y)
  change ((𝟙 _ ≫ (αₗ x y m).inv) ≫ (e.θ (x ⊗ y) m).hom) =
    ((e.θ x (y ⊙ₗ m)).hom ≫ L.obj x ⊴ₗ (e.θ y m).hom) ≫
      (𝟙 _ ≫ (αₗ (L.obj x) (L.obj y) m).inv) ≫ μ L x y ⊵ₗ m at h
  simpa only [Category.id_comp, Category.assoc] using h

/-- At the unit the component is the unit of `L`. -/
theorem TransportIso.θ_unit (e : M.TransportIso L) (m : M.carrier) :
    (λₗ m).inv ≫ (e.θ (𝟙_ C.carrier) m).hom = (λₗ m).inv ≫ ε L ⊵ₗ m := by
  have := e.isMonoidal
  have h := congrArg (fun f => (ModuleEnd.natTrans f).app m)
    (NatTrans.IsMonoidal.unit (τ := e.iso.hom))
  change (𝟙 _ ≫ (λₗ m).inv) ≫ (e.θ (𝟙_ C.carrier) m).hom =
    (𝟙 _ ≫ (λₗ m).inv) ≫ ε L ⊵ₗ m at h
  simpa only [Category.id_comp] using h

/-- An action that detects morphisms detects them on components. -/
theorem eq_of_actionHomLeft_eq [M.alphaMinus.Faithful] {a b : C.carrier} {f g : a ⟶ b}
    (h : ∀ m : M.carrier, f ⊵ₗ m = g ⊵ₗ m) : f = g :=
  M.alphaMinus.map_injective (ModuleEnd.hom_ext h)

/-- A transport at `y ⊗ x`, with the braiding of the two images last. -/
theorem TransportIso.θ_tensor_braiding (e : M.TransportIso L) (x y : C.carrier) (m : M.carrier) :
    (αₗ y x m).inv ≫ (e.θ (y ⊗ x) m).hom =
      y ⊴ₗ (e.θ x m).hom ≫ (αₗ y (L.obj x) m).inv ≫ (β_ (L.obj x) y).inv ⊵ₗ m ≫
        (αₗ (L.obj x) y m).hom ≫ L.obj x ⊴ₗ (e.θ y m).hom ≫
          (αₗ (L.obj x) (L.obj y) m).inv ≫
            ((β_ (L.obj y) (L.obj x)).inv ≫ μ L y x) ⊵ₗ m := by
  rw [e.θ_tensor, ← e.θ_naturality_right_assoc, e.θ_action]
  simp

/-- **The functor of a transport is braided** when the action detects morphisms. -/
theorem TransportIso.braided (e : M.TransportIso L) [M.alphaMinus.Faithful] (y x : C.carrier) :
    μ L y x ≫ L.map (β_ y x).hom = (β_ (L.obj y) (L.obj x)).hom ≫ μ L x y := by
  rw [← cancel_epi (β_ (L.obj y) (L.obj x)).inv, Iso.inv_hom_id_assoc]
  refine eq_of_actionHomLeft_eq (M := M) fun m => ?_
  have hyx := e.θ_tensor_braiding x y m
  have hxy : (αₗ y x m).inv ≫ (β_ y x).hom ⊵ₗ m ≫ (e.θ (x ⊗ y) m).hom =
      y ⊴ₗ (e.θ x m).hom ≫ (αₗ y (L.obj x) m).inv ≫ (β_ (L.obj x) y).inv ⊵ₗ m ≫
        (αₗ (L.obj x) y m).hom ≫ L.obj x ⊴ₗ (e.θ y m).hom ≫
          (αₗ (L.obj x) (L.obj y) m).inv ≫ μ L x y ⊵ₗ m := by
    rw [← Iso.hom_inv_id_assoc (αₗ x y m) (e.θ (x ⊗ y) m).hom, e.θ_tensor, e.θ_action]
    simp
  rw [e.θ_naturality_left, reassoc_of% hyx, ← MonoidalLeftAction.comp_actionHomLeft,
    Category.assoc] at hxy
  simpa only [cancel_epi] using hxy

variable (M) in
/-- When alpha-induction by the reversed braiding is an equivalence, some monoidal linear functor
has a transport, and it is an equivalence when both inductions are. -/
theorem exists_transportIso [M.alphaMinus.IsEquivalence] :
    ∃ (L : C.carrier ⥤ C.carrier) (_ : L.Monoidal), L.Additive ∧ L.Linear k ∧
      (M.alphaPlus.IsEquivalence → L.IsEquivalence) ∧ Nonempty (M.TransportIso L) := by
  let e := M.alphaMinus.asEquivalence
  let : e.functor.Monoidal := (inferInstance : M.alphaMinus.Monoidal)
  let : e.inverse.Monoidal := e.inverseMonoidal
  have : e.IsMonoidal := Adjunction.instIsMonoidal e.toAdjunction
  have : e.functor.Additive := (inferInstance : M.alphaMinus.Additive)
  have : e.functor.Linear k := (inferInstance : M.alphaMinus.Linear k)
  let i : M.alphaPlus ≅ (M.alphaPlus ⋙ e.inverse) ⋙ e.functor :=
    M.alphaPlus.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft M.alphaPlus e.counitIso.symm ≪≫
      (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal i.hom := by
    have : NatTrans.IsMonoidal M.alphaPlus.rightUnitor.inv := inferInstance
    have : NatTrans.IsMonoidal
        (Functor.associator M.alphaPlus e.inverse e.functor).inv := inferInstance
    have : NatTrans.IsMonoidal e.counitIso.inv := inferInstance
    exact NatTrans.IsMonoidal.comp (M.alphaPlus.rightUnitor.inv)
      (Functor.whiskerLeft M.alphaPlus e.counitIso.inv ≫
        (Functor.associator M.alphaPlus e.inverse e.functor).inv)
  exact ⟨M.alphaPlus ⋙ e.inverse, inferInstance, inferInstance, inferInstance,
    fun _ => inferInstance, ⟨⟨i, this⟩⟩⟩

/-- A transport of a linear monoidal autoequivalence names a braided autoequivalence. -/
def TransportIso.toBraidedAut {L : C.carrier ⥤ C.carrier} [L.Monoidal] [L.Additive] [L.Linear k]
    [L.IsEquivalence] (e : M.TransportIso L) [M.alphaMinus.Faithful] :
    BraidedAutGroupoid k C.carrier :=
  ⟨⟨LaxMonoidalFunctor.of L, ⟨inferInstanceAs (IsIso (ε L)),
    fun X Y => inferInstanceAs (IsIso (μ L X Y))⟩,
    ⟨‹L.Additive›, ‹L.Linear k›⟩, ‹L.IsEquivalence›, e.braided⟩⟩

end SemisimpleModuleCat

end TensorCat
