import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.UnitObjectExists

/-!
# Symmetric monoidal functors keep invertible objects

An object of a symmetric monoidal infinity-category is invertible if some tensor product of it is a
unit object.  A symmetric monoidal functor sends unit objects to unit objects and tensor products to
tensor products, so it sends invertible objects to invertible objects.  In an ordered monoid, as a
symmetric monoidal infinity-category, the invertible objects are the units of the monoid.

## Main results

* `Supplements.AlgebrasUnder.exists_isUnitObject_tensor`
* `Supplements.AlgebrasUnder.exists_isUnitObject_element_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

namespace Supplements.AlgebrasUnder

section Functor

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : C.IsSymmetricMonoidalFunctor D f) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}

include hf

/-- A symmetric monoidal functor sends unit objects to unit objects. -/
theorem isUnitObject_underlyingMap (hx : C.IsUnitObject x) :
    D.IsUnitObject ((underlyingMap f hf.1).app _ x) := by
  obtain ⟨e, he, hc, h₀⟩ := FoundationalLemmas.isUnitVertex_of_isUnitObject hx
  exact IsUnitVertex.isUnitObject D.isSymmetricMonoidal ⟨f.app _ e,
    (congrArg (fun φ => φ.app _ e) hf.1).trans he, hf.2 e hc,
    (SSet.δ_naturality_apply f 0 e).symm.trans (congrArg (f.app _) h₀)⟩

/-- **A symmetric monoidal functor sends invertible objects to invertible objects.** -/
theorem exists_isUnitObject_tensor
    (hx : ∃ T y, C.IsTensorProduct T ∧ C.IsUnitObject (T.app _ (x, y))) :
    ∃ T y, D.IsTensorProduct T ∧
      D.IsUnitObject (T.app _ ((underlyingMap f hf.1).app _ x, y)) := by
  obtain ⟨T, y, hT, h⟩ := hx
  obtain ⟨T', hT'⟩ := FoundationalLemmas.exists_isTensorProduct D
  obtain ⟨e, he⟩ := (Operators.areNaturallyEquivalent_lift_comp_tensor hf hT hT' (fst _ _)
    (snd _ _)).exists_edge (x, y)
  exact ⟨T', _, hT', FoundationalLemmas.isUnitObject_of_isInvertibleEdge
    (isUnitObject_underlyingMap hf h) he⟩

end Functor

/-! ### Ordered monoids -/

section Ordered

variable (G : Type u) [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- The ordered monoid `G` as a symmetric monoidal infinity-category. -/
abbrev ordered : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, OrderedMonoidModule.proj G, (OrderedMonoidModule.isCommutativeModule G).isSymmetricMonoidal⟩

variable {G}

/-- The object of an element. -/
noncomputable def element (g : G) : (underlying (ordered G).proj : SSet.{u}) _⦋0⦌ :=
  OrderedAction.fibrePt (OrderedMonoidModule.monoidFunctor G) (FinPtd.of 1) fun _ => g

/-- Every object is that of an element. -/
theorem exists_element (x : (underlying (ordered G).proj : SSet.{u}) _⦋0⦌) :
    ∃ g : G, element g = x := by
  let v : Fin 1 → G := OrderedAction.fibreVal (F := OrderedMonoidModule.monoidFunctor G)
    (b := FinPtd.of 1) x
  refine ⟨v 0, Eq.trans (congrArg (OrderedAction.fibrePt _ _) ?_)
    (OrderedAction.fibrePt_fibreVal (F := OrderedMonoidModule.monoidFunctor G)
      (b := FinPtd.of 1) x)⟩
  exact funext fun (i : Fin 1) => congrArg v (Subsingleton.elim 0 i)

/-- Transport along a pointed map multiplies the members of a family. -/
theorem app_family {n : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of 1}
    {F : (fibre (ordered G).proj (NFin.pt n) : SSet.{u}) ⟶ underlying (ordered G).proj}
    (hF : IsAssociatedFunctor (ordered G).proj (nerve.edgeMk f) F) (s : Fin n → G) :
    F.app _ (OrderedAction.fibrePt (OrderedMonoidModule.monoidFunctor G) (FinPtd.of n) s) =
      element ((OrderedMonoidModule.monoidFunctor G).map f s (0 : Fin 1)) :=
  (OrderedAction.app_fibrePt hF s).trans (congrArg (OrderedAction.fibrePt _ _)
    (funext fun (i : Fin 1) => congrArg ((OrderedMonoidModule.monoidFunctor G).map f s)
      (Subsingleton.elim i 0)))

/-- The tensor product is the product of the monoid. -/
theorem app_element {T : _} (hT : (ordered G).IsTensorProduct T) (g h : G) :
    T.app _ (element g, element h) = element (g * h) := by
  obtain ⟨F, R, hF, hR, e⟩ := hT
  have hR' (i : Fin 2) := (app_family (hR i) ![g, h]).trans
    (congrArg element (OrderedMonoidModule.map_rho G 2 i ![g, h]))
  refine (congrArg (T.app (op ⦋0⦌)) (Prod.ext (hR' 0) (hR' 1))).symm.trans
    ((congrArg (fun φ => φ.app (op ⦋0⦌) (OrderedAction.fibrePt _ _ ![g, h]))
      (OrderedAction.eq_of_areNaturallyEquivalent (F := OrderedMonoidModule.monoidFunctor G)
        e)).symm.trans ((app_family hF ![g, h]).trans (congrArg element ?_)))
  change ∏ i with some (0 : Fin 1) = some 0, ![g, h] i = g * h
  simp

/-- The element determines the object. -/
theorem element_injective : Function.Injective (element (G := G)) := fun g _ e =>
  congrFun (((OrderedAction.fibreVal_fibrePt (F := OrderedMonoidModule.monoidFunctor G)
    (b := FinPtd.of 1) fun _ => g).symm.trans (congrArg OrderedAction.fibreVal e)).trans
      (OrderedAction.fibreVal_fibrePt _)) (0 : Fin 1)

/-- The unit object is the unit of the monoid. -/
theorem isUnitObject_element_iff {g : G} : (ordered G).IsUnitObject (element g) ↔ g = 1 := by
  have key {x} (hx : (ordered G).IsUnitObject x) : x = element 1 := by
    obtain ⟨F, z, hF, rfl⟩ := hx
    obtain ⟨s, rfl⟩ : ∃ s : Fin 0 → G, OrderedAction.fibrePt (OrderedMonoidModule.monoidFunctor G)
      (FinPtd.of 0) s = z := ⟨_, OrderedAction.fibrePt_fibreVal _⟩
    refine (app_family hF s).trans (congrArg element ?_)
    change ∏ i with some (0 : Fin 1) = some 0, s i = 1
    simp
  refine ⟨fun h => element_injective (key h), fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_unit_object (ordered G)
  exact h ▸ key hx ▸ hx

/-- **The invertible objects of an ordered monoid** are its units. -/
theorem exists_isUnitObject_element_iff {g : G} :
    (∃ T y, (ordered G).IsTensorProduct T ∧ (ordered G).IsUnitObject (T.app _ (element g, y))) ↔
      IsUnit g := by
  refine ⟨fun ⟨T, y, hT, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨g', rfl⟩ := exists_element y
    rw [app_element hT] at h
    exact IsUnit.of_mul_eq_one g' (isUnitObject_element_iff.1 h)
  · obtain ⟨g', h⟩ := isUnit_iff_exists_inv.1 h
    obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (ordered G)
    exact ⟨T, element g', hT, (app_element hT g g').symm ▸ isUnitObject_element_iff.2 h⟩

end Ordered

end Supplements.AlgebrasUnder
