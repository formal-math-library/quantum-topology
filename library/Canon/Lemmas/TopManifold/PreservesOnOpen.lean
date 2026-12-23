import Canon.TopManifold.OrientationPreserving

/-!
# Preservation of orientation on open sets

* `TopManifold.Orientation.preservesOn_iff_of_isOpen`: on an open set preservation of orientation
  is read at all interior points of the set.
-/

open AlgebraicTopology Topology

universe u

namespace TopManifold

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- Preservation of orientation, with a name for the interior of the set. -/
theorem Orientation.preservesOn_iff_of_eq_interior {o : Orientation n M} {o' : Orientation n N}
    {f : M → N} {U V : Set M} (hV : V = interior U) :
    o.PreservesOn o' f U ↔
      ∃ (hm : ∀ x : ↥(manifoldInterior n M), (x : M) ∈ V → f x ∈ manifoldInterior n N)
        (hc : Continuous fun x : {x : ↥(manifoldInterior n M) // (x : M) ∈ V} =>
          (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior n N)))
        (hi : Function.Injective fun x : {x : ↥(manifoldInterior n M) // (x : M) ∈ V} =>
          (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior n N))),
        ∀ x : {x : ↥(manifoldInterior n M) // (x : M) ∈ V},
          ∃ α : homologyAlong ℤ ({x} : Set {x : ↥(manifoldInterior n M) // (x : M) ∈ V}) n,
            (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom α =
                (o.toFun x.1).val ∧
              (homologyAlong.map ℤ _ hc hi x n).hom α =
                (o'.toFun ⟨f x.1, hm x.1 x.2⟩).val := by
  subst hV
  rfl

/-- On an open set a map preserves orientation when it does at every interior point in the set. -/
theorem Orientation.preservesOn_iff_of_isOpen {o : Orientation n M} {o' : Orientation n N}
    {f : M → N} {U : Set M} (hU : IsOpen U) :
    o.PreservesOn o' f U ↔
      ∃ (hm : ∀ x : ↥(manifoldInterior n M), (x : M) ∈ U → f x ∈ manifoldInterior n N)
        (hc : Continuous fun x : {x : ↥(manifoldInterior n M) // (x : M) ∈ U} =>
          (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior n N)))
        (hi : Function.Injective fun x : {x : ↥(manifoldInterior n M) // (x : M) ∈ U} =>
          (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior n N))),
        ∀ x : {x : ↥(manifoldInterior n M) // (x : M) ∈ U},
          ∃ α : homologyAlong ℤ ({x} : Set {x : ↥(manifoldInterior n M) // (x : M) ∈ U}) n,
            (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom α =
                (o.toFun x.1).val ∧
              (homologyAlong.map ℤ _ hc hi x n).hom α =
                (o'.toFun ⟨f x.1, hm x.1 x.2⟩).val :=
  preservesOn_iff_of_eq_interior hU.interior_eq.symm

/-- Preservation of orientation on a set is preservation on the interior of the set. -/
theorem Orientation.preservesOn_interior {o : Orientation n M} {o' : Orientation n N}
    {f : M → N} {U : Set M} : o.PreservesOn o' f (interior U) ↔ o.PreservesOn o' f U :=
  (preservesOn_iff_of_isOpen isOpen_interior).trans (preservesOn_iff_of_eq_interior rfl).symm

end TopManifold
