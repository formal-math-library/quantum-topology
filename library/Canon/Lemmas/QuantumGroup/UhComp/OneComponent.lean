/-
The class map of a connected Dynkin diagram at a constant family of parameters, and products
over all components.
-/
import Canon.Lemmas.QuantumGroup.UhComp.ClassMap
import Canon.Lemmas.Hadic.Linear

/-!
# One component

For a constant family of parameters the algebra `QuantumGroup.UhComp.ofSeries k C (fun _ => τ)` is
`QuantumGroup.UhB k C τ`.  When moreover the Dynkin diagram of `C` is connected, the class map of
its component is the identity, and a product over all the components of images under the class
maps has one factor.

## Main results

* `Finset.noncommProd_univ_eq_list_prod`: a product of commuting elements over a finite type is
  the product along every list of all its members without repetitions.
* `QuantumGroup.UhComp.ofSeries.classMap_const_of_subsingleton`: the class map is the identity.
* `QuantumGroup.UhComp.ofSeries.noncommProd_completedTensorMap_classMap_const`: the product over the
  components of the images of one element of the completed tensor square is that element.
-/

/-- The product of pairwise commuting elements indexed by a finite type is their product along
every list of all the indices without repetitions. -/
theorem Finset.noncommProd_univ_eq_list_prod {α M : Type*} [Fintype α] [Monoid M] (f : α → M)
    (comm : ((Finset.univ : Finset α) : Set α).Pairwise (Function.onFun Commute f))
    (l : List α) (hl : l.Nodup) (hall : ∀ a, a ∈ l) :
    Finset.univ.noncommProd f comm = (l.map f).prod := by
  classical
  rw [← Finset.noncommProd_toFinset l f (fun a _ b _ h => comm (Finset.mem_univ a)
    (Finset.mem_univ b) h) hl]
  congr 1
  exact Finset.ext fun a => by simp [hall a]

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- A Cartan datum of rank at most one has at most one component. -/
theorem subsingleton_component [Subsingleton I] : Subsingleton C.Component :=
  ⟨fun a b => by
    obtain ⟨i, rfl⟩ := C.component_surjective a
    obtain ⟨j, rfl⟩ := C.component_surjective b
    rw [Subsingleton.elim i j]⟩

end CartanDatum

namespace UhComp.ofSeries

open PowerSeries

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- For a constant family of parameters and a connected Dynkin diagram, the class map of the
component is the identity of `UhB k C τ`. -/
theorem classMap_const_of_subsingleton [Subsingleton C.Component] (τ : k⟦X⟧)
    (κ : C.Component) :
    classMap k C (fun _ => τ) κ = AlgHom.id k⟦X⟧ (UhB k C τ) :=
  UhB.hom_ext (fun _ => classMap_E_of_mem (Subsingleton.elim _ _))
    (fun _ => classMap_F_of_mem (Subsingleton.elim _ _))
    fun _ => classMap_H_of_mem (Subsingleton.elim _ _)

/-- For a constant family of parameters and a connected Dynkin diagram, the completed tensor
square of the class map of the component is the identity. -/
theorem completedTensorMap_classMap_const_of_subsingleton [Subsingleton C.Component] (τ : k⟦X⟧)
    (κ : C.Component) (x : Hadic.completedTensor k (UhB k C τ) (UhB k C τ)) :
    Hadic.completedTensorMap k (classMap k C (fun _ => τ) κ) (classMap k C (fun _ => τ) κ) x =
      x := by
  have e : Hadic.completedTensorMap k (classMap k C (fun _ => τ) κ)
        (classMap k C (fun _ => τ) κ) =
      AlgHom.id k⟦X⟧ (Hadic.completedTensor k (UhB k C τ) (UhB k C τ)) :=
    Hadic.completedTensor_algHom_ext k
      (fun a => by
        rw [Hadic.inl_apply, Hadic.completedTensorMap_tmul, map_one]
        exact congrArg (fun y => Hadic.tmul k y (1 : UhB k C τ))
          (AlgHom.congr_fun (classMap_const_of_subsingleton k C τ κ) a))
      fun b => by
        rw [Hadic.inr_apply, Hadic.completedTensorMap_tmul, map_one]
        exact congrArg (fun y => Hadic.tmul k (1 : UhB k C τ) y)
          (AlgHom.congr_fun (classMap_const_of_subsingleton k C τ κ) b)
  exact AlgHom.congr_fun e x

/-- For a constant family of parameters and a connected Dynkin diagram, the product over the
components of the images under the class maps of an element of the completed tensor square of
`UhB k C τ` is that element. -/
theorem noncommProd_completedTensorMap_classMap_const [Subsingleton C.Component]
    {_ : Fintype C.Component} (τ : k⟦X⟧) (κ : C.Component)
    (x : Hadic.completedTensor k (UhB k C τ) (UhB k C τ))
    (comm : ((Finset.univ : Finset C.Component) : Set C.Component).Pairwise
      (Function.onFun Commute fun κ' =>
        Hadic.completedTensorMap k (classMap k C (fun _ => τ) κ') (classMap k C (fun _ => τ) κ')
          x)) :
    Finset.univ.noncommProd
        (fun κ' => Hadic.completedTensorMap k (classMap k C (fun _ => τ) κ')
          (classMap k C (fun _ => τ) κ') x) comm = x := by
  rw [Finset.noncommProd_univ_eq_list_prod _ comm [κ] (List.nodup_singleton κ)
    fun κ' => List.mem_singleton.2 (Subsingleton.elim κ' κ), List.map_singleton,
    List.prod_singleton]
  exact completedTensorMap_classMap_const_of_subsingleton k C τ κ x

end UhComp.ofSeries

end QuantumGroup
