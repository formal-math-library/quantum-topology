import Canon.Lemmas.StringNet.VecG
import Canon.Lemmas.StringNet.Walk
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Vertex colours of a face in graded vector spaces, and counting of state spaces

For the category `TensorCat.VecG k ω` of graded vector spaces of a group `G`, the space of
morphisms from the unit object to the product of the colours of the strands that leave a face of
a cell decomposition, for a labelling of the edges by classes of simple objects, is a line when
the product of the degrees along the face is trivial (the dual contributing the inverse degree)
and is zero otherwise. Together with the dimension of a direct sum of tensor products this
counts state spaces of labelled cell decompositions.

## Main results

* `Module.finrank_directSum_piTensorProduct`: the dimension of a direct sum of tensor products.
* `TensorCat.VecG.finrank_unit_hom_boundaryWord`: vertex colours of a face for a labelling by
  classes of simple objects.
-/

universe u v t

open CategoryTheory MonoidalCategory Module

open scoped TensorProduct DirectSum in
/-- The dimension of a finite direct sum of tensor products of finite families of
finite-dimensional vector spaces is the sum of the products of the dimensions. -/
theorem Module.finrank_directSum_piTensorProduct {K ι κ : Type*} [Field K] [Fintype ι]
    [Fintype κ] (W : ι → κ → Type*) [∀ i j, AddCommGroup (W i j)] [∀ i j, Module K (W i j)]
    [∀ i j, Module.Finite K (W i j)] :
    finrank K (⨁ i, ⨂[K] j, W i j) = ∑ i, ∏ j, finrank K (W i j) := by
  classical
  rw [Module.finrank_directSum]
  exact Finset.sum_congr rfl fun i _ => PiTensorProduct.finrank_eq_prod _

namespace TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The right duals of isomorphic objects are isomorphic. -/
theorem nonempty_rightDual_iso {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {X Y : C} (h : Nonempty (X ≅ Y)) :
    Nonempty ((Xᘁ : C) ≅ (Yᘁ : C)) := by
  obtain ⟨e⟩ := h
  exact ⟨⟨(e.inv)ᘁ, (e.hom)ᘁ,
    by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id],
    by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]⟩⟩

/-- The chosen representative of a class of simple objects, or its dual for the sign `false`,
is isomorphic to the one-dimensional object of the degree of the class, or of its inverse. -/
theorem nonempty_signed_out_iso_single (b : Bool) (a : SimpleClass (VecG k ω)) :
    Nonempty (StringNet.signed b a.out ≅
      single k ω (if b = true then classDeg k ω a else (classDeg k ω a)⁻¹)) := by
  cases b
  · exact nonempty_rightDual_iso (nonempty_out_iso_single_classDeg a)
  · exact nonempty_out_iso_single_classDeg a

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M) (base : F → D)

/-- For a labelling of the edges by classes of simple objects of `Vec_G^ω`, the space of vertex
colours of a face is a line when the product of the degrees of the edges of its sides, inverted
on the sides that are not positive, is trivial, and is zero otherwise. -/
theorem finrank_unit_hom_boundaryWord [DecidableEq G] (l : E → SimpleClass (VecG k ω)) (f : F) :
    finrank k (𝟙_ (VecG k ω) ⟶ StringNet.boundaryWord M o base (fun e => (l e).out) f) =
      if ((StringNet.walk M (base f)).map fun d =>
        if o.1 d = true then classDeg k ω (l (M.edge d))
        else (classDeg k ω (l (M.edge d)))⁻¹).prod = 1 then 1
      else 0 :=
  finrank_unit_hom_listObj _ _ (fun d => nonempty_signed_out_iso_single (o.1 d) _) _

end TensorCat.VecG
