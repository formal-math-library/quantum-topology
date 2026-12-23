/-
Graded vector spaces as a test case for string nets: morphisms from the unit object to a tensor
product of a list of simple objects.
-/
import Canon.Lemmas.Autonomous.ListTensor
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Multiplicity spaces of `Vec_G^ω`

In the category `TensorCat.VecG k ω` of graded vector spaces of a group `G` every simple object
is isomorphic to a one-dimensional object `δ_g`, and a tensor product of such objects is the
one-dimensional object of the product of the degrees. So the space of morphisms from the unit
object to a tensor product `X₁ ⊗ ⋯ ⊗ Xₙ` of simple objects of degrees `g₁, …, gₙ` has dimension
`1` when `g₁ ⋯ gₙ = 1` and `0` otherwise. The file proves this for tensor products of lists
(`Autonomous.listObj`), in the form used to compute state spaces of labelled cell decompositions
for this category, together with a general counting tool.

## Main results

* `PiTensorProduct.finrank_eq_prod`: the dimension of a tensor product of a finite family of
  finite-dimensional spaces.
* `TensorCat.VecG.classDeg`: the degree of a class of simple objects.
* `TensorCat.VecG.finrank_unit_hom_listObj_out`: the dimension of the space of morphisms from
  the unit object to the tensor product of the chosen representatives of a list of classes.
-/

universe u v

open CategoryTheory MonoidalCategory Module

open scoped TensorProduct in
/-- The dimension of the tensor product of a finite family of finite-dimensional vector spaces is
the product of their dimensions. -/
theorem PiTensorProduct.finrank_eq_prod {K ι : Type*} [Field K] [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module.Finite K (M i)] :
    finrank K (⨂[K] i, M i) = ∏ i, finrank K (M i) := by
  classical
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun i => Module.finBasis K (M i))]
  simp

namespace TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A tensor product of a list of objects, each isomorphic to a one-dimensional object, is
isomorphic to the one-dimensional object of the product of the degrees. -/
theorem nonempty_listObj_iso_single {ι : Type*} (o : ι → VecG k ω) (g : ι → G)
    (h : ∀ i, Nonempty (o i ≅ single k ω (g i))) (L : List ι) :
    Nonempty (Autonomous.listObj o L ≅ single k ω (L.map g).prod) := by
  induction L with
  | nil => exact nonempty_unit_iso_single
  | cons x L ih =>
    obtain ⟨e⟩ := h x
    obtain ⟨f⟩ := ih
    obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) (g x) (L.map g).prod
    exact ⟨(e ⊗ᵢ f) ≪≫ t ≪≫ eqToIso (by simp)⟩

/-- The space of morphisms from the unit object to a tensor product of a list of objects, each
isomorphic to a one-dimensional object, has dimension `1` when the product of the degrees is `1`
and `0` otherwise. -/
theorem finrank_unit_hom_listObj [DecidableEq G] {ι : Type*} (o : ι → VecG k ω) (g : ι → G)
    (h : ∀ i, Nonempty (o i ≅ single k ω (g i))) (L : List ι) :
    finrank k (𝟙_ (VecG k ω) ⟶ Autonomous.listObj o L) =
      if (L.map g).prod = 1 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_listObj_iso_single o g h L
  have h1 : finrank k (𝟙_ (VecG k ω) ⟶ Autonomous.listObj o L) =
      finrank k (single k ω (1 : G) ⟶ single k ω (L.map g).prod) :=
    LinearEquiv.finrank_eq (Linear.homCongr k (Iso.refl _) e)
  rw [h1, finrank_single_hom_single]
  simp [eq_comm]

variable (k ω) in
/-- The degree of a class of simple objects of `Vec_G^ω`: the element `g` of the group for which
the class is that of the one-dimensional object of degree `g`. -/
noncomputable def classDeg (a : SimpleClass (VecG k ω)) : G :=
  (simpleClassEquiv k ω).symm a

/-- The class of the one-dimensional object of degree `g` has degree `g`. -/
@[simp]
theorem classDeg_simpleClassEquiv (g : G) : classDeg k ω (simpleClassEquiv k ω g) = g :=
  (simpleClassEquiv k ω).symm_apply_apply g

/-- A class of simple objects is the class of the one-dimensional object of its degree. -/
@[simp]
theorem simpleClassEquiv_classDeg (a : SimpleClass (VecG k ω)) :
    simpleClassEquiv k ω (classDeg k ω a) = a :=
  (simpleClassEquiv k ω).apply_symm_apply a

/-- The chosen representative of a class is isomorphic to the one-dimensional object of the
degree of the class. -/
theorem nonempty_out_iso_single_classDeg (a : SimpleClass (VecG k ω)) :
    Nonempty (a.out ≅ single k ω (classDeg k ω a)) := by
  obtain ⟨g, rfl⟩ := (simpleClassEquiv k ω).surjective a
  rw [classDeg_simpleClassEquiv]
  exact nonempty_out_simpleClassEquiv_iso k ω g

/-- The dual of the class of the one-dimensional object of degree `g` is the class of the
one-dimensional object of degree `g⁻¹`. -/
theorem dual_simpleClassEquiv [Finite G] (g : G) :
    SimpleClass.dual k (simpleClassEquiv k ω g) = simpleClassEquiv k ω g⁻¹ := by
  rw [simpleClassEquiv_apply, SimpleClass.dual_mk_rightDual]
  rfl

/-- The space of morphisms from the unit object to the tensor product of the chosen
representatives of a list of classes of simple objects has dimension `1` when the product of the
degrees of the classes is `1` and `0` otherwise. -/
theorem finrank_unit_hom_listObj_out [DecidableEq G] {ι : Type*}
    (l : ι → SimpleClass (VecG k ω)) (L : List ι) :
    finrank k (𝟙_ (VecG k ω) ⟶ Autonomous.listObj (fun i => (l i).out) L) =
      if (L.map fun i => classDeg k ω (l i)).prod = 1 then 1 else 0 :=
  finrank_unit_hom_listObj _ _ (fun i => nonempty_out_iso_single_classDeg (l i)) L

end TensorCat.VecG
