import Canon.Lemmas.Autonomous.ListTensor
import Canon.Lemmas.TensorCat.PointedSkelHom
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cut nets on the annulus with colours in the pointed category of a monoid

A net on the annulus with boundary values `V` and `W`, cut along a radius, is a morphism
`X ⊗ V ⟶ W ⊗ X`, where `X` is the strand across the radius. In the skeletal pointed category
`TensorCat.PointedSkel k A` every morphism is a scalar, so sliding a morphism `φ : X ⟶ Y` across
the radius does not change a cut net in the direct sum of these spaces
(`TensorCat.PointedSkel.lof_whiskerRight_comp`, `span_slides_eq_bot`). Over a field the direct
sum has dimension the number of labels `x` with `x * v = w * x`
(`TensorCat.PointedSkel.finrank_cutNets`), and so has its quotient by a zero submodule
(`finrank_cutNets_quotient`).
-/

universe w u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DirectSum

namespace PointedSkel

section Ring

variable {k : Type w} [CommRing k] {A : Type u} [Monoid A]

/-- In the skeletal pointed category of a monoid, sliding `φ` across the radius does not change
a cut net: a morphism between two objects with different labels is zero, and a scalar commutes
with every cut net. -/
theorem lof_whiskerRight_comp [DecidableEq (PointedSkel k A)] (V W : PointedSkel k A)
    {X Y : PointedSkel k A} (φ : X ⟶ Y) (f : Y ⊗ V ⟶ W ⊗ X) :
    lof k (PointedSkel k A) (fun X => (X ⊗ V ⟶ W ⊗ X)) X (φ ▷ V ≫ f) =
      lof k (PointedSkel k A) (fun X => (X ⊗ V ⟶ W ⊗ X)) Y (f ≫ W ◁ φ) := by
  by_cases h : X.as = Y.as
  · obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    obtain rfl : x = y := h
    congr 1
    exact hom_ext (by simp [mul_comm])
  · obtain rfl : φ = 0 := hom_ext (val_eq_zero φ h)
    simp

/-- In the skeletal pointed category of a monoid the differences of a cut net and the net with
a morphism slid across the radius span the zero submodule. -/
theorem span_slides_eq_bot [DecidableEq (PointedSkel k A)] (V W : PointedSkel k A) :
    Submodule.span k {x | ∃ (X Y : PointedSkel k A) (φ : X ⟶ Y) (f : Y ⊗ V ⟶ W ⊗ X),
      x = lof k (PointedSkel k A) (fun X => (X ⊗ V ⟶ W ⊗ X)) X (φ ▷ V ≫ f) -
        lof k (PointedSkel k A) (fun X => (X ⊗ V ⟶ W ⊗ X)) Y (f ≫ W ◁ φ)} = ⊥ := by
  rw [Submodule.span_eq_bot]
  rintro _ ⟨X, Y, φ, f, rfl⟩
  exact sub_eq_zero.2 (lof_whiskerRight_comp V W φ f)

open Autonomous in
/-- The label of the tensor product of a list of objects of the skeletal pointed category is
the product of the labels. -/
theorem listObj_as (L : List (PointedSkel k A)) :
    (listObj (fun X : PointedSkel k A => X) L).as = (L.map PointedSkel.as).prod := by
  induction L with
  | nil => rfl
  | cons X L ih => rw [List.map_cons, List.prod_cons, ← ih]; rfl

end Ring

section Field

variable {k : Type w} [Field k] {A : Type u} [Monoid A]

/-- Over a field, the space of morphisms between two objects of the skeletal pointed category of a
monoid has finite dimension. -/
instance (X Y : PointedSkel k A) : Module.Finite k (X ⟶ Y) :=
  inferInstanceAs (Module.Finite k (homSubmodule X Y))

/-- Over a field, the space of morphisms between two objects of the skeletal pointed category of a
monoid is a free module. -/
instance (X Y : PointedSkel k A) : Module.Free k (X ⟶ Y) :=
  inferInstanceAs (Module.Free k (homSubmodule X Y))

/-- The dimension of the space of cut nets on the annulus from `V` to `W` in the skeletal
pointed category of a finite monoid: the number of labels `x` with `x * v = w * x`. -/
theorem finrank_cutNets [Fintype A] [DecidableEq A] (V W : PointedSkel k A) :
    Module.finrank k (⨁ X : PointedSkel k A, (X ⊗ V ⟶ W ⊗ X)) =
      Fintype.card {x : A // x * V.as = W.as * x} := by
  classical
  let e : PointedSkel k A ≃ A := ⟨fun X => X.as, fun a => ⟨a⟩, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype (PointedSkel k A) := Fintype.ofEquiv A e.symm
  rw [Module.finrank_directSum]
  simp_rw [finrank_hom, tensorObj_as]
  rw [Fintype.card_subtype, Finset.card_filter]
  exact Fintype.sum_equiv e _ _ fun X => rfl

/-- The quotient of the space of cut nets by a zero submodule has the dimension of the space
of cut nets. -/
theorem finrank_cutNets_quotient [Fintype A] [DecidableEq A] (V W : PointedSkel k A)
    {S : Submodule k (⨁ X : PointedSkel k A, (X ⊗ V ⟶ W ⊗ X))} (hS : S = ⊥) :
    Module.finrank k ((⨁ X : PointedSkel k A, (X ⊗ V ⟶ W ⊗ X)) ⧸ S) =
      Fintype.card {x : A // x * V.as = W.as * x} :=
  (Submodule.quotEquivOfEqBot S hS).finrank_eq.trans (finrank_cutNets V W)

end Field

end PointedSkel

end TensorCat
