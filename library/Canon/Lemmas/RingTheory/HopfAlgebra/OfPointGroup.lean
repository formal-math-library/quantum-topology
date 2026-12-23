/-
The Hopf algebra of a group functor corepresented by an algebra.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra of a corepresented group functor

An algebra with a universal element of a group valued functor is a Hopf algebra, and its points
with the convolution product are the values of the functor.

## Main results

* `CommAlgCat.UniversalPoint.exists_hopfAlgebra`: the Hopf algebra and the isomorphism of groups.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace CommAlgCat

variable {k : Type u} [CommRing k] (Γ : CommAlgCat.{u} k ⥤ GrpCat.{u}) (A : Type u) [CommRing A]
  [Algebra k A]

/-- An element over `A` that is universal among all elements. -/
structure UniversalPoint where
  /-- The element. -/
  point : Γ.obj (CommAlgCat.of k A)
  bijective : ∀ C : CommAlgCat.{u} k,
    Function.Bijective fun f : CommAlgCat.of k A ⟶ C ↦ Γ.map f point

namespace UniversalPoint

variable {Γ A} (U : UniversalPoint Γ A) {C D : Type u} [CommRing C] [Algebra k C] [CommRing D]
  [Algebra k D]

/-- The element of an algebra map. -/
def value (f : A →ₐ[k] C) : Γ.obj (CommAlgCat.of k C) :=
  Γ.map (CommAlgCat.ofHom f) U.point

/-- Values are natural. -/
theorem value_comp (f : A →ₐ[k] C) (g : C →ₐ[k] D) :
    U.value (g.comp f) = Γ.map (CommAlgCat.ofHom g) (U.value f) := by
  rw [value, value, CommAlgCat.ofHom_comp, Γ.map_comp]
  rfl

/-- Values determine the algebra map. -/
theorem value_injective : Function.Injective (U.value (C := C)) := fun _ _ h ↦
  congrArg CommAlgCat.Hom.hom ((U.bijective (CommAlgCat.of k C)).1 h)

/-- Every element is a value. -/
theorem value_surjective : Function.Surjective (U.value (C := C)) := fun x ↦
  let ⟨f, hf⟩ := (U.bijective (CommAlgCat.of k C)).2 x
  ⟨f.hom, hf⟩

/-- The identity gives the universal element. -/
theorem value_id : U.value (AlgHom.id k A) = U.point := by
  rw [value, CommAlgCat.ofHom_id, Γ.map_id]
  rfl

/-- The comultiplication: the product of the two copies of the universal element. -/
def comul : A →ₐ[k] A ⊗[k] A :=
  (U.value_surjective (U.value includeLeft * U.value includeRight)).choose

/-- The defining property of the comultiplication. -/
theorem value_comul : U.value U.comul = U.value includeLeft * U.value includeRight :=
  (U.value_surjective _).choose_spec

/-- The counit: the unit element. -/
def counit : A →ₐ[k] k := (U.value_surjective 1).choose

/-- The defining property of the counit. -/
theorem value_counit : U.value U.counit = 1 := (U.value_surjective _).choose_spec

/-- The antipode: the inverse of the universal element. -/
def antipode : A →ₐ[k] A := (U.value_surjective U.point⁻¹).choose

/-- The defining property of the antipode. -/
theorem value_antipode : U.value U.antipode = U.point⁻¹ := (U.value_surjective _).choose_spec

/-- The value of a map through the comultiplication. -/
theorem value_comp_comul (g : A ⊗[k] A →ₐ[k] C) :
    U.value (g.comp U.comul) =
      U.value (g.comp includeLeft) * U.value (g.comp includeRight) := by
  rw [value_comp, value_comul, map_mul, ← value_comp, ← value_comp]

/-- The value of two maps joined through the comultiplication. -/
theorem value_lift_comp_comul (f g : A →ₐ[k] C) (h : ∀ x y, Commute (f x) (g y)) :
    U.value ((Algebra.TensorProduct.lift f g h).comp U.comul) = U.value f * U.value g := by
  have h₁ : (Algebra.TensorProduct.lift f g h).comp includeLeft = f := by ext a; simp
  have h₂ : (Algebra.TensorProduct.lift f g h).comp includeRight = g := by ext a; simp
  rw [value_comp_comul, h₁, h₂]

/-- The bialgebra of a universal element. -/
abbrev bialgebra : Bialgebra k A :=
  Bialgebra.ofAlgHom U.comul U.counit
    (by
      refine U.value_injective ?_
      rw [AlgHom.comp_assoc _ _ U.comul |>.symm, value_comp_comul, value_comp_comul]
      have h₁ : ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
          (Algebra.TensorProduct.map U.comul (AlgHom.id k A))).comp includeLeft =
          ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp includeLeft).comp U.comul := by
        ext a; simp
      have h₂ : ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
          (Algebra.TensorProduct.map U.comul (AlgHom.id k A))).comp includeRight =
          (includeRight : A ⊗[k] A →ₐ[k] A ⊗[k] (A ⊗[k] A)).comp includeRight := by
        ext a; simp [Algebra.TensorProduct.one_def]
      have h₃ : (Algebra.TensorProduct.map (AlgHom.id k A) U.comul).comp includeLeft =
          (includeLeft : A →ₐ[k] A ⊗[k] (A ⊗[k] A)) := by
        ext a; simp
      have h₄ : (Algebra.TensorProduct.map (AlgHom.id k A) U.comul).comp includeRight =
          (includeRight : A ⊗[k] A →ₐ[k] A ⊗[k] (A ⊗[k] A)).comp U.comul := by
        ext a; simp
      have h₅ : ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp includeLeft).comp
          includeLeft = (includeLeft : A →ₐ[k] A ⊗[k] (A ⊗[k] A)) := by
        ext a; simp [Algebra.TensorProduct.one_def]
      have h₆ : ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp includeLeft).comp
          includeRight = (includeRight : A ⊗[k] A →ₐ[k] A ⊗[k] (A ⊗[k] A)).comp includeLeft := by
        ext a; simp
      rw [h₁, h₂, h₃, h₄, value_comp_comul, value_comp_comul, h₅, h₆, mul_assoc])
    (by
      refine U.value_injective ?_
      rw [value_comp_comul]
      have h₁ : (Algebra.TensorProduct.map U.counit (AlgHom.id k A)).comp includeLeft =
          (includeLeft : k →ₐ[k] k ⊗[k] A).comp U.counit := by ext a; simp
      have h₂ : (Algebra.TensorProduct.map U.counit (AlgHom.id k A)).comp includeRight =
          (Algebra.TensorProduct.lid k A).symm.toAlgHom := by ext a; simp
      rw [h₁, h₂, value_comp, value_counit, map_one, one_mul])
    (by
      refine U.value_injective ?_
      rw [value_comp_comul]
      have h₁ : (Algebra.TensorProduct.map (AlgHom.id k A) U.counit).comp includeLeft =
          (Algebra.TensorProduct.rid k k A).symm.toAlgHom := by ext a; simp
      have h₂ : (Algebra.TensorProduct.map (AlgHom.id k A) U.counit).comp includeRight =
          (includeRight : k →ₐ[k] A ⊗[k] k).comp U.counit := by ext a; simp
      rw [h₁, h₂, value_comp _ U.counit, value_counit, map_one, mul_one])

/-- The Hopf algebra of a universal element. -/
abbrev hopfAlgebra : HopfAlgebra k A :=
  letI := U.bialgebra
  HopfAlgebra.ofAlgHom U.antipode
    (by
      refine U.value_injective ?_
      change U.value ((Algebra.TensorProduct.lift U.antipode (AlgHom.id k A) _).comp U.comul) =
        U.value ((Algebra.ofId k A).comp U.counit)
      refine (U.value_lift_comp_comul _ _ _).trans ?_
      rw [value_antipode, value_id, inv_mul_cancel, value_comp, value_counit, map_one])
    (by
      refine U.value_injective ?_
      change U.value ((Algebra.TensorProduct.lift (AlgHom.id k A) U.antipode _).comp U.comul) =
        U.value ((Algebra.ofId k A).comp U.counit)
      refine (U.value_lift_comp_comul _ _ _).trans ?_
      rw [value_antipode, value_id, mul_inv_cancel, value_comp, value_counit, map_one])

/-- The points of the Hopf algebra are the values of the functor. -/
def pointsEquiv : letI := U.hopfAlgebra
    WithConv (A →ₐ[k] C) ≃* Γ.obj (CommAlgCat.of k C) :=
  letI := U.hopfAlgebra
  { toEquiv := (WithConv.equiv _).trans (Equiv.ofBijective U.value ⟨U.value_injective, U.value_surjective⟩)
    map_mul' := fun f g ↦ by
      change U.value (f * g).ofConv = U.value f.ofConv * U.value g.ofConv
      have h : (f * g).ofConv = (Algebra.TensorProduct.lift f.ofConv g.ofConv
          (fun _ _ ↦ Commute.all _ _)).comp U.comul := by
        ext a
        rw [AlgHom.convMul_apply]
        rfl
      rw [h, value_lift_comp_comul] }

/-- The isomorphism sends an algebra map to its value. -/
theorem pointsEquiv_apply (f : letI := U.hopfAlgebra; WithConv (A →ₐ[k] C)) :
    U.pointsEquiv f = Γ.map (CommAlgCat.ofHom f.ofConv) U.point := rfl

end UniversalPoint

end CommAlgCat
