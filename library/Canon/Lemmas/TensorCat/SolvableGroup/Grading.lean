import Canon.TensorCat.Graded
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleUnit
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.GroupTheory.Solvable

/-!
# The invertible objects of a graded fusion category

The group of isomorphism classes of invertible objects of a monoidal category `A` is
`(Skeleton A)ˣ`, the group of units of Mathlib's monoid of isomorphism classes of objects
(`CategoryTheory.isUnit_toSkeleton_iff`).

For a grading `γ` of a fusion category `A` by a group `Γ`, an invertible object is simple,
hence homogeneous, and its degree defines a homomorphism `(Skeleton A)ˣ →* Γ`. Its kernel is
the image of the group of the component of degree `1`, so that the group of `A` is solvable
when `Γ` and the group of the component are
(`TensorCat.Grading.isSolvable_units_skeleton_of_component_one`).
-/

universe w v u x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k]

/-- In a fusion category graded by a solvable group, the group of classes of invertible
objects is solvable as soon as that of the component of degree `1` is: the degree of an
invertible object is a homomorphism to the grading group, and its kernel consists of the
classes of the invertible objects of the component. -/
theorem Grading.isSolvable_units_skeleton_of_component_one {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [IsFusion k A] {Γ : Type x} [Group Γ]
    (hΓ : Group.IsSolvable Γ) (γ : Grading Γ A)
    (h : Group.IsSolvable (Skeleton (γ.component 1).FullSubcategory)ˣ) :
    Group.IsSolvable (Skeleton A)ˣ := by
  have h1 : Simple (𝟙_ A) := IsFusion.simple_unit k A
  have hker : HasKernels A := IsLocallyFinite.hasKernels k A
  have hout : ∀ u : (Skeleton A)ˣ, toSkeleton (u : Skeleton A).out = (u : Skeleton A) :=
    fun u => Quotient.out_eq _
  have hsimple : ∀ u : (Skeleton A)ˣ, Simple (u : Skeleton A).out := fun u => by
    have hu : IsUnit (toSkeleton (u : Skeleton A).out) := by
      rw [hout]
      exact u.isUnit
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 hu
    exact simple_of_tensorIso_unit e₁ e₂
  choose d hd using fun u : (Skeleton A)ˣ =>
    @Grading.exists_component_of_simple _ _ _ _ _ _ γ hker (u : Skeleton A).out (hsimple u)
  have hmul : ∀ u v : (Skeleton A)ˣ, d (u * v) = d u * d v := fun u v => by
    have he : toSkeleton ((u * v : (Skeleton A)ˣ) : Skeleton A).out =
        toSkeleton ((u : Skeleton A).out ⊗ (v : Skeleton A).out) := by
      rw [hout, Skeleton.toSkeleton_tensorObj, hout, hout, Units.val_mul]
    obtain ⟨e⟩ := Quotient.exact he
    have := hsimple (u * v)
    exact γ.eq_of_mem_of_mem (Simple.not_isZero _) (hd (u * v))
      (γ.of_iso e.symm (γ.tensor_mem (hd u) (hd v)))
  let deg : (Skeleton A)ˣ →* Γ := MonoidHom.mk' d hmul
  let ψ : (Skeleton (γ.component 1).FullSubcategory)ˣ →* (Skeleton A)ˣ :=
    Units.map (Skeleton.monoidHom (γ.component 1).ι)
  have hle : deg.ker ≤ ψ.range := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu
    have hu1 : γ.component 1 (u : Skeleton A).out := by
      have h := hd u
      rwa [show d u = 1 from hu] at h
    have hv1 : γ.component 1 ((u⁻¹ : (Skeleton A)ˣ) : Skeleton A).out := by
      have h := hd u⁻¹
      have hinv : d u⁻¹ = 1 := by
        have h' := map_inv deg u
        rw [hu, inv_one] at h'
        exact h'
      rwa [hinv] at h
    have he₁ : toSkeleton ((u : Skeleton A).out ⊗ ((u⁻¹ : (Skeleton A)ˣ) : Skeleton A).out) =
        toSkeleton (𝟙_ A) := by
      rw [Skeleton.toSkeleton_tensorObj, hout, hout, ← Units.val_mul, mul_inv_cancel]
      rfl
    have he₂ : toSkeleton (((u⁻¹ : (Skeleton A)ˣ) : Skeleton A).out ⊗ (u : Skeleton A).out) =
        toSkeleton (𝟙_ A) := by
      rw [Skeleton.toSkeleton_tensorObj, hout, hout, ← Units.val_mul, inv_mul_cancel]
      rfl
    obtain ⟨e₁⟩ := Quotient.exact he₁
    obtain ⟨e₂⟩ := Quotient.exact he₂
    let X' : (γ.component 1).FullSubcategory := ⟨(u : Skeleton A).out, hu1⟩
    let Y' : (γ.component 1).FullSubcategory := ⟨((u⁻¹ : (Skeleton A)ˣ) : Skeleton A).out, hv1⟩
    have hw : IsUnit (toSkeleton X') := (isUnit_toSkeleton_iff X').2
      ⟨Y', ⟨(γ.component 1).ι.preimageIso e₁⟩, ⟨(γ.component 1).ι.preimageIso e₂⟩⟩
    refine ⟨hw.unit, Units.ext ?_⟩
    change Skeleton.monoidHom (γ.component 1).ι (toSkeleton X') = (u : Skeleton A)
    rw [← hout u]
    exact Functor.mapSkeleton_obj_toSkeleton (γ.component 1).ι X'
  exact Group.isSolvable_of_ker_le_range ψ deg hle (hG' := h) (hG'' := hΓ)

end TensorCat
