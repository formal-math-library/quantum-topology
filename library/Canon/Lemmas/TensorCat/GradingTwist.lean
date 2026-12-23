/-
The monoidal natural automorphism of the identity functor given by a grading and a character
of the grading group.
-/
import Canon.Lemmas.TensorCat.AssociatorTwist
import Canon.Lemmas.TensorCat.GradedProjection
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The twist of a grading by a character

Let `γ` be a grading of a `k`-linear monoidal category `E` by a finite group `Z`, and let
`χ : Z →* kˣ` be a character. Multiplying the part of degree `a` of every object by `χ a`
gives a natural automorphism `γ.twist χ` of the identity functor of `E`, which is monoidal:
`θ (X ⊗ Y) = θ X ⊗ θ Y` and `θ 𝟙 = 𝟙`. On an object of degree `a` it is `χ a`.

* `TensorCat.twist_tensor`, `TensorCat.twist_unit`: the two laws of a monoidal natural
  endomorphism of the identity functor, in the form in which they are used.
* `TensorCat.Grading.twist`, with its instances `NatTrans.IsMonoidal` and `IsIso`, and
  `TensorCat.Grading.twist_app_of_mem`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Laws

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- A monoidal natural endomorphism of the identity functor is multiplicative on tensor
products. -/
theorem twist_tensor (θ : 𝟭 E ⟶ 𝟭 E) [NatTrans.IsMonoidal θ] (X Y : E) :
    θ.app (X ⊗ Y) = θ.app X ⊗ₘ θ.app Y := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ) X Y
  simpa using h

/-- A monoidal natural endomorphism of the identity functor is the identity on the unit
object. -/
theorem twist_unit (θ : 𝟭 E ⟶ 𝟭 E) [NatTrans.IsMonoidal θ] : θ.app (𝟙_ E) = 𝟙 (𝟙_ E) := by
  have h := NatTrans.IsMonoidal.unit (τ := θ)
  simpa using h

omit [MonoidalCategory E] in
/-- A natural endomorphism of the identity functor commutes with every morphism. -/
theorem twist_comm (θ : 𝟭 E ⟶ 𝟭 E) {X Y : E} (f : X ⟶ Y) : θ.app X ≫ f = f ≫ θ.app Y :=
  (θ.naturality f).symm

end Laws

namespace Grading

variable {k : Type w} [Field k] {Z : Type*} [Group Z] [Fintype Z] [DecidableEq Z]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]

/-- The twist of a grading `γ` by a character `χ` of the grading group: the natural
endomorphism of the identity functor that multiplies the part of degree `a` of every object
by `χ a`. -/
noncomputable def twist (γ : Grading Z E) (χ : Z →* kˣ) : 𝟭 E ⟶ 𝟭 E where
  app X := ∑ a, (χ a : k) • γ.proj a X
  naturality X Y f := by
    simp only [Functor.id_obj, Functor.id_map, Preadditive.comp_sum, Preadditive.sum_comp,
      Linear.comp_smul, Linear.smul_comp, γ.proj_naturality]

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- The twist by `χ` on an object is the sum of its parts of degree `a` multiplied by `χ a`. -/
theorem twist_app (γ : Grading Z E) (χ : Z →* kˣ) (X : E) :
    (γ.twist χ).app X = ∑ a, (χ a : k) • γ.proj a X := rfl

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- On an object of degree `a` the twist by `χ` is multiplication by `χ a`. -/
theorem twist_app_of_mem (γ : Grading Z E) (χ : Z →* kˣ) {a : Z} {X : E}
    (hX : γ.component a X) : (γ.twist χ).app X = (χ a : k) • 𝟙 X := by
  rw [twist_app, Finset.sum_eq_single a
    (fun b _ hb => by rw [γ.proj_of_mem hX, if_neg hb, smul_zero])
    (fun h => absurd (Finset.mem_univ a) h), γ.proj_of_mem hX, if_pos rfl]

/-- The part of degree `g` of a tensor product is the sum of the tensor products of the parts
of degrees `a` and `b` with `a * b = g`. -/
private theorem proj_tensor (γ : Grading Z E) (g : Z) (X Y : E) :
    γ.proj g (X ⊗ Y) = ∑ a, ∑ b, if a * b = g then γ.proj a X ⊗ₘ γ.proj b Y else 0 := by
  calc γ.proj g (X ⊗ Y)
      = ((∑ a, γ.proj a X) ⊗ₘ (∑ b, γ.proj b Y)) ≫ γ.proj g (X ⊗ Y) := by
        rw [γ.sum_proj, γ.sum_proj, id_tensorHom_id, Category.id_comp]
    _ = ∑ a, ∑ b, (γ.proj a X ⊗ₘ γ.proj b Y) ≫ γ.proj g (X ⊗ Y) := by
        rw [sum_tensor, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [tensor_sum, Preadditive.sum_comp]
    _ = ∑ a, ∑ b, if a * b = g then γ.proj a X ⊗ₘ γ.proj b Y else 0 := by
        simp only [γ.tensorHom_proj_comp_proj]

/-- The twist of a grading by a character is multiplicative on tensor products. -/
private theorem twist_app_tensor (γ : Grading Z E) (χ : Z →* kˣ) (X Y : E) :
    (γ.twist χ).app (X ⊗ Y) = (γ.twist χ).app X ⊗ₘ (γ.twist χ).app Y := by
  have hR : (∑ a, (χ a : k) • γ.proj a X) ⊗ₘ (∑ b, (χ b : k) • γ.proj b Y) =
      ∑ a, ∑ b, (χ (a * b) : k) • (γ.proj a X ⊗ₘ γ.proj b Y) := by
    rw [sum_tensor]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tensor_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Twist.smul_tensorHom, Twist.tensorHom_smul, smul_smul, map_mul, Units.val_mul]
  have hL : ∑ g, (χ g : k) • γ.proj g (X ⊗ Y) =
      ∑ a, ∑ b, (χ (a * b) : k) • (γ.proj a X ⊗ₘ γ.proj b Y) := by
    simp only [proj_tensor, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (a * b)
      (fun g _ hg => by rw [if_neg (Ne.symm hg), smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rw [twist_app, twist_app, twist_app, hL, hR]

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- The twists by two characters whose values are inverse to each other compose to the
identity. -/
private theorem twist_app_comp_of_mul_eq_one (γ : Grading Z E) {χ ψ : Z →* kˣ}
    (h : ∀ a, χ a * ψ a = 1) (X : E) : (γ.twist χ).app X ≫ (γ.twist ψ).app X = 𝟙 X := by
  calc (γ.twist χ).app X ≫ (γ.twist ψ).app X
      = ∑ a, ∑ b, ((χ a : k) * (ψ b : k)) • (γ.proj a X ≫ γ.proj b X) := by
        rw [twist_app, twist_app, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
    _ = ∑ a, γ.proj a X := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a
          (fun b _ hb => by rw [γ.proj_comp_proj, if_neg (Ne.symm hb), smul_zero])
          (fun h => absurd (Finset.mem_univ a) h), γ.proj_comp_proj, if_pos rfl,
          ← Units.val_mul, h a, Units.val_one, one_smul]
    _ = 𝟙 X := γ.sum_proj X

/-- The twist of a grading by a character is a monoidal natural transformation. -/
instance isMonoidal_twist (γ : Grading Z E) (χ : Z →* kˣ) :
    NatTrans.IsMonoidal (γ.twist (k := k) χ) := by
  refine ⟨?_, fun X Y => ?_⟩
  · have h := twist_app_of_mem γ χ γ.unit_mem
    rw [map_one, Units.val_one, one_smul] at h
    simp [h]
  · simp [twist_app_tensor]

/-- The twist of a grading by a character is an isomorphism: the twist by the inverse
character is its inverse. -/
instance isIso_twist (γ : Grading Z E) (χ : Z →* kˣ) : IsIso (γ.twist (k := k) χ) := by
  have h : ∀ X, IsIso ((γ.twist (k := k) χ).app X) := fun X =>
    ⟨⟨(γ.twist (k := k) χ⁻¹).app X,
      twist_app_comp_of_mul_eq_one γ (fun a => by rw [MonoidHom.inv_apply, mul_inv_cancel]) X,
      twist_app_comp_of_mul_eq_one γ (fun a => by rw [MonoidHom.inv_apply, inv_mul_cancel]) X⟩⟩
  exact NatIso.isIso_of_isIso_app _

end Grading

end TensorCat
