/-
The twisted associativity and unit isomorphisms on homogeneous objects.
-/
import Canon.TensorCat.CocycleTwist

/-!
# The twist of a graded category on homogeneous objects

Let `C` be a `k`-linear monoidal category graded by a group `G` and `ω : G → G → G → kˣ`. On
homogeneous objects the structure isomorphisms of the twist of `C` by `ω` are scalar multiples of
those of `C`:

* `TensorCat.Grading.twistAssociator_hom_of_mem`: the associativity isomorphism of objects of
  degrees `a`, `b`, `c` is multiplied by `ω a b c`;
* `TensorCat.Grading.twistLeftUnitor_hom_of_mem`, `TensorCat.Grading.twistRightUnitor_inv_of_mem`:
  the left unit isomorphism of an object of degree `a` is multiplied by `(ω 1 1 a)⁻¹`, the
  inverse of the right unit isomorphism by `(ω a 1 1)⁻¹`;
* `TensorCat.Grading.scale₃_of_mem_of_mem`: on `(Y ⊗ B) ⊗ D` with `B`, `D` homogeneous of
  degrees `b`, `c`, the scalars `w a b c` rescale the factor `Y`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w' w v u

namespace Twist

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {G : Type w'} [DecidableEq G]
  (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G)
  (orth : ∀ (a b : G) (X : C), p a X ≫ p b X = if a = b then p a X else 0)
  (total : ∀ X : C, ∑ a ∈ s X, p a X = 𝟙 X)

omit [MonoidalLinear k C] in
include orth total in
/-- On objects whose parts of degrees `a`, `b`, `c` are everything, `endo p s w` is
multiplication by `w a b c`. -/
theorem endo_of_proj_eq_id (w : G → G → G → k) {X Y Z : C} {a b c : G} (hX : p a X = 𝟙 X)
    (hY : p b Y = 𝟙 Y) (hZ : p c Z = 𝟙 Z) :
    endo p s w X Y Z = w a b c • 𝟙 ((X ⊗ Y) ⊗ Z) := by
  have h := tensorHom_comp_endo p s orth total w (f := 𝟙 X) (g := 𝟙 Y) (h := 𝟙 Z)
    (a := a) (b := b) (c := c) (by rw [Category.id_comp, hX]) (by rw [Category.id_comp, hY])
    (by rw [Category.id_comp, hZ])
  simpa only [id_tensorHom_id, Category.id_comp] using h

include orth total in
/-- On `(Y ⊗ B) ⊗ D`, with `B` and `D` equal to their parts of degrees `b` and `c`, the scalars
`w a b c` rescale the factor `Y`. -/
theorem endo_eq_scale_whiskerRight_of_proj_eq_id (w : G → G → G → k) (Y : C) {B D : C}
    {b c : G} (hB : p b B = 𝟙 B) (hD : p c D = 𝟙 D) :
    endo p s w Y B D = (scale p s (fun a => w a b c) Y ▷ B) ▷ D := by
  have h : ∀ a, ((p a Y ⊗ₘ 𝟙 B) ⊗ₘ 𝟙 D) ≫ endo p s w Y B D =
      w a b c • ((p a Y ⊗ₘ 𝟙 B) ⊗ₘ 𝟙 D) := fun a =>
    tensorHom_comp_endo p s orth total w (proj_comp_proj_self p orth a Y)
      (by rw [Category.id_comp, hB]) (by rw [Category.id_comp, hD])
  calc endo p s w Y B D
      = (∑ a ∈ s Y, ((p a Y ⊗ₘ 𝟙 B) ⊗ₘ 𝟙 D)) ≫ endo p s w Y B D := by
        rw [← sum_tensor, ← sum_tensor, total, id_tensorHom_id, id_tensorHom_id,
          Category.id_comp]
    _ = ∑ a ∈ s Y, w a b c • ((p a Y ⊗ₘ 𝟙 B) ⊗ₘ 𝟙 D) := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun a _ => h a
    _ = (scale p s (fun a => w a b c) Y ▷ B) ▷ D := by
        simp only [scale, ← smul_tensorHom, ← sum_tensor]
        rw [tensorHom_id, tensorHom_id]

end Twist

namespace Grading

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (γ : Grading G C)

omit [Linear k C] in
/-- On a homogeneous object of degree `a` the projection onto the part of degree `a` is the
identity. -/
theorem proj_eq_id_of_mem {X : C} {a : G} (hX : γ.component a X) : γ.proj a X = 𝟙 X := by
  rw [proj_of_mem γ hX, if_pos rfl]

/-- On a homogeneous object of degree `a` the endomorphism `γ.scale u` is multiplication by
`u a`. -/
theorem scale_of_mem (u : G → k) {X : C} {a : G} (hX : γ.component a X) :
    γ.scale u X = u a • 𝟙 X :=
  Twist.scale_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) u
    (proj_eq_id_of_mem γ hX)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- On homogeneous objects of degrees `a`, `b`, `c` the endomorphism `γ.scale₃ w` is
multiplication by `w a b c`. -/
theorem scale₃_of_mem (w : G → G → G → k) {X Y Z : C} {a b c : G} (hX : γ.component a X)
    (hY : γ.component b Y) (hZ : γ.component c Z) :
    γ.scale₃ w X Y Z = w a b c • 𝟙 ((X ⊗ Y) ⊗ Z) :=
  Twist.endo_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) w
    (proj_eq_id_of_mem γ hX) (proj_eq_id_of_mem γ hY) (proj_eq_id_of_mem γ hZ)

/-- On `(Y ⊗ B) ⊗ D` with `B` and `D` homogeneous of degrees `b` and `c`, the endomorphism
`γ.scale₃ w` rescales the factor `Y`, by `w a b c` on its part of degree `a`. -/
theorem scale₃_of_mem_of_mem (w : G → G → G → k) (Y : C) {B D : C} {b c : G}
    (hB : γ.component b B) (hD : γ.component c D) :
    γ.scale₃ w Y B D = (γ.scale (fun a => w a b c) Y ▷ B) ▷ D :=
  Twist.endo_eq_scale_whiskerRight_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ)
    (sum_degrees_proj γ) w Y (proj_eq_id_of_mem γ hB) (proj_eq_id_of_mem γ hD)

variable (ω : G → G → G → kˣ)

/-- On homogeneous objects of degrees `a`, `b`, `c` the associativity isomorphism of the twist
is `ω a b c` times that of `C`. -/
theorem twistAssociator_hom_of_mem {X Y Z : C} {a b c : G} (hX : γ.component a X)
    (hY : γ.component b Y) (hZ : γ.component c Z) :
    (γ.twistAssociator ω X Y Z).hom = (ω a b c : k) • (α_ X Y Z).hom := by
  change γ.scale₃ (fun a b c => (ω a b c : k)) X Y Z ≫ (α_ X Y Z).hom = _
  rw [scale₃_of_mem γ _ hX hY hZ, Linear.smul_comp, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a homogeneous object of degree `a` the left unit isomorphism of the twist is
`(ω 1 1 a)⁻¹` times that of `C`. -/
theorem twistLeftUnitor_hom_of_mem {X : C} {a : G} (hX : γ.component a X) :
    (γ.twistLeftUnitor ω X).hom = (((ω 1 1 a)⁻¹ : kˣ) : k) • (λ_ X).hom := by
  change (λ_ X).hom ≫ γ.scale (fun a => (((ω 1 1 a)⁻¹ : kˣ) : k)) X = _
  rw [scale_of_mem γ _ hX, Linear.comp_smul, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a homogeneous object of degree `a` the inverse of the right unit isomorphism of the
twist is `(ω a 1 1)⁻¹` times that of `C`. -/
theorem twistRightUnitor_inv_of_mem {X : C} {a : G} (hX : γ.component a X) :
    (γ.twistRightUnitor ω X).inv = (((ω a 1 1)⁻¹ : kˣ) : k) • (ρ_ X).inv := by
  change γ.scale (fun a => (((ω a 1 1)⁻¹ : kˣ) : k)) X ≫ (ρ_ X).inv = _
  rw [scale_of_mem γ _ hX, Linear.smul_comp, Category.id_comp]

end Grading

end TensorCat
