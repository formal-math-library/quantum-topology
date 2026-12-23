/-
Twisting the associator and the unit isomorphisms of a linear monoidal category by scalars,
along a family of natural projections indexed by a group.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Twisting an associator along natural projections

Let `C` be a `k`-linear monoidal category whose tensor product is bilinear, `G` a group,
`p a X : X ⟶ X` (`a : G`) endomorphisms of the objects of `C` and `s X` a finite set of elements
of `G` for every object `X`, such that the `p a X` are natural in `X`, orthogonal idempotents
with `∑ a ∈ s X, p a X = 𝟙 X`, and compatible with the tensor product and the unit:
`(p a X ⊗ₘ p b Y) ≫ p g (X ⊗ Y)` is `p a X ⊗ₘ p b Y` when `a * b = g` and `0` otherwise, and
`p 1 (𝟙_ C) = 𝟙`.

* `TensorCat.Twist.scale p s u X = ∑ a ∈ s X, u a • p a X` multiplies the part of degree `a` of
  `X` by `u a`, for a function `u : G → k`;
* `TensorCat.Twist.endo p s w X Y Z = ∑ a b c, w a b c • ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z)` multiplies
  the part of degrees `a, b, c` of `(X ⊗ Y) ⊗ Z` by `w a b c`, for `w : G → G → G → k`.

The lemmas of this file show that the associator of `C` composed with `endo p s ω`, for a
3-cocycle `ω`, is natural and satisfies the pentagon identity, and that it satisfies the triangle
identity with the unit isomorphisms of `C` composed with `scale p s u` and `scale p s v` as soon
as `ω a 1 c * u c = v a` for all `a`, `c`.
-/

namespace TensorCat

namespace Twist

open CategoryTheory MonoidalCategory

universe w' w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]

section

variable [MonoidalLinear k C]

theorem smul_tensorHom {X₁ Y₁ X₂ Y₂ : C} (r : k) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def]

theorem tensorHom_smul {X₁ Y₁ X₂ Y₂ : C} (r : k) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]

end

variable {G : Type w'} [DecidableEq G]

/-- The endomorphism of `X` that multiplies the part of degree `a`, cut out by the projection
`p a X`, by the scalar `u a`; the degrees `a` run over the finite set `s X`. -/
def scale (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G) (u : G → k) (X : C) : X ⟶ X :=
  ∑ a ∈ s X, u a • p a X

/-- The endomorphism of `(X ⊗ Y) ⊗ Z` that multiplies the part of degrees `a`, `b`, `c`, cut out
by the projections `p a X`, `p b Y`, `p c Z`, by the scalar `w a b c`; the degrees run over the
finite sets `s X`, `s Y`, `s Z`. -/
def endo (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G) (w : G → G → G → k) (X Y Z : C) :
    (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  ∑ a ∈ s X, ∑ b ∈ s Y, ∑ c ∈ s Z, w a b c • ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z)

variable (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G)
  (nat : ∀ (a : G) {X Y : C} (f : X ⟶ Y), p a X ≫ f = f ≫ p a Y)
  (orth : ∀ (a b : G) (X : C), p a X ≫ p b X = if a = b then p a X else 0)
  (total : ∀ X : C, ∑ a ∈ s X, p a X = 𝟙 X)

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth in
theorem comp_proj {X' X : C} {f : X' ⟶ X} {a : G} (hf : f ≫ p a X = f) (a' : G) :
    f ≫ p a' X = if a = a' then f else 0 := by
  rw [← hf, Category.assoc, orth]
  split_ifs with h
  · rfl
  · rw [Limits.comp_zero]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth in
theorem proj_comp_proj_self (a : G) (X : C) : p a X ≫ p a X = p a X := by
  rw [orth, if_pos rfl]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth total in
/-- A morphism that ends in the part of a degree outside `s X` is zero. -/
theorem eq_zero_of_notMem {X' X : C} {f : X' ⟶ X} {a : G} (hf : f ≫ p a X = f) (ha : a ∉ s X) :
    f = 0 := by
  rw [← Category.comp_id f, ← total X, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [comp_proj p orth hf, if_neg]
  rintro rfl
  exact ha hb

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth total in
/-- A morphism that ends in the part of degree `a` is multiplied by `u a` when it is followed by
`scale p s u`. -/
theorem comp_scale (u : G → k) {X' X : C} {f : X' ⟶ X} {a : G} (hf : f ≫ p a X = f) :
    f ≫ scale p s u X = u a • f := by
  by_cases ha : a ∈ s X
  · simp only [scale, Preadditive.comp_sum, Linear.comp_smul, comp_proj p orth hf, smul_ite,
      smul_zero, Finset.sum_ite_eq, ha, if_true]
  · rw [eq_zero_of_notMem p s orth total hf ha, Limits.zero_comp, smul_zero]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth total in
theorem proj_comp_scale (u : G → k) (a : G) (X : C) : p a X ≫ scale p s u X = u a • p a X :=
  comp_scale p s orth total u (proj_comp_proj_self p orth a X)

omit [MonoidalCategory C] [MonoidalPreadditive C] [DecidableEq G] in
include total in
theorem scale_one (X : C) : scale p s (fun _ => (1 : k)) X = 𝟙 X := by
  simp only [scale, one_smul]
  exact total X

omit [MonoidalCategory C] [MonoidalPreadditive C] [DecidableEq G] in
include total in
theorem scale_eq_id (u : G → k) (hu : ∀ a, u a = 1) (X : C) : scale p s u X = 𝟙 X := by
  rw [funext hu]
  exact scale_one p s total X

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth total in
theorem scale_comp_scale (u u' : G → k) (X : C) :
    scale p s u X ≫ scale p s u' X = scale p s (fun a => u a * u' a) X := by
  conv_lhs => rw [scale]
  simp only [Preadditive.sum_comp, Linear.smul_comp, proj_comp_scale p s orth total, smul_smul]
  rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [DecidableEq G] in
include total in
/-- Two morphisms out of `X` are equal when they agree on all parts of `X`. -/
theorem hom_ext₁ {X T : C} {f g : X ⟶ T} (h : ∀ a, p a X ≫ f = p a X ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← total X]
  simp only [Preadditive.sum_comp, h]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include nat orth total in
theorem scale_naturality (u : G → k) {X Y : C} (f : X ⟶ Y) :
    scale p s u X ≫ f = f ≫ scale p s u Y := by
  apply hom_ext₁ p s total
  intro a
  have hf : (p a X ≫ f) ≫ p a Y = p a X ≫ f := by
    rw [Category.assoc, ← nat, ← Category.assoc, proj_comp_proj_self p orth]
  rw [← Category.assoc, proj_comp_scale p s orth total, Linear.smul_comp, ← Category.assoc,
    comp_scale p s orth total u hf]

omit [MonoidalPreadditive C] in
include nat orth total in
/-- The left unit isomorphism of `C` followed by `scale p s u` is natural. -/
theorem leftUnitor_naturality (u : G → k) {X Y : C} (f : X ⟶ Y) :
    𝟙_ C ◁ f ≫ (λ_ Y).hom ≫ scale p s u Y = ((λ_ X).hom ≫ scale p s u X) ≫ f := by
  rw [← Category.assoc, MonoidalCategory.leftUnitor_naturality, Category.assoc, Category.assoc,
    scale_naturality p s nat orth total]

omit [MonoidalPreadditive C] in
include nat orth total in
/-- The right unit isomorphism of `C` followed by `scale p s u` is natural. -/
theorem rightUnitor_naturality (u : G → k) {X Y : C} (f : X ⟶ Y) :
    f ▷ 𝟙_ C ≫ (ρ_ Y).hom ≫ scale p s u Y = ((ρ_ X).hom ≫ scale p s u X) ≫ f := by
  rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc, Category.assoc,
    scale_naturality p s nat orth total]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth total in
/-- The automorphism of `X` that multiplies the part of degree `a` by the unit `u a`. -/
def scaleIso (u : G → kˣ) (X : C) : X ≅ X where
  hom := scale p s (fun a => (u a : k)) X
  inv := scale p s (fun a => (((u a)⁻¹ : kˣ) : k)) X
  hom_inv_id := by
    rw [scale_comp_scale p s orth total]
    simp only [Units.mul_inv]
    exact scale_one p s total X
  inv_hom_id := by
    rw [scale_comp_scale p s orth total]
    simp only [Units.inv_mul]
    exact scale_one p s total X

include orth total in
/-- A tensor product of three morphisms that end in the parts of degrees `a`, `b`, `c` is
multiplied by `w a b c` when it is followed by `endo p s w`. -/
theorem tensorHom_comp_endo (w : G → G → G → k) {X' Y' Z' X Y Z : C} {f : X' ⟶ X} {g : Y' ⟶ Y}
    {h : Z' ⟶ Z} {a b c : G} (hf : f ≫ p a X = f) (hg : g ≫ p b Y = g) (hh : h ≫ p c Z = h) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ endo p s w X Y Z = w a b c • ((f ⊗ₘ g) ⊗ₘ h) := by
  have key : ∀ a' b' c', ((f ⊗ₘ g) ⊗ₘ h) ≫ (w a' b' c' • ((p a' X ⊗ₘ p b' Y) ⊗ₘ p c' Z)) =
      if c = c' then if b = b' then if a = a' then w a' b' c' • ((f ⊗ₘ g) ⊗ₘ h) else 0 else 0
      else 0 := by
    intro a' b' c'
    rw [Linear.comp_smul, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      comp_proj p orth hf, comp_proj p orth hg, comp_proj p orth hh]
    by_cases h3 : c = c'
    · by_cases h2 : b = b'
      · by_cases h1 : a = a'
        · simp only [h1, h2, h3, if_true]
        · simp only [h1, h2, h3, if_true, if_false, MonoidalPreadditive.zero_tensor, smul_zero]
      · simp only [h2, h3, if_true, if_false, MonoidalPreadditive.tensor_zero,
          MonoidalPreadditive.zero_tensor, smul_zero]
    · simp only [h3, if_false, MonoidalPreadditive.tensor_zero, smul_zero]
  by_cases ha : a ∈ s X
  · by_cases hb : b ∈ s Y
    · by_cases hc : c ∈ s Z
      · simp only [endo, Preadditive.comp_sum, key, Finset.sum_ite_eq, ha, hb, hc, if_true]
      · rw [eq_zero_of_notMem p s orth total hh hc, MonoidalPreadditive.tensor_zero,
          Limits.zero_comp, smul_zero]
    · rw [eq_zero_of_notMem p s orth total hg hb, MonoidalPreadditive.tensor_zero,
        MonoidalPreadditive.zero_tensor, Limits.zero_comp, smul_zero]
  · rw [eq_zero_of_notMem p s orth total hf ha, MonoidalPreadditive.zero_tensor,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, smul_zero]

omit [DecidableEq G] in
include total in
theorem sum_proj₃ (X Y Z : C) :
    ∑ a ∈ s X, ∑ b ∈ s Y, ∑ c ∈ s Z, ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) = 𝟙 ((X ⊗ Y) ⊗ Z) := by
  simp only [← tensor_sum, ← sum_tensor, total, id_tensorHom_id]

omit [DecidableEq G] in
include total in
theorem endo_one (X Y Z : C) : endo p s (fun _ _ _ => (1 : k)) X Y Z = 𝟙 ((X ⊗ Y) ⊗ Z) := by
  simp only [endo, one_smul]
  exact sum_proj₃ p s total X Y Z

include orth total in
theorem endo_comp_endo (w w' : G → G → G → k) (X Y Z : C) :
    endo p s w X Y Z ≫ endo p s w' X Y Z = endo p s (fun a b c => w a b c * w' a b c) X Y Z := by
  have key : ∀ a b c, (w a b c • ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z)) ≫ endo p s w' X Y Z =
      (w a b c * w' a b c) • ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) := by
    intro a b c
    rw [Linear.smul_comp, tensorHom_comp_endo p s orth total w' (proj_comp_proj_self p orth a X)
      (proj_comp_proj_self p orth b Y) (proj_comp_proj_self p orth c Z), smul_smul]
  conv_lhs => rw [endo]
  simp only [Preadditive.sum_comp, key]
  rfl

omit [DecidableEq G] in
include total in
/-- Two morphisms out of `(X ⊗ Y) ⊗ Z` are equal when they agree on all parts of given
degrees. -/
theorem hom_ext₃ {X Y Z T : C} {u v : (X ⊗ Y) ⊗ Z ⟶ T}
    (h : ∀ a b c, ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) ≫ u = ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) ≫ v) :
    u = v := by
  rw [← Category.id_comp u, ← Category.id_comp v, ← sum_proj₃ p s total X Y Z]
  simp only [Preadditive.sum_comp, h]

omit [DecidableEq G] in
include total in
/-- Two morphisms out of `((W ⊗ X) ⊗ Y) ⊗ Z` are equal when they agree on all parts of given
degrees. -/
theorem hom_ext₄ {W X Y Z T : C} {u v : ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ T}
    (h : ∀ a b c d, (((p a W ⊗ₘ p b X) ⊗ₘ p c Y) ⊗ₘ p d Z) ≫ u =
      (((p a W ⊗ₘ p b X) ⊗ₘ p c Y) ⊗ₘ p d Z) ≫ v) :
    u = v := by
  have h1 : ∑ a ∈ s W, ∑ b ∈ s X, ∑ c ∈ s Y, ∑ d ∈ s Z,
      (((p a W ⊗ₘ p b X) ⊗ₘ p c Y) ⊗ₘ p d Z) = 𝟙 (((W ⊗ X) ⊗ Y) ⊗ Z) := by
    simp only [← tensor_sum, ← sum_tensor, total, id_tensorHom_id]
  rw [← Category.id_comp u, ← Category.id_comp v, ← h1]
  simp only [Preadditive.sum_comp, h]

include nat orth total in
theorem tensorHom_comp_endo_comm (w : G → G → G → k) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ endo p s w Y₁ Y₂ Y₃ = endo p s w X₁ X₂ X₃ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) := by
  apply hom_ext₃ p s total
  intro a b c
  have hf : ∀ (a : G) {X Y : C} (f : X ⟶ Y), (p a X ≫ f) ≫ p a Y = p a X ≫ f := by
    intro a X Y f
    rw [Category.assoc, ← nat, ← Category.assoc, proj_comp_proj_self p orth]
  rw [← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_endo p s orth total w (hf a f₁) (hf b f₂) (hf c f₃), ← Category.assoc,
    tensorHom_comp_endo p s orth total w (proj_comp_proj_self p orth a X₁)
      (proj_comp_proj_self p orth b X₂) (proj_comp_proj_self p orth c X₃), Linear.smul_comp,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

variable (ω : G → G → G → kˣ)

include orth total in
/-- The associator of `C` twisted by the scalars `ω a b c`: on the part of degrees `a`, `b`, `c`
of `(X ⊗ Y) ⊗ Z` it is `ω a b c` times the associator of `C`. -/
def associator (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) where
  hom := endo p s (fun a b c => (ω a b c : k)) X Y Z ≫ (α_ X Y Z).hom
  inv := (α_ X Y Z).inv ≫ endo p s (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) X Y Z
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, endo_comp_endo p s orth total]
    simp only [Units.mul_inv]
    exact endo_one p s total X Y Z
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (endo p s _ X Y Z), endo_comp_endo p s orth total]
    simp only [Units.inv_mul]
    rw [endo_one p s total X Y Z, Category.id_comp, Iso.inv_hom_id]

theorem associator_hom (X Y Z : C) : (associator p s orth total ω X Y Z).hom =
    endo p s (fun a b c => (ω a b c : k)) X Y Z ≫ (α_ X Y Z).hom := rfl

/-- On morphisms that end in the parts of degrees `a`, `b`, `c`, the twisted associator is
`ω a b c` times the associator of `C`. -/
theorem tensorHom_comp_associator {X' Y' Z' X Y Z : C} {f : X' ⟶ X} {g : Y' ⟶ Y}
    {h : Z' ⟶ Z} {a b c : G} (hf : f ≫ p a X = f) (hg : g ≫ p b Y = g) (hh : h ≫ p c Z = h) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (associator p s orth total ω X Y Z).hom =
      (ω a b c : k) • ((α_ X' Y' Z').hom ≫ (f ⊗ₘ (g ⊗ₘ h))) := by
  rw [associator_hom, ← Category.assoc, tensorHom_comp_endo p s orth total _ hf hg hh,
    Linear.smul_comp, associator_naturality]

/-- On objects whose parts of degrees `a`, `b`, `c` are everything, the twisted associator is
`ω a b c` times the associator of `C`. -/
theorem associator_hom_of_proj_eq_id {X Y Z : C} {a b c : G} (hX : p a X = 𝟙 X)
    (hY : p b Y = 𝟙 Y) (hZ : p c Z = 𝟙 Z) :
    (associator p s orth total ω X Y Z).hom = (ω a b c : k) • (α_ X Y Z).hom := by
  have h := tensorHom_comp_associator p s orth total ω (f := 𝟙 X) (g := 𝟙 Y) (h := 𝟙 Z)
    (a := a) (b := b) (c := c) (by rw [Category.id_comp, hX]) (by rw [Category.id_comp, hY])
    (by rw [Category.id_comp, hZ])
  simpa only [id_tensorHom_id, Category.id_comp, Category.comp_id] using h

include nat in
theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (associator p s orth total ω Y₁ Y₂ Y₃).hom =
      (associator p s orth total ω X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  rw [associator_hom, associator_hom, ← Category.assoc,
    tensorHom_comp_endo_comm p s nat orth total, Category.assoc, Category.assoc,
    MonoidalCategory.associator_naturality]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
include orth total in
/-- On an object whose part of degree `a` is everything, `scale p s u` is multiplication by
`u a`. -/
theorem scale_of_proj_eq_id (u : G → k) {X : C} {a : G} (hX : p a X = 𝟙 X) :
    scale p s u X = u a • 𝟙 X := by
  have h := comp_scale p s orth total u (f := 𝟙 X) (a := a) (by rw [Category.id_comp, hX])
  rwa [Category.id_comp] at h

variable [MonoidalLinear k C] [Group G]
  (tens : ∀ (a b g : G) (X Y : C),
    (p a X ⊗ₘ p b Y) ≫ p g (X ⊗ Y) = if a * b = g then p a X ⊗ₘ p b Y else 0)
  (unit : p 1 (𝟙_ C) = 𝟙 (𝟙_ C))

omit [MonoidalPreadditive C] in
include tens in
theorem tensorHom_comp_proj {X' Y' X Y : C} {f : X' ⟶ X} {g : Y' ⟶ Y} {a b : G}
    (hf : f ≫ p a X = f) (hg : g ≫ p b Y = g) :
    (f ⊗ₘ g) ≫ p (a * b) (X ⊗ Y) = f ⊗ₘ g := by
  conv_lhs => rw [← hf, ← hg, ← tensorHom_comp_tensorHom, Category.assoc, tens, if_pos rfl]
  rw [tensorHom_comp_tensorHom, hf, hg]

include orth total tens in
/-- The twisted associators satisfy the pentagon identity when `ω` is a 3-cocycle. -/
theorem pentagon
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (W X Y Z : C) :
    (associator p s orth total ω W X Y).hom ▷ Z ≫
        (associator p s orth total ω W (X ⊗ Y) Z).hom ≫
        W ◁ (associator p s orth total ω X Y Z).hom =
      (associator p s orth total ω (W ⊗ X) Y Z).hom ≫
        (associator p s orth total ω W X (Y ⊗ Z)).hom := by
  apply hom_ext₄ p s total
  intro a b c d
  have ha := proj_comp_proj_self p orth a W
  have hb := proj_comp_proj_self p orth b X
  have hc := proj_comp_proj_self p orth c Y
  have hd := proj_comp_proj_self p orth d Z
  have l1 : (((p a W ⊗ₘ p b X) ⊗ₘ p c Y) ⊗ₘ p d Z) ≫
      (associator p s orth total ω W X Y).hom ▷ Z =
      (ω a b c : k) • ((α_ W X Y).hom ▷ Z ≫ ((p a W ⊗ₘ (p b X ⊗ₘ p c Y)) ⊗ₘ p d Z)) := by
    rw [tensorHom_comp_whiskerRight, tensorHom_comp_associator p s orth total ω ha hb hc,
      smul_tensorHom, whiskerRight_comp_tensorHom]
  have l2 : ((p a W ⊗ₘ (p b X ⊗ₘ p c Y)) ⊗ₘ p d Z) ≫
      (associator p s orth total ω W (X ⊗ Y) Z).hom =
      (ω a (b * c) d : k) •
        ((α_ W (X ⊗ Y) Z).hom ≫ (p a W ⊗ₘ ((p b X ⊗ₘ p c Y) ⊗ₘ p d Z))) :=
    tensorHom_comp_associator p s orth total ω ha (tensorHom_comp_proj p tens hb hc) hd
  have l3 : (p a W ⊗ₘ ((p b X ⊗ₘ p c Y) ⊗ₘ p d Z)) ≫
      W ◁ (associator p s orth total ω X Y Z).hom =
      (ω b c d : k) • (W ◁ (α_ X Y Z).hom ≫ (p a W ⊗ₘ (p b X ⊗ₘ (p c Y ⊗ₘ p d Z)))) := by
    rw [tensorHom_comp_whiskerLeft, tensorHom_comp_associator p s orth total ω hb hc hd,
      tensorHom_smul, whiskerLeft_comp_tensorHom]
  have r1 : (((p a W ⊗ₘ p b X) ⊗ₘ p c Y) ⊗ₘ p d Z) ≫
      (associator p s orth total ω (W ⊗ X) Y Z).hom =
      (ω (a * b) c d : k) •
        ((α_ (W ⊗ X) Y Z).hom ≫ ((p a W ⊗ₘ p b X) ⊗ₘ (p c Y ⊗ₘ p d Z))) :=
    tensorHom_comp_associator p s orth total ω (tensorHom_comp_proj p tens ha hb) hc hd
  have r2 : ((p a W ⊗ₘ p b X) ⊗ₘ (p c Y ⊗ₘ p d Z)) ≫
      (associator p s orth total ω W X (Y ⊗ Z)).hom =
      (ω a b (c * d) : k) •
        ((α_ W X (Y ⊗ Z)).hom ≫ (p a W ⊗ₘ (p b X ⊗ₘ (p c Y ⊗ₘ p d Z)))) :=
    tensorHom_comp_associator p s orth total ω ha hb (tensorHom_comp_proj p tens hc hd)
  have hk : (ω a b c : k) * ((ω a (b * c) d : k) * (ω b c d : k)) =
      (ω (a * b) c d : k) * (ω a b (c * d) : k) := by
    have h := congrArg Units.val (hω a b c d)
    simp only [Units.val_mul] at h
    rw [h, mul_assoc]
  calc (((p a W ⊗ₘ p b X) ⊗ₘ p c Y) ⊗ₘ p d Z) ≫ (associator p s orth total ω W X Y).hom ▷ Z ≫
        (associator p s orth total ω W (X ⊗ Y) Z).hom ≫
        W ◁ (associator p s orth total ω X Y Z).hom
      = ((ω a b c : k) * ((ω a (b * c) d : k) * (ω b c d : k))) •
          (((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom) ≫
            (p a W ⊗ₘ (p b X ⊗ₘ (p c Y ⊗ₘ p d Z)))) := by
        rw [← Category.assoc, l1, Linear.smul_comp, Category.assoc, ← Category.assoc _ _ (W ◁ _),
          l2, Linear.smul_comp, Linear.comp_smul, Category.assoc, l3, Linear.comp_smul,
          Linear.comp_smul, smul_smul, smul_smul, Category.assoc, Category.assoc, mul_assoc]
    _ = ((ω (a * b) c d : k) * (ω a b (c * d) : k)) •
          (((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) ≫
            (p a W ⊗ₘ (p b X ⊗ₘ (p c Y ⊗ₘ p d Z)))) := by
        rw [MonoidalCategory.pentagon, hk]
    _ = _ := by
        symm
        rw [← Category.assoc, r1, Linear.smul_comp, Category.assoc, r2, Linear.comp_smul,
          smul_smul, Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include orth unit in
theorem proj_unit (b : G) : p b (𝟙_ C) = if b = 1 then 𝟙 (𝟙_ C) else 0 := by
  have h := orth b 1 (𝟙_ C)
  rw [unit, Category.comp_id] at h
  rw [h]
  split_ifs with hb
  · rw [hb, unit]
  · rfl

include orth total unit in
/-- The twisted associators satisfy the triangle identity with the unit isomorphisms of `C`
followed by `scale p s u` on the left and `scale p s v` on the right, when
`ω a 1 c * u c = v a` for all `a`, `c`. -/
theorem triangle (u v : G → k) (huv : ∀ a c : G, (ω a 1 c : k) * u c = v a) (X Y : C) :
    (associator p s orth total ω X (𝟙_ C) Y).hom ≫ X ◁ ((λ_ Y).hom ≫ scale p s u Y) =
      ((ρ_ X).hom ≫ scale p s v X) ▷ Y := by
  apply hom_ext₃ p s total
  intro a b c
  by_cases hb : b = 1
  · subst hb
    have h1 : (𝟙_ C ◁ p c Y) ≫ (λ_ Y).hom ≫ scale p s u Y = u c • ((λ_ Y).hom ≫ p c Y) := by
      rw [← Category.assoc, MonoidalCategory.leftUnitor_naturality, Category.assoc,
        proj_comp_scale p s orth total, Linear.comp_smul]
    have h2 : (p a X ▷ 𝟙_ C) ≫ (ρ_ X).hom ≫ scale p s v X = v a • ((ρ_ X).hom ≫ p a X) := by
      rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc,
        proj_comp_scale p s orth total, Linear.comp_smul]
    have h3 : (α_ X (𝟙_ C) Y).hom ≫ (p a X ⊗ₘ ((λ_ Y).hom ≫ p c Y)) =
        ((ρ_ X).hom ≫ p a X) ⊗ₘ p c Y := by
      rw [← whiskerLeft_comp_tensorHom, ← Category.assoc, MonoidalCategory.triangle,
        whiskerRight_comp_tensorHom]
    rw [← Category.assoc, tensorHom_comp_associator p s orth total ω
        (proj_comp_proj_self p orth a X) (proj_comp_proj_self p orth 1 (𝟙_ C))
        (proj_comp_proj_self p orth c Y),
      Linear.smul_comp, Category.assoc, tensorHom_comp_whiskerLeft, unit, id_tensorHom, h1,
      tensorHom_smul, Linear.comp_smul, smul_smul, huv, h3, tensorHom_comp_whiskerRight,
      tensorHom_id, h2, smul_tensorHom]
  · rw [proj_unit p orth unit b, if_neg hb, MonoidalPreadditive.tensor_zero,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.zero_comp]

end Twist

end TensorCat
