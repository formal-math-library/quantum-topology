/-
Exact pairings under a twist of the associativity constraint along natural projections.
-/
import Canon.Lemmas.TensorCat.AssociatorTwist

/-!
# Duals in a category with twisted associativity constraint

Let `C` be a `k`-linear monoidal category with bilinear tensor product, with natural orthogonal
idempotents `p a X` (`a` in a group `G`) that add up to the identity over the finite sets `s X`
and are compatible with the tensor product and the unit, as in
`Canon.Lemmas.TensorCat.AssociatorTwist`. Let `η : 𝟙 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 𝟙` be morphisms.
As the unit object is of degree `1`, `η` only meets the parts of `X ⊗ Y` of degrees `b`, `b⁻¹`,
and `ε` only the parts of `Y ⊗ X` of degrees `a⁻¹`, `a`. Hence a scalar `w a b c` inserted
between `η ▷ X` and `X ◁ ε` on the part of `(X ⊗ Y) ⊗ X` of degrees `a`, `b`, `c` acts as
`w a a⁻¹ a` on the part of `X` of degree `a`:

* `TensorCat.Twist.coev_endo_ev`, `TensorCat.Twist.coev_endo_ev'`: the two zigzag composites
  with the scalars `w` inserted are the plain composites, preceded by a rescaling of `X`, of `Y`;
* `TensorCat.Twist.unit_comp_scale_whiskerRight`: a rescaling of `X` after `η` is a rescaling
  of `Y` by the scalars of the inverse degrees;
* `TensorCat.Twist.evaluation_coevaluation_twist`, `TensorCat.Twist.coevaluation_evaluation_twist`:
  for an exact pairing `(η, ε)` of `C`, the coevaluation `η` rescaled on `X` and the evaluation
  `ε` satisfy the two triangle identities for the twisted associator and the rescaled unit
  isomorphisms, under the two relations between the scalars that a 3-cocycle fulfils.
-/

namespace TensorCat

namespace Twist

open CategoryTheory MonoidalCategory

universe w' w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {G : Type w'} [DecidableEq G] [Group G]
  (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G)
  (nat : ∀ (a : G) {X Y : C} (f : X ⟶ Y), p a X ≫ f = f ≫ p a Y)
  (orth : ∀ (a b : G) (X : C), p a X ≫ p b X = if a = b then p a X else 0)
  (total : ∀ X : C, ∑ a ∈ s X, p a X = 𝟙 X)
  (tens : ∀ (a b g : G) (X Y : C),
    (p a X ⊗ₘ p b Y) ≫ p g (X ⊗ Y) = if a * b = g then p a X ⊗ₘ p b Y else 0)
  (unit : p 1 (𝟙_ C) = 𝟙 (𝟙_ C))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Linear k C] in
include nat orth unit in
/-- A morphism out of the unit object ends in the part of degree `1`. -/
theorem unit_comp_proj {T : C} (η : 𝟙_ C ⟶ T) (g : G) :
    η ≫ p g T = if g = 1 then η else 0 := by
  rw [← nat, proj_unit p orth unit g]
  split_ifs
  · rw [Category.id_comp]
  · rw [Limits.zero_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Linear k C] in
include nat orth unit in
/-- A morphism into the unit object only sees the part of degree `1`. -/
theorem proj_comp_counit {T : C} (ε : T ⟶ 𝟙_ C) (g : G) :
    p g T ≫ ε = if g = 1 then ε else 0 := by
  rw [nat, proj_unit p orth unit g]
  split_ifs
  · rw [Category.comp_id]
  · rw [Limits.comp_zero]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Linear k C] in
include nat orth tens unit in
/-- A morphism from the unit object to `X ⊗ Y` misses the parts of degrees `b`, `c` with
`b * c ≠ 1`. -/
theorem unit_comp_tensorHom_proj {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) {b c : G} (h : b * c ≠ 1) :
    η ≫ (p b X ⊗ₘ p c Y) = 0 := by
  have h1 : (p b X ⊗ₘ p c Y) = p (b * c) (X ⊗ Y) ≫ (p b X ⊗ₘ p c Y) := by
    rw [nat, tens, if_pos rfl]
  rw [h1, ← Category.assoc, unit_comp_proj p nat orth unit, if_neg h, Limits.zero_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Linear k C] in
include nat orth tens unit in
/-- A morphism from `Y ⊗ X` to the unit object kills the parts of degrees `c`, `a` with
`c * a ≠ 1`. -/
theorem tensorHom_proj_comp_counit {X Y : C} (ε : Y ⊗ X ⟶ 𝟙_ C) {c a : G} (h : c * a ≠ 1) :
    (p c Y ⊗ₘ p a X) ≫ ε = 0 := by
  have h1 : (p c Y ⊗ₘ p a X) = (p c Y ⊗ₘ p a X) ≫ p (c * a) (Y ⊗ X) := by
    rw [tens, if_pos rfl]
  rw [h1, Category.assoc, proj_comp_counit p nat orth unit, if_neg h, Limits.comp_zero]

omit [Group G] [DecidableEq G] in
include total in
/-- The scalars `u c`, inserted on the parts of `(X ⊗ Y) ⊗ Z` whose third degree is `c`, rescale
the third factor. -/
theorem endo_eq_whiskerLeft_scale (u : G → k) (X Y Z : C) :
    endo p s (fun _ _ c => u c) X Y Z = (X ⊗ Y) ◁ scale p s u Z := by
  simp only [endo, scale, ← tensorHom_smul, ← tensor_sum, ← sum_tensor, total]
  rw [id_tensorHom_id, id_tensorHom]

omit [Group G] [DecidableEq G] in
include total in
/-- The scalars `u a`, inserted on the parts of `(X ⊗ Y) ⊗ Z` whose first degree is `a`, rescale
the first factor. -/
theorem endo_eq_scale_whiskerRight (u : G → k) (X Y Z : C) :
    endo p s (fun a _ _ => u a) X Y Z = (scale p s u X ▷ Y) ▷ Z := by
  have h : ∀ a : G, ∑ b ∈ s Y, ∑ c ∈ s Z, u a • ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) =
      ((u a • p a X) ▷ Y) ▷ Z := by
    intro a
    simp only [← smul_tensorHom, ← tensor_sum, ← sum_tensor, total]
    rw [tensorHom_id, tensorHom_id]
  simp only [endo, scale, h, ← sum_whiskerRight]

omit [MonoidalLinear k C] in
include nat orth tens unit in
/-- Between `η ▷ X` and `X ◁ ε` only the scalars `w a a⁻¹ a` of `endo p s w X Y X` matter. -/
theorem coev_endo_ev_congr {w w' : G → G → G → k} (h : ∀ a, w a a⁻¹ a = w' a a⁻¹ a) {X Y : C}
    (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C) :
    η ▷ X ≫ endo p s w X Y X ≫ (α_ X Y X).hom ≫ X ◁ ε =
      η ▷ X ≫ endo p s w' X Y X ≫ (α_ X Y X).hom ≫ X ◁ ε := by
  have key : ∀ a b c : G,
      η ▷ X ≫ (w a b c • ((p a X ⊗ₘ p b Y) ⊗ₘ p c X)) ≫ (α_ X Y X).hom ≫ X ◁ ε =
        η ▷ X ≫ (w' a b c • ((p a X ⊗ₘ p b Y) ⊗ₘ p c X)) ≫ (α_ X Y X).hom ≫ X ◁ ε := by
    intro a b c
    by_cases hab : a * b = 1
    · by_cases hbc : b * c = 1
      · obtain rfl : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
        obtain rfl : c = a := by rw [← inv_inv a]; exact eq_inv_of_mul_eq_one_right hbc
        rw [h]
      · have h0 : ((p a X ⊗ₘ p b Y) ⊗ₘ p c X) ≫ (α_ X Y X).hom ≫ X ◁ ε = 0 := by
          rw [← Category.assoc, MonoidalCategory.associator_naturality, Category.assoc,
            ← id_tensorHom, tensorHom_comp_tensorHom,
            tensorHom_proj_comp_counit p nat orth tens unit ε hbc,
            MonoidalPreadditive.tensor_zero, Limits.comp_zero]
        simp only [Linear.smul_comp, h0, Limits.comp_zero, smul_zero]
    · have h0 : η ▷ X ≫ ((p a X ⊗ₘ p b Y) ⊗ₘ p c X) = 0 := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom,
          unit_comp_tensorHom_proj p nat orth tens unit η hab, MonoidalPreadditive.zero_tensor]
      simp only [Linear.smul_comp, Linear.comp_smul, reassoc_of% h0, Limits.zero_comp,
        smul_zero]
  simp only [endo, Preadditive.sum_comp, Preadditive.comp_sum, key]

omit [MonoidalLinear k C] in
include nat orth tens unit in
/-- Between `Y ◁ η` and `ε ▷ Y` only the scalars `w c c⁻¹ c` of `endo p s w Y X Y` matter. -/
theorem coev_endo_ev_congr' {w w' : G → G → G → k} (h : ∀ c, w c c⁻¹ c = w' c c⁻¹ c) {X Y : C}
    (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C) :
    Y ◁ η ≫ (α_ Y X Y).inv ≫ endo p s w Y X Y ≫ ε ▷ Y =
      Y ◁ η ≫ (α_ Y X Y).inv ≫ endo p s w' Y X Y ≫ ε ▷ Y := by
  have key : ∀ a b c : G,
      Y ◁ η ≫ (α_ Y X Y).inv ≫ (w a b c • ((p a Y ⊗ₘ p b X) ⊗ₘ p c Y)) ≫ ε ▷ Y =
        Y ◁ η ≫ (α_ Y X Y).inv ≫ (w' a b c • ((p a Y ⊗ₘ p b X) ⊗ₘ p c Y)) ≫ ε ▷ Y := by
    intro a b c
    by_cases hab : a * b = 1
    · by_cases hbc : b * c = 1
      · obtain rfl : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
        obtain rfl : c = a := by rw [← inv_inv a]; exact eq_inv_of_mul_eq_one_right hbc
        rw [h]
      · have h0 : Y ◁ η ≫ (α_ Y X Y).inv ≫ ((p a Y ⊗ₘ p b X) ⊗ₘ p c Y) = 0 := by
          rw [← MonoidalCategory.associator_inv_naturality, ← Category.assoc, ← id_tensorHom,
            tensorHom_comp_tensorHom, unit_comp_tensorHom_proj p nat orth tens unit η hbc,
            MonoidalPreadditive.tensor_zero, Limits.zero_comp]
        simp only [Linear.smul_comp, Linear.comp_smul, reassoc_of% h0, Limits.zero_comp,
          smul_zero]
    · have h0 : ((p a Y ⊗ₘ p b X) ⊗ₘ p c Y) ≫ ε ▷ Y = 0 := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom,
          tensorHom_proj_comp_counit p nat orth tens unit ε hab, MonoidalPreadditive.zero_tensor]
      simp only [Linear.smul_comp, h0, Limits.comp_zero, smul_zero]
  simp only [endo, Preadditive.sum_comp, Preadditive.comp_sum, key]

include nat orth total tens unit in
/-- The scalars `w a b c` inserted between `η ▷ X` and `X ◁ ε` multiply the part of `X` of
degree `a` by `w a a⁻¹ a`. -/
theorem coev_endo_ev (w : G → G → G → k) {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C) :
    η ▷ X ≫ endo p s w X Y X ≫ (α_ X Y X).hom ≫ X ◁ ε =
      𝟙_ C ◁ scale p s (fun a => w a a⁻¹ a) X ≫ η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε := by
  rw [coev_endo_ev_congr p s nat orth tens unit (w' := fun _ _ c => w c c⁻¹ c)
    (fun a => rfl) η ε, endo_eq_whiskerLeft_scale p s total, ← Category.assoc,
    ← whisker_exchange, Category.assoc]

include nat orth total tens unit in
/-- The scalars `w a b c` inserted between `Y ◁ η` and `ε ▷ Y` multiply the part of `Y` of
degree `c` by `w c c⁻¹ c`. -/
theorem coev_endo_ev' (w : G → G → G → k) {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C) :
    Y ◁ η ≫ (α_ Y X Y).inv ≫ endo p s w Y X Y ≫ ε ▷ Y =
      scale p s (fun c => w c c⁻¹ c) Y ▷ 𝟙_ C ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y := by
  rw [coev_endo_ev_congr' p s nat orth tens unit (w' := fun a _ _ => w a a⁻¹ a)
    (fun a => rfl) η ε, endo_eq_scale_whiskerRight p s total,
    ← associator_inv_naturality_left_assoc, ← Category.assoc, whisker_exchange,
    Category.assoc]

include nat orth total tens unit in
/-- After a morphism from the unit object to `X ⊗ Y`, a rescaling of `X` is the rescaling of `Y`
by the scalars of the inverse degrees. -/
theorem unit_comp_scale_whiskerRight (f : G → k) {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) :
    η ≫ scale p s f X ▷ Y = η ≫ X ◁ scale p s (fun c => f c⁻¹) Y := by
  have hl : scale p s f X ▷ Y = ∑ a ∈ s X, ∑ b ∈ s Y, f a • (p a X ⊗ₘ p b Y) := by
    have h : ∀ a : G, ∑ b ∈ s Y, f a • (p a X ⊗ₘ p b Y) = (f a • p a X) ▷ Y := by
      intro a
      simp only [← smul_tensorHom, ← tensor_sum, total]
      rw [tensorHom_id]
    simp only [scale, h, ← sum_whiskerRight]
  have hr : X ◁ scale p s (fun c => f c⁻¹) Y =
      ∑ a ∈ s X, ∑ b ∈ s Y, f b⁻¹ • (p a X ⊗ₘ p b Y) := by
    simp only [scale, ← tensorHom_smul, ← tensor_sum, ← sum_tensor, total]
    rw [id_tensorHom]
  have key : ∀ a b : G, η ≫ (f a • (p a X ⊗ₘ p b Y)) = η ≫ (f b⁻¹ • (p a X ⊗ₘ p b Y)) := by
    intro a b
    by_cases hab : a * b = 1
    · rw [← eq_inv_of_mul_eq_one_left hab]
    · rw [Linear.comp_smul, Linear.comp_smul,
        unit_comp_tensorHom_proj p nat orth tens unit η hab, smul_zero, smul_zero]
  rw [hl, hr]
  simp only [Preadditive.comp_sum, key]

include nat orth total tens unit in
/-- The first triangle identity of a duality for the twisted associator: the coevaluation `η`
rescaled on `X` by `f` and the evaluation `ε` satisfy it with the unit isomorphisms rescaled by
`u` on the left and, inversely, by `v` on the right, when `w a a⁻¹ a * f a = u a * v a`. -/
theorem evaluation_coevaluation_twist {w : G → G → G → k} {f u v : G → k}
    (h : ∀ a, w a a⁻¹ a * f a = u a * v a) {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (hηε : η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    (η ≫ scale p s f X ▷ Y) ▷ X ≫ (endo p s w X Y X ≫ (α_ X Y X).hom) ≫ X ◁ ε =
      ((λ_ X).hom ≫ scale p s u X) ≫ scale p s v X ≫ (ρ_ X).inv := by
  have h1 : (scale p s f X ▷ Y) ▷ X ≫ endo p s w X Y X ≫ (α_ X Y X).hom ≫ X ◁ ε =
      (endo p s w X Y X ≫ (α_ X Y X).hom ≫ X ◁ ε) ≫ scale p s f X ▷ 𝟙_ C := by
    have h2 := tensorHom_comp_endo_comm p s nat orth total w (scale p s f X) (𝟙 Y) (𝟙 X)
    rw [tensorHom_id, tensorHom_id] at h2
    rw [← Category.assoc, h2, Category.assoc, associator_naturality_left_assoc,
      ← whisker_exchange]
    simp only [Category.assoc]
  calc (η ≫ scale p s f X ▷ Y) ▷ X ≫ (endo p s w X Y X ≫ (α_ X Y X).hom) ≫ X ◁ ε
      = η ▷ X ≫ (scale p s f X ▷ Y) ▷ X ≫ endo p s w X Y X ≫ (α_ X Y X).hom ≫ X ◁ ε := by
        rw [comp_whiskerRight, Category.assoc, Category.assoc]
    _ = (η ▷ X ≫ endo p s w X Y X ≫ (α_ X Y X).hom ≫ X ◁ ε) ≫ scale p s f X ▷ 𝟙_ C := by
        rw [h1]
        simp only [Category.assoc]
    _ = (𝟙_ C ◁ scale p s (fun a => w a a⁻¹ a) X ≫ (λ_ X).hom ≫ (ρ_ X).inv) ≫
          scale p s f X ▷ 𝟙_ C := by
        rw [coev_endo_ev p s nat orth total tens unit w η ε, hηε]
    _ = (λ_ X).hom ≫ (scale p s (fun a => w a a⁻¹ a) X ≫ scale p s f X) ≫ (ρ_ X).inv := by
        rw [Category.assoc, Category.assoc, ← rightUnitor_inv_naturality,
          MonoidalCategory.leftUnitor_naturality_assoc, Category.assoc]
    _ = ((λ_ X).hom ≫ scale p s u X) ≫ scale p s v X ≫ (ρ_ X).inv := by
        rw [scale_comp_scale p s orth total, Category.assoc, ← Category.assoc (scale p s u X),
          scale_comp_scale p s orth total]
        simp only [h]

include nat orth total tens unit in
/-- The second triangle identity of a duality for the twisted associator: the coevaluation `η`
rescaled on `X` by `f` and the evaluation `ε` satisfy it with the unit isomorphisms rescaled by
`u` on the right and, inversely, by `v` on the left, when `w c c⁻¹ c * f c⁻¹ = u c * v c`. -/
theorem coevaluation_evaluation_twist {w : G → G → G → k} {f u v : G → k}
    (h : ∀ c, w c c⁻¹ c * f c⁻¹ = u c * v c) {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (hηε : Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv) :
    Y ◁ (η ≫ scale p s f X ▷ Y) ≫ ((α_ Y X Y).inv ≫ endo p s w Y X Y) ≫ ε ▷ Y =
      ((ρ_ Y).hom ≫ scale p s u Y) ≫ scale p s v Y ≫ (λ_ Y).inv := by
  have h1 : (Y ⊗ X) ◁ scale p s (fun c => f c⁻¹) Y ≫ endo p s w Y X Y ≫ ε ▷ Y =
      (endo p s w Y X Y ≫ ε ▷ Y) ≫ 𝟙_ C ◁ scale p s (fun c => f c⁻¹) Y := by
    have h2 := tensorHom_comp_endo_comm p s nat orth total w (𝟙 Y) (𝟙 X)
      (scale p s (fun c => f c⁻¹) Y)
    rw [id_tensorHom_id, id_tensorHom] at h2
    rw [← Category.assoc, h2, Category.assoc, Category.assoc, whisker_exchange]
  calc Y ◁ (η ≫ scale p s f X ▷ Y) ≫ ((α_ Y X Y).inv ≫ endo p s w Y X Y) ≫ ε ▷ Y
      = Y ◁ η ≫ (α_ Y X Y).inv ≫ (Y ⊗ X) ◁ scale p s (fun c => f c⁻¹) Y ≫
          endo p s w Y X Y ≫ ε ▷ Y := by
        rw [unit_comp_scale_whiskerRight p s nat orth total tens unit f η,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
          associator_inv_naturality_right_assoc]
    _ = (Y ◁ η ≫ (α_ Y X Y).inv ≫ endo p s w Y X Y ≫ ε ▷ Y) ≫
          𝟙_ C ◁ scale p s (fun c => f c⁻¹) Y := by
        rw [h1]
        simp only [Category.assoc]
    _ = (scale p s (fun c => w c c⁻¹ c) Y ▷ 𝟙_ C ≫ (ρ_ Y).hom ≫ (λ_ Y).inv) ≫
          𝟙_ C ◁ scale p s (fun c => f c⁻¹) Y := by
        rw [coev_endo_ev' p s nat orth total tens unit w η ε, hηε]
    _ = (ρ_ Y).hom ≫ (scale p s (fun c => w c c⁻¹ c) Y ≫ scale p s (fun c => f c⁻¹) Y) ≫
          (λ_ Y).inv := by
        rw [Category.assoc, Category.assoc, ← leftUnitor_inv_naturality,
          MonoidalCategory.rightUnitor_naturality_assoc, Category.assoc]
    _ = ((ρ_ Y).hom ≫ scale p s u Y) ≫ scale p s v Y ≫ (λ_ Y).inv := by
        rw [scale_comp_scale p s orth total, Category.assoc, ← Category.assoc (scale p s u Y),
          scale_comp_scale p s orth total]
        simp only [h]

end Twist

end TensorCat
