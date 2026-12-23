/-
Comparing the twists of a linear monoidal category by two cohomologous cocycles, along a family
of natural projections indexed by a group.
-/
import Canon.Lemmas.TensorCat.AssociatorTwist

/-!
# Twists by cohomologous cocycles along natural projections

In the setting of `Canon.Lemmas.TensorCat.AssociatorTwist` (a `k`-linear monoidal category `C`
with bilinear tensor product, natural orthogonal idempotents `p a X : X ⟶ X` indexed by a group
`G` with `∑ a ∈ s X, p a X = 𝟙 X`, compatible with the tensor product and the unit):

* `TensorCat.Twist.scale₂ p s ψ X Y = ∑ a b, ψ a b • (p a X ⊗ₘ p b Y)` multiplies the part of
  degrees `a, b` of `X ⊗ Y` by `ψ a b`, for a function `ψ : G → G → k`.

The lemmas of this file show that `scale₂ p s ψ` is natural, that it intertwines the associators
twisted by `ω` and by `ω'` when `ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c`
(`scale₂_associativity`), and that it intertwines the unit isomorphisms followed by
`scale p s u` and by `scale p s u'` up to a scalar `ε` when `u' a = ε * ψ 1 a * u a`
(`scale₂_left_unitality`) or `u' a = ε * ψ a 1 * u a` (`scale₂_right_unitality`). These are the
laws that make the identity functor, with `scale₂ p s ψ` as the comparison of tensor products,
a monoidal functor between the two twists.
-/

namespace TensorCat

namespace Twist

open CategoryTheory MonoidalCategory

universe w' w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {G : Type w'} [DecidableEq G]

/-- The endomorphism of `X ⊗ Y` that multiplies the part of degrees `a`, `b`, cut out by the
projections `p a X`, `p b Y`, by the scalar `ψ a b`; the degrees run over the finite sets `s X`,
`s Y`. -/
def scale₂ (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G) (ψ : G → G → k) (X Y : C) :
    X ⊗ Y ⟶ X ⊗ Y :=
  ∑ a ∈ s X, ∑ b ∈ s Y, ψ a b • (p a X ⊗ₘ p b Y)

variable (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G)
  (nat : ∀ (a : G) {X Y : C} (f : X ⟶ Y), p a X ≫ f = f ≫ p a Y)
  (orth : ∀ (a b : G) (X : C), p a X ≫ p b X = if a = b then p a X else 0)
  (total : ∀ X : C, ∑ a ∈ s X, p a X = 𝟙 X)

include orth total in
/-- A tensor product of two morphisms that end in the parts of degrees `a`, `b` is multiplied
by `ψ a b` when it is followed by `scale₂ p s ψ`. -/
theorem tensorHom_comp_scale₂ (ψ : G → G → k) {X' Y' X Y : C} {f : X' ⟶ X} {g : Y' ⟶ Y}
    {a b : G} (hf : f ≫ p a X = f) (hg : g ≫ p b Y = g) :
    (f ⊗ₘ g) ≫ scale₂ p s ψ X Y = ψ a b • (f ⊗ₘ g) := by
  have key : ∀ a' b', (f ⊗ₘ g) ≫ (ψ a' b' • (p a' X ⊗ₘ p b' Y)) =
      if b = b' then if a = a' then ψ a' b' • (f ⊗ₘ g) else 0 else 0 := by
    intro a' b'
    rw [Linear.comp_smul, tensorHom_comp_tensorHom, comp_proj p orth hf, comp_proj p orth hg]
    by_cases h2 : b = b'
    · by_cases h1 : a = a'
      · simp only [h1, h2, if_true]
      · simp only [h1, h2, if_true, if_false, MonoidalPreadditive.zero_tensor, smul_zero]
    · simp only [h2, if_false, MonoidalPreadditive.tensor_zero, smul_zero]
  by_cases ha : a ∈ s X
  · by_cases hb : b ∈ s Y
    · simp only [scale₂, Preadditive.comp_sum, key, Finset.sum_ite_eq, ha, hb, if_true]
    · rw [eq_zero_of_notMem p s orth total hg hb, MonoidalPreadditive.tensor_zero,
        Limits.zero_comp, smul_zero]
  · rw [eq_zero_of_notMem p s orth total hf ha, MonoidalPreadditive.zero_tensor,
      Limits.zero_comp, smul_zero]

omit [DecidableEq G] in
include total in
theorem sum_proj₂ (X Y : C) : ∑ a ∈ s X, ∑ b ∈ s Y, (p a X ⊗ₘ p b Y) = 𝟙 (X ⊗ Y) := by
  simp only [← tensor_sum, ← sum_tensor, total, id_tensorHom_id]

omit [DecidableEq G] in
include total in
theorem scale₂_one (X Y : C) : scale₂ p s (fun _ _ => (1 : k)) X Y = 𝟙 (X ⊗ Y) := by
  simp only [scale₂, one_smul]
  exact sum_proj₂ p s total X Y

include orth total in
theorem scale₂_comp_scale₂ (ψ ψ' : G → G → k) (X Y : C) :
    scale₂ p s ψ X Y ≫ scale₂ p s ψ' X Y = scale₂ p s (fun a b => ψ a b * ψ' a b) X Y := by
  have key : ∀ a b, (ψ a b • (p a X ⊗ₘ p b Y)) ≫ scale₂ p s ψ' X Y =
      (ψ a b * ψ' a b) • (p a X ⊗ₘ p b Y) := by
    intro a b
    rw [Linear.smul_comp, tensorHom_comp_scale₂ p s orth total ψ'
      (proj_comp_proj_self p orth a X) (proj_comp_proj_self p orth b Y), smul_smul]
  conv_lhs => rw [scale₂]
  simp only [Preadditive.sum_comp, key]
  rfl

omit [DecidableEq G] in
include total in
/-- Two morphisms out of `X ⊗ Y` are equal when they agree on all parts of given degrees. -/
theorem hom_ext₂ {X Y T : C} {u v : X ⊗ Y ⟶ T}
    (h : ∀ a b, (p a X ⊗ₘ p b Y) ≫ u = (p a X ⊗ₘ p b Y) ≫ v) : u = v := by
  rw [← Category.id_comp u, ← Category.id_comp v, ← sum_proj₂ p s total X Y]
  simp only [Preadditive.sum_comp, h]

include nat orth total in
theorem tensorHom_comp_scale₂_comm (ψ : G → G → k) {X₁ X₂ Y₁ Y₂ : C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) :
    (f₁ ⊗ₘ f₂) ≫ scale₂ p s ψ Y₁ Y₂ = scale₂ p s ψ X₁ X₂ ≫ (f₁ ⊗ₘ f₂) := by
  apply hom_ext₂ p s total
  intro a b
  have hf : ∀ (a : G) {X Y : C} (f : X ⟶ Y), (p a X ≫ f) ≫ p a Y = p a X ≫ f := by
    intro a X Y f
    rw [Category.assoc, ← nat, ← Category.assoc, proj_comp_proj_self p orth]
  rw [← Category.assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_scale₂ p s orth total ψ (hf a f₁) (hf b f₂), ← Category.assoc,
    tensorHom_comp_scale₂ p s orth total ψ (proj_comp_proj_self p orth a X₁)
      (proj_comp_proj_self p orth b X₂), Linear.smul_comp, tensorHom_comp_tensorHom]

include nat orth total in
theorem whiskerRight_comp_scale₂ (ψ : G → G → k) {X Y : C} (f : X ⟶ Y) (Z : C) :
    f ▷ Z ≫ scale₂ p s ψ Y Z = scale₂ p s ψ X Z ≫ f ▷ Z := by
  rw [← tensorHom_id]
  exact tensorHom_comp_scale₂_comm p s nat orth total ψ f (𝟙 Z)

include nat orth total in
theorem whiskerLeft_comp_scale₂ (ψ : G → G → k) (Z : C) {X Y : C} (f : X ⟶ Y) :
    Z ◁ f ≫ scale₂ p s ψ Z Y = scale₂ p s ψ Z X ≫ Z ◁ f := by
  rw [← id_tensorHom]
  exact tensorHom_comp_scale₂_comm p s nat orth total ψ (𝟙 Z) f

/-- The automorphism of `X` that multiplies by the unit `u`. -/
def scalarIso (u : kˣ) (X : C) : X ≅ X where
  hom := (u : k) • 𝟙 X
  inv := ((u⁻¹ : kˣ) : k) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

include orth total in
/-- The automorphism of `X ⊗ Y` that multiplies the part of degrees `a`, `b` by the unit
`ψ a b`. -/
def scale₂Iso (ψ : G → G → kˣ) (X Y : C) : X ⊗ Y ≅ X ⊗ Y where
  hom := scale₂ p s (fun a b => (ψ a b : k)) X Y
  inv := scale₂ p s (fun a b => (((ψ a b)⁻¹ : kˣ) : k)) X Y
  hom_inv_id := by
    rw [scale₂_comp_scale₂ p s orth total]
    simp only [Units.mul_inv]
    exact scale₂_one p s total X Y
  inv_hom_id := by
    rw [scale₂_comp_scale₂ p s orth total]
    simp only [Units.inv_mul]
    exact scale₂_one p s total X Y

variable [MonoidalLinear k C] [Group G]
  (tens : ∀ (a b g : G) (X Y : C),
    (p a X ⊗ₘ p b Y) ≫ p g (X ⊗ Y) = if a * b = g then p a X ⊗ₘ p b Y else 0)
  (unit : p 1 (𝟙_ C) = 𝟙 (𝟙_ C))

include orth total tens in
/-- The endomorphisms `scale₂ p s ψ` intertwine the associators twisted by `ω` and by `ω'` when
`ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c`. -/
theorem scale₂_associativity (ω ω' : G → G → G → kˣ) (ψ : G → G → k)
    (h : ∀ a b c : G, (ω' a b c : k) * (ψ b c * ψ a (b * c)) =
      ψ a b * (ψ (a * b) c * (ω a b c : k))) (X Y Z : C) :
    scale₂ p s ψ X Y ▷ Z ≫ scale₂ p s ψ (X ⊗ Y) Z ≫ (associator p s orth total ω X Y Z).hom =
      (associator p s orth total ω' X Y Z).hom ≫ X ◁ scale₂ p s ψ Y Z ≫
        scale₂ p s ψ X (Y ⊗ Z) := by
  apply hom_ext₃ p s total
  intro a b c
  have ha := proj_comp_proj_self p orth a X
  have hb := proj_comp_proj_self p orth b Y
  have hc := proj_comp_proj_self p orth c Z
  have l1 : ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) ≫ scale₂ p s ψ X Y ▷ Z =
      ψ a b • ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) := by
    rw [tensorHom_comp_whiskerRight, tensorHom_comp_scale₂ p s orth total ψ ha hb,
      smul_tensorHom]
  have l2 : ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) ≫ scale₂ p s ψ (X ⊗ Y) Z =
      ψ (a * b) c • ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) :=
    tensorHom_comp_scale₂ p s orth total ψ (tensorHom_comp_proj p tens ha hb) hc
  have l3 : ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) ≫ (associator p s orth total ω X Y Z).hom =
      (ω a b c : k) • ((α_ X Y Z).hom ≫ (p a X ⊗ₘ (p b Y ⊗ₘ p c Z))) :=
    tensorHom_comp_associator p s orth total ω ha hb hc
  have r1 : ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) ≫ (associator p s orth total ω' X Y Z).hom =
      (ω' a b c : k) • ((α_ X Y Z).hom ≫ (p a X ⊗ₘ (p b Y ⊗ₘ p c Z))) :=
    tensorHom_comp_associator p s orth total ω' ha hb hc
  have r2 : (p a X ⊗ₘ (p b Y ⊗ₘ p c Z)) ≫ X ◁ scale₂ p s ψ Y Z =
      ψ b c • (p a X ⊗ₘ (p b Y ⊗ₘ p c Z)) := by
    rw [tensorHom_comp_whiskerLeft, tensorHom_comp_scale₂ p s orth total ψ hb hc,
      tensorHom_smul]
  have r3 : (p a X ⊗ₘ (p b Y ⊗ₘ p c Z)) ≫ scale₂ p s ψ X (Y ⊗ Z) =
      ψ a (b * c) • (p a X ⊗ₘ (p b Y ⊗ₘ p c Z)) :=
    tensorHom_comp_scale₂ p s orth total ψ ha (tensorHom_comp_proj p tens hb hc)
  calc ((p a X ⊗ₘ p b Y) ⊗ₘ p c Z) ≫ scale₂ p s ψ X Y ▷ Z ≫ scale₂ p s ψ (X ⊗ Y) Z ≫
        (associator p s orth total ω X Y Z).hom
      = (ψ a b * (ψ (a * b) c * (ω a b c : k))) •
          ((α_ X Y Z).hom ≫ (p a X ⊗ₘ (p b Y ⊗ₘ p c Z))) := by
        rw [← Category.assoc, l1, Linear.smul_comp, ← Category.assoc, l2, Linear.smul_comp, l3,
          smul_smul, smul_smul, mul_assoc]
    _ = ((ω' a b c : k) * (ψ b c * ψ a (b * c))) •
          ((α_ X Y Z).hom ≫ (p a X ⊗ₘ (p b Y ⊗ₘ p c Z))) := by rw [h]
    _ = _ := by
        symm
        rw [← Category.assoc, r1, Linear.smul_comp, Category.assoc, ← Category.assoc _ _
          (scale₂ p s ψ X (Y ⊗ Z)), r2, Linear.smul_comp, r3, Linear.comp_smul, Linear.comp_smul,
          smul_smul, smul_smul, mul_assoc]

include orth total unit in
/-- The endomorphism `scale₂ p s ψ` and the scalar `ε` intertwine the left unit isomorphisms
followed by `scale p s u` and by `scale p s u'` when `u' a = ε * (ψ 1 a * u a)`. -/
theorem scale₂_left_unitality (u u' : G → k) (ε : k) (ψ : G → G → k)
    (h : ∀ a : G, u' a = ε * (ψ 1 a * u a)) (X : C) :
    (λ_ X).hom ≫ scale p s u' X =
      (ε • 𝟙 (𝟙_ C)) ▷ X ≫ scale₂ p s ψ (𝟙_ C) X ≫ (λ_ X).hom ≫ scale p s u X := by
  have hsum : ∑ a ∈ s X, 𝟙_ C ◁ p a X = 𝟙 (𝟙_ C ⊗ X) := by
    rw [← whiskerLeft_sum, total, MonoidalCategory.whiskerLeft_id]
  rw [← Category.id_comp ((λ_ X).hom ≫ scale p s u' X), ← Category.id_comp ((ε • 𝟙 (𝟙_ C)) ▷ X ≫
    scale₂ p s ψ (𝟙_ C) X ≫ (λ_ X).hom ≫ scale p s u X), ← hsum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ v : G → k, 𝟙_ C ◁ p a X ≫ (λ_ X).hom ≫ scale p s v X =
      v a • (𝟙_ C ◁ p a X ≫ (λ_ X).hom) := by
    intro v
    rw [← Category.assoc, MonoidalCategory.leftUnitor_naturality, Category.assoc,
      proj_comp_scale p s orth total, Linear.comp_smul]
  have h2 : 𝟙_ C ◁ p a X ≫ (ε • 𝟙 (𝟙_ C)) ▷ X = ε • (𝟙_ C ◁ p a X) := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
  have h3 : 𝟙_ C ◁ p a X ≫ scale₂ p s ψ (𝟙_ C) X = ψ 1 a • (𝟙_ C ◁ p a X) := by
    rw [← id_tensorHom]
    exact tensorHom_comp_scale₂ p s orth total ψ
      (by rw [Category.id_comp, unit]) (proj_comp_proj_self p orth a X)
  rw [h1, ← Category.assoc, h2, Linear.smul_comp, ← Category.assoc, h3, Linear.smul_comp, h1,
    smul_smul, smul_smul, h, mul_assoc]

include orth total unit in
/-- The endomorphism `scale₂ p s ψ` and the scalar `ε` intertwine the right unit isomorphisms
followed by `scale p s v` and by `scale p s v'` when `v' a = ε * (ψ a 1 * v a)`. -/
theorem scale₂_right_unitality (v v' : G → k) (ε : k) (ψ : G → G → k)
    (h : ∀ a : G, v' a = ε * (ψ a 1 * v a)) (X : C) :
    (ρ_ X).hom ≫ scale p s v' X =
      X ◁ (ε • 𝟙 (𝟙_ C)) ≫ scale₂ p s ψ X (𝟙_ C) ≫ (ρ_ X).hom ≫ scale p s v X := by
  have hsum : ∑ a ∈ s X, p a X ▷ 𝟙_ C = 𝟙 (X ⊗ 𝟙_ C) := by
    rw [← sum_whiskerRight, total, MonoidalCategory.id_whiskerRight]
  rw [← Category.id_comp ((ρ_ X).hom ≫ scale p s v' X), ← Category.id_comp (X ◁ (ε • 𝟙 (𝟙_ C)) ≫
    scale₂ p s ψ X (𝟙_ C) ≫ (ρ_ X).hom ≫ scale p s v X), ← hsum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ w : G → k, p a X ▷ 𝟙_ C ≫ (ρ_ X).hom ≫ scale p s w X =
      w a • (p a X ▷ 𝟙_ C ≫ (ρ_ X).hom) := by
    intro w
    rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc,
      proj_comp_scale p s orth total, Linear.comp_smul]
  have h2 : p a X ▷ 𝟙_ C ≫ X ◁ (ε • 𝟙 (𝟙_ C)) = ε • (p a X ▷ 𝟙_ C) := by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have h3 : p a X ▷ 𝟙_ C ≫ scale₂ p s ψ X (𝟙_ C) = ψ a 1 • (p a X ▷ 𝟙_ C) := by
    rw [← tensorHom_id]
    exact tensorHom_comp_scale₂ p s orth total ψ (proj_comp_proj_self p orth a X)
      (by rw [Category.id_comp, unit])
  rw [h1, ← Category.assoc, h2, Linear.smul_comp, ← Category.assoc, h3, Linear.smul_comp, h1,
    smul_smul, smul_smul, h, mul_assoc]

end Twist

end TensorCat
