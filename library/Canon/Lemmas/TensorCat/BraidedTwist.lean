/-
The twist of a graded braided category by an abelian 3-cocycle.
-/
import Canon.GroupCohomology.AbelianCocycle
import Canon.Lemmas.TensorCat.TwistHomogeneous
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided twist of a graded category

Let `C` be a braided `k`-linear monoidal category with bilinear tensor product, graded by an
abelian group `G`, and `(ω, c)` an abelian 3-cocycle on `G` with values in `kˣ`. The twist `C^ω`
is braided by the braiding of `C` multiplied by `c a b` on the parts of degrees `a` and `b`.

* `TensorCat.Grading.scale₂`: the endomorphism of `X ⊗ Y` that rescales the parts of two degrees.
* `TensorCat.Grading.twistBraiding`: the twisted braiding of two objects.
* `TensorCat.Grading.twistBraided`: the braided structure on the twist.
* `TensorCat.Grading.twistBraiding_hom_of_mem`: on homogeneous objects it is `c a b` times the
  braiding of `C`.
-/

namespace TensorCat.Grading

open CategoryTheory MonoidalCategory groupCohomology

universe w' w v u

variable {k : Type w'} [CommRing k] {G : Type w} [CommGroup G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (γ : Grading G C)

/-- The endomorphism of `X ⊗ Y` that multiplies the tensor product of the parts of degrees `a`
and `b` by the scalar `w a b`. -/
noncomputable def scale₂ (w : G → G → k) (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  ∑ a ∈ γ.degrees X, ∑ b ∈ γ.degrees Y, w a b • (γ.proj a X ⊗ₘ γ.proj b Y)

omit [Linear k C] in
/-- A projection fixes itself. -/
theorem proj_comp_proj_eq (a : G) (X : C) : γ.proj a X ≫ γ.proj a X = γ.proj a X :=
  TensorCat.Twist.proj_comp_proj_self γ.proj (proj_comp_proj γ) a X

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- On morphisms that end in the parts of degrees `a` and `b`, `scale₂ w` is multiplication by
`w a b`. -/
theorem tensorHom_comp_scale₂ (w : G → G → k) {X' Y' X Y : C} {f : X' ⟶ X} {g : Y' ⟶ Y} {a b : G}
    (hf : f ≫ γ.proj a X = f) (hg : g ≫ γ.proj b Y = g) :
    (f ⊗ₘ g) ≫ γ.scale₂ w X Y = w a b • (f ⊗ₘ g) := by
  have key : ∀ a' b', (f ⊗ₘ g) ≫ (w a' b' • (γ.proj a' X ⊗ₘ γ.proj b' Y)) =
      if b = b' then if a = a' then w a' b' • (f ⊗ₘ g) else 0 else 0 := by
    intro a' b'
    rw [Linear.comp_smul, tensorHom_comp_tensorHom,
      TensorCat.Twist.comp_proj γ.proj (proj_comp_proj γ) hf,
      TensorCat.Twist.comp_proj γ.proj (proj_comp_proj γ) hg]
    by_cases h2 : b = b'
    · by_cases h1 : a = a'
      · simp only [h1, h2, if_true]
      · simp only [h1, h2, if_true, if_false, MonoidalPreadditive.zero_tensor, smul_zero]
    · simp only [h2, if_false, MonoidalPreadditive.tensor_zero, smul_zero]
  by_cases ha : a ∈ γ.degrees X
  · by_cases hb : b ∈ γ.degrees Y
    · simp only [scale₂, Preadditive.comp_sum, key, Finset.sum_ite_eq, ha, hb, if_true]
    · rw [TensorCat.Twist.eq_zero_of_notMem γ.proj γ.degrees (proj_comp_proj γ)
        (sum_degrees_proj γ) hg hb, MonoidalPreadditive.tensor_zero, Limits.zero_comp, smul_zero]
  · rw [TensorCat.Twist.eq_zero_of_notMem γ.proj γ.degrees (proj_comp_proj γ)
      (sum_degrees_proj γ) hf ha, MonoidalPreadditive.zero_tensor, Limits.zero_comp, smul_zero]

omit [Linear k C] [MonoidalLinear k C] in
/-- The parts of a tensor product add up to the identity. -/
theorem sum_proj₂ (X Y : C) :
    ∑ a ∈ γ.degrees X, ∑ b ∈ γ.degrees Y, (γ.proj a X ⊗ₘ γ.proj b Y) = 𝟙 (X ⊗ Y) := by
  simp only [← tensor_sum, ← sum_tensor, sum_degrees_proj, id_tensorHom_id]

omit [Linear k C] [MonoidalLinear k C] in
/-- Two morphisms out of `X ⊗ Y` are equal when they agree on all parts. -/
theorem hom_ext₂ {X Y T : C} {u v : X ⊗ Y ⟶ T}
    (h : ∀ a b, (γ.proj a X ⊗ₘ γ.proj b Y) ≫ u = (γ.proj a X ⊗ₘ γ.proj b Y) ≫ v) : u = v := by
  rw [← Category.id_comp u, ← Category.id_comp v, ← sum_proj₂ γ X Y]
  simp only [Preadditive.sum_comp, h]

omit [MonoidalLinear k C] in
/-- The scalars `1` give the identity. -/
theorem scale₂_one (X Y : C) : γ.scale₂ (fun _ _ => (1 : k)) X Y = 𝟙 (X ⊗ Y) := by
  simp only [scale₂, one_smul, sum_proj₂]

omit [MonoidalLinear k C] in
/-- Rescalings compose by multiplying their scalars. -/
theorem scale₂_comp_scale₂ (w w' : G → G → k) (X Y : C) :
    γ.scale₂ w X Y ≫ γ.scale₂ w' X Y = γ.scale₂ (fun a b => w a b * w' a b) X Y := by
  refine hom_ext₂ γ fun a b => ?_
  rw [← Category.assoc, tensorHom_comp_scale₂ γ w (proj_comp_proj_eq γ a X)
      (proj_comp_proj_eq γ b Y), Linear.smul_comp,
    tensorHom_comp_scale₂ γ w' (proj_comp_proj_eq γ a X) (proj_comp_proj_eq γ b Y), smul_smul,
    tensorHom_comp_scale₂ γ _ (proj_comp_proj_eq γ a X) (proj_comp_proj_eq γ b Y)]

omit [MonoidalLinear k C] in
/-- Rescalings are natural. -/
theorem scale₂_naturality (w : G → G → k) {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ γ.scale₂ w Y₁ Y₂ = γ.scale₂ w X₁ X₂ ≫ (f ⊗ₘ g) := by
  refine hom_ext₂ γ fun a b => ?_
  have hf : ∀ (a : G) {X Y : C} (f : X ⟶ Y), (γ.proj a X ≫ f) ≫ γ.proj a Y = γ.proj a X ≫ f := by
    intro a X Y f
    rw [Category.assoc, ← proj_naturality, ← Category.assoc, proj_comp_proj_eq]
  rw [← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_scale₂ γ w (hf a f) (hf b g),
    ← Category.assoc, tensorHom_comp_scale₂ γ w (proj_comp_proj_eq γ a X₁)
      (proj_comp_proj_eq γ b X₂), Linear.smul_comp, tensorHom_comp_tensorHom]

variable [BraidedCategory C] (c : G → G → kˣ)

/-- The twisted braiding: the braiding of `C` after multiplying the parts of degrees `a` and `b`
by `c a b`. -/
noncomputable def twistBraiding (X Y : C) : X ⊗ Y ≅ Y ⊗ X where
  hom := γ.scale₂ (fun a b => (c a b : k)) X Y ≫ (β_ X Y).hom
  inv := (β_ X Y).inv ≫ γ.scale₂ (fun a b => (((c a b)⁻¹ : kˣ) : k)) X Y
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, scale₂_comp_scale₂]
    simp only [Units.mul_inv]
    exact scale₂_one γ X Y
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (γ.scale₂ _ X Y), scale₂_comp_scale₂]
    simp only [Units.inv_mul]
    rw [scale₂_one, Category.id_comp, Iso.inv_hom_id]

omit [MonoidalLinear k C] in
/-- On morphisms that end in the parts of degrees `a` and `b`, the twisted braiding is `c a b`
times the braiding of `C`. -/
theorem tensorHom_comp_twistBraiding {X' Y' X Y : C} {f : X' ⟶ X} {g : Y' ⟶ Y} {a b : G}
    (hf : f ≫ γ.proj a X = f) (hg : g ≫ γ.proj b Y = g) :
    (f ⊗ₘ g) ≫ (γ.twistBraiding c X Y).hom = (c a b : k) • ((β_ X' Y').hom ≫ (g ⊗ₘ f)) := by
  rw [twistBraiding, ← Category.assoc, tensorHom_comp_scale₂ γ _ hf hg, Linear.smul_comp,
    BraidedCategory.braiding_naturality]

omit [MonoidalLinear k C] in
/-- On homogeneous objects of degrees `a` and `b` the twisted braiding is `c a b` times the
braiding of `C`. -/
theorem twistBraiding_hom_of_mem {X Y : C} {a b : G} (hX : γ.component a X)
    (hY : γ.component b Y) : (γ.twistBraiding c X Y).hom = (c a b : k) • (β_ X Y).hom := by
  have h := tensorHom_comp_twistBraiding γ c (f := 𝟙 X) (g := 𝟙 Y) (a := a) (b := b)
    (by rw [Category.id_comp, proj_eq_id_of_mem γ hX])
    (by rw [Category.id_comp, proj_eq_id_of_mem γ hY])
  simpa only [id_tensorHom_id, Category.id_comp, Category.comp_id] using h

omit [MonoidalLinear k C] in
/-- The twisted braiding is natural. -/
theorem twistBraiding_naturality {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (γ.twistBraiding c Y₁ Y₂).hom = (γ.twistBraiding c X₁ X₂).hom ≫ (g ⊗ₘ f) := by
  rw [twistBraiding, twistBraiding, ← Category.assoc, scale₂_naturality, Category.assoc,
    Category.assoc, BraidedCategory.braiding_naturality]

variable (ω : G → G → G → kˣ)

omit [BraidedCategory C] in
/-- The twisted associator on morphisms that end in parts of given degrees. -/
theorem tensorHom_comp_twistAssociator {X' Y' Z' X Y Z : C} {f : X' ⟶ X} {g : Y' ⟶ Y}
    {h : Z' ⟶ Z} {a b d : G} (hf : f ≫ γ.proj a X = f) (hg : g ≫ γ.proj b Y = g)
    (hh : h ≫ γ.proj d Z = h) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (γ.twistAssociator ω X Y Z).hom =
      (ω a b d : k) • ((α_ X' Y' Z').hom ≫ (f ⊗ₘ (g ⊗ₘ h))) :=
  TensorCat.Twist.tensorHom_comp_associator γ.proj γ.degrees (proj_comp_proj γ)
    (sum_degrees_proj γ) ω hf hg hh

omit [BraidedCategory C] in
/-- The inverse of the twisted associator on morphisms that end in parts of given degrees. -/
theorem tensorHom_comp_twistAssociator_inv {X' Y' Z' X Y Z : C} {f : X' ⟶ X} {g : Y' ⟶ Y}
    {h : Z' ⟶ Z} {a b d : G} (hf : f ≫ γ.proj a X = f) (hg : g ≫ γ.proj b Y = g)
    (hh : h ≫ γ.proj d Z = h) :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ (γ.twistAssociator ω X Y Z).inv =
      (((ω a b d)⁻¹ : kˣ) : k) • ((α_ X' Y' Z').inv ≫ ((f ⊗ₘ g) ⊗ₘ h)) := by
  rw [Iso.comp_inv_eq, Linear.smul_comp, Category.assoc,
    tensorHom_comp_twistAssociator γ ω hf hg hh, Linear.comp_smul, smul_smul, Units.inv_mul,
    one_smul, Iso.inv_hom_id_assoc]

variable {ω c}

omit [BraidedCategory C] [MonoidalLinear k C] [Linear k C] in
/-- The tensor product of parts of degrees `a` and `b` has degree `a * b`. -/
theorem tensorHom_proj_eq (a b : G) (X Y : C) :
    (γ.proj a X ⊗ₘ γ.proj b Y) ≫ γ.proj (a * b) (X ⊗ Y) = γ.proj a X ⊗ₘ γ.proj b Y := by
  rw [tensorHom_proj_comp_proj, if_pos rfl]

/-- The twisted braidings satisfy the first hexagon identity with the twisted associators. -/
theorem twist_hexagon_forward (h : IsAbelianMulCocycle₃ ω c) (X Y Z : C) :
    (γ.twistAssociator ω X Y Z).hom ≫ (γ.twistBraiding c X (Y ⊗ Z)).hom ≫
        (γ.twistAssociator ω Y Z X).hom =
      ((γ.twistBraiding c X Y).hom ▷ Z) ≫ (γ.twistAssociator ω Y X Z).hom ≫
        Y ◁ (γ.twistBraiding c X Z).hom := by
  apply TensorCat.Twist.hom_ext₃ γ.proj γ.degrees (sum_degrees_proj γ)
  intro a b d
  have ha := proj_comp_proj_eq γ a X
  have hb := proj_comp_proj_eq γ b Y
  have hd := proj_comp_proj_eq γ d Z
  have hk : (ω a b d : k) * ((c a (b * d) : k) * (ω b d a : k)) =
      (c a b : k) * ((ω b a d : k) * (c a d : k)) := by
    have := congrArg Units.val (h.2.1 a b d)
    simp only [Units.val_mul] at this
    linear_combination this
  have r1 : ((γ.proj a X ⊗ₘ γ.proj b Y) ⊗ₘ γ.proj d Z) ≫ (γ.twistBraiding c X Y).hom ▷ Z =
      (c a b : k) • ((β_ X Y).hom ▷ Z ≫ ((γ.proj b Y ⊗ₘ γ.proj a X) ⊗ₘ γ.proj d Z)) := by
    rw [tensorHom_comp_whiskerRight, tensorHom_comp_twistBraiding γ c ha hb,
      TensorCat.Twist.smul_tensorHom, whiskerRight_comp_tensorHom]
  have r3 : (γ.proj b Y ⊗ₘ (γ.proj a X ⊗ₘ γ.proj d Z)) ≫ Y ◁ (γ.twistBraiding c X Z).hom =
      (c a d : k) • (Y ◁ (β_ X Z).hom ≫ (γ.proj b Y ⊗ₘ (γ.proj d Z ⊗ₘ γ.proj a X))) := by
    rw [tensorHom_comp_whiskerLeft, tensorHom_comp_twistBraiding γ c ha hd,
      TensorCat.Twist.tensorHom_smul, whiskerLeft_comp_tensorHom]
  calc ((γ.proj a X ⊗ₘ γ.proj b Y) ⊗ₘ γ.proj d Z) ≫ (γ.twistAssociator ω X Y Z).hom ≫
        (γ.twistBraiding c X (Y ⊗ Z)).hom ≫ (γ.twistAssociator ω Y Z X).hom
      = ((ω a b d : k) * ((c a (b * d) : k) * (ω b d a : k))) •
          (((α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) ≫
            (γ.proj b Y ⊗ₘ (γ.proj d Z ⊗ₘ γ.proj a X))) := by
        rw [← Category.assoc, tensorHom_comp_twistAssociator γ ω ha hb hd, Linear.smul_comp,
          Category.assoc, ← Category.assoc (γ.proj a X ⊗ₘ _),
          tensorHom_comp_twistBraiding γ c ha (tensorHom_proj_eq γ b d Y Z), Linear.smul_comp,
          Linear.comp_smul, Category.assoc, tensorHom_comp_twistAssociator γ ω hb hd ha,
          Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul, Category.assoc,
          Category.assoc, mul_assoc]
    _ = ((c a b : k) * ((ω b a d : k) * (c a d : k))) •
          (((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫
            (γ.proj b Y ⊗ₘ (γ.proj d Z ⊗ₘ γ.proj a X))) := by
        rw [BraidedCategory.hexagon_forward, hk]
    _ = _ := by
        symm
        rw [← Category.assoc _ ((γ.twistBraiding c X Y).hom ▷ Z), r1, Linear.smul_comp,
          Category.assoc, ← Category.assoc (_ ⊗ₘ γ.proj d Z),
          tensorHom_comp_twistAssociator γ ω hb ha hd, Linear.smul_comp, Linear.comp_smul,
          Category.assoc, r3, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul,
          Category.assoc, Category.assoc, mul_assoc]

/-- The twisted braidings satisfy the second hexagon identity with the twisted associators. -/
theorem twist_hexagon_reverse (h : IsAbelianMulCocycle₃ ω c) (X Y Z : C) :
    (γ.twistAssociator ω X Y Z).inv ≫ (γ.twistBraiding c (X ⊗ Y) Z).hom ≫
        (γ.twistAssociator ω Z X Y).inv =
      X ◁ (γ.twistBraiding c Y Z).hom ≫ (γ.twistAssociator ω X Z Y).inv ≫
        (γ.twistBraiding c X Z).hom ▷ Y := by
  rw [← cancel_epi (α_ X Y Z).hom]
  apply TensorCat.Twist.hom_ext₃ γ.proj γ.degrees (sum_degrees_proj γ)
  intro a b d
  have ha := proj_comp_proj_eq γ a X
  have hb := proj_comp_proj_eq γ b Y
  have hd := proj_comp_proj_eq γ d Z
  rw [← Category.assoc _ (α_ X Y Z).hom, ← Category.assoc _ (α_ X Y Z).hom,
    MonoidalCategory.associator_naturality, Category.assoc, Category.assoc]
  congr 1
  have hk : (((ω a b d)⁻¹ : kˣ) : k) * ((c (a * b) d : k) * (((ω d a b)⁻¹ : kˣ) : k)) =
      (c b d : k) * ((((ω a d b)⁻¹ : kˣ) : k) * (c a d : k)) := by
    have := congrArg Units.val (h.2.2 a b d)
    simp only [Units.val_mul] at this
    linear_combination this
  have r1 : (γ.proj a X ⊗ₘ (γ.proj b Y ⊗ₘ γ.proj d Z)) ≫ X ◁ (γ.twistBraiding c Y Z).hom =
      (c b d : k) • (X ◁ (β_ Y Z).hom ≫ (γ.proj a X ⊗ₘ (γ.proj d Z ⊗ₘ γ.proj b Y))) := by
    rw [tensorHom_comp_whiskerLeft, tensorHom_comp_twistBraiding γ c hb hd,
      TensorCat.Twist.tensorHom_smul, whiskerLeft_comp_tensorHom]
  have r3 : ((γ.proj a X ⊗ₘ γ.proj d Z) ⊗ₘ γ.proj b Y) ≫ (γ.twistBraiding c X Z).hom ▷ Y =
      (c a d : k) • ((β_ X Z).hom ▷ Y ≫ ((γ.proj d Z ⊗ₘ γ.proj a X) ⊗ₘ γ.proj b Y)) := by
    rw [tensorHom_comp_whiskerRight, tensorHom_comp_twistBraiding γ c ha hd,
      TensorCat.Twist.smul_tensorHom, whiskerRight_comp_tensorHom]
  calc (γ.proj a X ⊗ₘ (γ.proj b Y ⊗ₘ γ.proj d Z)) ≫ (γ.twistAssociator ω X Y Z).inv ≫
        (γ.twistBraiding c (X ⊗ Y) Z).hom ≫ (γ.twistAssociator ω Z X Y).inv
      = ((((ω a b d)⁻¹ : kˣ) : k) * ((c (a * b) d : k) * (((ω d a b)⁻¹ : kˣ) : k))) •
          (((α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) ≫
            ((γ.proj d Z ⊗ₘ γ.proj a X) ⊗ₘ γ.proj b Y)) := by
        rw [← Category.assoc, tensorHom_comp_twistAssociator_inv γ ω ha hb hd, Linear.smul_comp,
          Category.assoc, ← Category.assoc (_ ⊗ₘ γ.proj d Z),
          tensorHom_comp_twistBraiding γ c (tensorHom_proj_eq γ a b X Y) hd, Linear.smul_comp,
          Linear.comp_smul, Category.assoc, tensorHom_comp_twistAssociator_inv γ ω hd ha hb,
          Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul, Category.assoc,
          Category.assoc, mul_assoc]
    _ = ((c b d : k) * ((((ω a d b)⁻¹ : kˣ) : k) * (c a d : k))) •
          ((X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y) ≫
            ((γ.proj d Z ⊗ₘ γ.proj a X) ⊗ₘ γ.proj b Y)) := by
        rw [BraidedCategory.hexagon_reverse, hk]
    _ = _ := by
        symm
        rw [← Category.assoc _ (X ◁ (γ.twistBraiding c Y Z).hom), r1, Linear.smul_comp,
          Category.assoc, ← Category.assoc (γ.proj a X ⊗ₘ _),
          tensorHom_comp_twistAssociator_inv γ ω ha hd hb, Linear.smul_comp, Linear.comp_smul,
          Category.assoc, r3, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul,
          Category.assoc, Category.assoc, mul_assoc]

/-- The braided structure on the twist of a graded braided category by an abelian 3-cocycle:
`twistBraiding` on the monoidal structure `twistMonoidal`. -/
@[instance_reducible]
noncomputable def twistBraided (h : IsAbelianMulCocycle₃ ω c) :
    @BraidedCategory C _ (γ.twistMonoidal ω h.1) :=
  @BraidedCategory.mk C _ (γ.twistMonoidal ω h.1)
    (fun X Y => γ.twistBraiding c X Y)
    (fun X Y Z f => by
      show X ◁ f ≫ _ = _ ≫ f ▷ X
      rw [← id_tensorHom, twistBraiding_naturality, tensorHom_id])
    (fun {X Y} f Z => by
      show f ▷ Z ≫ _ = _ ≫ Z ◁ f
      rw [← tensorHom_id, twistBraiding_naturality, id_tensorHom])
    (fun X Y Z => twist_hexagon_forward γ h X Y Z)
    (fun X Y Z => twist_hexagon_reverse γ h X Y Z)

end TensorCat.Grading
