import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braiding
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Pairing
import Canon.Other.Proofs.Lemmas.Category.Splitting.Natural
import Canon.Other.Proofs.Lemmas.Category.HomFinrank

/-!
# Ribbon structures from scalars on the simple objects

In a braided category with bases of its fusion spaces, scalars on the labels that satisfy the
balancing equation with the scalars of the braiding, and that agree on dual labels, are the twists
of a ribbon structure.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.FusionBases

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {L : Type w} {fusion : L → L → Finset L} {unit : L} {B : FusionBases k C fusion unit}
  {R : L → L → L → kˣ}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- A non-zero morphism out of a product of two members to a member makes it a summand. -/
theorem mem_fusion_of_ne_zero {x y z : L} {g : B.obj x ⊗ B.obj y ⟶ B.obj z} (hg : g ≠ 0) :
    z ∈ fusion x y := by
  by_contra h
  refine hg ?_
  rw [← Category.id_comp g, ← B.total x y, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun z' hz' => ?_
  rw [Category.assoc, B.isSplittingFamily.eq_zero z' z (fun e => h (e ▸ hz')) (B.incl x y z' ≫ g),
    comp_zero]

variable [RightRigidCategory C]

omit [MonoidalLinear k C] [BraidedCategory C] in
/-- The mate of a sum is the sum of the mates. -/
theorem rightAdjointMate_sum {ι : Type*} {X Y : C} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ :=
  map_sum (AddMonoidHom.mk' (fun f : X ⟶ Y => fᘁ) rightAdjointMate_add) f s

omit [BraidedCategory C] in
/-- A label mapping non-trivially to the dual of another has the unit in the product with it. -/
theorem unit_mem_fusion_of_hom_dual {x y : L} {f : B.obj y ⟶ (B.obj x)ᘁ} (hf : f ≠ 0) :
    unit ∈ fusion y x := by
  refine mem_fusion_of_ne_zero (B := B)
    (g := f ▷ B.obj x ≫ ε_ (B.obj x) (B.obj x)ᘁ ≫ B.unitIso.inv) fun h => hf ?_
  rw [← Category.assoc] at h
  have h' := zero_of_comp_mono _ h
  let e := HomFinrank.tensorRightLinearEquiv k (B.obj y) (B.obj x) ((B.obj x)ᘁ : C) (𝟙_ C)
  have h0 : f ≫ (λ_ _).inv = e (f ▷ B.obj x ≫ ε_ _ _) :=
    (tensorRightHomEquiv_whiskerRight_comp_evaluation f).symm
  rwa [h', map_zero, ← zero_comp (f := (λ_ ((B.obj x)ᘁ : C)).inv), cancel_mono] at h0

/-- Scalars satisfying the balancing equation, equal on dual labels, are the twists of a ribbon
structure. -/
theorem exists_ribbonCategory (hB : B.HasBraiding R) (t : L → kˣ)
    (hbal : ∀ x y z, z ∈ fusion x y → t z = R x y z * R y x z * (t x * t y))
    (hdual : ∀ x y, unit ∈ fusion x y → t x = t y) :
    ∃ r : RibbonCategory C, ∀ x, (r.twist (B.obj x)).hom = (t x : k) • 𝟙 _ := by
  have hs := B.isSplittingFamily
  obtain ⟨θ, hθ⟩ := hs.exists_natIso (F := 𝟭 C) (G := 𝟭 C) fun x =>
    { hom := (t x : k) • 𝟙 (B.obj x)
      inv := ((t x)⁻¹ : kˣ).val • 𝟙 (B.obj x)
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  obtain ⟨T, hT, hnat⟩ : ∃ T : ∀ X : C, X ≅ X, (∀ x, (T (B.obj x)).hom = (t x : k) • 𝟙 _) ∧
      ∀ {X Y : C} (f : X ⟶ Y), f ≫ (T Y).hom = (T X).hom ≫ f :=
    ⟨fun X => θ.app X, fun x => by exact hθ x, fun f => θ.hom.naturality f⟩
  have htensor : ∀ X Y : C, (T (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((T X).hom ⊗ₘ (T Y).hom) := by
    have n₁ : ∀ (Z : C) {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ (β_ Y Z).hom ≫ (β_ Z Y).hom ≫
          ((T Y).hom ⊗ₘ (T Z).hom) =
        ((β_ X Z).hom ≫ (β_ Z X).hom ≫ ((T X).hom ⊗ₘ (T Z).hom)) ≫ f ▷ Z := by
      intro Z X Y f
      rw [BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right_assoc, Category.assoc, Category.assoc,
        ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hnat,
        Category.id_comp, Category.comp_id]
    have n₂ : ∀ (Z : C) {X Y : C} (f : X ⟶ Y), Z ◁ f ≫ (β_ Z Y).hom ≫ (β_ Y Z).hom ≫
          ((T Z).hom ⊗ₘ (T Y).hom) =
        ((β_ Z X).hom ≫ (β_ X Z).hom ≫ ((T Z).hom ⊗ₘ (T X).hom)) ≫ Z ◁ f := by
      intro Z X Y f
      rw [BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_left_assoc, Category.assoc, Category.assoc,
        ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hnat f,
        Category.id_comp, Category.comp_id]
    intro X Y
    refine hs.natural_ext (F := tensorRight Y) (G := tensorRight Y)
      (η := fun X => (T (X ⊗ Y)).hom)
      (η' := fun X => (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((T X).hom ⊗ₘ (T Y).hom))
      (fun f => hnat _) (fun f => n₁ Y f) (fun x => ?_) X
    refine hs.natural_ext (F := tensorLeft (B.obj x)) (G := tensorLeft (B.obj x))
      (η := fun Y => (T (B.obj x ⊗ Y)).hom)
      (η' := fun Y => (β_ (B.obj x) Y).hom ≫ (β_ Y (B.obj x)).hom ≫
        ((T (B.obj x)).hom ⊗ₘ (T Y).hom))
      (fun f => hnat _) (fun f => n₂ (B.obj x) f) (fun y => ?_) Y
    rw [← Category.id_comp ((T _).hom), ← Category.id_comp ((β_ _ _).hom ≫ _), ← B.total x y,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Category.assoc, Category.assoc, hnat, hT, hT, hT, reassoc_of% (hB x y z hz)]
    simp only [Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Category.comp_id, smul_smul]
    rw [hB y x z (by rwa [B.fusion_comm y x])]
    simp only [Linear.comp_smul, smul_smul, hbal x y z hz,
      Units.val_mul]
    congr 1
    ring
  have hdualθ : ∀ x, (T ((B.obj x)ᘁ : C)).hom = (t x : k) • 𝟙 _ := fun x => by
    obtain ⟨n, idx, u, v, huv⟩ := hs.exists_sum_eq_id (B.obj x)ᘁ
    rw [← Category.id_comp ((T _).hom), ← huv, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Category.assoc, hnat, hT]
    by_cases hv : v a = 0
    · simp [hv]
    · simp [hdual _ _ (unit_mem_fusion_of_hom_dual hv)]
  refine ⟨{ twist := T
            twist_naturality := fun f => hnat f
            twist_tensor := htensor
            twist_rightDual := fun X => ?_ }, hT⟩
  obtain ⟨n, idx, u, v, huv⟩ := hs.exists_sum_eq_id X
  calc (T (Xᘁ : C)).hom = (𝟙 X)ᘁ ≫ (T (Xᘁ : C)).hom := by rw [rightAdjointMate_id, Category.id_comp]
    _ = ∑ a, rightAdjointMate (u a ≫ ((t (idx a) : k) • v a)) := by
        rw [← huv, rightAdjointMate_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [comp_rightAdjointMate, comp_rightAdjointMate, Category.assoc, hnat, hdualθ,
          Linear.smul_comp, Category.id_comp, rightAdjointMate_smul, Linear.smul_comp,
          Linear.comp_smul]
    _ = ((T X).hom)ᘁ := by
        rw [← rightAdjointMate_sum]
        congr 1
        conv_rhs => rw [← Category.id_comp ((T X).hom), ← huv, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Category.assoc, hnat, hT, Linear.smul_comp, Category.id_comp]

end Canon.FusionBases
