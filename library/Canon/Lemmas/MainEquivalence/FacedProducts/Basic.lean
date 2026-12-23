import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValueProducts
import Canon.MainEquivalence.FacedSpaces

/-!
# Products of values in quadruples

Products of values on triples give products on the triples in quadruples, naturally.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory SatakeTheory

namespace MainEquivalence.FacedSpaces

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] {S : FacedSpaces ℬ} (κ : PullbackComp pull)
  (a b c : Fin 4) {A A' B B' D D' : 𝒞 S.pairs}

/-- The product in a quadruple, followed by a map. -/
theorem mulOn_comp_map (m : S.Mul pull A B D) (h : D ⟶ D') :
    S.mulOn κ a b c (m ≫ (pull _).map h) = S.mulOn κ a b c m ≫ (pull _).map h :=
  κ.pullMul_comp_map _ _ _ m h

/-- The product in a quadruple after two maps. -/
theorem map_comp_mulOn (f : A ⟶ A') (g : B ⟶ B') (m : S.Mul pull A' B' D) :
    S.mulOn κ a b c (((pull _).map f ⊗ₘ (pull _).map g) ≫ m) =
      ((pull _).map f ⊗ₘ (pull _).map g) ≫ S.mulOn κ a b c m :=
  κ.map_comp_pullMul _ _ _ f g m

namespace Product

variable {κ} {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] {U : C ⥤ 𝒞 S.pairs}

/-- Natural products are natural in quadruples. -/
theorem naturality_mulOn {V V' W W' : C} {f : V ⟶ V'} {g : W ⟶ W'}
    {m : S.Mul pull (U.obj V) (U.obj W) (U.obj (V ⊗ W))}
    {m' : S.Mul pull (U.obj V') (U.obj W') (U.obj (V' ⊗ W'))}
    (h : ((pull _).map (U.map f) ⊗ₘ (pull _).map (U.map g)) ≫ m' =
      m ≫ (pull _).map (U.map (f ⊗ₘ g))) :
    ((pull _).map (U.map f) ⊗ₘ (pull _).map (U.map g)) ≫ S.mulOn κ a b c m' =
      S.mulOn κ a b c m ≫ (pull _).map (U.map (f ⊗ₘ g)) := by
  rw [← map_comp_mulOn, h, mulOn_comp_map]

variable {m : ∀ V W : C, S.Mul pull (U.obj V) (U.obj W) (U.obj (V ⊗ W))}
  (hm : ∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'),
    ((pull _).map (U.map f) ⊗ₘ (pull _).map (U.map g)) ≫ m V' W' =
      m V W ≫ (pull _).map (U.map (f ⊗ₘ g)))

include hm

/-- Products of three values, the first two first, with maps after both products. -/
theorem mulOn_comp_left {V W Z O P : C} (f : V ⊗ W ⟶ P) (g : P ⊗ Z ⟶ O) :
    S.mulOn κ 0 1 2 (m V W ≫ (pull _).map (U.map f)) ▷ _ ≫
        S.mulOn κ 0 2 3 (m P Z ≫ (pull _).map (U.map g)) =
      S.mulOn κ 0 1 2 (m V W) ▷ _ ≫ S.mulOn κ 0 2 3 (m (V ⊗ W) Z) ≫
        (pull _).map (U.map (f ▷ Z ≫ g)) := by
  have h := naturality_mulOn (κ := κ) 0 2 3 (hm f (𝟙 Z))
  simp only [CategoryTheory.Functor.map_id, tensorHom_id] at h
  rw [mulOn_comp_map, mulOn_comp_map, comp_whiskerRight, Category.assoc, reassoc_of% h,
    Functor.map_comp, Functor.map_comp]

/-- Products of three values, the last two first, with maps after both products. -/
theorem mulOn_comp_right {V W Z O P : C} (f : W ⊗ Z ⟶ P) (g : V ⊗ P ⟶ O) :
    _ ◁ S.mulOn κ 1 2 3 (m W Z ≫ (pull _).map (U.map f)) ≫
        S.mulOn κ 0 1 3 (m V P ≫ (pull _).map (U.map g)) =
      _ ◁ S.mulOn κ 1 2 3 (m W Z) ≫ S.mulOn κ 0 1 3 (m V (W ⊗ Z)) ≫
        (pull _).map (U.map (V ◁ f ≫ g)) := by
  have h := naturality_mulOn (κ := κ) 0 1 3 (hm (𝟙 V) f)
  simp only [CategoryTheory.Functor.map_id, id_tensorHom] at h
  rw [mulOn_comp_map, mulOn_comp_map, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% h, Functor.map_comp, Functor.map_comp]

end Product

end MainEquivalence.FacedSpaces
