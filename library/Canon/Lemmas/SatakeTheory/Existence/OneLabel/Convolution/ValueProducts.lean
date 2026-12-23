import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.NaturalProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts

/-!
# Products of values, given on simple objects

Let a functor on a semisimple monoidal category take values over a space.  Products of pullbacks of
its values that lie over the pullbacks of tensor products are given by their components at simple
objects, and they are associative up to constants when these components are.

## Main results

* `SatakeTheory.exists_valueProduct`: the products.
* `SatakeTheory.exists_assoc_valueProduct`: associativity.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory TensorCat MonoidalCategory

noncomputable section

namespace SatakeTheory

namespace PullbackComp

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {W T S₁ S₂ S₃ : ℬ} {e₁ : T ⟶ S₁} {e₂ : T ⟶ S₂} {e₃ : T ⟶ S₃} {f₁ : W ⟶ S₁} {f₂ : W ⟶ S₂}
  {f₃ : W ⟶ S₃} {d : W ⟶ T} (s₁ : d ≫ e₁ = f₁) (s₂ : d ≫ e₂ = f₂) (s₃ : d ≫ e₃ = f₃)
  {A A' : 𝒞 S₁} {B B' : 𝒞 S₂} {D D' : 𝒞 S₃}

/-- The pullback of a product that is followed by a map of objects. -/
theorem pullMul_comp_map (x : (pull e₁).obj A ⊗ (pull e₂).obj B ⟶ (pull e₃).obj D) (h : D ⟶ D') :
    κ.pullMul s₁ s₂ s₃ (x ≫ (pull e₃).map h) = κ.pullMul s₁ s₂ s₃ x ≫ (pull f₃).map h := by
  rw [κ.pullMul_comp s₁ s₂ s₃ s₃, κ.pullHom_map]

/-- The pullback of a product of maps of objects. -/
theorem map_comp_pullMul (f : A' ⟶ A) (g : B' ⟶ B)
    (x : (pull e₁).obj A ⊗ (pull e₂).obj B ⟶ (pull e₃).obj D) :
    κ.pullMul s₁ s₂ s₃ (((pull e₁).map f ⊗ₘ (pull e₂).map g) ≫ x) =
      ((pull f₁).map f ⊗ₘ (pull f₂).map g) ≫ κ.pullMul s₁ s₂ s₃ x := by
  rw [κ.tensor_comp_pullMul s₁ s₂ s₃ s₁ s₂, κ.pullHom_map, κ.pullHom_map]

end PullbackComp

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C]
  {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)] [∀ X, MonoidalPreadditive (𝒞 X)]
  {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X} [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive]
  {S T W : ℬ} {U : C ⥤ 𝒞 S} [U.Additive] {e₁ e₂ e₃ : T ⟶ S}

/-- **Products of values are given on simple objects.** -/
theorem exists_valueProduct (Φ : ∀ a b c : SimpleClass C, (a.out ⊗ b.out ⟶ c.out) →+
      ((pull e₁).obj (U.obj a.out) ⊗ (pull e₂).obj (U.obj b.out) ⟶ (pull e₃).obj (U.obj c.out)))
    (hΦ : ∀ a b c p (r : k), Φ a b c (r • p) = Φ a b c p ≫ (pull e₃).map (U.map (r • 𝟙 c.out)))
    (hB : ∀ a b c p (r : k),
      (pull e₁).map (U.map (r • 𝟙 a.out)) ▷ _ ≫ Φ a b c p = Φ a b c (r • p))
    (hB' : ∀ a b c p (r : k),
      _ ◁ (pull e₂).map (U.map (r • 𝟙 b.out)) ≫ Φ a b c p = Φ a b c (r • p)) :
    ∃ μ : ∀ X Y : C,
        (pull e₁).obj (U.obj X) ⊗ (pull e₂).obj (U.obj Y) ⟶ (pull e₃).obj (U.obj (X ⊗ Y)),
      (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
        ((pull e₁).map (U.map f) ⊗ₘ (pull e₂).map (U.map g)) ≫ μ X' Y' =
          μ X Y ≫ (pull e₃).map (U.map (f ⊗ₘ g))) ∧
      ∀ a b c (p : a.out ⊗ b.out ⟶ c.out),
        μ a.out b.out ≫ (pull e₃).map (U.map p) = Φ a b c p := by
  let B : C ⥤ C ⥤ 𝒞 T := (U ⋙ pull e₁) ⋙ curriedTensor (𝒞 T) ⋙
    (Functor.whiskeringLeft _ _ _).obj (U ⋙ pull e₂)
  have : B.Additive := ⟨fun {X Y f g} => by
    ext
    simp [B]⟩
  have (A : C) : (B.obj A).Additive := ⟨fun {X Y f g} => by simp [B]⟩
  obtain ⟨μ, hμ, -⟩ := existsUnique_product_of_simple k (B := B) (Q := U ⋙ pull e₃) Φ hΦ hB hB'
  refine ⟨fun X Y => (μ.app X).app Y, fun {X X' Y Y'} f g => ?_, hμ⟩
  have h₁ := NatTrans.congr_app (μ.naturality f) Y
  have h₂ := (μ.app X').naturality g
  simp only [B, Functor.comp_map, Functor.comp_obj, NatTrans.comp_app,
    Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, curriedTensor_map_app,
    Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, Functor.whiskeringLeft_obj_obj,
    curriedTensor_obj_map, Functor.whiskeringRight_obj_obj] at h₁ h₂
  rw [tensorHom_def, Category.assoc, h₂, reassoc_of% h₁, ← Functor.map_comp, ← Functor.map_comp,
    ← tensorHom_def]

variable [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ : W ⟶ S} {d₀ d₁ d₂ d₃ : W ⟶ T} (s₁ : d₃ ≫ e₁ = f₁) (s₂ : d₃ ≫ e₂ = f₂)
  (s₃ : d₃ ≫ e₃ = f₁₂) (t₁ : d₁ ≫ e₁ = f₁₂) (t₂ : d₁ ≫ e₂ = f₃) (t₃ : d₁ ≫ e₃ = f₁₃)
  (u₁ : d₀ ≫ e₁ = f₂) (u₂ : d₀ ≫ e₂ = f₃) (u₃ : d₀ ≫ e₃ = f₂₃) (v₁ : d₂ ≫ e₁ = f₁)
  (v₂ : d₂ ≫ e₂ = f₂₃) (v₃ : d₂ ≫ e₃ = f₁₃)

omit [IsAlgClosed k] [MonoidalLinear k C] [∀ X, MonoidalPreadditive (𝒞 X)] in
/-- **Products of values are associative** from some level on, up to constants, when their
components at simple objects are. -/
theorem exists_assoc_valueProduct
    {μ : ℕ × ℕ × ℕ → ∀ X Y : C,
      (pull e₁).obj (U.obj X) ⊗ (pull e₂).obj (U.obj Y) ⟶ (pull e₃).obj (U.obj (X ⊗ Y))}
    (hμ : ∀ l {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      ((pull e₁).map (U.map f) ⊗ₘ (pull e₂).map (U.map g)) ≫ μ l X' Y' =
        μ l X Y ≫ (pull e₃).map (U.map (f ⊗ₘ g))) (t : ℕ → ℕ → ℕ → ℕ → k)
    (h : ∀ (a b c d : SimpleClass C) {J J' : Type} [Fintype J] [Fintype J'] (m : J → SimpleClass C)
      (p : ∀ j, a.out ⊗ b.out ⟶ (m j).out) (q : ∀ j, (m j).out ⊗ c.out ⟶ d.out)
      (m' : J' → SimpleClass C) (p' : ∀ j, b.out ⊗ c.out ⟶ (m' j).out)
      (q' : ∀ j, a.out ⊗ (m' j).out ⟶ d.out),
      ∑ j, p j ▷ c.out ≫ q j = (α_ _ _ _).hom ≫ ∑ j, a.out ◁ p' j ≫ q' j →
        ∃ n, ∀ i₀ i₁ i₂ i₃, i₀ + n ≤ i₁ ∧ i₁ + n ≤ i₂ ∧ i₂ + n ≤ i₃ →
          (∑ j, κ.pullMul s₁ s₂ s₃ (μ (i₁, i₂, i₃) _ _ ≫ (pull e₃).map (U.map (p j))) ▷ _ ≫
            κ.pullMul t₁ t₂ t₃ (μ (i₀, i₁, i₃) _ _ ≫ (pull e₃).map (U.map (q j)))) ≫
              (pull f₁₃).map (U.map (t i₀ i₁ i₂ i₃ • 𝟙 _)) =
          ∑ j, (α_ _ _ _).hom ≫
            _ ◁ κ.pullMul u₁ u₂ u₃ (μ (i₀, i₁, i₂) _ _ ≫ (pull e₃).map (U.map (p' j))) ≫
              κ.pullMul v₁ v₂ v₃ (μ (i₀, i₂, i₃) _ _ ≫ (pull e₃).map (U.map (q' j))))
    (X Y Z : C) : ∃ n, ∀ i₀ i₁ i₂ i₃, i₀ + n ≤ i₁ ∧ i₁ + n ≤ i₂ ∧ i₂ + n ≤ i₃ →
      κ.pullMul s₁ s₂ s₃ (μ (i₁, i₂, i₃) X Y) ▷ _ ≫
        κ.pullMul t₁ t₂ t₃ (μ (i₀, i₁, i₃) (X ⊗ Y) Z) ≫
          (pull f₁₃).map (U.map (t i₀ i₁ i₂ i₃ • (α_ X Y Z).hom)) =
      (α_ _ _ _).hom ≫ _ ◁ κ.pullMul u₁ u₂ u₃ (μ (i₀, i₁, i₂) Y Z) ≫
        κ.pullMul v₁ v₂ v₃ (μ (i₀, i₂, i₃) X (Y ⊗ Z)) := by
  have nat {l X X' Y Y'} {W' : ℬ} {g₁ g₂ g₃ : W' ⟶ S} {d : W' ⟶ T} (r₁ : d ≫ e₁ = g₁)
      (r₂ : d ≫ e₂ = g₂) (r₃ : d ≫ e₃ = g₃) (f : X ⟶ X') (g : Y ⟶ Y') :
      ((pull g₁).map (U.map f) ⊗ₘ (pull g₂).map (U.map g)) ≫ κ.pullMul r₁ r₂ r₃ (μ l X' Y') =
        κ.pullMul r₁ r₂ r₃ (μ l X Y) ≫ (pull g₃).map (U.map (f ⊗ₘ g)) := by
    rw [← κ.map_comp_pullMul, hμ, κ.pullMul_comp_map]
  have nat_assoc {l X X' Y Y'} {W' : ℬ} {g₁ g₂ g₃ : W' ⟶ S} {d : W' ⟶ T} (r₁ : d ≫ e₁ = g₁)
      (r₂ : d ≫ e₂ = g₂) (r₃ : d ≫ e₃ = g₃) (f : X ⟶ X') (g : Y ⟶ Y') {Z'} (a : _ ⟶ Z') :
      ((pull g₁).map (U.map f) ⊗ₘ (pull g₂).map (U.map g)) ≫ κ.pullMul r₁ r₂ r₃ (μ l X' Y') ≫ a =
        κ.pullMul r₁ r₂ r₃ (μ l X Y) ≫ (pull g₃).map (U.map (f ⊗ₘ g)) ≫ a := by
    rw [reassoc_of% nat]
  have natLeft {l X X' Y} (f : X ⟶ X') {Z'} (a : _ ⟶ Z') :
      (pull f₁₂).map (U.map f) ▷ _ ≫ κ.pullMul t₁ t₂ t₃ (μ l X' Y) ≫ a =
        κ.pullMul t₁ t₂ t₃ (μ l X Y) ≫ (pull f₁₃).map (U.map (f ▷ Y)) ≫ a := by
    simpa using nat_assoc t₁ t₂ t₃ f (𝟙 Y) a
  have natRight {l X Y Y'} (g : Y ⟶ Y') {Z'} (a : _ ⟶ Z') :
      _ ◁ (pull f₂₃).map (U.map g) ≫ κ.pullMul v₁ v₂ v₃ (μ l X Y') ≫ a =
        κ.pullMul v₁ v₂ v₃ (μ l X Y) ≫ (pull f₁₃).map (U.map (X ◁ g)) ≫ a := by
    simpa using nat_assoc v₁ v₂ v₃ (𝟙 X) g a
  have key := exists_forall_eq_of_simple k (L := ℕ × ℕ × ℕ × ℕ) (Q := U ⋙ pull f₁₃)
    (W := fun n => {l | l.1 + n ≤ l.2.1 ∧ l.2.1 + n ≤ l.2.2.1 ∧ l.2.2.1 + n ≤ l.2.2.2})
    (fun m n h l hl => ⟨by have := hl.1; omega, by have := hl.2.1; omega, by have := hl.2.2; omega⟩)
    (T := fun X Y Z =>
      ((pull f₁).obj (U.obj X) ⊗ (pull f₂).obj (U.obj Y)) ⊗ (pull f₃).obj (U.obj Z))
    (μ := fun l X Y Z => κ.pullMul s₁ s₂ s₃ (μ (l.2.1, l.2.2.1, l.2.2.2) X Y) ▷ _ ≫
        κ.pullMul t₁ t₂ t₃ (μ (l.1, l.2.1, l.2.2.2) (X ⊗ Y) Z) ≫
          (pull f₁₃).map (U.map (t l.1 l.2.1 l.2.2.1 l.2.2.2 • 𝟙 _)))
    (ν := fun l X Y Z => (α_ _ _ _).hom ≫ _ ◁ κ.pullMul u₁ u₂ u₃ (μ (l.1, l.2.1, l.2.2.1) Y Z) ≫
        κ.pullMul v₁ v₂ v₃ (μ (l.1, l.2.2.1, l.2.2.2) X (Y ⊗ Z)) ≫
          (pull f₁₃).map (U.map (α_ X Y Z).inv))
    (fun {X X' Y Y' Z Z'} f g h =>
      ⟨((pull f₁).map (U.map f) ⊗ₘ (pull f₂).map (U.map g)) ⊗ₘ (pull f₃).map (U.map h),
        fun l => ⟨?_, ?_⟩⟩) ?_ X Y Z
  · obtain ⟨n, hn⟩ := key
    refine ⟨n, fun i₀ i₁ i₂ i₃ hi => ?_⟩
    have := hn (i₀, i₁, i₂, i₃) hi =≫ (pull f₁₃).map (U.map (α_ X Y Z).hom)
    simpa [← Functor.map_comp] using this
  · simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp, Linear.smul_comp,
      Category.id_comp]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, nat, Category.comp_id, ← tensorHom_id,
      ← Category.id_comp ((pull f₃).map (U.map h)), ← tensorHom_comp_tensorHom_assoc,
      nat_assoc, ← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Category.comp_id]
  · simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp]
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, nat,
      Category.comp_id, ← id_tensorHom, ← Category.id_comp ((pull f₁).map (U.map f)),
      ← tensorHom_comp_tensorHom_assoc, nat_assoc, ← Functor.map_comp, ← Functor.map_comp,
      associator_inv_naturality]
  · intro a b c d J J' _ _ m p q m' p' q' e
    obtain ⟨n, hn⟩ := h a b c d m p q m' p' q' e
    refine ⟨n, fun l hl => ?_⟩
    have := hn l.1 l.2.1 l.2.2.1 l.2.2.2 hl
    rw [Preadditive.sum_comp] at this
    refine ((Finset.sum_congr rfl fun j _ => ?_).trans this).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    · simp only [κ.pullMul_comp_map, comp_whiskerRight, Category.assoc, Functor.comp_map, natLeft,
        ← Functor.map_comp, Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp]
    · simp only [κ.pullMul_comp_map, whiskerLeft_comp, Category.assoc, Functor.comp_map, natRight,
        ← Functor.map_comp, Iso.inv_hom_id_assoc]

end SatakeTheory

end
