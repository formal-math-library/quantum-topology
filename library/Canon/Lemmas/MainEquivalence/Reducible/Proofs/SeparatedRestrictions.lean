import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeparatedSplits

/-!
# Restriction of separated values

Values in labels `A ⊗ A₂` are the products of the values of the `A` and of the `A₂`.  If the labels
`A` and `A₂` are inverse images, their values are inverse images as well.  This is shown for
arbitrary prestacks, so that Lean compares no sheaves on products.

## Main definitions and results

* `SatakeTheory.MainEquivalence.separateRestricted`: values separate and restrict.
* `SatakeTheory.MainEquivalence.splitMovingValues_comp_separateRestricted`: the value of a moving
  label splits.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

section Squares

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟]

/-- Maps of products, after maps of their factors. -/
theorem comp_comp_tensorHom {a a' x y x' y' z w z' w' : 𝒟} {α : a ⟶ a'} {s : a ⟶ x ⊗ y}
    {s' : a' ⟶ x' ⊗ y'} {f₁ : x ⟶ x'} {f₂ : y ⟶ y'} (h : α ≫ s' = s ≫ (f₁ ⊗ₘ f₂)) {r₁ : x ⟶ z}
    {r₂ : y ⟶ w} {r₁' : x' ⟶ z'} {r₂' : y' ⟶ w'} {g₁ : z ⟶ z'} {g₂ : w ⟶ w'}
    (h₁ : f₁ ≫ r₁' = r₁ ≫ g₁) (h₂ : f₂ ≫ r₂' = r₂ ≫ g₂) :
    α ≫ s' ≫ (r₁' ⊗ₘ r₂') = (s ≫ (r₁ ⊗ₘ r₂)) ≫ (g₁ ⊗ₘ g₂) := by
  rw [reassoc_of% h, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, h₂]

/-- Maps of products over a monoidal functor, after maps of their factors. -/
theorem comp_map_comp_tensorHom (F : 𝒞 ⥤ 𝒟) [F.LaxMonoidal] {a x y z w : 𝒟} {a' x' y' z' w' : 𝒞}
    {φ : a ⟶ F.obj a'} {s : a ⟶ x ⊗ y} {s' : a' ⟶ x' ⊗ y'} {φ₁ : x ⟶ F.obj x'} {φ₂ : y ⟶ F.obj y'}
    (h : φ ≫ F.map s' = s ≫ (φ₁ ⊗ₘ φ₂) ≫ μ F x' y') {r₁ : x ⟶ z} {r₂ : y ⟶ w} {r₁' : x' ⟶ z'}
    {r₂' : y' ⟶ w'} {w₁ : z ⟶ F.obj z'} {w₂ : w ⟶ F.obj w'} (h₁ : r₁ ≫ w₁ = φ₁ ≫ F.map r₁')
    (h₂ : r₂ ≫ w₂ = φ₂ ≫ F.map r₂') :
    φ ≫ F.map (s' ≫ (r₁' ⊗ₘ r₂')) = (s ≫ (r₁ ⊗ₘ r₂)) ≫ (w₁ ⊗ₘ w₂) ≫ μ F z' w' := by
  rw [F.map_comp, reassoc_of% h, ← μ_natural, tensorHom_comp_tensorHom_assoc, ← h₁, ← h₂,
    Category.assoc, tensorHom_comp_tensorHom_assoc]

end Squares

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y₁ Y₁' Y₂ Y₂' Q B B₂ : Prestack k} {f₁ : Y ⟶ Y₁}
  {f₂ : Y ⟶ Y₂} {b : Q ⟶ B} {b₂ : Q ⟶ B₂} {p : Y ⟶ Q} {p₁ : Y₁ ⟶ B} {p₂ : Y₂ ⟶ B₂}
  {𝒱 𝒱₂ 𝒲 𝒲₂ : Type*} [Category* 𝒱] [Category* 𝒱₂] [Category* 𝒲] [Category* 𝒲₂]
  (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱) (V₂ : 𝒱₂ ⥤ sheafColours B₂) (E₂ : 𝒲₂ ⥤ 𝒱₂) {n : ℕ}

section Values

variable {v : Fin n → (Y ⟶ Q)} {v₁ : Fin n → (Y₁ ⟶ B)} {v₂ : Fin n → (Y₂ ⟶ B₂)}
  (h₁ : f₁ ≫ p₁ = p ≫ b) (h₁' : ∀ j, f₁ ≫ v₁ j = v j ≫ b) (h₂ : f₂ ≫ p₂ = p ≫ b₂)
  (h₂' : ∀ j, f₂ ≫ v₂ j = v j ≫ b₂) (U : 𝒱 × 𝒱₂) (W : Fin n → 𝒲 × 𝒲₂)

/-- **Values of products separate and restrict.** -/
def separateRestricted : (valueProducts ((V ⋙ colourPullback b).prod (V₂ ⋙ colourPullback b₂) ⋙
      MonoidalCategory.tensor _) (E.prod E₂) p v).obj (U, W) ⟶
    (colourPullback f₁).obj ((valueProducts V E p₁ v₁).obj (U.1, fun j => (W j).1)) ⊗
      (colourPullback f₂).obj ((valueProducts V₂ E₂ p₂ v₂).obj (U.2, fun j => (W j).2)) :=
  separateValues (V ⋙ colourPullback b) (V₂ ⋙ colourPullback b₂) E E₂ p v U W ≫
    (restrictValues V E h₁ h₁' U.1 (fun j => (W j).1) ⊗ₘ
      restrictValues V₂ E₂ h₂ h₂' U.2 fun j => (W j).2)

/-- Values separate and restrict, with maps of the labels of the two parts. -/
theorem separateRestricted_comp_map {L : Fin n → 𝒲} {L₂ : Fin n → 𝒲₂}
    (w : (fun j => (W j).1) ⟶ L) (w₂ : (fun j => (W j).2) ⟶ L₂) :
    separateRestricted V E V₂ E₂ h₁ h₁' h₂ h₂' U W ≫
        ((colourPullback f₁).map ((valueProducts V E p₁ v₁).map (Prod.mkHom (𝟙 U.1) w)) ⊗ₘ
          (colourPullback f₂).map ((valueProducts V₂ E₂ p₂ v₂).map (Prod.mkHom (𝟙 U.2) w₂))) =
      (separateValues (V ⋙ colourPullback b) (V₂ ⋙ colourPullback b₂) E E₂ p v U W ≫
        ((valueProducts (V ⋙ colourPullback b) E p v).map (Prod.mkHom (𝟙 U.1) w) ⊗ₘ
          (valueProducts (V₂ ⋙ colourPullback b₂) E₂ p v).map (Prod.mkHom (𝟙 U.2) w₂))) ≫
        (restrictValues V E h₁ h₁' U.1 L ⊗ₘ restrictValues V₂ E₂ h₂ h₂' U.2 L₂) :=
  ((Category.assoc _ _ _).trans (comp_comp_tensorHom rfl
    (restrictProduct_naturality h₁ h₁' (V.map (𝟙 U.1)) fun j => V.map (E.map (w j)))
    (restrictProduct_naturality h₂ h₂' (V₂.map (𝟙 U.2)) fun j => V₂.map (E₂.map (w₂ j))))).symm

end Values

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱₂] [V.Monoidal] [V₂.Monoidal] [MonoidalCategory 𝒲]
  [MonoidalCategory 𝒲₂] [E.Monoidal] [E₂.Monoidal] {g : Y ⟶ Y'} {g₁ : Y₁ ⟶ Y₁'} {g₂ : Y₂ ⟶ Y₂'}
  {f₁' : Y' ⟶ Y₁'} {f₂' : Y' ⟶ Y₂'} {p' : Y' ⟶ Q} {p₁' : Y₁' ⟶ B} {p₂' : Y₂' ⟶ B₂}

/-- **Values separate and restrict if the value of a moving label splits.** -/
theorem splitMovingValues_comp_separateRestricted (s₁ : f₁ ≫ g₁ = g ≫ f₁') (s₂ : f₂ ≫ g₂ = g ≫ f₂')
    {v : Fin (n + 1) → (Y ⟶ Q)} {v' : Fin (n + 2) → (Y' ⟶ Q)} {v₁ : Fin (n + 1) → (Y₁ ⟶ B)}
    {v₁' : Fin (n + 2) → (Y₁' ⟶ B)} {v₂ : Fin (n + 1) → (Y₂ ⟶ B₂)} {v₂' : Fin (n + 2) → (Y₂' ⟶ B₂)}
    (h₁ : f₁ ≫ p₁ = p ≫ b) (h₁' : ∀ j, f₁ ≫ v₁ j = v j ≫ b) (h₂ : f₂ ≫ p₂ = p ≫ b₂)
    (h₂' : ∀ j, f₂ ≫ v₂ j = v j ≫ b₂) (h₃ : f₁' ≫ p₁' = p' ≫ b) (h₃' : ∀ j, f₁' ≫ v₁' j = v' j ≫ b)
    (h₄ : f₂' ≫ p₂' = p' ≫ b₂) (h₄' : ∀ j, f₂' ≫ v₂' j = v' j ≫ b₂) (e : g ≫ p' = p)
    (e₀ : g ≫ v' 0 = v 0) (e' : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j) (l : g₁ ≫ p₁' = p₁)
    (l₀ : g₁ ≫ v₁' 0 = v₁ 0) (l' : ∀ j : Fin (n + 1), g₁ ≫ v₁' j.succ = v₁ j) (m : g₂ ≫ p₂' = p₂)
    (m₀ : g₂ ≫ v₂' 0 = v₂ 0) (m' : ∀ j : Fin (n + 1), g₂ ≫ v₂' j.succ = v₂ j) (U : 𝒱 × 𝒱₂)
    (W₀ : 𝒲 × 𝒲₂) (W : Fin (n + 1) → 𝒲 × 𝒲₂) :
    splitMovingValues ((V ⋙ colourPullback b).prod (V₂ ⋙ colourPullback b₂) ⋙
        MonoidalCategory.tensor _) (E.prod E₂) e e₀ e' U W₀ W ≫ (colourPullback g).map
          (separateRestricted V E V₂ E₂ h₃ h₃' h₄ h₄' U (Fin.cons W₀ W) ≫
            ((colourPullback f₁').map ((valueProducts V E p₁' v₁').map
                (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1))) ⊗ₘ
              (colourPullback f₂').map ((valueProducts V₂ E₂ p₂' v₂').map
                (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2))))) =
      (separateRestricted V E V₂ E₂ h₁ h₁' h₂ h₂' U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ≫
          ((colourPullback f₁).map ((valueProducts V E p₁ v₁).map
              (Prod.mkHom (𝟙 U.1) (toCons (𝟙 (W₀.1 ⊗ (W 0).1)) fun j => 𝟙 (W j.succ).1))) ⊗ₘ
            (colourPullback f₂).map ((valueProducts V₂ E₂ p₂ v₂).map
              (Prod.mkHom (𝟙 U.2) (toCons (𝟙 (W₀.2 ⊗ (W 0).2)) fun j => 𝟙 (W j.succ).2))))) ≫
        ((colourPullback f₁).map (splitMovingValues V E l l₀ l' U.1 W₀.1 fun j => (W j).1) ≫
            eqToHom (colourPullback_obj_comm s₁ _) ⊗ₘ
          (colourPullback f₂).map (splitMovingValues V₂ E₂ m m₀ m' U.2 W₀.2 fun j => (W j).2) ≫
            eqToHom (colourPullback_obj_comm s₂ _)) ≫ μ (colourPullback g) _ _ :=
  comp_map_eq_of_eq (comp_map_comp_tensorHom (colourPullback g)
      (splitMovingValues_comp_separateValues (V ⋙ colourPullback b) (V₂ ⋙ colourPullback b₂) E E₂
        e e₀ e' U W₀ W)
      (restrictValues_splitMoving V E s₁ h₁ h₁' l l₀ l' e e₀ e' h₃ h₃' U.1 W₀.1 fun j => (W j).1)
      (restrictValues_splitMoving V₂ E₂ s₂ h₂ h₂' m m₀ m' e e₀ e' h₄ h₄' U.2 W₀.2
        fun j => (W j).2)) rfl (separateRestricted_comp_map V E V₂ E₂ h₃ h₃' h₄ h₄' U _ _ _)
    (separateRestricted_comp_map V E V₂ E₂ h₁ h₁' h₂ h₂' U _ _ _) rfl

end SatakeTheory.MainEquivalence

end
