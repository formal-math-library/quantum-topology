/-
Morphisms at the leaves of the tree of pants with a mate at one leg.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedAlgebra

/-!
# A mate at a leg of pants

A family of morphisms at the leaves of the tree of pants from the outer mark which is a mate at
one leg and keeps the others sends a value, carried by morphisms at the leaves, to the bent
composite.

## Main results

* `blockMap_pantsLegs_right`, `blockMap_pantsLegs_left`: **the two legs.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {ι : Type t} (s : ι → ι) {w z' : ι → DrinfeldCenter C} (η : ∀ y, w y ⟶ z' y) (i : ι)
  {P c A W V x : DrinfeldCenter C} (φ : 𝟙_ (DrinfeldCenter C) ⟶ c ⊗ P) (b : c ⟶ x) (u : P ⟶ V)

/-- **A mate at the right leg.** -/
theorem blockMap_pantsLegs_right (e₀ : z' i = w i) (h₀ : η i = eqToHom e₀.symm)
    (e₁ : z' (s (s i)) = w (s (s i))) (h₁ : η (s (s i)) = eqToHom e₁.symm)
    {a : w (s (s (s (s (s i))))) ⟶ (xᘁ : DrinfeldCenter C)}
    (e₂ : z' (s (s (s (s (s i))))) = P)
    (h₂ : η (s (s (s (s (s i))))) =
      contractLeg ((a ⊗ₘ b) ≫ ε_ x (xᘁ : DrinfeldCenter C)) φ ≫ eqToHom e₂.symm)
    (f : 𝟙_ (DrinfeldCenter C) ⟶
      w i ⊗ ((w (s (s i)) ⊗ 𝟙_ _) ⊗ ((w (s (s (s (s (s i))))) ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (j₀ : w i ⟶ A) (j₁ : w (s (s i)) ⟶ W)
    (E : (TreeShape.block s z' (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i :
        DrinfeldCenter C) =
      w i ⊗ ((w (s (s i)) ⊗ 𝟙_ _) ⊗ ((P ⊗ 𝟙_ _) ⊗ 𝟙_ _))) :
    f ≫ TreeShape.blockMap s η (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i ≫
        eqToHom E ≫ pantsLegs j₀ j₁ u =
      (f ≫ pantsLegs j₀ j₁ a) ≫ A ◁ (W ◁ Pieces.bendEquiv k x V (φ ≫ (b ⊗ₘ u))) := by
  refine Eq.trans ?_ (pantsLegs_grafted_right (k := k) (η₀ := 𝟙 (w i)) (η₁ := 𝟙 (w (s (s i))))
    (j₀ := j₀) (j₁ := j₁) (u := u) (a := a) (b := b) (φ₁ := φ)
    rfl f) |>.trans (by simp)
  refine congrArg (f ≫ ·) ?_
  have key : ∀ {A A' R R' S Q Q' : DrinfeldCenter C} (p₀ : A = A') (p₁ : R = R') (q : S ⟶ Q)
      (p₂ : Q = Q')
      (E : A' ⊗ ((R' ⊗ 𝟙_ _) ⊗ ((Q' ⊗ 𝟙_ _) ⊗ 𝟙_ _)) =
        A ⊗ ((R ⊗ 𝟙_ _) ⊗ ((Q ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ 𝟙_ _))),
      (eqToHom p₀ ⊗ₘ ((eqToHom p₁ ⊗ₘ 𝟙 _) ⊗ₘ (((q ≫ eqToHom p₂) ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _))) ≫
          eqToHom E = 𝟙 A ⊗ₘ ((𝟙 R ⊗ₘ 𝟙 _) ⊗ₘ ((q ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _)) := by
    intro A A' R R' S Q Q' p₀ p₁ q p₂ E
    subst p₀ p₁ p₂
    simp
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  show (η i ⊗ₘ ((η (s (s i)) ⊗ₘ 𝟙 _) ⊗ₘ ((η (s (s (s (s (s i))))) ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _))) ≫
    eqToHom E = _
  rw [h₀, h₁, h₂]
  exact key _ _ _ _ _

/-- **A mate at the left leg.** -/
theorem blockMap_pantsLegs_left (e₀ : z' i = w i) (h₀ : η i = eqToHom e₀.symm)
    (e₁ : z' (s (s (s (s (s i))))) = w (s (s (s (s (s i))))))
    (h₁ : η (s (s (s (s (s i))))) = eqToHom e₁.symm)
    {a : w (s (s i)) ⟶ (xᘁ : DrinfeldCenter C)}
    (e₂ : z' (s (s i)) = P)
    (h₂ : η (s (s i)) =
      contractLeg ((a ⊗ₘ b) ≫ ε_ x (xᘁ : DrinfeldCenter C)) φ ≫ eqToHom e₂.symm)
    (f : 𝟙_ (DrinfeldCenter C) ⟶
      w i ⊗ ((w (s (s i)) ⊗ 𝟙_ _) ⊗ ((w (s (s (s (s (s i))))) ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (j₀ : w i ⟶ A) (j₁ : w (s (s (s (s (s i))))) ⟶ W)
    (E : (TreeShape.block s z' (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i :
        DrinfeldCenter C) =
      w i ⊗ ((P ⊗ 𝟙_ _) ⊗ ((w (s (s (s (s (s i))))) ⊗ 𝟙_ _) ⊗ 𝟙_ _))) :
    f ≫ TreeShape.blockMap s η (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) i ≫
        eqToHom E ≫ pantsLegs j₀ u j₁ =
      (f ≫ pantsLegs j₀ a j₁) ≫ A ◁ (Pieces.bendEquiv k x V (φ ≫ (b ⊗ₘ u)) ▷ W) := by
  refine Eq.trans ?_ (pantsLegs_grafted_left (k := k) (η₀ := 𝟙 (w i))
    (η₁ := 𝟙 (w (s (s (s (s (s i))))))) (j₀ := j₀) (j₁ := j₁) (u := u) (a := a) (b := b) (φ₁ := φ)
    rfl f) |>.trans (by simp)
  refine congrArg (f ≫ ·) ?_
  have key : ∀ {A A' R R' S Q Q' : DrinfeldCenter C} (p₀ : A = A') (p₁ : R = R') (q : S ⟶ Q)
      (p₂ : Q = Q')
      (E : A' ⊗ ((Q' ⊗ 𝟙_ _) ⊗ ((R' ⊗ 𝟙_ _) ⊗ 𝟙_ _)) =
        A ⊗ ((Q ⊗ 𝟙_ _) ⊗ ((R ⊗ 𝟙_ (DrinfeldCenter C)) ⊗ 𝟙_ _))),
      (eqToHom p₀ ⊗ₘ (((q ≫ eqToHom p₂) ⊗ₘ 𝟙 _) ⊗ₘ ((eqToHom p₁ ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _))) ≫
          eqToHom E = 𝟙 A ⊗ₘ ((q ⊗ₘ 𝟙 _) ⊗ₘ ((𝟙 R ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _)) := by
    intro A A' R R' S Q Q' p₀ p₁ q p₂ E
    subst p₀ p₁ p₂
    simp
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  show (η i ⊗ₘ ((η (s (s i)) ⊗ₘ 𝟙 _) ⊗ₘ ((η (s (s (s (s (s i))))) ⊗ₘ 𝟙 _) ⊗ₘ 𝟙 _))) ≫
    eqToHom E = _
  rw [h₀, h₁, h₂]
  exact key _ _ _ _ _

end ShortProofs.TuraevViroExtended
