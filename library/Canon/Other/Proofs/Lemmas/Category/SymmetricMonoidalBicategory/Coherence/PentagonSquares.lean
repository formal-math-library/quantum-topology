import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ReadingPentagon
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Squares
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse

/-!
# The pentagon of readings as squares

Read as squares with identity sides on the readings, the five rebracketings of four factors compose
on the two sides of the pentagonator to squares natural along it.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u

/-- Five squares with identity sides making a pentagon compose to squares natural along it. -/
theorem BicatSquare.isNatural_of_pentagon {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ o₂ o₃ p₁ n : B} {u₁ : o₀ ⟶ o₁} {u₂ : o₁ ⟶ o₂} {u₃ : o₂ ⟶ o₃} {w₂ : o₁ ⟶ o₃}
    {W : o₀ ⟶ o₃} {v₁ : o₀ ⟶ p₁} {v₂ : p₁ ⟶ o₃} {V : o₀ ⟶ o₃} {r₀ : o₀ ⟶ n} {r₁ : o₁ ⟶ n}
    {r₂ : o₂ ⟶ n} {r₃ : o₃ ⟶ n} {r₄ : p₁ ⟶ n}
    {C₂ : u₂ ≫ u₃ ≅ w₂} {C₁ : u₁ ≫ w₂ ≅ W} {C₃ : v₁ ≫ v₂ ≅ V} {T : W ⟶ V}
    {S₁ : BicatSquare r₀ r₁ u₁ (𝟙 n)} {S₂ : BicatSquare r₁ r₂ u₂ (𝟙 n)}
    {S₃ : BicatSquare r₂ r₃ u₃ (𝟙 n)} {S₄ : BicatSquare r₀ r₄ v₁ (𝟙 n)}
    {S₅ : BicatSquare r₄ r₃ v₂ (𝟙 n)}
    (h : 𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ r₃) ⊗≫ u₁ ◁ u₂ ◁ (S₃.hom ≫ (ρ_ r₂).hom) ⊗≫
        u₁ ◁ (S₂.hom ≫ (ρ_ r₁).hom) ⊗≫ (S₁.hom ≫ (ρ_ r₀).hom) ⊗≫ 𝟙 r₀ =
      𝟙 _ ⊗≫ ((whiskerLeftIso u₁ C₂ ≪≫ C₁).hom ≫ T ≫ C₃.inv) ▷ r₃ ⊗≫
        v₁ ◁ (S₅.hom ≫ (ρ_ r₄).hom) ⊗≫ (S₄.hom ≫ (ρ_ r₀).hom) ⊗≫ 𝟙 _) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides C₁ (λ_ (𝟙 n))
        (BicatSquare.comp S₁ (BicatSquare.changeSides C₂ (λ_ (𝟙 n)) (BicatSquare.comp S₂ S₃))))
      (BicatSquare.changeSides C₃ (λ_ (𝟙 n)) (BicatSquare.comp S₄ S₅)) T (𝟙 (𝟙 n)) := by
  dsimp [BicatSquare.IsNatural, whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ (T ≫ C₃.inv) ▷ r₃ ⊗≫ v₁ ◁ (S₅.hom ≫ (ρ_ r₄).hom) ⊗≫
        (S₄.hom ≫ (ρ_ r₀).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (C₁.inv ≫ u₁ ◁ C₂.inv) ▷ r₃ ⊗≫
        (𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ r₃) ⊗≫ ((u₁ ◁ C₂.hom ≫ C₁.hom) ≫ T ≫ C₃.inv) ▷ r₃ ⊗≫
          v₁ ◁ (S₅.hom ≫ (ρ_ r₄).hom) ⊗≫ (S₄.hom ≫ (ρ_ r₀).hom) ⊗≫ 𝟙 r₀) ⊗≫ 𝟙 _ := by
      conv_lhs => rw [show T ≫ C₃.inv = (C₁.inv ≫ u₁ ◁ C₂.inv) ≫
        ((u₁ ◁ C₂.hom ≫ C₁.hom) ≫ T ≫ C₃.inv) by simp]
      simp only [comp_whiskerRight, Category.assoc]
      bicategory
    _ = _ := by rw [← h]; bicategory

/-- The pentagon of squares from the pentagon of the pieces of its first and third squares. -/
theorem BicatSquare.isNatural_of_pentagon_pieces {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ o₂ o₃ p₁ n m₀ m₁ k₀ k₁ k₂ k₃ : B} {u₁ : o₀ ⟶ o₁} {u₂ : o₁ ⟶ o₂} {u₃ : o₂ ⟶ o₃}
    {w₂ : o₁ ⟶ o₃} {W : o₀ ⟶ o₃} {v₁ : o₀ ⟶ p₁} {v₂ : p₁ ⟶ o₃} {V : o₀ ⟶ o₃}
    {A₀ : o₀ ⟶ k₀} {B₁ : o₁ ⟶ k₁} {A₁ : o₂ ⟶ k₂} {A₃ : o₃ ⟶ k₃}
    {K₀ : k₀ ⟶ m₀} {K₁ : k₁ ⟶ m₁} {Y₀ : m₀ ⟶ n} {X₁ : m₁ ⟶ n} {f₁ : k₀ ⟶ k₁} {g₁ : m₀ ⟶ m₁}
    {k : B} {Z : k₂ ⟶ k} {Z₃ : k₃ ⟶ k} {f₃ : k₂ ⟶ k₃} {K : k ⟶ n} {r₄ : p₁ ⟶ n}
    {C₂ : u₂ ≫ u₃ ≅ w₂} {C₁ : u₁ ≫ w₂ ≅ W} {C₃ : v₁ ≫ v₂ ≅ V} {T : W ⟶ V}
    {F₁ : u₁ ≫ B₁ ⟶ A₀ ≫ f₁} {I : f₁ ≫ K₁ ⟶ K₀ ≫ g₁} {R₁ : g₁ ≫ X₁ ⟶ Y₀}
    {F₃ : u₃ ≫ A₃ ⟶ A₁ ≫ f₃} {X : f₃ ≫ Z₃ ⟶ Z}
    {R₂ : u₂ ≫ A₁ ≫ Z ≫ K ≅ B₁ ≫ K₁ ≫ X₁}
    {R₄ : v₁ ≫ r₄ ≅ A₀ ≫ K₀ ≫ Y₀} {R₅ : v₂ ≫ A₃ ≫ Z₃ ≫ K ≅ r₄}
    {S₁ : BicatSquare (A₀ ≫ K₀ ≫ Y₀) (B₁ ≫ K₁ ≫ X₁) u₁ (𝟙 n)}
    {S₃ : BicatSquare (A₁ ≫ Z ≫ K) (A₃ ≫ Z₃ ≫ K) u₃ (𝟙 n)}
    (h₁ : S₁.hom ≫ (ρ_ _).hom = 𝟙 _ ⊗≫ F₁ ▷ (K₁ ≫ X₁) ⊗≫ A₀ ◁ I ▷ X₁ ⊗≫ A₀ ◁ K₀ ◁ R₁ ⊗≫ 𝟙 _)
    (h₃ : S₃.hom ≫ (ρ_ _).hom = 𝟙 _ ⊗≫ F₃ ▷ (Z₃ ≫ K) ⊗≫ A₁ ◁ X ▷ K ⊗≫ 𝟙 _)
    (h : 𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₃ ≫ Z₃ ≫ K) ⊗≫ u₁ ◁ u₂ ◁ F₃ ▷ (Z₃ ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ X ▷ K ⊗≫ u₁ ◁ R₂.hom ⊗≫ F₁ ▷ (K₁ ≫ X₁) ⊗≫ A₀ ◁ I ▷ X₁ ⊗≫
        A₀ ◁ K₀ ◁ R₁ ⊗≫ 𝟙 (A₀ ≫ K₀ ≫ Y₀) =
      𝟙 _ ⊗≫ ((whiskerLeftIso u₁ C₂ ≪≫ C₁).hom ≫ T ≫ C₃.inv) ▷ (A₃ ≫ Z₃ ≫ K) ⊗≫
        v₁ ◁ R₅.hom ⊗≫ R₄.hom ⊗≫ 𝟙 _) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides C₁ (λ_ (𝟙 n)) (BicatSquare.comp S₁
        (BicatSquare.changeSides C₂ (λ_ (𝟙 n)) (BicatSquare.comp (R₂ ≪≫ (ρ_ _).symm) S₃))))
      (BicatSquare.changeSides C₃ (λ_ (𝟙 n))
        (BicatSquare.comp (R₄ ≪≫ (ρ_ _).symm) (R₅ ≪≫ (ρ_ _).symm))) T (𝟙 (𝟙 n)) := by
  refine BicatSquare.isNatural_of_pentagon ?_
  rw [h₁, h₃]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
    at h ⊢
  refine Eq.trans ?_ (h.trans ?_) <;> bicategory

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a b c d L M₁ M₂ M₃ N : M}

/-- The first square of the pentagon, its unitors removed. -/
theorem pentagon_first_square {n : M} {x y : M} (g : x ⟶ y) {X : tensorObj y M₁ ⟶ n}
    {Y : tensorObj x M₁ ⟶ n} (Kd : tensorObj d L ⟶ M₁) (R : tensorHom g (𝟙 M₁) ≫ X ≅ Y) :
    (BicatSquare.paste (associatorNat g (𝟙 d) (𝟙 L))
          (BicatSquare.paste
            (BicatSquare.tensor (BicatSquare.id g)
              (BicatSquare.changeSides (tensorId d L).symm (Iso.refl _) (BicatSquare.idSides Kd)))
            (R ≪≫ (ρ_ _).symm))).hom ≫ (ρ_ _).hom =
      𝟙 _ ⊗≫ (associatorNatFirst g d L).hom ▷ (tensorHom (𝟙 y) Kd ≫ X) ⊗≫
        (associator x d L).hom ◁ (interchange g Kd).hom ▷ X ⊗≫
        (associator x d L).hom ◁ tensorHom (𝟙 x) Kd ◁ R.hom ⊗≫ 𝟙 _ := by
  have hI : BicatSquare.tensor (BicatSquare.id g)
      (BicatSquare.changeSides (tensorId d L).symm (Iso.refl _) (BicatSquare.idSides Kd)) =
      BicatSquare.changeSides (tensorIso (Iso.refl g) (tensorId d L).symm) (Iso.refl _)
        (interchange g Kd) := by
    rw [← BicatSquare.changeSides_refl (BicatSquare.id g), BicatSquare.tensor_changeSides,
      tensorIso_refl]
  rw [hI]
  simp only [associatorNatFirst]
  generalize interchange g Kd = I
  generalize associatorNat g (𝟙 d) (𝟙 L) = A
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The third square of the pentagon, its unitors removed. -/
theorem pentagon_third_square {x y n : M} (g : x ⟶ y) {X : tensorObj y L ⟶ M₃}
    {Y : tensorObj x L ⟶ M₃} (Ka : tensorObj a M₃ ⟶ n) (R : tensorHom g (𝟙 L) ≫ X ≅ Y) :
    (BicatSquare.paste (associatorNat (𝟙 a) g (𝟙 L))
          (BicatSquare.paste
            (BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a)
              (BicatSquare.id (𝟙 a)) (f' := tensorHom g (𝟙 L)) (g' := 𝟙 M₃) (R ≪≫ (ρ_ _).symm))
            (BicatSquare.changeSides (tensorId a M₃).symm (Iso.refl _)
              (BicatSquare.idSides Ka)))).hom ≫ (ρ_ _).hom =
      𝟙 _ ⊗≫ (associatorNatSecond a g L).hom ▷ (tensorHom (𝟙 a) X ≫ Ka) ⊗≫
        (associator a x L).hom ◁
          ((compTensorLeft a (tensorHom g (𝟙 L)) X).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) R.hom) ▷ Ka ⊗≫
        𝟙 _ := by
  rw [show R.hom = (R ≪≫ (ρ_ _).symm).hom ≫ (ρ_ Y).hom by simp, ← tensor_id_rightUnitor a]
  simp only [associatorNatSecond]
  generalize BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a)
    (BicatSquare.id (𝟙 a)) (f' := tensorHom g (𝟙 L)) (g' := 𝟙 M₃) (R ≪≫ (ρ_ _).symm) = T
  generalize associatorNat (𝟙 a) g (𝟙 L) = A
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The pentagon of rebracketings as squares. -/
theorem isNatural_rebracketIso_pentagon (Kd : tensorObj d L ⟶ M₁) (Kc : tensorObj c M₁ ⟶ M₂)
    (Kb : tensorObj b M₂ ⟶ M₃) (Ka : tensorObj a M₃ ⟶ N) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (compTensorRight _ _ L) (λ_ (𝟙 N))
        (BicatSquare.comp
          (BicatSquare.paste (associatorNat (associator a b c).hom (𝟙 d) (𝟙 L))
            (BicatSquare.paste
              (BicatSquare.tensor (BicatSquare.id (associator a b c).hom)
                (BicatSquare.changeSides (tensorId d L).symm (Iso.refl _)
                  (BicatSquare.idSides Kd)))
              (rebracketIso Kc Kb Ka ≪≫ (ρ_ _).symm)))
          (BicatSquare.changeSides (compTensorRight _ _ L) (λ_ (𝟙 N))
            (BicatSquare.comp
              (rebracketIso Kd ((associator b c M₁).hom ≫ tensorHom (𝟙 b) Kc ≫ Kb) Ka ≪≫
                (ρ_ _).symm)
              (BicatSquare.paste (associatorNat (𝟙 a) (associator b c d).hom (𝟙 L))
                (BicatSquare.paste
                  (BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a)
                    (BicatSquare.id (𝟙 a)) (f' := tensorHom (associator b c d).hom (𝟙 L))
                    (g' := 𝟙 M₃) (rebracketIso Kd Kc Kb ≪≫ (ρ_ _).symm))
                  (BicatSquare.changeSides (tensorId a M₃).symm (Iso.refl _)
                    (BicatSquare.idSides Ka))))))))
      (BicatSquare.changeSides (compTensorRight _ _ L) (λ_ (𝟙 N))
        (BicatSquare.comp
          (rebracketIso Kd Kc ((associator a b M₂).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) ≪≫ (ρ_ _).symm)
          (rebracketIso ((associator c d L).hom ≫ tensorHom (𝟙 c) Kd ≫ Kc) Kb Ka ≪≫
            (ρ_ _).symm)))
      (tensorHom₂ (pentagonator a b c d).hom (𝟙 (𝟙 L))) (𝟙 (𝟙 N)) := by
  exact BicatSquare.isNatural_of_pentagon_pieces (pentagon_first_square _ Kd _)
    (pentagon_third_square _ Ka _) (rebracketIso_pentagon Kd Kc Kb Ka)

end SymmetricMonoidalBicategoryData

end Canon
