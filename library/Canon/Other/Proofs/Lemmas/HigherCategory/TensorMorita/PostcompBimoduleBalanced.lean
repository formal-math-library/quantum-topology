import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Comparison
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAdjointBimoduleFunctor

/-!
# Following a bimodule balanced functor by a bimodule functor

A balanced functor compatible with the outer actions followed by a bimodule functor is again one,
and carries centred structures if both do. A balanced Deligne–Kelly product that carries centred
structures is thus transported backwards along a centred equivalence.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v v₀ u u' u₀ u₁ u₂ u₃ u₄ u₅

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  {Q : Type u'} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction C Q] [MonoidalRightAction E Q] [BimoduleCategory k C E Q]

namespace BimoduleBalancedFunctor

/-- A bimodule balanced functor followed by a bimodule functor. -/
def postcomp (B : BimoduleBalancedFunctor k C D E M N P) (S : BimoduleFunctor k C E P Q) :
    BimoduleBalancedFunctor k C D E M N Q where
  toBalancedFunctor := B.toBalancedFunctor.postcompObj ⟨S.toFunctor, S.rightExactLinear⟩
  leftIso c m n := Functor.LeftLinear.μₗIso S.toFunctor c ((B.toFunctor.obj m).obj n) ≪≫
    S.toFunctor.mapIso (B.leftIso c m n)
  rightIso m n e := Functor.RightLinear.μᵣIso S.toFunctor ((B.toFunctor.obj m).obj n) e ≪≫
    S.toFunctor.mapIso (B.rightIso m n e)
  leftIso_naturality_left {c c'} f m n := by
    change f ⊵ₗ _ ≫ μₗ S.toFunctor c' _ ≫ S.toFunctor.map (B.leftIso c' m n).hom =
      (μₗ S.toFunctor c _ ≫ S.toFunctor.map (B.leftIso c m n).hom) ≫
        S.toFunctor.map ((B.toFunctor.map (f ⊵ₗ m)).app n)
    rw [μₗ_naturality_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      B.leftIso_naturality_left]
  leftIso_naturality_middle c {m m'} g n := by
    change c ⊴ₗ S.toFunctor.map ((B.toFunctor.map g).app n) ≫ μₗ S.toFunctor c _ ≫
        S.toFunctor.map (B.leftIso c m' n).hom =
      (μₗ S.toFunctor c _ ≫ S.toFunctor.map (B.leftIso c m n).hom) ≫
        S.toFunctor.map ((B.toFunctor.map (c ⊴ₗ g)).app n)
    rw [μₗ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      B.leftIso_naturality_middle]
  leftIso_naturality_right c m {n n'} h := by
    change c ⊴ₗ S.toFunctor.map ((B.toFunctor.obj m).map h) ≫ μₗ S.toFunctor c _ ≫
        S.toFunctor.map (B.leftIso c m n').hom =
      (μₗ S.toFunctor c _ ≫ S.toFunctor.map (B.leftIso c m n).hom) ≫
        S.toFunctor.map ((B.toFunctor.obj (c ⊙ₗ m)).map h)
    rw [μₗ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      B.leftIso_naturality_right]
  rightIso_naturality_left {m m'} g n e := by
    change S.toFunctor.map ((B.toFunctor.map g).app n) ⊵ᵣ e ≫ μᵣ S.toFunctor _ e ≫
        S.toFunctor.map (B.rightIso m' n e).hom =
      (μᵣ S.toFunctor _ e ≫ S.toFunctor.map (B.rightIso m n e).hom) ≫
        S.toFunctor.map ((B.toFunctor.map g).app (n ⊙ᵣ e))
    rw [μᵣ_naturality_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      B.rightIso_naturality_left]
  rightIso_naturality_middle m {n n'} h e := by
    change S.toFunctor.map ((B.toFunctor.obj m).map h) ⊵ᵣ e ≫ μᵣ S.toFunctor _ e ≫
        S.toFunctor.map (B.rightIso m n' e).hom =
      (μᵣ S.toFunctor _ e ≫ S.toFunctor.map (B.rightIso m n e).hom) ≫
        S.toFunctor.map ((B.toFunctor.obj m).map (h ⊵ᵣ e))
    rw [μᵣ_naturality_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      B.rightIso_naturality_middle]
  rightIso_naturality_right m n {e e'} f := by
    change S.toFunctor.obj _ ⊴ᵣ f ≫ μᵣ S.toFunctor _ e' ≫
        S.toFunctor.map (B.rightIso m n e').hom =
      (μᵣ S.toFunctor _ e ≫ S.toFunctor.map (B.rightIso m n e).hom) ≫
        S.toFunctor.map ((B.toFunctor.obj m).map (n ⊴ᵣ f))
    rw [μᵣ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      B.rightIso_naturality_right]
  leftIso_assoc c c' m n := by
    change (μₗ S.toFunctor (c ⊗ c') _ ≫ S.toFunctor.map (B.leftIso (c ⊗ c') m n).hom) ≫
        S.toFunctor.map ((B.toFunctor.map (αₗ c c' m).hom).app n) =
      (αₗ c c' _).hom ≫ c ⊴ₗ (μₗ S.toFunctor c' _ ≫ S.toFunctor.map (B.leftIso c' m n).hom) ≫
        μₗ S.toFunctor c _ ≫ S.toFunctor.map (B.leftIso c (c' ⊙ₗ m) n).hom
    rw [Category.assoc, ← Functor.map_comp, B.leftIso_assoc, Functor.map_comp,
      μₗ_associativity_assoc, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      μₗ_naturality_right_assoc, Functor.map_comp]
  leftIso_unit m n := by
    change (μₗ S.toFunctor (𝟙_ C) _ ≫ S.toFunctor.map (B.leftIso (𝟙_ C) m n).hom) ≫
        S.toFunctor.map ((B.toFunctor.map (λₗ m).hom).app n) = (λₗ _).hom
    rw [Category.assoc, ← Functor.map_comp, B.leftIso_unit, ← μₗ_unitality]
  rightIso_assoc m n e e' := by
    change (μᵣ S.toFunctor _ (e ⊗ e') ≫ S.toFunctor.map (B.rightIso m n (e ⊗ e')).hom) ≫
        S.toFunctor.map ((B.toFunctor.obj m).map (αᵣ n e e').hom) =
      (αᵣ _ e e').hom ≫ (μᵣ S.toFunctor _ e ≫ S.toFunctor.map (B.rightIso m n e).hom) ⊵ᵣ e' ≫
        μᵣ S.toFunctor _ e' ≫ S.toFunctor.map (B.rightIso m (n ⊙ᵣ e) e').hom
    rw [Category.assoc, ← Functor.map_comp, B.rightIso_assoc, Functor.map_comp,
      μᵣ_associativity_assoc, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      μᵣ_naturality_left_assoc, Functor.map_comp]
  rightIso_unit m n := by
    change (μᵣ S.toFunctor _ (𝟙_ E) ≫ S.toFunctor.map (B.rightIso m n (𝟙_ E)).hom) ≫
        S.toFunctor.map ((B.toFunctor.obj m).map (ρᵣ n).hom) = (ρᵣ _).hom
    rw [Category.assoc, ← Functor.map_comp, B.rightIso_unit, ← μᵣ_unitality]
  leftIso_balance c m d n := by
    change c ⊴ₗ S.toFunctor.map (B.balance m d n).hom ≫ μₗ S.toFunctor c _ ≫
        S.toFunctor.map (B.leftIso c m (d ⊙ₗ n)).hom =
      (μₗ S.toFunctor c _ ≫ S.toFunctor.map (B.leftIso c (m ⊙ᵣ d) n).hom) ≫
        S.toFunctor.map ((B.toFunctor.map (BimoduleCategory.middle k c m d).inv).app n) ≫
          S.toFunctor.map (B.balance (c ⊙ₗ m) d n).hom
    rw [μₗ_naturality_right_assoc, ← Functor.map_comp, B.leftIso_balance]
    simp
  rightIso_balance m d n e := by
    change S.toFunctor.map (B.balance m d n).hom ⊵ᵣ e ≫ μᵣ S.toFunctor _ e ≫
        S.toFunctor.map (B.rightIso m (d ⊙ₗ n) e).hom =
      (μᵣ S.toFunctor _ e ≫ S.toFunctor.map (B.rightIso (m ⊙ᵣ d) n e).hom) ≫
        S.toFunctor.map (B.balance m d (n ⊙ᵣ e)).hom ≫
          S.toFunctor.map ((B.toFunctor.obj m).map (BimoduleCategory.middle k d n e).inv)
    rw [μᵣ_naturality_left_assoc, ← Functor.map_comp, B.rightIso_balance]
    simp
  leftIso_rightIso c m n e := by
    change (μₗ S.toFunctor c _ ≫ S.toFunctor.map (B.leftIso c m n).hom) ⊵ᵣ e ≫
        μᵣ S.toFunctor _ e ≫ S.toFunctor.map (B.rightIso (c ⊙ₗ m) n e).hom =
      (BimoduleCategory.middle k c _ e).hom ≫
        c ⊴ₗ (μᵣ S.toFunctor _ e ≫ S.toFunctor.map (B.rightIso m n e).hom) ≫
          μₗ S.toFunctor c _ ≫ S.toFunctor.map (B.leftIso c m (n ⊙ᵣ e)).hom
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, μᵣ_naturality_left_assoc,
      ← Functor.map_comp, B.leftIso_rightIso, Functor.map_comp, Functor.map_comp,
      reassoc_of% S.μ_middle, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      μₗ_naturality_right_assoc]

/-- A balanced Deligne–Kelly product followed by an equivalence of bimodule categories is one. -/
theorem isBalancedDeligneKellyProduct_postcomp {B : BimoduleBalancedFunctor k C D E M N P}
    {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q] [BimoduleCategory k C E Q]
    (hB : B.toBalancedFunctor.IsBalancedDeligneKellyProduct) [IsLocallyPresentable.{v} Q]
    (S : BimoduleFunctor k C E P Q) [S.toFunctor.IsEquivalence] :
    (B.postcomp S).toBalancedFunctor.IsBalancedDeligneKellyProduct :=
  hB.postcompObj (G := ⟨S.toFunctor,
    ⟨S.rightExactLinear.additive, S.rightExactLinear.linear, inferInstance⟩⟩)

variable {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
  {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]
  {H : Z ⥤ DrinfeldCenter E} [H.Monoidal]
  {η : CenteredStructure k F G M} {η' : CenteredStructure k G H N}
  {θ : CenteredStructure k F H P} {θ' : CenteredStructure k F H Q}
  {B : BimoduleBalancedFunctor k C D E M N P} {S : BimoduleFunctor k C E P Q}

/-- Following by a centred bimodule functor carries centred structures. -/
theorem CarriesCentering.postcomp (h : B.CarriesCentering η η' θ) (hS : S.IsCentered θ θ') :
    (B.postcomp S).CarriesCentering η η' θ' := fun a m n ↦ by
  change (θ'.iso a _).hom ≫ μᵣ S.toFunctor _ (H.obj a).1 ≫
      S.toFunctor.map (B.rightIso m n (H.obj a).1).hom =
    (μₗ S.toFunctor (F.obj a).1 _ ≫ S.toFunctor.map (B.leftIso (F.obj a).1 m n).hom) ≫
      S.toFunctor.map ((B.toFunctor.map (η.iso a m).hom).app n) ≫
        S.toFunctor.map (B.balance m (G.obj a).1 n).hom ≫
          S.toFunctor.map ((B.toFunctor.obj m).map (η'.iso a n).hom)
  rw [← reassoc_of% hS a, ← Functor.map_comp, h a m n]
  simp

end BimoduleBalancedFunctor

/-- A quasi-inverse of a bimodule equivalence is right exact linear. -/
theorem BimoduleFunctor.isRightExactLinear_inv (S : BimoduleFunctor k C E P Q)
    [S.toFunctor.IsEquivalence] : IsRightExactLinear k S.toFunctor.inv := by
  obtain ⟨_, _, -⟩ := S.rightExactLinear
  have : S.toFunctor.asEquivalence.functor.Additive := ‹S.toFunctor.Additive›
  have : S.toFunctor.asEquivalence.functor.Linear k := ‹S.toFunctor.Linear k›
  exact ⟨inferInstanceAs S.toFunctor.asEquivalence.inverse.Additive,
    inferInstanceAs (S.toFunctor.asEquivalence.inverse.Linear k), inferInstance⟩

end Canon
