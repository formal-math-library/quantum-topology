import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear

/-!
# Pulling back a balanced functor along a pair of linear functors

A balanced functor out of `M'` and `N'`, composed with a right linear functor `M ⥤ M'` and a left
linear functor `N ⥤ N'`, is balanced on `M` and `N`; if it is compatible with outer actions and
the two functors are bimodule functors, so is the composite.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

variable {k : Type w} [CommRing k]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]
  {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction D M']
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  {N' : Type u₅} [Category.{v₅} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction D N']
  {P : Type u₆} [Category.{v₆} P] [Preadditive P] [Linear k P]

namespace BalancedFunctor

/-- The balanced functor `(m, n) ↦ B (F m) (G n)`. -/
def pullback (B : BalancedFunctor k D M' N' P) (F : M ⥤ M') [F.RightLinear D] (G : N ⥤ N')
    [G.LeftLinear D] (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) :
    BalancedFunctor k D M N P where
  toFunctor := F ⋙ B.toFunctor ⋙ (Functor.whiskeringLeft N N' P).obj G
  rightExactLinear_left m := hG.comp (B.rightExactLinear_left (F.obj m))
  rightExactLinear_right n := hF.comp (B.rightExactLinear_right (G.obj n))
  balance m c n :=
    (B.toFunctor.mapIso (Functor.RightLinear.μᵣIso F m c).symm).app (G.obj n) ≪≫
      B.balance (F.obj m) c (G.obj n) ≪≫
        (B.toFunctor.obj (F.obj m)).mapIso (Functor.LeftLinear.μₗIso G c n)
  balance_naturality_left {m m'} f c n := by
    change (B.toFunctor.map (F.map (f ⊵ᵣ c))).app _ ≫ (B.toFunctor.map (δᵣ F m' c)).app _ ≫ _ ≫
        (B.toFunctor.obj _).map (μₗ G c n) =
      ((B.toFunctor.map (δᵣ F m c)).app _ ≫ _ ≫ (B.toFunctor.obj _).map (μₗ G c n)) ≫
        (B.toFunctor.map (F.map f)).app _
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, δᵣ_naturality_left, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% (B.balance_naturality_left (F.map f) c (G.obj n))]
    simp
  balance_naturality_middle m {c c'} g n := by
    change (B.toFunctor.map (F.map (m ⊴ᵣ g))).app _ ≫ (B.toFunctor.map (δᵣ F m c')).app _ ≫ _ ≫
        (B.toFunctor.obj _).map (μₗ G c' n) =
      ((B.toFunctor.map (δᵣ F m c)).app _ ≫ _ ≫ (B.toFunctor.obj _).map (μₗ G c n)) ≫
        (B.toFunctor.obj _).map (G.map (g ⊵ₗ n))
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, δᵣ_naturality_right, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% (B.balance_naturality_middle (F.obj m) g (G.obj n))]
    simp [← Functor.map_comp]
  balance_naturality_right m c {n n'} h := by
    change (B.toFunctor.obj _).map (G.map h) ≫ (B.toFunctor.map (δᵣ F m c)).app _ ≫ _ ≫
        (B.toFunctor.obj _).map (μₗ G c n') =
      ((B.toFunctor.map (δᵣ F m c)).app _ ≫ _ ≫ (B.toFunctor.obj _).map (μₗ G c n)) ≫
        (B.toFunctor.obj _).map (G.map (c ⊴ₗ h))
    rw [NatTrans.naturality_assoc,
      reassoc_of% (B.balance_naturality_right (F.obj m) c (G.map h))]
    simp [← Functor.map_comp]
  pentagon m c c' n := by
    change ((B.toFunctor.map (δᵣ F m (c ⊗ c'))).app _ ≫ _ ≫
          (B.toFunctor.obj _).map (μₗ G (c ⊗ c') n)) ≫ (B.toFunctor.obj _).map (G.map _) =
      (B.toFunctor.map (F.map _)).app _ ≫
        ((B.toFunctor.map (δᵣ F (m ⊙ᵣ c) c')).app _ ≫ _ ≫
          (B.toFunctor.obj _).map (μₗ G c' n)) ≫
        (B.toFunctor.map (δᵣ F m c)).app _ ≫ _ ≫ (B.toFunctor.obj _).map (μₗ G c (c' ⊙ₗ n))
    simp only [Category.assoc, ← Functor.map_comp, μₗ_associativity]
    rw [Functor.map_comp (B.toFunctor.obj (F.obj m)), reassoc_of% (B.pentagon (F.obj m) c c'),
      Functor.map_comp (B.toFunctor.obj (F.obj m)), NatTrans.naturality_assoc,
      ← reassoc_of% (B.balance_naturality_right (F.obj m) c (μₗ G c' n)),
      ← reassoc_of% (B.balance_naturality_left (δᵣ F m c) c' (G.obj n))]
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, δᵣ_associativity]
  triangle m n := by
    change ((B.toFunctor.map (δᵣ F m (𝟙_ D))).app _ ≫ _ ≫
          (B.toFunctor.obj _).map (μₗ G (𝟙_ D) n)) ≫ (B.toFunctor.obj _).map (G.map _) =
      (B.toFunctor.map (F.map _)).app _
    simp only [Category.assoc, ← Functor.map_comp, ← μₗ_unitality]
    rw [B.triangle, ← NatTrans.comp_app, ← Functor.map_comp, δᵣ_unitality_hom]

end BalancedFunctor

section Bimodule

variable [Preadditive D] [Linear k D]
  {C : Type u₇} [Category.{v₇} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {E : Type u₈} [Category.{v₈} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  [MonoidalLeftAction C M] [BimoduleCategory k C D M]
  [MonoidalLeftAction C M'] [BimoduleCategory k C D M']
  [MonoidalRightAction E N] [BimoduleCategory k D E N]
  [MonoidalRightAction E N'] [BimoduleCategory k D E N']
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]

/-- The balanced functor `(m, n) ↦ B (F m) (G n)` of bimodule functors `F` and `G`, with its
comparisons for the outer actions. -/
def BimoduleBalancedFunctor.pullback (B : BimoduleBalancedFunctor k C D E M' N' P)
    (F : BimoduleFunctor k C D M M') (G : BimoduleFunctor k D E N N') :
    BimoduleBalancedFunctor k C D E M N P where
  toBalancedFunctor :=
    B.toBalancedFunctor.pullback F.toFunctor G.toFunctor F.rightExactLinear G.rightExactLinear
  leftIso c m n :=
    B.leftIso c (F.toFunctor.obj m) (G.toFunctor.obj n) ≪≫
      (B.toFunctor.mapIso (Functor.LeftLinear.μₗIso F.toFunctor c m)).app (G.toFunctor.obj n)
  rightIso m n e :=
    B.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) e ≪≫
      (B.toFunctor.obj (F.toFunctor.obj m)).mapIso (Functor.RightLinear.μᵣIso G.toFunctor n e)
  leftIso_naturality_left {c c'} f m n := by
    change f ⊵ₗ _ ≫ (B.leftIso c' _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c' m)).app _ =
      ((B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c m)).app _) ≫
        (B.toFunctor.map (F.toFunctor.map (f ⊵ₗ m))).app _
    rw [reassoc_of% (B.leftIso_naturality_left f), Category.assoc, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, μₗ_naturality_left]
  leftIso_naturality_middle c {m m'} g n := by
    change c ⊴ₗ (B.toFunctor.map (F.toFunctor.map g)).app _ ≫ (B.leftIso c _ _).hom ≫
        (B.toFunctor.map (μₗ F.toFunctor c m')).app _ =
      ((B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c m)).app _) ≫
        (B.toFunctor.map (F.toFunctor.map (c ⊴ₗ g))).app _
    rw [reassoc_of% (B.leftIso_naturality_middle c), Category.assoc, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, μₗ_naturality_right]
  leftIso_naturality_right c m {n n'} h := by
    change c ⊴ₗ (B.toFunctor.obj _).map (G.toFunctor.map h) ≫ (B.leftIso c _ _).hom ≫
        (B.toFunctor.map (μₗ F.toFunctor c m)).app _ =
      ((B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c m)).app _) ≫
        (B.toFunctor.obj _).map (G.toFunctor.map h)
    rw [reassoc_of% (B.leftIso_naturality_right c), NatTrans.naturality, Category.assoc]
  rightIso_naturality_left {m m'} g n e := by
    change (B.toFunctor.map (F.toFunctor.map g)).app _ ⊵ᵣ e ≫ (B.rightIso _ _ e).hom ≫
        (B.toFunctor.obj _).map (μᵣ G.toFunctor n e) =
      ((B.rightIso _ _ e).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n e)) ≫
        (B.toFunctor.map (F.toFunctor.map g)).app _
    rw [reassoc_of% B.rightIso_naturality_left, Category.assoc, NatTrans.naturality]
  rightIso_naturality_middle m {n n'} h e := by
    change (B.toFunctor.obj _).map (G.toFunctor.map h) ⊵ᵣ e ≫ (B.rightIso _ _ e).hom ≫
        (B.toFunctor.obj _).map (μᵣ G.toFunctor n' e) =
      ((B.rightIso _ _ e).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n e)) ≫
        (B.toFunctor.obj _).map (G.toFunctor.map (h ⊵ᵣ e))
    rw [reassoc_of% B.rightIso_naturality_middle, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, μᵣ_naturality_left]
  rightIso_naturality_right m n {e e'} f := by
    change _ ⊴ᵣ f ≫ (B.rightIso _ _ e').hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n e') =
      ((B.rightIso _ _ e).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n e)) ≫
        (B.toFunctor.obj _).map (G.toFunctor.map (n ⊴ᵣ f))
    rw [reassoc_of% (B.rightIso_naturality_right (F.toFunctor.obj m) (G.toFunctor.obj n) f),
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, μᵣ_naturality_right]
  leftIso_assoc c c' m n := by
    change ((B.leftIso _ _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor (c ⊗ c') m)).app _) ≫
        (B.toFunctor.map (F.toFunctor.map _)).app _ =
      (αₗ c c' _).hom ≫ c ⊴ₗ ((B.leftIso c' _ _).hom ≫
          (B.toFunctor.map (μₗ F.toFunctor c' m)).app _) ≫
        (B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c (c' ⊙ₗ m))).app _
    rw [Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, μₗ_associativity]
    simp only [Functor.map_comp, NatTrans.comp_app, reassoc_of% B.leftIso_assoc,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      reassoc_of% B.leftIso_naturality_middle]
  leftIso_unit m n := by
    change ((B.leftIso _ _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor (𝟙_ C) m)).app _) ≫
        (B.toFunctor.map (F.toFunctor.map _)).app _ = _
    rw [Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← μₗ_unitality, B.leftIso_unit]
    rfl
  rightIso_assoc m n e e' := by
    change ((B.rightIso _ _ _).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n (e ⊗ e'))) ≫
        (B.toFunctor.obj _).map (G.toFunctor.map _) =
      (αᵣ _ e e').hom ≫ ((B.rightIso _ _ e).hom ≫
          (B.toFunctor.obj _).map (μᵣ G.toFunctor n e)) ⊵ᵣ e' ≫
        (B.rightIso _ _ e').hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor (n ⊙ᵣ e) e')
    rw [Category.assoc, ← Functor.map_comp, μᵣ_associativity]
    simp only [Functor.map_comp, reassoc_of% B.rightIso_assoc,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      reassoc_of% B.rightIso_naturality_middle]
  rightIso_unit m n := by
    change ((B.rightIso _ _ _).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n (𝟙_ E))) ≫
        (B.toFunctor.obj _).map (G.toFunctor.map _) = _
    rw [Category.assoc, ← Functor.map_comp, ← μᵣ_unitality, B.rightIso_unit]
    rfl
  leftIso_balance c m d n := by
    have hF : δᵣ F.toFunctor (c ⊙ₗ m) d =
        F.toFunctor.map (BimoduleCategory.middle k c m d).hom ≫
          δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d ≫
            (BimoduleCategory.middle k c (F.toFunctor.obj m) d).inv ≫
              μₗ F.toFunctor c m ⊵ᵣ d := by
      rw [← cancel_epi (μᵣ F.toFunctor (c ⊙ₗ m) d),
        ← cancel_epi (μₗ F.toFunctor c m ⊵ᵣ d), reassoc_of% (F.μ_middle c m d)]
      simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
    change c ⊴ₗ ((B.toFunctor.map (δᵣ F.toFunctor m d)).app _ ≫ (B.balance _ d _).hom ≫
          (B.toFunctor.obj _).map (μₗ G.toFunctor d n)) ≫
        (B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c m)).app _ =
      ((B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c (m ⊙ᵣ d))).app _) ≫
        (B.toFunctor.map (F.toFunctor.map (BimoduleCategory.middle k c m d).inv)).app _ ≫
          (B.toFunctor.map (δᵣ F.toFunctor (c ⊙ₗ m) d)).app _ ≫ (B.balance _ d _).hom ≫
            (B.toFunctor.obj _).map (μₗ G.toFunctor d n)
    rw [hF]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      reassoc_of% B.leftIso_naturality_right, reassoc_of% B.leftIso_balance,
      reassoc_of% B.leftIso_naturality_middle, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    simp [← reassoc_of% B.balance_naturality_left, NatTrans.naturality]
  rightIso_balance m d n e := by
    change ((B.toFunctor.map (δᵣ F.toFunctor m d)).app _ ≫ (B.balance _ d _).hom ≫
          (B.toFunctor.obj _).map (μₗ G.toFunctor d n)) ⊵ᵣ e ≫
        (B.rightIso _ _ e).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor (d ⊙ₗ n) e) =
      ((B.rightIso _ _ e).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n e)) ≫
        ((B.toFunctor.map (δᵣ F.toFunctor m d)).app _ ≫ (B.balance _ d _).hom ≫
          (B.toFunctor.obj _).map (μₗ G.toFunctor d (n ⊙ᵣ e))) ≫
        (B.toFunctor.obj _).map (G.toFunctor.map (BimoduleCategory.middle k d n e).inv)
    have hG : μₗ G.toFunctor d n ⊵ᵣ e ≫ μᵣ G.toFunctor (d ⊙ₗ n) e =
        (BimoduleCategory.middle k d (G.toFunctor.obj n) e).hom ≫
          d ⊴ₗ μᵣ G.toFunctor n e ≫ μₗ G.toFunctor d (n ⊙ᵣ e) ≫
            G.toFunctor.map (BimoduleCategory.middle k d n e).inv := by
      rw [← reassoc_of% (G.μ_middle d n e)]
      simp [← Functor.map_comp]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      reassoc_of% B.rightIso_naturality_middle, reassoc_of% B.rightIso_balance,
      reassoc_of% B.rightIso_naturality_left]
    rw [NatTrans.naturality_assoc, reassoc_of% (B.balance_naturality_right (F.toFunctor.obj m))]
    simp only [← Functor.map_comp]
    rw [hG]
    simp
  leftIso_rightIso c m n e := by
    change ((B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c m)).app _) ⊵ᵣ e ≫
        (B.rightIso _ _ e).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n e) =
      (BimoduleCategory.middle k c _ e).hom ≫
        c ⊴ₗ ((B.rightIso _ _ e).hom ≫ (B.toFunctor.obj _).map (μᵣ G.toFunctor n e)) ≫
          (B.leftIso c _ _).hom ≫ (B.toFunctor.map (μₗ F.toFunctor c m)).app _
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, reassoc_of% B.rightIso_naturality_left,
      reassoc_of% B.leftIso_naturality_right, ← reassoc_of% B.leftIso_rightIso]
    rw [NatTrans.naturality]

end Bimodule

end Canon
