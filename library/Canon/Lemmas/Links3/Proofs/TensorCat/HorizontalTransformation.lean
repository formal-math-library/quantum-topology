import Canon.Bridge.Proofs.TensorCat.TC.Composite

/-!
# Horizontal composites of bimodule transformations

For composites of finite bimodule categories, diagrams of bimodule functors and transformations are
induced, as in `TensorCat.SubThreeCat.IsInducedDiagram`, exactly when their functors are horizontal
composites and their transformations are so too, as in
`Canon.BimoduleFunctor.HorizontalComposite.IsHorizontalTransformation`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace Published3.Links.HorizontalTransformation

universe w

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : Composite M N P} {c' : Composite M' N' P'} {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : P ⟶ P'}

/-- The comparison isomorphisms of a horizontal composite of bimodule functors. -/
def comparison
    (h : Canon.BimoduleFunctor.HorizontalComposite c.toOther c'.toOther (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H)) (m : M.carrier) (n : N.carrier) :
    H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) :=
  h.iso m n

/-- The comparison isomorphisms of a horizontal composite of bimodule functors exhibit it as induced
on composites. -/
theorem isInducedIso
    (h : Canon.BimoduleFunctor.HorizontalComposite c.toOther c'.toOther (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H)) :
    c.IsInducedIso c' F G H (comparison h) := by
  refine ⟨fun {m m' n n'} f g ↦ ?_, fun m b n ↦ ?_, fun a m n ↦ ?_, fun m n d ↦ ?_⟩
  · have h₁ : H.toFunctor.map ((c.functor.functor.map f).app n) ≫ (comparison h m' n).hom =
        (comparison h m n).hom ≫
          (c'.functor.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) :=
      h.naturality_left f n
    have h₂ : H.toFunctor.map ((c.functor.functor.obj m').map g) ≫ (comparison h m' n').hom =
        (comparison h m' n).hom ≫
          (c'.functor.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g) :=
      h.naturality_right m' g
    rw [Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁]
  · have hb : H.toFunctor.map (c.functor.balancing m b n).hom ≫ (comparison h m (b ⊙ₗ n)).hom =
        (comparison h (m ⊙ᵣ b) n).hom ≫
          (c'.functor.functor.map (δᵣ F.toFunctor m b)).app (G.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toFunctor.obj m) b (G.toFunctor.obj n)).hom ≫
              (c'.functor.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor b n) :=
      h.balance m b n
    rw [reassoc_of% hb, ← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ]
    simp
  · have hl : μₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
        H.toFunctor.map (μₗ (c.functor.functor.flip.obj n) a m) ≫ (comparison h (a ⊙ₗ m) n).hom =
      a ⊴ₗ (comparison h m n).hom ≫
        μₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫
          (c'.functor.functor.map (μₗ F.toFunctor a m)).app (G.toFunctor.obj n) :=
      h.leftAction a m n
    calc _ = H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
            (a ⊴ₗ (comparison h m n).hom ≫
              μₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫
              (c'.functor.functor.map (μₗ F.toFunctor a m)).app (G.toFunctor.obj n)) ≫
            (c'.functor.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
              δₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) := by
          simp only [Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
            Functor.LeftLinear.μₗ_comp_δₗ]
          simp
      _ = _ := by
          rw [← hl]
          simp only [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc,
            ← Functor.map_comp_assoc]
          simp
  · have hr : μᵣ H.toFunctor ((c.functor.functor.obj m).obj n) d ≫
        H.toFunctor.map (μᵣ (c.functor.functor.obj m) n d) ≫ (comparison h m (n ⊙ᵣ d)).hom =
      (comparison h m n).hom ⊵ᵣ d ≫
        μᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) d ≫
          (c'.functor.functor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n d) :=
      h.rightAction m n d
    calc _ = H.toFunctor.map (δᵣ (c.functor.functor.obj m) n d) ≫
          δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) d ≫
            ((comparison h m n).hom ⊵ᵣ d ≫
              μᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) d ≫
              (c'.functor.functor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n d)) ≫
            (c'.functor.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n d) ≫
              δᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) d := by
          simp only [Category.assoc, ← Functor.map_comp_assoc, Functor.RightLinear.μᵣ_comp_δᵣ]
          simp
      _ = _ := by
          rw [← hr]
          simp only [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc,
            ← Functor.map_comp_assoc]
          simp

/-- A transformation is a horizontal composite of two others exactly when it is induced by them
through the same comparison isomorphisms. -/
theorem isHorizontalTransformation_iff
    (h : Canon.BimoduleFunctor.HorizontalComposite c.toOther c'.toOther (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H))
    (h₁ : Canon.BimoduleFunctor.HorizontalComposite c.toOther c'.toOther (toOtherFunctor F₁)
      (toOtherFunctor G₁) (toOtherFunctor H₁)) (α : F ⟶ F₁) (β : G ⟶ G₁) (γ : H ⟶ H₁) :
    h.IsHorizontalTransformation h₁ (toOtherTransformation α) (toOtherTransformation β)
        (toOtherTransformation γ) ↔
      SubThreeCat.IsInducedTransformation c c' (comparison h) (comparison h₁) α β γ :=
  ⟨fun e ↦ ⟨isInducedIso h, isInducedIso h₁, e⟩, fun e ↦ e.2.2⟩

/-- A diagram of bimodule functors and transformations is induced by two others exactly when its
functors are horizontal composites of theirs, in such a way that its transformations are horizontal
composites of theirs. -/
theorem isInducedDiagram_iff {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M')) (Φ₂ : J ⥤ (N ⟶ N'))
    (Φ₃ : J ⥤ (P ⟶ P')) :
    SubThreeCat.IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ ↔
      ∃ h : ∀ j, Canon.BimoduleFunctor.HorizontalComposite c.toOther c'.toOther
          (toOtherFunctor (Φ₁.obj j)) (toOtherFunctor (Φ₂.obj j)) (toOtherFunctor (Φ₃.obj j)),
        ∀ {i j : J} (s : i ⟶ j), (h i).IsHorizontalTransformation (h j)
          (toOtherTransformation (Φ₁.map s)) (toOtherTransformation (Φ₂.map s))
          (toOtherTransformation (Φ₃.map s)) :=
  ⟨fun ⟨e, he⟩ ↦ ⟨fun j ↦ c.toHorizontalComposite c' (e j) (he (𝟙 j)).1, fun s ↦ (he s).2.2⟩,
    fun ⟨h, hh⟩ ↦ ⟨fun j ↦ comparison (h j), fun s ↦
      (isHorizontalTransformation_iff _ _ _ _ _).1 (hh s)⟩⟩

end Published3.Links.HorizontalTransformation

end
