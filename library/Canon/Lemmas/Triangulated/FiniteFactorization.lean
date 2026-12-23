import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Coproducts of distinguished triangles and finite factorisation

A coproduct of distinguished triangles is distinguished.  As a consequence, if maps from the
shifts of an object `V` into the coproducts of two families factor through finite partial
coproducts, the same holds for every family of extensions of the one family by the other.

## Main results

* `CategoryTheory.Pretriangulated.exists_distinguished_sigma`: coproducts of triangles.
* `CategoryTheory.Pretriangulated.exists_sigmaRestrict_of_triangles`: closure under extensions.
-/

universe w v u

namespace CategoryTheory.Pretriangulated

open Category Limits Preadditive

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {J : Type w} [HasCoproductsOfShape J C]

/-- The coproduct of a family of distinguished triangles is distinguished, with a connecting
map which is the connecting map of the `j`-th triangle on the `j`-th summand. -/
theorem exists_distinguished_sigma (T : J → Triangle C) (hT : ∀ j, T j ∈ distTriang C) :
    ∃ h : (∐ fun j => (T j).obj₃) ⟶ (∐ fun j => (T j).obj₁)⟦(1 : ℤ)⟧,
      (∀ j, Sigma.ι (fun j => (T j).obj₃) j ≫ h =
        (T j).mor₃ ≫ (Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' ) ∧
      Triangle.mk (Limits.Sigma.map fun j => (T j).mor₁)
        (Limits.Sigma.map fun j => (T j).mor₂) h ∈ distTriang C := by
  obtain ⟨Z, g, δ, hT'⟩ := distinguished_cocone_triangle (Limits.Sigma.map fun j => (T j).mor₁)
  have hφ : ∀ j, ∃ c : (T j).obj₃ ⟶ Z,
      (T j).mor₂ ≫ c = Sigma.ι (fun j => (T j).obj₂) j ≫ g ∧
      (T j).mor₃ ≫ (Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' = c ≫ δ := fun j =>
    complete_distinguished_triangle_morphism (T j) _ (hT j) hT' _
      (Sigma.ι (fun j => (T j).obj₂) j) (by simp [Limits.Sigma.map, Triangle.mk])
  choose c hc₂ hc₃ using hφ
  let c' : (∐ fun j => (T j).obj₃) ⟶ Z := Sigma.desc c
  have hshift₁ := isColimitCofanMkObjOfIsColimit (shiftFunctor C (1 : ℤ)) _ _
    (coproductIsCoproduct fun j => (T j).obj₁)
  have hshift₂ := isColimitCofanMkObjOfIsColimit (shiftFunctor C (1 : ℤ)) _ _
    (coproductIsCoproduct fun j => (T j).obj₂)
  have hc' : Limits.Sigma.map (fun j => (T j).mor₂) ≫ c' = g :=
    Sigma.hom_ext _ _ fun j => by simp [c', hc₂]
  have : IsIso c' := by
    have key : ∀ (A : C), Function.Bijective fun b : Z ⟶ A => c' ≫ b := by
      intro A
      refine ⟨(injective_iff_map_eq_zero (Preadditive.leftComp A c')).2 fun b hb => ?_, fun a => ?_⟩
      · replace hb : c' ≫ b = 0 := hb
        have h₁ : g ≫ b = 0 := by rw [← hc', assoc, hb, comp_zero]
        obtain ⟨d, hd⟩ : ∃ d : (∐ fun j => (T j).obj₁)⟦(1 : ℤ)⟧ ⟶ A, b = δ ≫ d :=
          Triangle.yoneda_exact₃ _ hT' b h₁
        have h₂ : ∀ j, ∃ e : (T j).obj₂⟦(1 : ℤ)⟧ ⟶ A,
            (Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ d = (T j).mor₁⟦(1 : ℤ)⟧' ≫ e := by
          intro j
          obtain ⟨e, he⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (hT j))
            ((Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ d) (by
              change (T j).mor₃ ≫ (Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ d = 0
              rw [reassoc_of% (hc₃ j), ← hd,
                show c j = Sigma.ι (fun j => (T j).obj₃) j ≫ c' from (Sigma.ι_desc c j).symm,
                assoc, hb, comp_zero])
          exact ⟨-e, he.trans ((neg_comp _ _).trans (comp_neg _ _).symm)⟩
        choose e he using h₂
        obtain ⟨e', he'⟩ : ∃ e' : (∐ fun j => (T j).obj₂)⟦(1 : ℤ)⟧ ⟶ A,
            ∀ j, (Sigma.ι (fun j => (T j).obj₂) j)⟦(1 : ℤ)⟧' ≫ e' = e j :=
          ⟨Cofan.IsColimit.desc hshift₂ e, fun j => Cofan.IsColimit.fac hshift₂ e j⟩
        have h₃ : d = (Limits.Sigma.map fun j => (T j).mor₁)⟦(1 : ℤ)⟧' ≫ e' := by
          refine Cofan.IsColimit.hom_ext hshift₁ _ _ fun j => ?_
          change (Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ d =
            (Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ _
          rw [he j, ← he' j, ← assoc, ← Functor.map_comp, ← assoc, ← Functor.map_comp]
          simp
        have h₄ : δ ≫ (Limits.Sigma.map fun j => (T j).mor₁)⟦(1 : ℤ)⟧' = 0 :=
          comp_distTriang_mor_zero₃₁ _ hT'
        rw [hd, h₃, reassoc_of% h₄, zero_comp]
      · have h₁ : (Limits.Sigma.map fun j => (T j).mor₁) ≫
            (Limits.Sigma.map fun j => (T j).mor₂) ≫ a = 0 :=
          Sigma.hom_ext _ _ fun j => by
            simp [reassoc_of% (comp_distTriang_mor_zero₁₂ _ (hT j))]
        obtain ⟨b, hb⟩ : ∃ b : Z ⟶ A, (Limits.Sigma.map fun j => (T j).mor₂) ≫ a = g ≫ b :=
          Triangle.yoneda_exact₂ _ hT' _ h₁
        have h₂ : ∀ j, ∃ d : (T j).obj₁⟦(1 : ℤ)⟧ ⟶ A,
            Sigma.ι (fun j => (T j).obj₃) j ≫ (a - c' ≫ b) = (T j).mor₃ ≫ d := fun j =>
          Triangle.yoneda_exact₃ _ (hT j) _ (by
            have := Sigma.ι (fun j => (T j).obj₂) j ≫= hb
            simp only [Sigma.ι_map_assoc] at this
            simp [c', reassoc_of% (hc₂ j), this])
        choose d hd using h₂
        obtain ⟨d', hd'⟩ : ∃ d' : (∐ fun j => (T j).obj₁)⟦(1 : ℤ)⟧ ⟶ A,
            ∀ j, (Sigma.ι (fun j => (T j).obj₁) j)⟦(1 : ℤ)⟧' ≫ d' = d j :=
          ⟨Cofan.IsColimit.desc hshift₁ d, fun j => Cofan.IsColimit.fac hshift₁ d j⟩
        refine ⟨b + δ ≫ d', ?_⟩
        refine Sigma.hom_ext _ _ fun j => ?_
        have := hd j
        rw [comp_sub, sub_eq_iff_eq_add, ← hd' j, reassoc_of% (hc₃ j)] at this
        rw [this]
        simp [c', add_comm]
    obtain ⟨i, hi : c' ≫ i = 𝟙 _⟩ := (key _).2 (𝟙 _)
    exact ⟨i, hi, (key Z).1 (by simp [reassoc_of% hi])⟩
  refine ⟨c' ≫ δ, fun j => by simp [c', hc₃], ?_⟩
  exact isomorphic_distinguished _ hT' _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (@asIso _ _ _ _ c' this)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (hc'.trans (Category.id_comp _).symm)
      ((congrArg ((c' ≫ δ) ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans (Category.comp_id _)))

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
open Triangulated.CompactThick in
/-- The restriction to finitely many summands commutes with a map of coproducts. -/
theorem sigmaRestrict_comp_map {Y Z : J → C} (φ : ∀ j, Y j ⟶ Z j) (s : Finset J) :
    sigmaRestrict Y s ≫ Limits.Sigma.map φ = Limits.Sigma.map φ ≫ sigmaRestrict Z s := by
  refine Sigma.hom_ext _ _ fun j => ?_
  rw [Sigma.ι_map_assoc]
  by_cases h : j ∈ s
  · rw [reassoc_of% ι_sigmaRestrict_of_mem Y h, Sigma.ι_map, ι_sigmaRestrict_of_mem Z h]
  · rw [reassoc_of% ι_sigmaRestrict_of_notMem Y h, zero_comp, ι_sigmaRestrict_of_notMem Z h,
      comp_zero]

open Triangulated.CompactThick in
/-- If maps from `V` into the coproducts of the first and of the third objects of a family of
triangles are fixed by finite restrictions, so are those into the coproduct of the second. -/
theorem exists_sigmaRestrict_of_triangles (V : C) (T : J → Triangle C)
    (hT : ∀ j, T j ∈ distTriang C)
    (h₁ : ∀ f : V ⟶ ∐ fun j => (T j).obj₁, ∃ s, f ≫ sigmaRestrict _ s = f)
    (h₃ : ∀ f : V ⟶ ∐ fun j => (T j).obj₃, ∃ s, f ≫ sigmaRestrict _ s = f)
    (f : V ⟶ ∐ fun j => (T j).obj₂) : ∃ s, f ≫ sigmaRestrict _ s = f := by
  classical
  obtain ⟨h, -, hσ⟩ := exists_distinguished_sigma T hT
  obtain ⟨s, hs⟩ := h₃ (f ≫ Limits.Sigma.map fun j => (T j).mor₂)
  obtain ⟨a, ha⟩ : ∃ a : V ⟶ ∐ fun j => (T j).obj₁,
      f - f ≫ sigmaRestrict _ s = a ≫ Limits.Sigma.map fun j => (T j).mor₁ :=
    Triangle.coyoneda_exact₂ _ hσ (f - f ≫ sigmaRestrict _ s) (by
      change (f - f ≫ sigmaRestrict _ s) ≫ (Limits.Sigma.map fun j => (T j).mor₂) = 0
      rw [sub_comp, assoc, sigmaRestrict_comp_map, ← assoc, hs, sub_self])
  obtain ⟨t, ht⟩ := h₁ a
  refine ⟨s ∪ t, ?_⟩
  have hs' : (f ≫ sigmaRestrict _ s) ≫ sigmaRestrict _ (s ∪ t) = f ≫ sigmaRestrict _ s :=
    comp_sigmaRestrict_mono _ Finset.subset_union_left <| by
      rw [assoc, show sigmaRestrict (fun j => (T j).obj₂) s ≫ sigmaRestrict _ s = sigmaRestrict _ s
        from comp_sigmaRestrict_mono _ subset_rfl (Sigma.hom_ext _ _ fun j => by
          by_cases hj : j ∈ s
          · rw [← assoc, ι_sigmaRestrict_of_mem _ hj, ι_sigmaRestrict_of_mem _ hj]
          · rw [← assoc, ι_sigmaRestrict_of_notMem _ hj, zero_comp])]
  rw [show f = f ≫ sigmaRestrict _ s + a ≫ Limits.Sigma.map fun j => (T j).mor₁ by
    rw [← ha, add_sub_cancel], add_comp, hs', assoc, ← sigmaRestrict_comp_map, ← assoc,
    comp_sigmaRestrict_mono _ Finset.subset_union_right ht]

end CategoryTheory.Pretriangulated
