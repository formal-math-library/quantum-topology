import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Triangles of direct summands

In a triangulated category where idempotents split, direct summands of the middle term of a
distinguished triangle are extensions of direct summands of the outer terms, if there are no maps
from the first term to the third one.

## Main results

* `WebsterWilliamson.exists_distinguished_retract`: the direct summands of the middle term.
* `WebsterWilliamson.nonempty_iso_of_retract`: a direct summand as the top cohomology of a cone.
* `WebsterWilliamson.isTriangulatedClosed₂_essImage`: extensions of values of a functor.
-/

open CategoryTheory Limits Pretriangulated

namespace WebsterWilliamson

variable {K : Type*} [Category* K] [HasZeroObject K] [HasShift K ℤ] [Preadditive K]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]

/-- A distinguished triangle with another first term. -/
theorem distinguished_of_iso₁ {X X' Y Z : K} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (h : Triangle.mk f g δ ∈ distTriang K) (e : X' ≅ X) :
    Triangle.mk (e.hom ≫ f) g (δ ≫ (shiftFunctor K 1).map e.inv) ∈ distTriang K :=
  isomorphic_distinguished _ h _ (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (show (δ ≫ (shiftFunctor K 1).map e.inv) ≫ e.hom⟦(1 : ℤ)⟧' = 𝟙 Z ≫ δ by
      simp [← Functor.map_comp]))

/-- Let a distinguished triangle have no maps from its first term and its shift to the third term,
in a category where idempotents split. Then a direct summand of the middle term is an extension of
direct summands of the outer terms. -/
theorem exists_distinguished_retract [IsIdempotentComplete K] {T : Triangle K}
    (hT : T ∈ distTriang K) (h : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (h' : ∀ f : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, f = 0) {X : K} (s : Retract X T.obj₂) :
    ∃ (A C : K) (f : A ⟶ X) (g : X ⟶ C) (δ : C ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang K ∧
      Nonempty (Retract A T.obj₁) ∧ Nonempty (Retract C T.obj₃) := by
  obtain ⟨c, hc⟩ := T.yoneda_exact₂ hT ((s.r ≫ s.i) ≫ T.mor₂) (by simpa using h _)
  have hc' : c ≫ c = c := by
    obtain ⟨d, hd⟩ := T.yoneda_exact₃ hT (c ≫ c - c) (by
      rw [Preadditive.comp_sub, ← reassoc_of% hc, ← hc]
      simp)
    rw [← sub_eq_zero, hd, h' d, comp_zero]
  obtain ⟨C, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split _ c hc'
  obtain ⟨g, hg⟩ : ∃ g, g = s.i ≫ T.mor₂ ≫ r := ⟨_, rfl⟩
  have h₁ : g ≫ i = s.i ≫ T.mor₂ := by simp [hg, hri, ← hc]
  have h₂ : T.mor₂ ≫ r = s.r ≫ g := by
    simpa [hg, ← hri, hir] using congr($hc ≫ r).symm
  obtain ⟨A, f, δ, hT'⟩ := distinguished_cocone_triangle₁ g
  obtain ⟨a, ha, ha'⟩ : ∃ a : A ⟶ T.obj₁, f ≫ s.i = a ≫ T.mor₁ ∧ δ ≫ a⟦(1 : ℤ)⟧' = i ≫ T.mor₃ :=
    complete_distinguished_triangle_morphism₁ _ _ hT' hT s.i i h₁
  obtain ⟨b, hb, hb'⟩ : ∃ b : T.obj₁ ⟶ A, T.mor₁ ≫ s.r = b ≫ f ∧ T.mor₃ ≫ b⟦(1 : ℤ)⟧' = r ≫ δ :=
    complete_distinguished_triangle_morphism₁ _ _ hT hT' s.r r h₂
  let φ : Triangle.mk f g δ ⟶ Triangle.mk f g δ := ⟨a ≫ b, 𝟙 X, 𝟙 C,
    show f ≫ 𝟙 X = (a ≫ b) ≫ f by simp [← hb, ← reassoc_of% ha],
    show g ≫ 𝟙 C = 𝟙 X ≫ g by simp,
    show δ ≫ (a ≫ b)⟦(1 : ℤ)⟧' = 𝟙 C ≫ δ by simp [reassoc_of% ha', hb', reassoc_of% hir]⟩
  have : IsIso (a ≫ b) := isIso₁_of_isIso₂₃ φ hT' hT' (IsIso.id _) (IsIso.id _)
  exact ⟨A, C, f, g, δ, hT', ⟨a, b ≫ inv (a ≫ b), by rw [← Category.assoc, IsIso.hom_inv_id]⟩,
    ⟨i, r, hir⟩⟩

/-- Let `X` be a direct summand of `V`, and let the complement be the image of a map `g`, up to an
isomorphism. Let `V'` be the top cohomology of the cone of `g`. Then `X` is isomorphic to `V'`. -/
theorem nonempty_iso_of_retract {X V M V' N : K} {g : V ⟶ V} {π : V ⟶ M} {d : M ⟶ V⟦(1 : ℤ)⟧}
    (h : Triangle.mk g π d ∈ distTriang K) {i : N ⟶ M} {p : M ⟶ V'} {δ : V' ⟶ N⟦(1 : ℤ)⟧}
    (h' : Triangle.mk i p δ ∈ distTriang K) (s : Retract X V) (hs : g ≫ s.r = 0) {z : V ⟶ V}
    (hz : z ≫ g = 𝟙 V - s.r ≫ s.i) (h₁ : ∀ f : N ⟶ V, f = 0) (h₂ : ∀ f : V⟦(1 : ℤ)⟧ ⟶ V', f = 0)
    (h₃ : ∀ f : N⟦(1 : ℤ)⟧ ⟶ V', f = 0) : Nonempty (X ≅ V') := by
  have hπ : g ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ h
  have hu : s.r ≫ s.i ≫ π ≫ p = π ≫ p := by
    have h := congr($hz ≫ π ≫ p)
    rw [Category.assoc, reassoc_of% hπ, zero_comp, comp_zero, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, eq_comm, sub_eq_zero] at h
    exact h.symm
  obtain ⟨r, hr⟩ : ∃ r : M ⟶ X, s.r = π ≫ r := Triangle.yoneda_exact₂ _ h s.r hs
  have hir : i ≫ r = 0 := by rw [← cancel_mono s.i, h₁ ((i ≫ r) ≫ s.i), zero_comp]
  obtain ⟨t, ht⟩ : ∃ t : V' ⟶ X, r = p ≫ t := Triangle.yoneda_exact₂ _ h' r hir
  refine ⟨⟨s.i ≫ π ≫ p, t, ?_, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, ← ht, ← hr, s.retract]
  · rw [← sub_eq_zero]
    obtain ⟨a, ha⟩ : ∃ a : V⟦(1 : ℤ)⟧ ⟶ V', p ≫ (t ≫ s.i ≫ π ≫ p - 𝟙 V') = d ≫ a :=
      Triangle.yoneda_exact₃ _ h _ (by
        change π ≫ p ≫ _ = 0
        rw [Preadditive.comp_sub, Preadditive.comp_sub, ← reassoc_of% ht, ← reassoc_of% hr, hu]
        simp)
    obtain ⟨b, hb⟩ : ∃ b : N⟦(1 : ℤ)⟧ ⟶ V', t ≫ s.i ≫ π ≫ p - 𝟙 V' = δ ≫ b :=
      Triangle.yoneda_exact₃ _ h' _ (ha.trans ((congrArg (d ≫ ·) (h₂ a)).trans comp_zero))
    rw [hb, h₃ b, comp_zero]

/-- Let the maps between values of a triangulated functor come from maps, up to scalars. Then the
extensions of values are values. -/
theorem isTriangulatedClosed₂_essImage {A C D : Type*} [Ring A] [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category* D] [Preadditive D] [Linear A D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated]
    (hF : ∀ {X Y : C} (f : F.obj X ⟶ F.obj Y), ∃ (a : Aˣ) (g : X ⟶ Y), a • f = F.map g) :
    F.essImage.IsTriangulatedClosed₂ := by
  refine .mk' fun T hT ⟨L₁, ⟨e₁⟩⟩ ⟨L₃, ⟨e₃⟩⟩ ↦ ?_
  obtain ⟨a, g, hg⟩ := hF (e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦1⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app L₁)
  obtain ⟨L, i, p, hL⟩ := distinguished_cocone_triangle₂ g
  let e : T.obj₃ ≅ F.obj L₃ := ⟨a⁻¹ • e₃.inv, a • e₃.hom, by simp, by simp⟩
  have h : T.mor₃ ≫ e₁.inv⟦1⟧' = e.hom ≫ F.map g ≫ (F.commShiftIso (1 : ℤ)).hom.app L₁ := by
    simp [← hg, e]
  obtain ⟨b, hb, hb'⟩ := complete_distinguished_triangle_morphism₂ _ _ hT
    (F.map_distinguished _ hL) e₁.inv e.hom h
  have : IsIso b := isIso₂_of_isIso₁₃ (Triangle.homMk _ _ _ _ _ hb hb' h) hT
    (F.map_distinguished _ hL) e₁.isIso_inv e.isIso_hom
  exact ⟨L, ⟨(asIso b).symm⟩⟩

end WebsterWilliamson
