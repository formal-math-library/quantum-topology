import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Triangles that an exact functor sees

Three objects of a triangulated category are *in a triangle* if there is a distinguished triangle
`A ⟶ B ⟶ D ⟶ A⟦1⟧`.  An exact functor that sees all maps out of the objects in the kernel of another
exact functor sees whether three such objects are in a triangle.

## Main results

* `CategoryTheory.Pretriangulated.exists_distTriang_of_isos`
* `CategoryTheory.Pretriangulated.exists_distTriang_of_map`
-/

universe v v' v'' v''' u u' u'' u'''

namespace CategoryTheory.Pretriangulated

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Objects in a triangle may be replaced by isomorphic ones. -/
theorem exists_distTriang_of_isos {A B D A' B' D' : C} (a : A ≅ A') (b : B ≅ B') (d : D ≅ D')
    (h : ∃ (f : A ⟶ B) (g : B ⟶ D) (h : _), Triangle.mk f g h ∈ distTriang C) :
    ∃ (f : A' ⟶ B') (g : B' ⟶ D') (h : _), Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨f, g, h, hT⟩ := h
  exact ⟨a.inv ≫ f ≫ b.hom, b.inv ≫ g ≫ d.hom, d.inv ≫ h ≫ (shiftFunctor C 1).map a.hom,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ a.symm b.symm d.symm
      (show (a.inv ≫ f ≫ b.hom) ≫ b.inv = a.inv ≫ f by simp)
      (show (b.inv ≫ g ≫ d.hom) ≫ d.inv = b.inv ≫ g by simp)
      (show (d.inv ≫ h ≫ (shiftFunctor C 1).map a.hom) ≫ a.inv⟦(1 : ℤ)⟧' = d.inv ≫ h by
        simp [← Functor.map_comp]))⟩

variable {T : Type u'} [Category.{v'} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]

/-- **Triangles lift along an exact functor** that sees the maps out of the objects which another
exact functor kills. -/
theorem exists_distTriang_of_map (F : C ⥤ T) [F.CommShift ℤ] [F.IsTriangulated] (G : C ⥤ K)
    [G.CommShift ℤ] [G.IsTriangulated] (hF : ∀ {X : C} (Y : C), IsZero (G.obj X) →
      Function.Bijective (F.map : (X ⟶ Y) → _)) {A B D : C} (hA : IsZero (G.obj A))
    (hB : IsZero (G.obj B)) (hD : IsZero (G.obj D))
    (h : ∃ (f : F.obj A ⟶ F.obj B) (g : F.obj B ⟶ F.obj D) (h : _),
      Triangle.mk f g h ∈ distTriang T) :
    ∃ (f : A ⟶ B) (g : B ⟶ D) (h : _), Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨f, g, h, hT⟩ := h
  obtain ⟨f, rfl⟩ := (hF B hA).2 f
  obtain ⟨Z, g', h', hT'⟩ := distinguished_cocone_triangle f
  have hZ : IsZero (G.obj Z) :=
    Triangle.isZero₃_of_isZero₁₂ _ (G.map_distinguished _ hT') hA hB
  let e : F.obj Z ≅ F.obj D := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _
    (F.map_distinguished _ hT') hT (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨p, hp⟩ := (hF D hZ).2 e.hom
  obtain ⟨q, hq⟩ := (hF Z hD).2 e.inv
  exact exists_distTriang_of_isos (Iso.refl _) (Iso.refl _)
    ⟨p, q, (hF Z hZ).1 (by simp [hp, hq]), (hF D hD).1 (by simp [hp, hq])⟩ ⟨f, g', h', hT'⟩

variable {C' : Type u'''} [Category.{v'''} C'] [Preadditive C'] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']

/-- **Triangles pass from one category to another** if exact functors to a third one take their
objects to isomorphic ones, and the functor on the second category sees the maps out of the objects
which another exact functor kills. -/
theorem exists_distTriang_of_map_iso (F : C ⥤ T) [F.CommShift ℤ] [F.IsTriangulated] (G : C ⥤ K)
    [G.CommShift ℤ] [G.IsTriangulated] (F' : C' ⥤ T) [F'.CommShift ℤ] [F'.IsTriangulated]
    (hF : ∀ {X : C} (Y : C), IsZero (G.obj X) → Function.Bijective (F.map : (X ⟶ Y) → _))
    {A B D : C} (hA : IsZero (G.obj A)) (hB : IsZero (G.obj B)) (hD : IsZero (G.obj D))
    {A' B' D' : C'} (a : F.obj A ≅ F'.obj A') (b : F.obj B ≅ F'.obj B') (d : F.obj D ≅ F'.obj D')
    {n : ℤ} (h : ∃ (f : A'⟦n⟧ ⟶ B') (g : B' ⟶ D') (h : _), Triangle.mk f g h ∈ distTriang C') :
    ∃ (f : A⟦n⟧ ⟶ B) (g : B ⟶ D) (h : _), Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨f, g, h, hT⟩ := h
  exact exists_distTriang_of_map F G hF
    (((shiftFunctor K n).map_isZero hA).of_iso ((G.commShiftIso n).app A)) hB hD
    (exists_distTriang_of_isos ((F'.commShiftIso n).app A' ≪≫ (shiftFunctor T n).mapIso a.symm ≪≫
      ((F.commShiftIso n).app A).symm) b.symm d.symm ⟨_, _, _, F'.map_distinguished _ hT⟩)

end CategoryTheory.Pretriangulated
