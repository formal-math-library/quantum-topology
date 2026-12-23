import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Universal arrows to a class of objects, by triangles

Let `P` be a class of objects of a pretriangulated category, stable under shifts. The first term of
a distinguished triangle has no arrows to objects of `P` if and only if arrows from the second term
to these objects factor uniquely over the third one. So such triangles are carried along
equivalences of categories, whether or not these keep triangles.

## Main results

* `CategoryTheory.Pretriangulated.leftOrthogonal_obj₁_iff`
* `CategoryTheory.Pretriangulated.exists_triangle_of_equivalence`
-/

open CategoryTheory Limits

namespace CategoryTheory.Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Universal arrows by triangles**. -/
theorem leftOrthogonal_obj₁_iff {P : ObjectProperty C} [P.IsStableUnderShift ℤ] {T : Triangle C}
    (hT : T ∈ distTriang C) : P.leftOrthogonal T.obj₁ ↔
      ∀ Z, P Z → Function.Bijective fun l : T.obj₃ ⟶ Z => T.mor₂ ≫ l := by
  refine ⟨fun h Z hZ => ⟨fun l l' hl => sub_eq_zero.1 ?_, fun f => ?_⟩, fun h Z f hZ => ?_⟩
  · obtain ⟨m, hm⟩ := Triangle.yoneda_exact₃ T hT (l - l') (by
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact hl)
    rw [hm, P.leftOrthogonal.le_shift (1 : ℤ) _ h m hZ, comp_zero]
  · obtain ⟨l, hl⟩ := Triangle.yoneda_exact₂ T hT f (h _ hZ)
    exact ⟨l, hl.symm⟩
  · have h₀ : T.mor₃ ≫ f⟦(1 : ℤ)⟧' = 0 := (h _ (P.le_shift (1 : ℤ) _ hZ)).1 (by
      change T.mor₂ ≫ T.mor₃ ≫ f⟦(1 : ℤ)⟧' = T.mor₂ ≫ 0
      rw [comp_distTriang_mor_zero₂₃_assoc T hT, zero_comp, comp_zero])
    obtain ⟨l, hl⟩ : ∃ l : T.obj₂⟦(1 : ℤ)⟧ ⟶ Z⟦(1 : ℤ)⟧, f⟦(1 : ℤ)⟧' = (-T.mor₁⟦(1 : ℤ)⟧' ) ≫ l :=
      Triangle.yoneda_exact₂ _ (rot_of_distTriang _ (rot_of_distTriang T hT)) _ h₀
    obtain ⟨l, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective l
    obtain ⟨l, rfl⟩ := (h _ hZ).2 l
    refine (shiftFunctor C (1 : ℤ)).map_injective ?_
    rw [hl, Functor.map_zero, Preadditive.neg_comp, ← Functor.map_comp,
      comp_distTriang_mor_zero₁₂_assoc T hT, zero_comp, Functor.map_zero, neg_zero]

/-- **Triangles of universal arrows along an equivalence**. -/
theorem exists_triangle_of_equivalence (E : C ⥤ D) [E.IsEquivalence] {P : ObjectProperty C}
    [P.IsStableUnderShift ℤ] {Q : ObjectProperty D} [Q.IsStableUnderShift ℤ]
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ Z, P Z ↔ Q (E.obj Z)) {X : C} {Y Z : D}
    {f : Y ⟶ E.obj X} {g : E.obj X ⟶ Z} {δ : Z ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang D)
    (hY : Q.leftOrthogonal Y) (hZ : Q Z) :
    ∃ (A B : C) (f : A ⟶ X) (g : X ⟶ B) (δ : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ P B ∧ P.leftOrthogonal A := by
  let i := E.objObjPreimageIso Z
  obtain ⟨g', hg'⟩ := E.map_surjective (g ≫ i.inv)
  obtain ⟨A, f', δ', hT'⟩ := distinguished_cocone_triangle₁ g'
  suffices h' : ∀ W, P W → Function.Bijective fun l : E.objPreimage Z ⟶ W => g' ≫ l from
    ⟨A, _, f', g', δ', hT', (hPQ _).2 (Q.prop_of_iso i.symm hZ), (leftOrthogonal_obj₁_iff hT').2 h'⟩
  intro W hW
  have h : Function.Bijective fun l : Z ⟶ E.obj W => g ≫ l :=
    (leftOrthogonal_obj₁_iff hT).1 hY (E.obj W) ((hPQ W).1 hW)
  have hg (l : E.objPreimage Z ⟶ W) : E.map (g' ≫ l) = g ≫ i.inv ≫ E.map l := by
    rw [E.map_comp, hg', Category.assoc]
  refine ⟨fun l l' hl => E.map_injective ((cancel_epi i.inv).1 (h.1 ?_)), fun a => ?_⟩
  · exact (hg l).symm.trans ((congrArg E.map hl).trans (hg l'))
  · obtain ⟨m, hm⟩ := h.2 (E.map a)
    obtain ⟨b, hb⟩ := E.map_surjective (i.hom ≫ m)
    exact ⟨b, E.map_injective ((hg b).trans (by rw [hb, i.inv_hom_id_assoc]; exact hm))⟩

end CategoryTheory.Pretriangulated
