import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.CategoryTheory.Triangulated.KilledGeneration
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Where a map of homological functors is invertible

The objects at whose shifts a map of homological functors is invertible form a thick subcategory. So
the cones of a scalar on the objects of a triangle lie there if two of them do.

## Main results

* `CategoryTheory.NatTrans.isTriangulated_shiftInvertible_of_isHomological`
* `SatakeTheory.MainEquivalence.isIso_app_of_triangle`: the cones of a scalar.
-/

namespace CategoryTheory.NatTrans

open Limits Pretriangulated ZeroObject

variable {C A : Type*} [Category* C] [Category* A] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Abelian A] {F G : C ⥤ A}
  [F.IsHomological] [G.IsHomological] (τ : F ⟶ G)

/-- **The five lemma** for a map of homological functors. -/
theorem isIso_app_obj₂_of_isHomological {T : Triangle C} (hT : T ∈ distTriang C)
    (h₀ : IsIso (τ.app (T.obj₃⟦(-1 : ℤ)⟧))) (h₁ : IsIso (τ.app T.obj₁))
    (h₃ : IsIso (τ.app T.obj₃)) (h₄ : IsIso (τ.app (T.obj₁⟦(1 : ℤ)⟧))) :
    IsIso (τ.app T.obj₂) := by
  let R : ComposableArrows C 4 := .mk₄ T.invRotate.mor₁ T.mor₁ T.mor₂ T.mor₃
  have h (H : C ⥤ A) [H.IsHomological] : ComposableArrows.Exact (n := 4) (R ⋙ H) := by
    have h1 := H.map_distinguished_exact _ (inv_rot_of_distTriang _ hT)
    have h2 := H.map_distinguished_exact _ hT
    have h3 := H.map_distinguished_exact _ (rot_of_distTriang _ hT)
    have h4 := ((shortComplexOfDistTriangle _ (rot_of_distTriang _ hT)).map H).zero
    refine ComposableArrows.exact_of_δ₀ h1.exact_toComposableArrows (ComposableArrows.exact_of_δ₀
      h2.exact_toComposableArrows (ComposableArrows.exact₂_mk _ h4 h3))
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (h F) (h G) (Functor.whiskerLeft R τ)
    (by exact (inferInstance : Epi (τ.app (T.obj₃⟦(-1 : ℤ)⟧)))) h₁ h₃
    (by exact (inferInstance : Mono (τ.app (T.obj₁⟦(1 : ℤ)⟧))))

/-- The objects all of whose shifts are inverted form a triangulated subcategory. -/
instance isTriangulated_shiftInvertible_of_isHomological : τ.shiftInvertible.IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n =>
    ⟨0, (F.map_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))).eq_of_src _ _,
      (G.map_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))).eq_of_src _ _⟩⟩
  isStableUnderShiftBy m :=
    { le_shift := fun X h n =>
        (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C m n).app X)).1 (h (m + n)) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    have hS := Triangle.shift_distinguished T hT n
    refine τ.isIso_app_obj₂_of_isHomological hS ?_ (h₁ n) (h₃ n) ?_
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C n (-1)).app _)).1 (h₃ _)
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C n 1).app _)).1 (h₁ _)

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Abelian A] [F.IsHomological] [G.IsHomological] in
/-- The objects all of whose shifts are inverted are closed under retracts. -/
instance isStableUnderRetracts_shiftInvertible : τ.shiftInvertible.IsStableUnderRetracts where
  of_retract r h n := MorphismProperty.of_retract (P := .isomorphisms A)
    (retractArrowApp τ (r.map (shiftFunctor C n))) (h n)

end CategoryTheory.NatTrans

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts]

/-- An object that is zero in the quotient by a thick subcategory lies in it. -/
theorem prop_of_isZero_map {X : C} (h : IsZero (Q.trW.Q.obj X)) : Q X := by
  obtain ⟨Y, s, hs, e⟩ := (MorphismProperty.map_eq_iff_postcomp Q.trW.Q Q.trW (𝟙 X) 0).1
    (h.eq_of_src _ _)
  rw [Category.id_comp, zero_comp] at e
  subst e
  exact Q.prop_of_trW_zero hs

/-- A cone of a map that is invertible in the quotient by a thick subcategory lies in it. -/
theorem prop_obj₃_of_isIso_map {T : Triangle C} (hT : T ∈ distTriang C)
    (h : IsIso (Q.trW.Q.map T.mor₁)) : Q T.obj₃ :=
  Q.prop_of_isZero_map ((Triangle.isZero₃_iff_isIso₁ _ (Q.trW.Q.map_distinguished T hT)).2 h)

end CategoryTheory.ObjectProperty

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated

variable {R C : Type*} [CommRing R] [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear R C]
  [∀ n : ℤ, (shiftFunctor C n).Linear R]

/-- A scalar as an endomorphism of a triangle. -/
def smulTriangle (t : R) (T : Triangle C) : T ⟶ T :=
  Triangle.homMk _ _ (t • 𝟙 _) (t • 𝟙 _) (t • 𝟙 _) (by simp) (by simp) (by simp)

/-- **The cones of a scalar** on the objects of a triangle lie in a thick subcategory if two of them
do. -/
theorem prop_cone_smul_of_triangle [IsTriangulated C] (Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsStableUnderRetracts] (t : R) {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {d : Z ⟶ X⟦(1 : ℤ)⟧} (h : Triangle.mk f g d ∈ distTriang C) {x : X ⟶ X'}
    {x' : X' ⟶ X⟦(1 : ℤ)⟧} (hX : Triangle.mk (t • 𝟙 X) x x' ∈ distTriang C) {y : Y ⟶ Y'}
    {y' : Y' ⟶ Y⟦(1 : ℤ)⟧} (hY : Triangle.mk (t • 𝟙 Y) y y' ∈ distTriang C) {z : Z ⟶ Z'}
    {z' : Z' ⟶ Z⟦(1 : ℤ)⟧} (hZ : Triangle.mk (t • 𝟙 Z) z z' ∈ distTriang C)
    (hX' : Q X') (hY' : Q Y') : Q Z' := by
  refine Q.prop_obj₃_of_isIso_map hZ ?_
  exact isIso₃_of_isIso₁₂ (Q.trW.Q.mapTriangle.map (smulTriangle t _))
    (Q.trW.Q.map_distinguished _ h) (Q.trW.Q.map_distinguished _ h)
    (Localization.inverts Q.trW.Q Q.trW _ (ObjectProperty.trW.mk Q hX hX'))
    (Localization.inverts Q.trW.Q Q.trW _ (ObjectProperty.trW.mk Q hY hY'))

variable {A : Type*} [Category* A] [Abelian A] {G F : C ⥤ A} [G.IsHomological] [F.IsHomological]

/-- **The cones of a scalar** on the objects of a triangle: a map of homological functors is
invertible at the shifts of the third one if it is so at those of the others. -/
theorem isIso_app_of_triangle [IsTriangulated C] (u : G ⟶ F) (t : R) {X Y Z X' Y' Z' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {d : Z ⟶ X⟦(1 : ℤ)⟧} (h : Triangle.mk f g d ∈ distTriang C)
    {x : X ⟶ X'} {x' : X' ⟶ X⟦(1 : ℤ)⟧} (hX : Triangle.mk (t • 𝟙 X) x x' ∈ distTriang C)
    {y : Y ⟶ Y'} {y' : Y' ⟶ Y⟦(1 : ℤ)⟧} (hY : Triangle.mk (t • 𝟙 Y) y y' ∈ distTriang C)
    {z : Z ⟶ Z'} {z' : Z' ⟶ Z⟦(1 : ℤ)⟧} (hZ : Triangle.mk (t • 𝟙 Z) z z' ∈ distTriang C)
    (hX' : ∀ i : ℤ, IsIso (u.app (X'⟦i⟧))) (hY' : ∀ i : ℤ, IsIso (u.app (Y'⟦i⟧))) (i : ℤ) :
    IsIso (u.app (Z'⟦i⟧)) :=
  prop_cone_smul_of_triangle u.shiftInvertible t h hX hY hZ hX' hY' i

end SatakeTheory.MainEquivalence
