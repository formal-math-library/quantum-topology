import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Extending morphisms along the image of a triangle

Let `F` be a triangulated functor and `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` a distinguished triangle.

## Main results

* `SatakeTheory.Tori.eq_zero_of_map_comp_eq_zero`: morphisms out of `F Z` that kill `F Y` vanish when
  there are none out of `F X`;
* `SatakeTheory.Tori.map_comp_shift_eq_zero`, `SatakeTheory.Tori.exists_map_comp_eq`: a morphism out of
  `X` extends to `F Y` exactly when its obstruction vanishes;
* `SatakeTheory.Tori.hom_ext_map_sigma`: morphisms out of the image of a coproduct;
* `SatakeTheory.Tori.subsingleton_map_shift`: representing objects and shifts.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace SatakeTheory.Tori

/-- There is at most one morphism out of an object if there is out of an isomorphic one. -/
theorem subsingleton_hom_of_isIso {C : Type*} [Category* C] {A B X : C} (e : A ⟶ B)
    (_ : IsIso e) (H : Subsingleton (B ⟶ X)) : Subsingleton (A ⟶ X) :=
  ⟨fun a b => by
    rw [← cancel_epi (inv e)]
    exact H.allEq _ _⟩

/-- Morphisms out of the image of a coproduct are determined on the terms. -/
theorem hom_ext_map_sigma {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {J : Type u}
    [PreservesColimitsOfShape (Discrete J) F] {A : J → C} [HasCoproduct A] {X : D}
    {f g : F.obj (∐ A) ⟶ X} (h : ∀ j, F.map (Sigma.ι A j) ≫ f = F.map (Sigma.ι A j) ≫ g) :
    f = g :=
  (isColimitOfPreserves F (coproductIsCoproduct A)).hom_ext fun ⟨j⟩ => h j

section

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

/-- Morphisms out of a shift are morphisms into the opposite shift. -/
theorem subsingleton_shift_left {X Y : C} {a b : ℤ} (h : a + b = 0)
    (H : Subsingleton (X ⟶ Y⟦b⟧)) : Subsingleton (X⟦a⟧ ⟶ Y) :=
  ⟨fun f g => (shiftFunctor C b).map_injective (by
    rw [← cancel_epi ((shiftFunctorCompIsoId C a b h).inv.app X)]
    exact H.allEq _ _)⟩

/-- Morphisms into a shift are morphisms out of the opposite shift. -/
theorem subsingleton_shift_right {X Y : C} {a b : ℤ} (h : b + a = 0)
    (H : Subsingleton (X⟦a⟧ ⟶ Y)) : Subsingleton (X ⟶ Y⟦b⟧) :=
  ⟨fun f g => (shiftFunctor C a).map_injective (by
    rw [← cancel_mono ((shiftFunctorCompIsoId C b a h).hom.app Y)]
    exact H.allEq _ _)⟩

/-- A representing object of morphisms out of the values of a functor represents those to
shifts. -/
theorem subsingleton_map_shift (F : C ⥤ D) [F.CommShift ℤ] {E : C} {G : D} (b : F.obj E ⟶ G)
    (hb : ∀ N, Function.Surjective fun f : N ⟶ E => F.map f ≫ b) {N : C} {m : ℤ}
    (H : Subsingleton (N ⟶ E⟦m⟧)) : Subsingleton (F.obj N ⟶ G⟦m⟧) := by
  have h₁ : Subsingleton (N⟦-m⟧ ⟶ E) := subsingleton_shift_left (neg_add_cancel m) H
  have h₂ : Subsingleton (F.obj (N⟦-m⟧) ⟶ G) := ⟨fun f g => by
    obtain ⟨f', rfl⟩ := hb _ f
    obtain ⟨g', rfl⟩ := hb _ g
    rw [h₁.allEq f' g']⟩
  exact subsingleton_shift_right (add_neg_cancel m)
    (subsingleton_hom_of_isIso ((F.commShiftIso (-m)).inv.app N) inferInstance h₂)

end

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  {X Y Z G : C} {f : X ⟶ Y} {g : Y ⟶ Z} {d : Z ⟶ X⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f g d ∈ distTriang C)

include hT

/-- A morphism out of the image of the third object vanishes once its composite does and there are
no morphisms out of the first. -/
theorem eq_zero_of_map_comp_eq_zero {a b : ℤ} (hab : a + 1 = b)
    (H : Subsingleton (F.obj X ⟶ F.obj (G⟦a⟧))) (x : F.obj Z ⟶ F.obj (G⟦b⟧))
    (hx : F.map g ≫ x = 0) : x = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : (F.obj X)⟦(1 : ℤ)⟧ ⟶ F.obj (G⟦b⟧),
      x = (F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app X) ≫ y :=
    Triangle.yoneda_exact₃ _ (F.map_distinguished _ hT) x hx
  let e : F.obj (G⟦b⟧) ≅ (F.obj (G⟦a⟧))⟦(1 : ℤ)⟧ :=
    F.mapIso ((shiftFunctorAdd' C a 1 b hab).app G) ≪≫ (F.commShiftIso (1 : ℤ)).app (G⟦a⟧)
  obtain ⟨y', hy'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (y ≫ e.hom)
  have h0 : y = 0 := by
    rw [← cancel_mono e.hom, ← hy', zero_comp, H.allEq y' 0, Functor.map_zero]
  rw [hy, h0, comp_zero]

/-- A morphism out of the image of the second object that kills the first factors through the
third. -/
theorem exists_eq_map_comp {A : D} (x : F.obj Y ⟶ A) (hx : F.map f ≫ x = 0) :
    ∃ y : F.obj Z ⟶ A, x = F.map g ≫ y :=
  Triangle.yoneda_exact₂ _ (F.map_distinguished _ hT) x hx

/-- The obstruction to an extension vanishes where there is one. -/
theorem map_comp_shift_eq_zero (b : X ⟶ G) (φ : F.obj Y ⟶ F.obj G) (hφ : F.map f ≫ φ = F.map b) :
    F.map (d ≫ b⟦(1 : ℤ)⟧' ) = 0 := by
  have h := comp_distTriang_mor_zero₃₁ _ hT
  rw [← cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app G), zero_comp, Functor.map_comp,
    Category.assoc, Functor.commShiftIso_hom_naturality, ← hφ, Functor.map_comp,
    ← Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp_assoc]
  exact (congrArg (fun e => F.map e ≫ _) h).trans ((congrArg (· ≫ _) (F.map_zero _ _)).trans
    zero_comp)

/-- A morphism out of the first object extends to the second when its obstruction vanishes. -/
theorem exists_map_comp_eq (b : X ⟶ G) (hb : F.map (d ≫ b⟦(1 : ℤ)⟧' ) = 0) :
    ∃ φ : F.obj Y ⟶ F.obj G, F.map f ≫ φ = F.map b := by
  have h0 : (F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app X) ≫ (F.map b)⟦(1 : ℤ)⟧' = 0 := by
    rw [Category.assoc, ← Functor.commShiftIso_hom_naturality, ← Functor.map_comp_assoc, hb,
      zero_comp]
  obtain ⟨x, hx⟩ : ∃ x : (F.obj Y)⟦(1 : ℤ)⟧ ⟶ (F.obj G)⟦(1 : ℤ)⟧,
      (F.map b)⟦(1 : ℤ)⟧' = (-(F.map f)⟦(1 : ℤ)⟧' ) ≫ x :=
    Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (F.map_distinguished _ hT)) _ h0
  obtain ⟨ψ, rfl⟩ := (shiftFunctor D (1 : ℤ)).map_surjective x
  refine ⟨-ψ, (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
  rw [hx, Preadditive.comp_neg, Functor.map_neg, Functor.map_comp, Preadditive.neg_comp]

end SatakeTheory.Tori
