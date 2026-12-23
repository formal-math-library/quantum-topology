import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Where a transformation consists of universal arrows

Let `F : B ⥤ D` and `G : B ⥤ C` be exact functors of triangulated categories, `Φ : C ⥤ D` an
additive functor and `τ : F ⟶ G ⋙ Φ` a natural transformation, in no given relation with the
shifts.  By the five lemma the objects `X` of `B` at all shifts of which `τ` is a universal arrow
to `Φ` form a triangulated subcategory, closed under the coproducts that `F` and `G` preserve.  No
other arrow to `Φ` has to be universal, and `Φ` needs no left adjoint.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.universalSources`: these objects.
* `SatakeTheory.CoarseFunctor.isTriangulated_universalSources` and
  `SatakeTheory.CoarseFunctor.isClosedUnderColimitsOfShape_universalSources`: the closure properties.
-/

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace SatakeTheory.CoarseFunctor

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] {F : B ⥤ D} {G : B ⥤ C}
  {Φ : C ⥤ D} (τ : F ⟶ G ⋙ Φ)

/-- Isomorphic objects are alike for the universality of a transformation. -/
theorem isUniversalArrowTo_app_of_iso {X Y : B} (e : X ≅ Y) (h : Φ.IsUniversalArrowTo (τ.app X)) :
    Φ.IsUniversalArrowTo (τ.app Y) := by
  have hn : τ.app Y = F.map e.inv ≫ τ.app X ≫ Φ.map (G.map e.hom) := by
    have := τ.naturality e.hom
    dsimp only [Functor.comp_obj, Functor.comp_map] at this
    rw [← this, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp]
  rw [hn, Functor.IsUniversalArrowTo.precomp_iff, Functor.IsUniversalArrowTo.postcomp_iff]
  exact h

/-- A transformation is universal at a coproduct, in the source, of objects at which it is. -/
theorem isUniversalArrowTo_app_of_isColimit {J : Type*} [Category* J] {K : J ⥤ B} {c : Cocone K}
    (hc : IsColimit c) [PreservesColimit K F] [PreservesColimit K G]
    (h : ∀ j, Φ.IsUniversalArrowTo (τ.app (K.obj j))) : Φ.IsUniversalArrowTo (τ.app c.pt) := by
  have hF := isColimitOfPreserves F hc
  have hG := isColimitOfPreserves G hc
  have hn (j : J) : F.map (c.ι.app j) ≫ τ.app c.pt = τ.app (K.obj j) ≫ Φ.map (G.map (c.ι.app j)) :=
    τ.naturality (c.ι.app j)
  refine fun W => ⟨fun φ ψ e => hG.hom_ext fun j => (h j W).1 ?_, fun g => ?_⟩
  · dsimp only at e
    simp only [Functor.mapCocone_ι_app, Functor.map_comp, ← Category.assoc, ← hn]
    rw [Category.assoc, e, Category.assoc]
  · choose a ha using fun j => (h j W).2 (F.map (c.ι.app j) ≫ g)
    dsimp only at ha
    have hnat {i j : J} (f : i ⟶ j) : G.map (K.map f) ≫ a j = a i := (h i W).1 (by
      have := τ.naturality (K.map f)
      dsimp only [Functor.comp_obj, Functor.comp_map] at this
      dsimp only
      rw [Φ.map_comp, ← Category.assoc, ← this, Category.assoc, ha, ha, ← F.map_comp_assoc, c.w])
    let s : Cocone (K ⋙ G) := ⟨W, { app := a, naturality := fun i j f => by simpa using hnat f }⟩
    refine ⟨hG.desc s, hF.hom_ext fun j => ?_⟩
    have hs : G.map (c.ι.app j) ≫ hG.desc s = a j := hG.fac s j
    dsimp only [Functor.mapCocone_ι_app]
    rw [← Category.assoc, hn, Category.assoc, ← Φ.map_comp, hs, ha]

variable [HasShift B ℤ]

/-- The objects at all shifts of which a transformation is a universal arrow. -/
def universalSources : ObjectProperty B :=
  fun X => ∀ n : ℤ, Φ.IsUniversalArrowTo (τ.app (X⟦n⟧))

instance : (universalSources τ).IsClosedUnderIsomorphisms where
  of_iso e h n := isUniversalArrowTo_app_of_iso τ ((shiftFunctor B n).mapIso e) (h n)

/-- The objects at all shifts of which a transformation is universal are closed under the colimits
of a shape which both functors preserve. -/
theorem isClosedUnderColimitsOfShape_universalSources (J : Type*) [Category* J]
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    (universalSources τ).IsClosedUnderColimitsOfShape J :=
  ⟨fun _ ⟨p⟩ n => isUniversalArrowTo_app_of_isColimit τ
    (isColimitOfPreserves (shiftFunctor B n) p.isColimit) fun j => p.prop_diag_obj j n⟩

variable [Preadditive B] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ]
  [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated] [Φ.Additive]

/-- **The five lemma for universal arrows.** -/
theorem isUniversalArrowTo_app_obj₂ {T : Triangle B} (hT : T ∈ distTriang B)
    (h₀ : Φ.IsUniversalArrowTo (τ.app (T.obj₃⟦(-1 : ℤ)⟧)))
    (h₁ : Φ.IsUniversalArrowTo (τ.app T.obj₁)) (h₃ : Φ.IsUniversalArrowTo (τ.app T.obj₃))
    (h₄ : Φ.IsUniversalArrowTo (τ.app (T.obj₁⟦(1 : ℤ)⟧))) :
    Φ.IsUniversalArrowTo (τ.app T.obj₂) := by
  have hn {X Y : B} (f : X ⟶ Y) : F.map f ≫ τ.app Y = τ.app X ≫ Φ.map (G.map f) := τ.naturality f
  have hF {S : Triangle B} (hS : S ∈ distTriang B) {Z : D} (g : F.obj S.obj₂ ⟶ Z)
      (hg : F.map S.mor₁ ≫ g = 0) : ∃ a : F.obj S.obj₃ ⟶ Z, g = F.map S.mor₂ ≫ a :=
    Triangle.yoneda_exact₂ _ (F.map_distinguished S hS) g hg
  have hG {S : Triangle B} (hS : S ∈ distTriang B) {Z : C} (g : G.obj S.obj₂ ⟶ Z)
      (hg : G.map S.mor₁ ≫ g = 0) : ∃ a : G.obj S.obj₃ ⟶ Z, g = G.map S.mor₂ ≫ a :=
    Triangle.yoneda_exact₂ _ (G.map_distinguished S hS) g hg
  let m : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
  have hm : m ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT)
  have hF' {Z : D} (g : F.obj T.obj₃ ⟶ Z) (hg : F.map T.mor₂ ≫ g = 0) :
      ∃ a : F.obj (T.obj₁⟦(1 : ℤ)⟧) ⟶ Z, g = F.map T.mor₃ ≫ a :=
    hF (rot_of_distTriang _ hT) g hg
  have hG' {Z : C} (g : G.obj T.obj₁ ⟶ Z) (hg : G.map m ≫ g = 0) :
      ∃ a : G.obj T.obj₂ ⟶ Z, g = G.map T.mor₁ ≫ a :=
    hG (inv_rot_of_distTriang _ hT) g hg
  intro W
  constructor
  · suffices h : ∀ φ : G.obj T.obj₂ ⟶ W, τ.app T.obj₂ ≫ Φ.map φ = 0 → φ = 0 by
      intro φ ψ e
      refine sub_eq_zero.1 (h _ ?_)
      rw [Φ.map_sub, Preadditive.comp_sub]
      exact sub_eq_zero.2 e
    intro φ hφ
    obtain ⟨a, rfl⟩ := hG hT φ ((h₁ W).1 (by
      dsimp only
      rw [Φ.map_comp, ← Category.assoc, ← hn, Category.assoc, hφ, comp_zero, Φ.map_zero,
        comp_zero]))
    obtain ⟨b, hb⟩ := hF' (τ.app T.obj₃ ≫ Φ.map a) (by
      rw [← Category.assoc, hn, Category.assoc, ← Φ.map_comp, hφ])
    obtain ⟨b, rfl⟩ := (h₄ W).2 b
    have hab : a = G.map T.mor₃ ≫ b := (h₃ W).1 (by
      dsimp only
      rw [Φ.map_comp, ← Category.assoc, ← hn, Category.assoc, hb])
    rw [hab, ← G.map_comp_assoc, comp_distTriang_mor_zero₂₃ _ hT, G.map_zero, zero_comp]
  · intro g
    obtain ⟨a, ha⟩ := (h₁ W).2 (F.map T.mor₁ ≫ g)
    dsimp only at ha
    obtain ⟨b, rfl⟩ := hG' a ((h₀ W).1 (by
      dsimp only
      rw [Φ.map_comp, ← Category.assoc, ← hn, Category.assoc, ha, ← F.map_comp_assoc, hm,
        F.map_zero, zero_comp, Φ.map_zero, comp_zero]))
    obtain ⟨c, hc⟩ := hF hT (g - τ.app T.obj₂ ≫ Φ.map b) (by
      rw [Preadditive.comp_sub, ← ha, ← Category.assoc, hn, Category.assoc, ← Φ.map_comp, sub_self])
    obtain ⟨c, rfl⟩ := (h₃ W).2 c
    refine ⟨b + G.map T.mor₂ ≫ c, ?_⟩
    dsimp only at hc ⊢
    rw [Φ.map_add, Preadditive.comp_add, Φ.map_comp, ← Category.assoc, ← hn, Category.assoc, ← hc,
      add_sub_cancel]

/-- The objects at all shifts of which a transformation is universal form a triangulated
subcategory. -/
instance isTriangulated_universalSources : (universalSources τ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero B, fun n W =>
    have h := (shiftFunctor B n).map_isZero (isZero_zero B)
    ⟨fun φ ψ _ => (G.map_isZero h).eq_of_src _ _, fun g => ⟨0, (F.map_isZero h).eq_of_src _ _⟩⟩⟩
  isStableUnderShiftBy m :=
    { le_shift := fun X h n =>
        isUniversalArrowTo_app_of_iso τ ((shiftFunctorAdd B m n).app X) (h (m + n)) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    have hS := Triangle.shift_distinguished T hT n
    refine isUniversalArrowTo_app_obj₂ τ hS ?_ (h₁ n) (h₃ n) ?_
    · exact isUniversalArrowTo_app_of_iso τ ((shiftFunctorAdd B n (-1)).app _) (h₃ _)
    · exact isUniversalArrowTo_app_of_iso τ ((shiftFunctorAdd B n 1).app _) (h₁ _)

end SatakeTheory.CoarseFunctor
