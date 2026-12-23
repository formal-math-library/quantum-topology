import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.RingTheory.Idempotents

/-!
# Direct summands of distinguished triangles

Let `F` be an additive functor from a triangulated category to an idempotent complete category with
a shift. If commutative squares between the images of distinguished triangles extend to morphisms of
triangles, and each map is a direct summand of a map in the image of `F`, then the direct summands
of the images of distinguished triangles have the properties of distinguished triangles.

## Main definitions and results

* `CategoryTheory.Functor.IsRetractTriangle`: the direct summands of the images of distinguished
  triangles.
* `CategoryTheory.Functor.exists_isRetractTriangle`: a map is part of such a triangle.
* `CategoryTheory.Functor.IsRetractTriangle.extends`: commutative squares extend to morphisms.
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory

namespace Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- Commutative squares extend to morphisms of triangles. -/
def Extends (T T' : Triangle C) : Prop :=
  ∀ (a : T.obj₁ ⟶ T'.obj₁) (b : T.obj₂ ⟶ T'.obj₂), T.mor₁ ≫ b = a ≫ T'.mor₁ →
    ∃ f : T ⟶ T', f.hom₁ = a ∧ f.hom₂ = b

theorem Extends.of_retract {T T' U V : Triangle C} (h : U.Extends V) (r : Retract T U)
    (s : Retract T' V) : T.Extends T' := fun a b hab ↦ by
  obtain ⟨f, h₁, h₂⟩ := h (r.r.hom₁ ≫ a ≫ s.i.hom₁) (r.r.hom₂ ≫ b ≫ s.i.hom₂) <| by
    rw [reassoc_of% r.r.comm₁, reassoc_of% hab, s.i.comm₁, Category.assoc, Category.assoc]
  have hr₁ : r.i.hom₁ ≫ r.r.hom₁ = 𝟙 _ := congrArg (·.hom₁) r.retract
  have hr₂ : r.i.hom₂ ≫ r.r.hom₂ = 𝟙 _ := congrArg (·.hom₂) r.retract
  have hs₁ : s.i.hom₁ ≫ s.r.hom₁ = 𝟙 _ := congrArg (·.hom₁) s.retract
  have hs₂ : s.i.hom₂ ≫ s.r.hom₂ = 𝟙 _ := congrArg (·.hom₂) s.retract
  refine ⟨r.i ≫ f ≫ s.r, ?_, ?_⟩
  · rw [comp_hom₁, comp_hom₁, h₁, Category.assoc, Category.assoc, hs₁, Category.comp_id,
      reassoc_of% hr₁]
  · rw [comp_hom₂, comp_hom₂, h₂, Category.assoc, Category.assoc, hs₂, Category.comp_id,
      reassoc_of% hr₂]

theorem Extends.map {D : Type*} [Category* D] [HasShift D ℤ] {T T' : Triangle C}
    (h : T.Extends T') (F : C ⥤ D) [F.CommShift ℤ] [F.Full] [F.Faithful] :
    (F.mapTriangle.obj T).Extends (F.mapTriangle.obj T') := fun a b hab ↦ by
  obtain ⟨a, rfl⟩ := F.map_surjective a
  obtain ⟨b, rfl⟩ := F.map_surjective b
  obtain ⟨f, rfl, rfl⟩ := h a b (F.map_injective
    ((F.map_comp _ _).trans (hab.trans (F.map_comp _ _).symm)))
  exact ⟨F.mapTriangle.map f, rfl, rfl⟩

/-- A direct summand of the first map of a triangle is the first map of a direct summand, if
commutative squares extend to endomorphisms of the triangle, and two of these differ by an
endomorphism with square zero. -/
theorem Extends.exists_retract [Preadditive C] [IsIdempotentComplete C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] {U : Triangle C} (h : U.Extends U)
    (hU : ∀ f : U ⟶ U, f.hom₁ = 0 → f.hom₂ = 0 → f ≫ f = 0) {X Y : C} (f : X ⟶ Y)
    (r : RetractArrow f U.mor₁) :
    ∃ (Z : C) (v : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧), Nonempty (Retract (.mk f v w) U) := by
  obtain ⟨i₁, i₂, r₁, r₂, hi, hr, h₁, h₂⟩ : ∃ (i₁ : X ⟶ U.obj₁) (i₂ : Y ⟶ U.obj₂)
      (r₁ : U.obj₁ ⟶ X) (r₂ : U.obj₂ ⟶ Y), f ≫ i₂ = i₁ ≫ U.mor₁ ∧ U.mor₁ ≫ r₂ = r₁ ≫ f ∧
      i₁ ≫ r₁ = 𝟙 X ∧ i₂ ≫ r₂ = 𝟙 Y :=
    ⟨r.i.left, r.i.right, r.r.left, r.r.right, r.i_w.symm, r.r_w.symm, r.retract_left,
      r.retract_right⟩
  -- the projection extends to an idempotent endomorphism of the triangle
  let F : End U →+* End U.obj₁ × End U.obj₂ :=
    { toFun p := (p.hom₁, p.hom₂)
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  have hF : ∀ p ∈ RingHom.ker F, IsNilpotent p := fun p hp ↦
    ⟨2, (sq p).trans (hU p (Prod.ext_iff.1 hp).1 (Prod.ext_iff.1 hp).2)⟩
  obtain ⟨p, hp, hpr⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent F hF
    (r₁ ≫ i₁, r₂ ≫ i₂) (by
      obtain ⟨p, h₁, h₂⟩ := h (r₁ ≫ i₁) (r₂ ≫ i₂) (by rw [reassoc_of% hr, hi, Category.assoc])
      exact ⟨p, Prod.ext h₁ h₂⟩) (Prod.ext
        (by change (r₁ ≫ i₁) ≫ r₁ ≫ i₁ = r₁ ≫ i₁; rw [Category.assoc, reassoc_of% h₁])
        (by change (r₂ ≫ i₂) ≫ r₂ ≫ i₂ = r₂ ≫ i₂; rw [Category.assoc, reassoc_of% h₂]))
  obtain ⟨Z, i₃, r₃, h₃, hp₃⟩ :=
    IsIdempotentComplete.idempotents_split U.obj₃ p.hom₃ (congrArg TriangleMorphism.hom₃ hp)
  have hp₁ : r₁ ≫ i₁ = p.hom₁ := (Prod.ext_iff.1 hpr).1.symm
  have hp₂ : r₂ ≫ i₂ = p.hom₂ := (Prod.ext_iff.1 hpr).2.symm
  refine ⟨Z, i₂ ≫ U.mor₂ ≫ r₃, i₃ ≫ U.mor₃ ≫ (CategoryTheory.shiftFunctor C (1 : ℤ)).map r₁,
    ⟨⟨⟨i₁, i₂, i₃, hi, ?_, ?_⟩, ⟨r₁, r₂, r₃, hr, ?_, ?_⟩, ?_⟩⟩⟩
  · change (i₂ ≫ U.mor₂ ≫ r₃) ≫ i₃ = i₂ ≫ U.mor₂
    rw [Category.assoc, Category.assoc, hp₃, p.comm₂, ← hp₂, Category.assoc, reassoc_of% h₂]
  · change (i₃ ≫ U.mor₃ ≫ (CategoryTheory.shiftFunctor C (1 : ℤ)).map r₁) ≫
      (CategoryTheory.shiftFunctor C (1 : ℤ)).map i₁ = i₃ ≫ U.mor₃
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hp₁, p.comm₃, ← hp₃, Category.assoc,
      reassoc_of% h₃]
  · change U.mor₂ ≫ r₃ = r₂ ≫ i₂ ≫ U.mor₂ ≫ r₃
    rw [reassoc_of% hp₂, ← reassoc_of% p.comm₂, ← hp₃, Category.assoc, h₃, Category.comp_id]
  · change U.mor₃ ≫ (CategoryTheory.shiftFunctor C (1 : ℤ)).map r₁ =
      r₃ ≫ i₃ ≫ U.mor₃ ≫ (CategoryTheory.shiftFunctor C (1 : ℤ)).map r₁
    rw [reassoc_of% hp₃, ← reassoc_of% p.comm₃, ← Functor.map_comp, ← hp₁, Category.assoc, h₁,
      Category.comp_id]
  · ext
    exacts [h₁, h₂, h₃]

end Pretriangulated.Triangle

namespace Functor

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasShift D ℤ]
  {F : C ⥤ D} [F.CommShift ℤ]

variable (F) in
/-- The direct summands of the images of distinguished triangles. -/
def IsRetractTriangle (T : Triangle D) : Prop :=
  ∃ U ∈ distTriang C, Nonempty (Retract T (F.mapTriangle.obj U))

theorem IsRetractTriangle.of_retract {T T' : Triangle D} (h : F.IsRetractTriangle T')
    (r : Retract T T') : F.IsRetractTriangle T :=
  h.imp fun _ ⟨hU, ⟨s⟩⟩ ↦ ⟨hU, ⟨r.trans s⟩⟩

section

variable (hF : ∀ U ∈ distTriang C, ∀ V ∈ distTriang C,
  (F.mapTriangle.obj U).Extends (F.mapTriangle.obj V))
include hF

theorem IsRetractTriangle.extends {T T' : Triangle D} (h : F.IsRetractTriangle T)
    (h' : F.IsRetractTriangle T') : T.Extends T' := by
  obtain ⟨U, hU, ⟨r⟩⟩ := h
  obtain ⟨V, hV, ⟨s⟩⟩ := h'
  exact (hF U hU V hV).of_retract r s

variable [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]

theorem comp_eq_zero_of_hom_eq_zero {U : Triangle C} (hU : U ∈ distTriang C)
    (p : F.mapTriangle.obj U ⟶ F.mapTriangle.obj U) (h₁ : p.hom₁ = 0) (h₂ : p.hom₂ = 0) :
    p ≫ p = 0 := by
  have h : F.map U.mor₂ ≫ p.hom₃ = 0 := p.comm₂.trans (by rw [h₂, zero_comp]; rfl)
  obtain ⟨q, -, hq⟩ := hF _ (rot_of_distTriang U hU) _ (contractible_distinguished₁ U.obj₃) 0
    p.hom₃ (h.trans zero_comp.symm)
  have h₃ : F.map U.mor₃ ≫ q.hom₃ = p.hom₃ :=
    q.comm₂.trans ((congr($hq ≫ F.map (𝟙 _))).trans
      ((congrArg _ (F.map_id _)).trans (Category.comp_id _)))
  have h₄ : p.hom₃ ≫ F.map U.mor₃ = 0 := by
    rw [← cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app U.obj₁), zero_comp]
    refine (Category.assoc _ _ _).trans (p.comm₃.symm.trans ?_)
    rw [h₁, Functor.map_zero, comp_zero]
    rfl
  ext
  · exact (congr($h₁ ≫ $h₁)).trans zero_comp
  · exact (congr($h₂ ≫ $h₂)).trans zero_comp
  · exact (congr(p.hom₃ ≫ $h₃.symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congr($h₄ ≫ q.hom₃)).trans zero_comp))

theorem exists_isRetractTriangle [IsIdempotentComplete D] {X Y : D} (f : X ⟶ Y) {X' Y' : C}
    (g : X' ⟶ Y') (r : RetractArrow f (F.map g)) :
    ∃ (Z : D) (v : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧), F.IsRetractTriangle (.mk f v w) := by
  obtain ⟨Z', v, w, hU⟩ := distinguished_cocone_triangle g
  obtain ⟨Z, v, w, h⟩ := (hF _ hU _ hU).exists_retract (comp_eq_zero_of_hom_eq_zero hF hU) f r
  exact ⟨Z, v, w, _, hU, h⟩

end

variable [Preadditive D] [F.Additive]

theorem isRetractTriangle_contractible [HasZeroObject D] {X : C} {Y : D}
    (r : Retract Y (F.obj X)) : F.IsRetractTriangle (contractibleTriangle Y) := by
  refine ⟨_, contractible_distinguished X,
    ⟨⟨⟨r.i, r.i, 0, ?_, ?_, ?_⟩, ⟨r.r, r.r, 0, ?_, ?_, ?_⟩, ?_⟩⟩⟩
  · exact (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg _ (F.map_id X).symm))
  · exact ((F.map_isZero (isZero_zero C)).eq_of_tgt _ _)
  · exact (isZero_zero D).eq_of_src _ _
  · exact (congrArg (· ≫ _) (F.map_id X)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact (isZero_zero D).eq_of_tgt _ _
  · exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
  · ext
    · exact r.retract
    · exact r.retract
    · exact (isZero_zero D).eq_of_src _ _

theorem IsRetractTriangle.rotate {T : Triangle D} (h : F.IsRetractTriangle T) :
    F.IsRetractTriangle T.rotate := by
  obtain ⟨U, hU, ⟨s⟩⟩ := h
  exact ⟨U.rotate, rot_of_distTriang U hU,
    ⟨(s.map (Pretriangulated.rotate D)).trans (.ofIso (F.mapTriangleRotateIso.app U))⟩⟩

theorem IsRetractTriangle.invRotate {T : Triangle D} (h : F.IsRetractTriangle T) :
    F.IsRetractTriangle T.invRotate := by
  obtain ⟨U, hU, ⟨s⟩⟩ := h
  exact ⟨U.invRotate, inv_rot_of_distTriang U hU,
    ⟨(s.map (Pretriangulated.invRotate D)).trans (.ofIso (F.mapTriangleInvRotateIso.app U))⟩⟩

theorem isRetractTriangle_rotate_iff [∀ n : ℤ, (shiftFunctor D n).Additive] {T : Triangle D} :
    F.IsRetractTriangle T.rotate ↔ F.IsRetractTriangle T :=
  ⟨fun h ↦ h.invRotate.of_retract (.ofIso (rotCompInvRot.app T)), .rotate⟩

end Functor

end CategoryTheory
