/-
Steps of linked triangulations followed by isotopies that fix the free vertices.
-/
import Canon.Lemmas.SpineCalculus.Moves.AbsorptionSystem
import Canon.Lemmas.SpineCalculus.Moves.GrowMove

/-!
# Steps followed by isotopies

Growing and a step commute only up to an isotopy inside the changed tetrahedra, which fixes every
vertex. A step is therefore allowed to be followed by an isotopy that fixes the free vertices.
What is asked of a relation of steps passes to these adjusted steps, and a marked step is absorbed
when the step before its adjustment is: growing and absorption are carried along by the isotopy.

## Main definitions

* `SpineCalculus.LinkedTriangulation.IsAdjusted R X Y`: a step of `R` and then such an isotopy.
* `SpineCalculus.LinkedTriangulation.Marked.Absorbs R P Q`: both marks reach states joined by
  moves, or grow to a move of marks with a smaller count outside the star.

## Main results

* `SpineCalculus.LinkedTriangulation.IsStepRelation.isAdjusted`.
* `SpineCalculus.LinkedTriangulation.Marked.Absorbs.of_isotopy`: absorption after an adjustment.
-/

open Relation
open scoped unitInterval

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M]
  {R : LinkedTriangulation M → LinkedTriangulation M → Prop} {X Y Z : LinkedTriangulation M}

/-- An ambient isotopy whose last stage carries `X` to `Y` and fixes every free vertex of `X`. -/
def IsIsotopicFixingFree (X Y : LinkedTriangulation M) : Prop :=
  ∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
    Nonempty (Carrying (h 1) X Y) ∧ ∀ p, X.IsFree p → h 1 p = p

/-- A step of `R` followed by an isotopy that fixes the free vertices. -/
def IsAdjusted (R : LinkedTriangulation M → LinkedTriangulation M → Prop)
    (X Y : LinkedTriangulation M) : Prop :=
  ∃ Z, R X Z ∧ IsIsotopicFixingFree Z Y

/-- A renaming fixes every free vertex. -/
theorem IsIsotopicFixingFree.of_carrying (C : Carrying (Homeomorph.refl M) X Y) :
    IsIsotopicFixingFree X Y :=
  ⟨fun _ => Homeomorph.refl M, by simpa using continuous_snd, rfl, ⟨C⟩, fun _ _ => rfl⟩

/-- It is an isotopy. -/
theorem IsIsotopicFixingFree.isIsotopicTo (h : IsIsotopicFixingFree X Y) : X.IsIsotopicTo Y :=
  let ⟨g, hc, h0, hC, _⟩ := h
  ⟨g, hc, h0, hC⟩

/-- It keeps the free vertices. -/
theorem IsIsotopicFixingFree.isFree_iff (h : IsIsotopicFixingFree X Y) (p : M) :
    Y.IsFree p ↔ X.IsFree p := by
  obtain ⟨g, -, -, ⟨C⟩, hfix⟩ := h
  refine ⟨fun hp => ?_, fun hp => hfix p hp ▸ C.isFree_apply hp⟩
  have hq := C.symm.isFree_apply hp
  have := hfix _ hq
  rw [(g 1).apply_symm_apply] at this
  exact this ▸ hq

/-- Two such isotopies compose. -/
theorem IsIsotopicFixingFree.trans (h : IsIsotopicFixingFree X Y)
    (h' : IsIsotopicFixingFree Y Z) : IsIsotopicFixingFree X Z := by
  have hfree := h.isFree_iff
  obtain ⟨g, gc, g0, ⟨C⟩, gfix⟩ := h
  obtain ⟨k, kc, k0, ⟨D⟩, kfix⟩ := h'
  refine ⟨fun t => (g t).trans (k t), kc.comp (continuous_fst.prodMk gc), ?_, ⟨C.trans D⟩,
    fun p hp => ?_⟩
  · ext x
    simp [g0, k0]
  · show k 1 (g 1 p) = p
    rw [gfix p hp, kfix p ((hfree p).2 hp)]

/-- An isotopy that fixes the free vertices can be undone by one. -/
theorem IsIsotopicFixingFree.symm (h : IsIsotopicFixingFree X Y) :
    IsIsotopicFixingFree Y X := by
  have hfree := h.isFree_iff
  obtain ⟨g, hc, h0, ⟨C⟩, hfix⟩ := h
  have hlast : (g 1).symm.trans (g (unitInterval.symm 1)) = (g 1).symm := by
    ext x
    simp [h0]
  refine ⟨fun t => (g 1).symm.trans (g (unitInterval.symm t)), hc.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((g 1).symm.continuous.comp continuous_snd)), ?_, ?_, fun p hp => ?_⟩
  · ext x
    simp
  · show Nonempty (Carrying ((g 1).symm.trans (g (unitInterval.symm 1))) Y X)
    rw [hlast]
    exact ⟨C.symm⟩
  · show (g 1).symm.trans (g (unitInterval.symm 1)) p = p
    rw [hlast, Homeomorph.symm_apply_eq]
    exact (hfix p ((hfree p).1 hp)).symm

/-- A step needs no adjustment. -/
theorem IsAdjusted.of_rel (h : R X Y) : IsAdjusted R X Y :=
  ⟨Y, h, .of_carrying (Carrying.refl Y)⟩

/-- An adjusted step may be adjusted again. -/
theorem IsAdjusted.adjust (h : IsAdjusted R X Y) (h' : IsIsotopicFixingFree Y Z) :
    IsAdjusted R X Z :=
  let ⟨W, hW, hY⟩ := h
  ⟨W, hW, hY.trans h'⟩

/-- Adjusted steps have the properties of steps. -/
theorem IsStepRelation.isAdjusted (hR : IsStepRelation R) : IsStepRelation (IsAdjusted R) where
  isFree_iff := fun ⟨_, h, h'⟩ p => (h'.isFree_iff p).trans (hR.isFree_iff h p)
  ambientIsotopic := fun ⟨_, h, h'⟩ =>
    (hR.ambientIsotopic h).trans h'.isIsotopicTo.ambientIsotopic
  isHStep := fun hX hY _ ⟨Z, h, h'⟩ hL => by
    have hi := h'.isIsotopicTo
    have hZ : Z.level = 0 := hi.level_eq.symm.trans hY
    have hLZ := hL.trans (hR.ambientIsotopic h)
    exact (hR.isHStep hX hZ h hL).tail
      ⟨⟨hLZ, hLZ.trans hi.ambientIsotopic⟩, Or.inl (hi.isIsotopic hZ hY)⟩
  isHStep_back := fun hX hY _ ⟨Z, h, h'⟩ hL => by
    have hi := h'.isIsotopicTo
    have hZ : Z.level = 0 := hi.level_eq.symm.trans hX
    have hLZ := hL.trans hi.ambientIsotopic.symm
    exact .head (b := ⟨_, Z.toHTriangulation hZ⟩)
      ⟨⟨hL, hLZ⟩, Or.inl (hi.symm.isIsotopic hX hZ)⟩ (hR.isHStep_back hZ hY h hLZ)

namespace Marked

variable [T2Space M] {P Q P' : Marked M} {f : M ≃ₜ M}

/-- A chain of growing moves is carried along. -/
theorem exists_grows_of_carrying (C : Carrying f P.base P'.base) (hm : f P.mark = P'.mark)
    (h : ReflTransGen Grow P Q) :
    ∃ Q', ReflTransGen Grow P' Q' ∧ f Q.mark = Q'.mark ∧ Nonempty (Carrying f Q.base Q'.base) := by
  induction h with
  | refl => exact ⟨P', .refl, hm, ⟨C⟩⟩
  | tail _ h ih =>
    obtain ⟨Q', hQ', hm', ⟨C'⟩⟩ := ih
    obtain ⟨Q'', hQ'', hm'', hC''⟩ := h.of_carrying C' hm'
    exact ⟨Q'', hQ'.tail hQ'', hm'', hC''⟩

/-- Growing keeps the mark and the free vertices. -/
theorem mark_eq_and_isFree_iff_of_grows (h : ReflTransGen Grow P Q) :
    P.mark = Q.mark ∧ ∀ p, Q.base.IsFree p ↔ P.base.IsFree p := by
  induction h with
  | refl => exact ⟨rfl, fun _ => Iff.rfl⟩
  | tail _ h ih =>
    exact ⟨ih.1.trans h.1, fun p => (h.isFlipStep.isFree_iff p).trans (ih.2 p)⟩

/-- What is asked of a move of marks: both marks reach states joined by moves, or they grow to
marks joined by a move with fewer tetrahedra outside the star. -/
def Absorbs (R : LinkedTriangulation M → LinkedTriangulation M → Prop) (P Q : Marked M) : Prop :=
  (∃ x y, Reaches Grow Red P x ∧ Reaches Grow Red Q y ∧ EqvGen (Move R) x y) ∨
    ∃ P' Q', ReflTransGen Grow P P' ∧ ReflTransGen Grow Q Q' ∧ MarkedMove R P' Q' ∧
      P'.outside < P.outside

/-- Both marks absorbed at once, one step apart, absorb the move. -/
theorem Absorbs.of_red {x y : LinkedTriangulation M} (hx : Red P x) (hy : Red Q y) (h : R x y) :
    Absorbs R P Q :=
  Or.inl ⟨x, y, ⟨P, .refl, hx⟩, ⟨Q, .refl, hy⟩, .rel _ _ (Or.inr h)⟩

/-- An isotopy that fixes the free vertices after the move does not matter. -/
theorem Absorbs.of_isotopy (h : Absorbs (IsAdjusted R) P Q)
    (hi : IsIsotopicFixingFree Q.base P'.base) (hm : Q.mark = P'.mark) :
    Absorbs (IsAdjusted R) P P' := by
  obtain ⟨g, hc, h0, ⟨C⟩, hfix⟩ := hi
  have hgm : g 1 Q.mark = P'.mark := (hfix _ Q.isFree).trans hm
  rcases h with ⟨x, y, hx, ⟨Q₁, hQ, hy⟩, he⟩ | ⟨P₁, Q₁, hP, hQ, hmove, hlt⟩ <;>
    obtain ⟨hmk, hfree⟩ := mark_eq_and_isFree_iff_of_grows hQ <;>
    obtain ⟨Q₂, hQ₂, hm₂, ⟨D⟩⟩ := exists_grows_of_carrying C hgm hQ
  · obtain ⟨z, hz, hyz⟩ := hy.exists_isIsotopicTo hc h0 D hm₂
    exact Or.inl ⟨x, z, hx, ⟨Q₂, hQ₂, hz⟩, he.trans _ _ _ (.rel _ _ (Or.inl hyz))⟩
  refine Or.inr ⟨P₁, Q₂, hP, hQ₂, ?_, hlt⟩
  rcases hmove with ⟨k, kc, k0, ⟨E⟩, hk⟩ | ⟨hs, hk⟩
  · refine Or.inl ⟨fun t => (k t).trans (g t), hc.comp (continuous_fst.prodMk kc), ?_,
      ⟨E.trans D⟩, ?_⟩
    · ext z
      simp [h0, k0]
    · show g 1 (k 1 P₁.mark) = Q₂.mark
      rw [hk, hm₂]
  · refine Or.inr ⟨hs.adjust ⟨g, hc, h0, ⟨D⟩, fun p hp => hfix p ((hfree p).1 hp)⟩, ?_⟩
    rw [hk, ← hm₂, hfix _ ((hfree _).1 Q₁.isFree)]

end Marked

end SpineCalculus.LinkedTriangulation

end
