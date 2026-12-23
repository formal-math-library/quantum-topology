/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CrossingWord
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.SideLine

/-!
# Translations of the cover by the free group on the edges

The free group on the edges of a glued space of ideal triangles moves the glued space of the
translates of the triangles without fixed points, and boundary sides stay boundary sides in it.

## Main definitions and statements

* `Surface.IdealRealization.crossingTranslate`: the translation by an element.
* `Surface.IdealRealization.eq_one_of_crossingTranslate`: it has a fixed point for `1` only.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A boundary side is a boundary side of every translate. -/
theorem isBoundarySide_crossingSide {f : F} {k : Fin 3} (hb : IsBoundarySide side f k)
    (g : FreeGroup E) : IsBoundarySide (crossingSide side) (g, f) k := by
  rintro ⟨⟨g', f'⟩, l⟩ h
  have e := hb (f', l) (congrArg Prod.snd h)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [show g' = g from
    (isTranslateCover_crossingSide (side := side)).eq_of_side_eq _ _ _ _ h]

/-- The projection of a point of a side of a translate. -/
theorem proj_sidePt (g : FreeGroup E) (f : F) (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (isTranslateCover_crossingSide (side := side)).proj
      (sidePt (crossingSide side) (g, f) k t) = sidePt side f k t := by
  rw [sidePt_eq_mk _ _ ht, sidePt_eq_mk _ _ ht, IsTranslateCover.proj_mk]

/-- The translation by an element of the free group. -/
def crossingTranslate (w : FreeGroup E) :
    IdealRealization (crossingSide side) → IdealRealization (crossingSide side) :=
  letI := translateAction (side' := crossingSide side) crossingSide_mul
  fun z => w • z

theorem crossingTranslate_mk (w : FreeGroup E) (p : FreeGroup E × F) (x : idealTriangle) :
    crossingTranslate w (mk (crossingSide side) p x) =
      mk (crossingSide side) (w * p.1, p.2) x :=
  rfl

/-- The translations are continuous. -/
theorem continuous_crossingTranslate (w : FreeGroup E) :
    Continuous (crossingTranslate (side := side) w) :=
  continuous_lift
    (Φ := fun (p : FreeGroup E × F) x => mk (crossingSide side) (w * p.1, p.2) x) _
    fun p => continuous_mk (crossingSide side) (w * p.1, p.2)

/-- The translations do not move the projection. -/
theorem proj_crossingTranslate (w : FreeGroup E) (z : IdealRealization (crossingSide side)) :
    (isTranslateCover_crossingSide (side := side)).proj (crossingTranslate w z) =
      (isTranslateCover_crossingSide (side := side)).proj z := by
  obtain ⟨p, x, rfl⟩ := exists_rep z
  rfl

/-- The translation of a point of a side. -/
theorem crossingTranslate_sidePt (w g : FreeGroup E) (f : F) (k : Fin 3) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    crossingTranslate w (sidePt (crossingSide side) (g, f) k t) =
      sidePt (crossingSide side) (w * g, f) k t := by
  rw [sidePt_eq_mk _ _ ht, sidePt_eq_mk _ _ ht, crossingTranslate_mk]

/-- Only the translation by `1` has a fixed point. -/
theorem eq_one_of_crossingTranslate (hs : SideLeTwo side) {w : FreeGroup E}
    {z : IdealRealization (crossingSide side)} (h : crossingTranslate w z = z) : w = 1 := by
  obtain ⟨⟨g, f⟩, x, rfl⟩ := exists_rep z
  rw [crossingTranslate_mk] at h
  have hP := (isTranslateCover_crossingSide (side := side)).sideLeTwo hs
  rcases (mk_eq_mk_iff hP).1 h with ⟨hp, -⟩ | ⟨k, l, -, hkl, hxk, hxl, -⟩
  · exact mul_eq_right.1 (congrArg Prod.fst hp)
  · obtain rfl : k = l := side_unique x.2 hxk hxl
    exact mul_eq_right.1
      ((isTranslateCover_crossingSide (side := side)).eq_of_side_eq _ _ _ _ hkl)

end Surface.IdealRealization
