import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Basic

/-!
# Filtered colimits in groupoids

In a groupoid every filtered diagram is isomorphic to a constant one.  So it has a colimit, every
cocone on it is a colimit cocone, and maps out of any object preserve these colimits.

## Main results

* `SatakeTheory.IndCompletion.hasColimitsOfShape_groupoid`
* `SatakeTheory.IndCompletion.isCardinalPresentable_groupoid`
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SatakeTheory.IndCompletion

variable {D : Type u} [Groupoid.{v} D]

section

variable {J : Type*} [Category* J] [IsFiltered J] {F : J ⥤ D}

/-- In a groupoid every cocone on a filtered diagram is a colimit cocone. -/
theorem nonempty_isColimit_groupoid (c : Cocone F) : Nonempty (IsColimit c) := by
  obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
  have key (s : Cocone F) {i j : J} (f : i ⟶ j) :
      inv (c.ι.app i) ≫ s.ι.app i = inv (c.ι.app j) ≫ s.ι.app j := by
    rw [IsIso.inv_comp_eq, ← c.w f, Category.assoc, IsIso.hom_inv_id_assoc, s.w f]
  refine ⟨{ desc s := inv (c.ι.app j₀) ≫ s.ι.app j₀, fac s j := ?_, uniq s m hm := ?_ }⟩
  · rw [key s (IsFiltered.rightToMax j j₀), ← key s (IsFiltered.leftToMax j j₀),
      IsIso.hom_inv_id_assoc]
  · rw [← hm j₀, IsIso.inv_hom_id_assoc]

/-- A groupoid has filtered colimits. -/
theorem hasColimitsOfShape_groupoid (J : Type*) [Category* J] [IsFiltered J] :
    HasColimitsOfShape J D := by
  refine ⟨fun F => ?_⟩
  obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
  let l (j : J) : F.obj j ⟶ F.obj j₀ :=
    F.map (IsFiltered.leftToMax j j₀) ≫ inv (F.map (IsFiltered.rightToMax j j₀))
  have hl {j k : J} (a : j ⟶ k) (b : j₀ ⟶ k) : l j = F.map a ≫ inv (F.map b) := by
    obtain ⟨s, α, β, h₁, h₂⟩ :=
      IsFiltered.bowtie (IsFiltered.leftToMax j j₀) a (IsFiltered.rightToMax j j₀) b
    have e : l j ≫ F.map (b ≫ β) = F.map (a ≫ β) := by
      rw [← h₁, ← h₂]
      simp [l]
    exact (cancel_mono (F.map (b ≫ β))).1 (e.trans (by simp))
  obtain ⟨h⟩ := nonempty_isColimit_groupoid (F := F)
    { pt := F.obj j₀
      ι :=
        { app := l
          naturality i j f := by
            rw [hl (f ≫ IsFiltered.leftToMax j j₀) (IsFiltered.rightToMax j j₀)]
            simp [l] } }
  exact ⟨_, h⟩

end

/-- In a groupoid every object is `κ`-presentable. -/
theorem isCardinalPresentable_groupoid (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : D) :
    IsCardinalPresentable X κ where
  preservesColimitOfShape J _ _ := ⟨fun {F} => ⟨fun {c} _ => by
    have := isFiltered_of_isCardinalFiltered J κ
    obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
    exact ⟨Types.FilteredColimit.isColimitOf' _ _
      (fun f => ⟨j₀, (show X ⟶ c.pt from f) ≫ inv (c.ι.app j₀), by simp⟩)
      fun j f g h => ⟨j, 𝟙 j, congrArg _ ((cancel_mono (c.ι.app j)).1 h)⟩⟩⟩⟩

end SatakeTheory.IndCompletion
