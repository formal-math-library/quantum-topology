/-
Isometries of families of odd lines in charts.
-/
import Canon.Lemmas.Checks.Supergeometry.OddFamilies

/-!
# Isometries of families of odd lines in charts

A morphism between families of odd lines is an isometry if and only if for each pair of charts there
is exactly one isometry of the odd line, depending on the parameters, that describes it there.
-/

open TopologicalSpace (Opens)
open SuperCommAlgebra (OddIsometry)

universe u

namespace Supermanifold.OddFamily

variable {S S' : Supermanifold.{u}} {f : Hom S' S} {Y' : OddFamily S'} {Y : OddFamily S}

/-- A morphism `m` over `f` is an isometry of families if and only if for all charts `c'` and `c`
there is exactly one isometry of the odd line that sends the coordinate `c'` to the coordinate `c`
composed with `m` and depends on the parameters of the points of `c'` that `m` takes to `c`. -/
theorem exists_isometry_iff {m : Hom Y'.total Y.total} (hm : Y.proj.comp m = f.comp Y'.proj) :
    (∃ e : Isometry f Y' Y, e.map = m) ↔
      ∀ c' ∈ Y'.atlas, ∀ c ∈ Y.atlas, ∀ (V : Opens S'.space)
        (_ : Y'.proj.toContinuousMap '' (c'.domain ⊓ (c.pullback m).domain : Opens _) = V)
        (h : c'.domain ⊓ (c.pullback m).domain ≤ Opens.comap Y'.proj.toContinuousMap V),
        ∃! g : OddIsometry (S'.functions V),
          Y'.total.restrict inf_le_right (c.pullback m).coord =
            Y'.total.restrict h (Y'.proj.pullback V g.translation) +
              Y'.total.restrict h (Y'.proj.pullback V g.sign) *
                Y'.total.restrict inf_le_left c'.coord := by
  constructor
  · rintro ⟨e, rfl⟩ c' hc' c hc V hV h
    exact Checks.existsUnique_isometry (Y'.isOpenEmbedding c' hc') inf_le_left inf_le_right
      (fun y hy => e.isometricAt c' hc' c hc y hy.1 hy.2) hV h
  · refine fun H => ⟨⟨m, hm, fun c' hc' c hc y hy hy' => ?_⟩, rfl⟩
    have h : c'.domain ⊓ (c.pullback m).domain ≤ Opens.comap Y'.proj.toContinuousMap
        ⟨_, Checks.isOpen_image (Y'.isOpenEmbedding c' hc') inf_le_left⟩ :=
      fun y hy => ⟨y, hy, rfl⟩
    obtain ⟨g, hg, -⟩ := H c' hc' c hc _ rfl h
    exact ⟨_, g, _, inf_le_left, inf_le_right, h, ⟨hy, hy'⟩, hg⟩

end Supermanifold.OddFamily
