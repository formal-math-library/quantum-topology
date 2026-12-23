import Canon.Lemmas.Supergeometry.Line.Global
import Canon.Lemmas.Supergeometry.Line.Transition

/-!
# The isometries of `S × ℝ^{1|1}`

## Main results

* `Supermanifold.LineFamily.GlobalCoords.existsUnique_eq_move`: isometries between products with the
  super Euclidean line are given by isometries of the line that depend on the parameters.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

namespace LineFamily.GlobalCoords

variable {S : Supermanifold.{0}} {Y : LineFamily S} (c : GlobalCoords Y)

/-- A point of the line that is locally the image of the coordinates under isometries depending on
the parameters is so globally. -/
theorem existsUnique_eq_apply {m : LinePoint (Y.total.functions ⊤)}
    (hm : ∀ y, c.chart.IsometricAt Y.proj ⟨⊤, m⟩ y) :
    ∃! g : LineIsometry (S.functions ⊤), m = (g.map Y.proj.onGlobal).apply c.coords := by
  have r (n : LinePoint (Y.total.functions ⊤)) : n.map (Y.total.restrict le_rfl) = n :=
    LinePoint.ext (Y.total.restrict_refl _ _) (Y.total.restrict_refl _ _)
  have h := LineChart.existsUnique_isometry (Y.isOpenEmbedding _ c.mem_atlas) (c' := ⟨⊤, m⟩)
    (D := ⊤) (U := ⊤) le_rfl le_rfl (fun y _ => hm y) (fun s => ?_) (fun _ _ => trivial)
      fun s _ => ⟨c.homeomorph.symm (s, 0), trivial,
        congrArg Prod.fst (c.homeomorph.apply_symm_apply (s, 0))⟩
  · simp only [r] at h
    exact h
  · have hγ : Continuous fun t : ℝ => c.homeomorph.symm (s, t) :=
      c.homeomorph.symm.continuous.comp (by fun_prop)
    convert isPreconnected_range hγ using 1
    ext y
    refine ⟨fun h => ⟨c.time y, c.homeomorph.symm_apply_eq.2 (Prod.ext h.2.symm rfl)⟩, ?_⟩
    rintro ⟨t, rfl⟩
    exact ⟨trivial, congrArg Prod.fst (c.homeomorph.apply_symm_apply (s, t))⟩

/-- **The isometries of products with the super Euclidean line**: over a morphism of the parameter
spaces they are given by isometries of the line that depend on the parameters. -/
theorem existsUnique_eq_move {S' : Supermanifold.{0}} {Y' : LineFamily S'} (c' : GlobalCoords Y')
    {f : Hom S' S} (φ : Isometry f Y' Y) :
    ∃! g : LineIsometry (S'.functions ⊤), φ.map = c.move c' f g := by
  obtain ⟨g, hg, hu⟩ := c'.existsUnique_eq_apply (m := c.coords.map φ.map.onGlobal) fun y => by
    obtain ⟨V, g, W, h, h', hV, hy, e⟩ :=
      φ.isometricAt _ c'.mem_atlas _ c.mem_atlas y trivial trivial
    refine ⟨V, g, W, h, le_top, hV, hy, Eq.trans ?_ e⟩
    exact LinePoint.ext (Y'.total.restrict_restrict _ _ _) (Y'.total.restrict_restrict _ _ _)
  refine ⟨g, c.hom_ext (φ.proj_comp.trans (c.proj_comp_move c' f g).symm)
    (hg.trans (c.coords_move c' f g).symm), fun k hk => hu k ?_⟩
  exact (congrArg (fun h : Hom _ _ => c.coords.map h.onGlobal) hk).trans (c.coords_move c' f k)

end LineFamily.GlobalCoords

end Supermanifold

end
