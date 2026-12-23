/-
Vertical ribbons in a cylinder are its identity.
-/
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.Supplements.CollarDrawings.Surface
import Canon.RibbonGraph.Stack

/-!
# The drawn identity cylinder

The vertical ribbons over the points of a face of the cube, drawn in the cylinder over a surface,
make it the identity of the surface with these points.

## Main results

* `Supplements.PlaneDisc.isMappingCylinder_cylinderGraph`
-/

universe v u

open BordismB CategoryTheory DGGPR Filter Function Manifold MonoidalCategory RibbonGraphB Set
open CGP (cylinderPoint)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements.PlaneDisc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (L : ExtendedSurface) (d : PlaneDisc L.surface) {A : Boundary C} {β : ℝ → ℝ}

/-- The figure of a vertical ribbon at one height. -/
theorem image_vertical (hβ : IsCylinderReparam β) {D : Diagram A A} (hD : D.IsVertical)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pushPoint (d.cylinderChart (invFun β)) ''
        {z ∈ D.figure.1 | z.1 = (a.1.1, a.1.2, t)} =
      coreFigure (fun z : ℝ × L.surface.carrier => cylinderPoint L.surface z.1 z.2)
        (d.mark a (A.framing_ne_zero a ha)) (invFun β t) := by
  obtain ⟨hs, hpos, hm⟩ := invFun_isCylinderReparam hβ
  refine image_at_core (γ := fun _ => a.1) (γ' := 0) (A := fun x => (x.1, x.2.1))
    (l := invFun β) (g := d.coord) (ν := a.2.1) (a := a.1) (v := a.2.1) D ?_ ?_
    (Eventually.of_forall fun _ => rfl) (by fun_prop)
    (d.contMDiff_coord.mdifferentiableAt (by simp)) ?_ ?_
    (hasDerivAt_const _ _) (Eventually.of_forall fun _ => rfl) ?_ rfl rfl ?_
  · exact ((CGP.contMDiffOn_cylinderPoint L.surface).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hm ht, mem_univ _⟩)).mdifferentiableAt (by simp)
  · exact ((isLayerChart_cylinder L d hβ).contMDiffOn.contMDiffAt
      (isOpen_layer.mem_nhds ht)).mdifferentiableAt (by simp)
  · exact hs.contDiffAt.differentiableAt (by simp)
  · exact hpos t
  · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _ (a.1.1, a.1.2, t) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    simp [hπ.fderiv]
  · rw [hD]
    exact ⟨a, ha, t, Ioo_subset_Icc_self ht, 1, one_pos, 1, one_pos, 0, by simp [mark]⟩

/-- The figure of the vertical ribbons. -/
theorem figure_vertical (hβ : IsCylinderReparam β) {D : Diagram A A} (hD : D.IsVertical) :
    (cylinderGraph L d hβ D).figure = verticalFigure (surface L d A) (cylinderPoint L.surface) := by
  obtain ⟨hs, hpos, hm⟩ := invFun_isCylinderReparam hβ
  rw [figure_cylinderGraph]
  refine Prod.ext (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 fun z hz => ?_)
  · constructor
    · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
      obtain ⟨a, ha, t, _, _, _, _, _, _, e⟩ := hD.le.1 hw
      have hw₁ : w.1 = (a.1.1, a.1.2, t) := congrArg Prod.fst e
      rw [hw₁] at hc
      obtain ⟨x, hx, y, hy, v, e'⟩ := (image_vertical L d hβ hD ha hc.2).le ⟨w, ⟨hw, hw₁⟩, rfl⟩
      exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, invFun β t, hm hc.2, x, hx, y, hy, v, e'⟩
    · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, t, ht, x, hx, y, hy, v, rfl⟩
      have ht' : β t ∈ Ioo (0 : ℝ) 1 := ⟨hβ.pos ht.1, hβ.lt_one ht.2⟩
      have h := image_vertical L d hβ hD ha ht'
      rw [hβ.invFun_apply] at h
      obtain ⟨w, ⟨hw, hw₁⟩, e⟩ := h.ge ⟨x, hx, y, hy, v, rfl⟩
      exact ⟨w, ⟨hw, hw₁ ▸ ⟨A.mem_openSquare a ha, ht'⟩⟩, e⟩
  · obtain ⟨w, hw, -⟩ := hz
    exact hD.le.2 hw

/-- **Vertical ribbons are the identity.** -/
theorem isMappingCylinder_cylinderGraph (hβ : IsCylinderReparam β) {D : Diagram A A}
    (hD : D.IsVertical) : DecoratedCobordism.IsMappingCylinder (S := surface L d A)
      (S' := surface L d A) (Diffeomorph.refl (𝓡 2) L.surface.carrier ∞)
      ⟨BordismB.cylinder L.surface, cylinderGraph L d hβ D, 0⟩ :=
  ⟨cylinderDiffeomorph L.surface, CGP.isCylinderMap_cylinder L.surface, figure_vertical L d hβ hD,
    rfl⟩

end Supplements.PlaneDisc

end
