import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.MixedColours
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture

/-!
# Colours changed point by point

The colours of a closed ribbon graph are changed by a rule that depends on the point of space. When
graphs have a picture in a cube and the rule is the same outside it, the new graphs have one, too.

## Main results

* `RibbonGraphB.Diagram.exists_figure_pointwise`: the graph with the new colours.
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.recolour`: pictures in a cube with new colours.
-/

open CategoryTheory LatticeConjectures.Skein MonoidalCategory Set

universe v u v' u'

noncomputable section

namespace RibbonGraphB

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [RightRigidCategory K']

/-- **Colours carried along by location.** A function on space chooses a functor at each point, the
same on each coupon and, for its colour, on each ribbon. The colours of a closed graph are carried
along these functors. -/
theorem Diagram.exists_figure_pointwise {J : Type*} {F : J → K ⥤ K'}
    (hF : ∀ j, IsStrictOnObjects (F j))
    (D : Diagram (Boundary.empty : Boundary K) Boundary.empty) (l : ℝ × ℝ × ℝ → J)
    (hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (F (l (D.strand r s))).obj (D.colouring.ribbon r) =
      (F (l (D.strand r 0))).obj (D.colouring.ribbon r))
    (hc : ∀ c, ∀ q ∈ unitSquare, l (D.plaque c q) = l (D.plaque c 0)) (q₀ : unitSquare) :
    ∃ D' : Diagram (Boundary.empty : Boundary K') Boundary.empty, D'.figure =
      ((fun z => (z.1, z.2.1, z.2.2.1, (F (l z.1)).obj z.2.2.2)) '' D.figure.1,
        (fun w => (w.1, (F (l (w.1 q₀))).mapArrow.obj w.2)) '' D.figure.2) := by
  let L : MixData F D (Boundary.empty : Boundary K') Boundary.empty :=
    { ribbon := fun r => l (D.strand r 0)
      coupon := fun c => l (D.plaque c 0)
      agree := fun c top b hb => by
        obtain ⟨x, hx, hleg, -⟩ := D.exists_isLegAt hb
        rw [← hc c _ (Diagram.mem_unitSquare_level hx top), ← hleg]
        exact (hr _ _ (Diagram.level_mem b.2)).symm
      bottom_pts := ⟨l 0, (image_empty _).symm⟩
      top_pts := ⟨l 0, (image_empty _).symm⟩
      free := fun b hb => by
        obtain ⟨top, a, ha, -⟩ := D.free_end b hb
        cases top <;> exact (notMem_empty _ ha).elim }
  have hL : ∀ c, Arrow.mk ((L.colouring hF).coupon c) =
      (F (l (D.plaque c q₀))).mapArrow.obj (Arrow.mk (D.colouring.coupon c)) := fun c =>
    (L.mk_colouring_coupon hF c).trans
      (congrArg (fun j => (F j).mapArrow.obj _) (hc c q₀ q₀.2)).symm
  refine ⟨L.diagram hF, Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩,
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hr r s hs)))⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hr r s hs)))⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, Prod.ext rfl (hL c).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, Prod.ext rfl (hL c)⟩

/-- **New colours outside and inside a cube.** When the colours of graphs that agree outside a cube
are changed point by point, in the same way outside it, the new graphs agree outside it. -/
theorem SurfaceDiagram.IsCubePicture.recolour {n : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {F : Fin n → Figure K} {G : Fin n → Diagram (Boundary.empty : Boundary K) Boundary.empty}
    (h : IsCubePicture ε F fun a => (G a).toSurface) {F' : Fin n → Figure K'}
    {G' : Fin n → Diagram (Boundary.empty : Boundary K') Boundary.empty}
    (f : Fin n → ℝ × ℝ × ℝ → K → K') (g : Fin n → (unitSquare → ℝ × ℝ × ℝ) → Arrow K → Arrow K')
    (hG : ∀ a, (G' a).figure = ((fun z => (z.1, z.2.1, z.2.2.1, f a z.1 z.2.2.2)) '' (G a).figure.1,
      (fun w => (w.1, g a w.1 w.2)) '' (G a).figure.2))
    (hF : ∀ a, F' a = ((fun z => (z.1, z.2.1, z.2.2.1, f a (spacePt (ε z.1)) z.2.2.2)) '' (F a).1,
      (fun w => (w.1, g a (fun q => spacePt (ε (w.1 q))) w.2)) '' (F a).2))
    (hf : ∀ a b, ∀ z ∈ (G a).figure.1, surfacePt z.1 ∉ ε '' Icc 0 1 →
      f a z.1 z.2.2.2 = f b z.1 z.2.2.2)
    (hg : ∀ a b, ∀ w ∈ (G a).figure.2, (∀ q, surfacePt (w.1 q) ∉ ε '' Icc 0 1) →
      g a w.1 w.2 = g b w.1 w.2) :
    IsCubePicture ε F' fun a => (G' a).toSurface := by
  let r₁ := fun a (z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K) =>
    (z.1, z.2.1, z.2.2.1, f a (spacePt z.1) z.2.2.2)
  let r₂ := fun a (w : (unitSquare → (ℝ × ℝ) × ℝ) × Arrow K) =>
    (w.1, g a (fun q => spacePt (w.1 q)) w.2)
  have hS : ∀ a, (G' a).toSurface.figure =
      (r₁ a '' (G a).toSurface.figure.1, r₂ a '' (G a).toSurface.figure.2) := fun a => by
    rw [Diagram.figure_toSurface, Diagram.figure_toSurface, hG]
    simp only [Figure.toSurface, image_image]
    rfl
  refine ⟨h.cube, fun a => ?_, fun a b => ?_⟩
  · have hin : (G' a).toSurface.figure.inside (ε '' Icc 0 1) =
        (r₁ a '' ((G a).toSurface.figure.inside (ε '' Icc 0 1)).1,
          r₂ a '' ((G a).toSurface.figure.inside (ε '' Icc 0 1)).2) := by
      rw [hS]
      exact Prod.ext (image_inter_preimage _ _ _).symm (image_inter_preimage _ _ _).symm
    rw [hin, h.inside_eq a, hF]
    simp only [Figure.push, image_image]
    rfl
  · have hout : ∀ a, (G' a).toSurface.figure.outside (ε '' Icc 0 1) =
        (r₁ a '' ((G a).toSurface.figure.outside (ε '' Icc 0 1)).1,
          r₂ a '' ((G a).toSurface.figure.outside (ε '' Icc 0 1)).2) := fun a => by
      rw [hS]
      exact Prod.ext (image_inter_preimage _ _ _).symm (image_inter_preimage _ _ _).symm
    rw [hout, hout, ← h.outside_eq a b]
    refine Prod.ext (image_congr ?_) (image_congr ?_)
    · rintro _ ⟨hz, hi⟩
      rw [Diagram.figure_toSurface] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hf a b z hz hi)))
    · rintro _ ⟨hw, hi⟩
      rw [Diagram.figure_toSurface] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      exact Prod.ext rfl (hg a b w hw fun q => disjoint_left.1 hi ⟨q, rfl⟩)

end RibbonGraphB

end
