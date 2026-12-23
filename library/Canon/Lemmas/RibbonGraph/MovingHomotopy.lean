/-
The value of the diagram of moving points does not change along homotopies of moving points.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Homotopies of moving points

A smooth family of families of moving framed points, all resting at the same points near the
times `0` and `1`, sweeps out a smooth family of ribbon diagrams, so the diagrams at both ends of
the family have the same value in a ribbon category.

## Main results

* `RibbonGraphB.MovingPoints.presentedVal_eq_of_homotopy`: the statement.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.MovingPoints

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The diagram of moving points, between any two objects with the points of its ends, with the
data of that diagram. -/
theorem exists_diagram_shape {k : ℕ} (W : MovingPoints (Fin k) V) {X Y : Boundary V}
    (hX : X.pts = (W.boundary 0).pts) (hY : Y.pts = (W.boundary 1).pts) :
    ∃ E : Diagram X Y, E.shape = Shape.mk (strands k W.dir)
      { ribbon := W.colour, coupon := fun c => c.elim0 } W.curve W.normal fun c => c.elim0 := by
  obtain rfl : X = W.boundary 0 := Boundary.eq_of_pts_eq hX
  obtain rfl : Y = W.boundary 1 := Boundary.eq_of_pts_eq hY
  exact ⟨W.diagram, rfl⟩

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Homotopic families of moving points have diagrams of the same value.** Let the positions
`p i (u, t)` and the framing vectors `ν i (u, t)` depend smoothly on the two parameters, form
moving points for every `u`, and be independent of `u` near the times `0` and `1`. Then the
diagrams swept out by the points at `u = 0` and at `u = 1` have the same value. -/
theorem presentedVal_eq_of_homotopy (hθ : TensorCat.IsRibbon θ) {k : ℕ}
    (p ν : Fin k → ℝ × ℝ → ℝ × ℝ) (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hν : ∀ i, ContDiff ℝ ∞ (ν i))
    (hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, p i (u, t) ∈ openSquare)
    (hν0 : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ν i (u, t) ≠ 0)
    (hinj : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, p i (u, t) = p j (u, t) → i = j)
    (hrest : ∃ δ > 0, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (t ≤ δ → p i (u, t) = p i (0, 0) ∧ ν i (u, t) = ν i (0, 0)) ∧
        (1 - δ ≤ t → p i (u, t) = p i (0, 1) ∧ ν i (u, t) = ν i (0, 1)))
    (W W' : MovingPoints (Fin k) V) (hcol : W'.colour = W.colour) (hdir : W'.dir = W.dir)
    (hW : ∀ i t, W.pos i t = p i (0, t) ∧ W.frame i t = ν i (0, t))
    (hW' : ∀ i t, W'.pos i t = p i (1, t) ∧ W'.frame i t = ν i (1, t)) {X Y : Boundary V}
    (hX : X.IsCentred) (hY : Y.IsCentred) (hXp : X.pts = (W.boundary 0).pts)
    (hYp : Y.pts = (W.boundary 1).pts) {D D' : Diagram X Y} (hD : D.figure = W.figure)
    (hD' : D'.figure = W'.figure) : D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  set c : ℝ → ℝ := smoothStep 0 1
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hc0 : c 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hc1 : c 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  have hpair : ContDiff ℝ ∞ fun z : ℝ × ℝ => (c z.1, z.2) :=
    ((contDiff_smoothStep 0 1).comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨δ, hδ, hrest⟩ := hrest
  -- the moving points of the homotopy at a parameter
  let M : ℝ → MovingPoints (Fin k) V := fun u =>
    { pos := fun i t => p i (c u, t)
      frame := fun i t => ν i (c u, t)
      colour := W.colour
      dir := W.dir
      pos_contDiff := fun i => (hp i).comp (contDiff_const.prodMk contDiff_id)
      frame_contDiff := fun i => (hν i).comp (contDiff_const.prodMk contDiff_id)
      pos_mem := fun i t => hmem i _ (hc u) t
      frame_ne_zero := fun i t => hν0 i _ (hc u) t
      pos_injective := fun i j t => hinj i j _ (hc u) t
      const_near := by
        refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
        · have h0 := ((hrest i _ (hc u) 0).1 hδ.le)
          have h := (hrest i _ (hc u) t).1 (ht.trans (min_le_left _ _))
          exact ⟨h.1.trans h0.1.symm, h.2.trans h0.2.symm⟩
        · have h1 := (hrest i _ (hc u) 1).2 (by linarith)
          have h := (hrest i _ (hc u) t).2 (by linarith [min_le_left δ (1 / 2 : ℝ)])
          exact ⟨h.1.trans h1.1.symm, h.2.trans h1.2.symm⟩ }
  -- every member runs between the same objects
  have hX' : ∀ u, X.pts = ((M u).boundary 0).pts := fun u => by
    rw [hXp]
    refine congrArg range (funext fun i => ?_)
    have h := (hrest i _ (hc u) 0).1 hδ.le
    simp only [M, (hW i 0).1, (hW i 0).2, h.1, h.2]
  have hY' : ∀ u, Y.pts = ((M u).boundary 1).pts := fun u => by
    rw [hYp]
    refine congrArg range (funext fun i => ?_)
    have h := (hrest i _ (hc u) 1).2 (by linarith)
    simp only [M, (hW i 1).1, (hW i 1).2, h.1, h.2]
  let F : Diagram.Family X Y univ :=
    { graph := strands k W.dir
      colouring := { ribbon := W.colour, coupon := fun c => c.elim0 }
      strand := fun r z => ((p r (c z.1, z.2)).1, (p r (c z.1, z.2)).2, z.2)
      framing := fun r z => ((ν r (c z.1, z.2)).1, (ν r (c z.1, z.2)).2, 0)
      plaque := fun c => c.elim0
      strand_contDiffOn := fun r => (((hp r).comp hpair).fst.prodMk
        (((hp r).comp hpair).snd.prodMk contDiff_snd)).contDiffOn
      framing_contDiffOn := fun r => (((hν r).comp hpair).fst.prodMk
        (((hν r).comp hpair).snd.prodMk contDiff_const)).contDiffOn
      plaque_contDiffOn := fun c => c.elim0
      exists_diagram := fun u _ => by
        obtain ⟨E, hE⟩ := (M u).exists_diagram_shape (hX' u) (hY' u)
        refine ⟨E, hE.trans ?_⟩
        congr 4
        exact funext fun c => c.elim0 }
  have hfig : ∀ (u : ℝ) (Z : MovingPoints (Fin k) V), (∀ i t, Z.pos i t = p i (c u, t) ∧
      Z.frame i t = ν i (c u, t)) → Z.colour = W.colour → Z.dir = W.dir →
      (F.diagram u (mem_univ u)).figure = Z.figure := by
    intro u Z hZ hcol hdir
    obtain ⟨E, hE⟩ := (M u).exists_diagram_shape (hX' u) (hY' u)
    have hpos : Z.pos = (M u).pos := funext fun i => funext fun t => (hZ i t).1
    have hfr : Z.frame = (M u).frame := funext fun i => funext fun t => (hZ i t).2
    have hEF : E = F.diagram u (mem_univ u) := F.eq_diagram (mem_univ u)
      (hE.trans (by congr 4; exact funext fun c => c.elim0))
    rw [← hEF]
    obtain rfl : X = (M u).boundary 0 := Boundary.eq_of_pts_eq (hX' u)
    obtain rfl : Y = (M u).boundary 1 := Boundary.eq_of_pts_eq (hY' u)
    rw [show E = (M u).diagram from Diagram.shape_injective hE, figure_diagram]
    simp only [figure, curve, velocity, normal, hpos, hfr, hcol, hdir]
    rfl
  have key := Diagram.Family.presentedVal_eq hθ hX hY univ F isOpen_univ ordConnected_univ
    (fun r => rfl) 0 1 (mem_univ _) (mem_univ _)
  rw [Diagram.presentedVal_eq_of_figure_eq hθ hX hY
      (hD.trans (hfig 0 W (fun i t => by rw [hc0]; exact hW i t) rfl rfl).symm),
    Diagram.presentedVal_eq_of_figure_eq hθ hX hY
      (hD'.trans (hfig 1 W' (fun i t => by rw [hc1]; exact hW' i t) hcol hdir).symm)]
  exact key

end RibbonGraphB.MovingPoints

end
