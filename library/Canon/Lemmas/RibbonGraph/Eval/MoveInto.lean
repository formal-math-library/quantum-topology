/-
A ribbon diagram over the square moved by an affine map of the square that keeps the diagram
inside the cube.
-/
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.RibbonGraph.Monoidal

/-!
# Diagrams moved inside the cube

A block that carries the open square into itself moves every ribbon diagram over the square
(`RibbonGraphB.Diagram.moveBy`). A block that does not, such as a translation or an enlargement,
still moves the diagrams whose images stay inside the cube, for instance the diagrams that lie in
one vertical plane.

## Main definitions and results

* `RibbonGraphB.Boundary.moveInto`: an object moved by a block that preserves orientation and
  carries its points into the open square.
* `RibbonGraphB.Diagram.moveInto`: a diagram moved by a block that preserves orientation and
  carries its points inside the cube into the open cube.
* `RibbonGraphB.Diagram.figure_moveInto`: the figure of the moved diagram is the image of the
  figure of the diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An object moved by a block that preserves orientation and carries the points of the object
into the open square: positions are moved by the block and framing vectors by its linear
part. -/
def Boundary.moveInto (A : Boundary C) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ a ∈ A.pts, m.app a.1 ∈ openSquare) : Boundary C where
  pts := Boundary.movePt m '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact hm a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩ h0
    have h1 : m.inv.lin (m.lin a.2.1) = m.inv.lin 0 := congrArg m.inv.lin h0
    rw [Block.lin_inv_lin hdet.ne'] at h1
    exact A.framing_ne_zero a ha (h1.trans (by simp [Block.lin]))
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb (Block.app_injective hdet.ne' h)]

namespace Diagram

variable {A B A' B' : Boundary C}

/-- A diagram moved by the map of space given by one block that preserves orientation and
carries the points of the diagram inside the cube into the open cube, between two objects whose
points are the moved points of the bottom and of the top of the diagram. -/
def moveInto (F : Diagram A B) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ F.support, p ∈ openCube → Block.tube (fun _ => m) p ∈ openCube)
    (hA : A'.pts = Boundary.movePt m '' A.pts) (hB : B'.pts = Boundary.movePt m '' B.pts) :
    Diagram A' B' where
  graph := F.graph
  colouring := F.colouring
  strand r s := Block.tube (fun _ => m) (F.strand r s)
  framing r s := m.linTube (F.framing r s)
  plaque c q := Block.tube (fun _ => m) (F.plaque c q)
  boundary_covered top a ha := by
    have ha' : ∃ a₀ ∈ (if top then B else A).pts, a = Boundary.movePt m a₀ := by
      cases top
      · rw [if_neg Bool.false_ne_true, hA] at ha
        obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, by rwa [if_neg Bool.false_ne_true], rfl⟩
      · rw [if_pos rfl, hB] at ha
        obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, by rwa [if_pos rfl], rfl⟩
    obtain ⟨a₀, h₀, rfl⟩ := ha'
    obtain ⟨b, hb, hb'⟩ := F.boundary_covered top a₀ h₀
    exact ⟨b, hb, by rw [hb']; rfl⟩
  plaque_upward c q hq := by
    rw [Block.fderiv_tube_const_comp m
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt)]
    exact F.plaque_upward c q hq
  strand_contDiff r := (Block.contDiff_tube_const m).comp (F.strand_contDiff r)
  framing_contDiff r := (Block.contDiff_linTube m).comp (F.framing_contDiff r)
  plaque_contDiff c := (Block.contDiff_tube_const m).comp (F.plaque_contDiff c)
  framing_independent r s hs := by
    rw [Block.deriv_tube_const_comp m
      (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    have h := LinearIndependent.pair_iff.1 (F.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun a b hab => h a b ?_
    apply Block.linTube_injective hdet.ne'
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  plaque_immersion c q hq := by
    intro x y hxy
    rw [Block.fderiv_tube_const_comp m
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt),
      Block.fderiv_tube_const_comp m
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt)] at hxy
    exact F.plaque_immersion c q hq (Block.linTube_injective hdet.ne' hxy)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(F.annular_periodic r hr).1 s],
      fun s => by simp only [(F.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' h :=
    F.strand_injective r r' s s' hs hs' (Block.tube_const_injective hdet.ne' h)
  plaque_injective c c' q q' hq hq' h :=
    F.plaque_injective c c' q q' hq hq' (Block.tube_const_injective hdet.ne' h)
  strand_plaque r c s q hs hq h :=
    F.strand_plaque r c s q hs hq (Block.tube_const_injective hdet.ne' h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
    exact ⟨xs, h1, h2, h3.imp fun b x hb => hb.tube_const hdet
      ((F.strand_contDiff b.1).differentiable (by simp))
      ((F.plaque_contDiff c).differentiable (by simp))⟩
  strand_mem_openCube r s hs h :=
    hm _ (F.strand_mem_support r hs) (F.strand_mem_openCube r s hs h)
  plaque_mem_openCube c q hq :=
    hm _ (F.plaque_mem_support c hq) (F.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := F.free_end b hb
    refine ⟨top, Boundary.movePt m a, ?_, h1, h2, h3.tube_const m⟩
    cases top
    · rw [if_neg Bool.false_ne_true] at ha ⊢
      rw [hA]
      exact mem_image_of_mem _ ha
    · rw [if_pos rfl] at ha ⊢
      rw [hB]
      exact mem_image_of_mem _ ha

variable (F : Diagram A B) (m : Block) (hdet : 0 < m.det)
  (hm : ∀ p ∈ F.support, p ∈ openCube → Block.tube (fun _ => m) p ∈ openCube)
  (hA : A'.pts = Boundary.movePt m '' A.pts) (hB : B'.pts = Boundary.movePt m '' B.pts)

/-- The moved diagram has the graph of the diagram. -/
@[simp]
theorem graph_moveInto : (F.moveInto m hdet hm hA hB).graph = F.graph :=
  rfl

/-- The moved diagram has the colouring of the diagram. -/
@[simp]
theorem colouring_moveInto : (F.moveInto m hdet hm hA hB).colouring = F.colouring :=
  rfl

/-- The figure of a moved diagram is the image of the figure of the diagram. -/
theorem figure_moveInto :
    (F.moveInto m hdet hm hA hB).figure = F.figure.map (Block.tube fun _ => m) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [moveInto, Block.fderiv_tube_const, map_add, map_smul]
      rw [Block.deriv_tube_const_comp m
        (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [moveInto, Block.fderiv_tube_const, map_add, map_smul]
      rw [Block.deriv_tube_const_comp m
        (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
  · show (F.moveInto m hdet hm hA hB).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

end Diagram

end RibbonGraphB
