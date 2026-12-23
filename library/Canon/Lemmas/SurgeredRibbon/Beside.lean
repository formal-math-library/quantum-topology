/-
Ribbon diagrams with surgery ribbons side by side.
-/
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Ribbon diagrams with surgery ribbons side by side

Two ribbon diagrams with surgery ribbons are put side by side as ribbon diagrams are: the first
is retracted into the half `y < 1 / 2` of the cube and the second into the half `y > 1 / 2`,
each with its surgery ribbons.

## Main definitions

* `RibbonGraphB.Block.moveBands`: stripped ribbons moved by the map of space given by a block.

## Main results

* `RibbonGraphB.Diagram.IsTensor.support_eq`: the points of a juxtaposition of two diagrams.
* `RibbonGraphB.ESRG.Rep.exists_juxtaposition`: two ribbon diagrams with surgery ribbons have a
  juxtaposition.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- Stripped ribbons moved by the map of space given by the block `m`, which moves every level
plane by `m` and keeps heights: points are moved by this map, tangent and framing vectors by
its linear part. -/
def Block.moveBands (m : Block) (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  (fun z => (Block.tube (fun _ => m) z.1, m.linTube z.2.1, m.linTube z.2.2)) '' S

/-- The stripped ribbons of a figure moved by the map of space given by one block. -/
theorem Figure.bands_map_tube (m : Block) (T : Figure C) :
    (T.map (Block.tube fun _ => m)).bands = m.moveBands T.bands := by
  rw [Figure.bands_map]
  refine image_congr fun z _ => ?_
  rw [Block.fderiv_tube_const, Block.fderiv_tube_const]

variable [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' X Y : Boundary C}

/-- The points of a diagram moved by a block are the images of the points of the diagram. -/
theorem support_moveBy (F : Diagram A B) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) :
    (F.moveBy m hdet hm).support = Block.tube (fun _ => m) '' F.support := by
  show (⋃ r, (fun s => Block.tube (fun _ => m) (F.strand r s)) '' Icc 0 1) ∪
      ⋃ c, (fun q => Block.tube (fun _ => m) (F.plaque c q)) '' unitSquare = _
  rw [support, image_union, image_iUnion, image_iUnion]
  simp only [image_image]

/-- The points of a diagram whose figure is the union of the figures of two diagrams moved by
two blocks. -/
theorem support_eq_of_figure_eq_map_sup (F : Diagram A B) (G : Diagram A' B') {m m' : Block}
    (hdet : 0 < m.det) (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) (hdet' : 0 < m'.det)
    (hm' : ∀ p ∈ openSquare, m'.app p ∈ openSquare) (E : Diagram X Y)
    (h : E.figure =
      F.figure.map (Block.tube fun _ => m) ⊔ G.figure.map (Block.tube fun _ => m')) :
    E.support =
      Block.tube (fun _ => m) '' F.support ∪ Block.tube (fun _ => m') '' G.support := by
  rw [← F.support_moveBy m hdet hm, ← G.support_moveBy m' hdet' hm']
  refine support_eq_union_of_figure_eq_sup E _ _ ?_
  rw [figure_moveBy, figure_moveBy]
  exact h

/-- The points of a juxtaposition of two diagrams: the points of the first, retracted into the
half `y < 1 / 2` of the cube, and the points of the second, retracted into the half
`y > 1 / 2`. -/
theorem IsTensor.support_eq {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G H) :
    H.support = Block.tube (fun _ => Block.lHalf) '' F.support ∪
      Block.tube (fun _ => Block.rHalf) '' G.support :=
  support_eq_of_figure_eq_map_sup F G (Block.isConfig_halves.1 0) (Block.isConfig_halves.2.1 0)
    (Block.isConfig_halves.1 1) (Block.isConfig_halves.2.1 1) H h

end Diagram

namespace ESRG.Rep

variable {A B A' B' : Boundary C} {P : Set C}

/-- Two ribbon diagrams with surgery ribbons have a juxtaposition: a ribbon diagram with surgery
ribbons whose graph is a juxtaposition of the two graphs, and whose surgery ribbons are those of
the first, retracted into the half `y < 1 / 2` of the cube, and those of the second, retracted
into the half `y > 1 / 2`. -/
theorem exists_juxtaposition (R₁ : ESRG.Rep P A B) (R₂ : ESRG.Rep P A' B') :
    ∃ R : ESRG.Rep P (A.tensor A') (B.tensor B'), R₁.graph.IsTensor R₂.graph R.graph ∧
      R.ribbons = Block.lHalf.moveBands R₁.ribbons ∪ Block.rHalf.moveBands R₂.ribbons := by
  obtain ⟨Λ₁, h₁⟩ := R₁.exists_link
  obtain ⟨Λ₂, h₂⟩ := R₂.exists_link
  obtain ⟨G, hG⟩ := R₁.graph.exists_isTensor R₂.graph
  have hl0 : 0 < Block.lHalf.det := Block.isConfig_halves.1 0
  have hr0 : 0 < Block.rHalf.det := Block.isConfig_halves.1 1
  have hlm : ∀ p ∈ openSquare, Block.lHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 0
  have hrm : ∀ p ∈ openSquare, Block.rHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 1
  have hne : ∀ p ∈ openSquare, ∀ q ∈ openSquare, Block.lHalf.app p ≠ Block.rHalf.app q :=
    Block.isConfig_halves.2.2 0 1 (by decide)
  obtain ⟨Λ, hΛ⟩ := exists_diagram_juxtapose (X := (Boundary.empty : Boundary C))
    (Y := (Boundary.empty : Boundary C)) Λ₁ Λ₂ hl0 hlm hr0 hrm hne
    (by simp [Boundary.empty_pts]) (by simp [Boundary.empty_pts])
  have hGs := Diagram.support_eq_of_figure_eq_map_sup R₁.graph R₂.graph hl0 hlm hr0 hrm G hG
  have hΛs := Diagram.support_eq_of_figure_eq_map_sup Λ₁ Λ₂ hl0 hlm hr0 hrm Λ hΛ
  -- two points over the open square in the two halves are different
  have hsplit : ∀ (p q : ℝ × ℝ × ℝ), (p.1, p.2.1) ∈ openSquare → (q.1, q.2.1) ∈ openSquare →
      Block.tube (fun _ => Block.lHalf) p ≠ Block.tube (fun _ => Block.rHalf) q := by
    intro p q hp hq e
    exact hne _ hp _ hq (Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) e)
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e))
  refine ⟨⟨(G, Block.lHalf.moveBands R₁.ribbons ∪ Block.rHalf.moveBands R₂.ribbons), ?_, Λ,
    ?_, ?_, ?_⟩, hG, rfl⟩
  · intro r
    have hr : G.colouring.ribbon r ∈ range G.colouring.ribbon := mem_range_self r
    rw [G.range_colouring_ribbon, hG] at hr
    obtain ⟨w, hw, e⟩ := hr
    rcases hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩
    · have hc : w₀.2.2.2 ∈ range R₁.graph.colouring.ribbon := by
        rw [R₁.graph.range_colouring_ribbon]
        exact ⟨w₀, hw₀, rfl⟩
      obtain ⟨r₁, hr₁⟩ := hc
      rw [← e]
      show w₀.2.2.2 ∈ P
      rw [← hr₁]
      exact R₁.colour_mem r₁
    · have hc : w₀.2.2.2 ∈ range R₂.graph.colouring.ribbon := by
        rw [R₂.graph.range_colouring_ribbon]
        exact ⟨w₀, hw₀, rfl⟩
      obtain ⟨r₂, hr₂⟩ := hc
      rw [← e]
      show w₀.2.2.2 ∈ P
      rw [← hr₂]
      exact R₂.colour_mem r₂
  · refine Λ.coupons_eq_zero_of_figure_snd ?_
    rw [hΛ]
    show (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
        (Block.tube (fun _ => Block.lHalf) ∘ w.1, w.2)) '' Λ₁.figure.2 ∪
      (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
        (Block.tube (fun _ => Block.rHalf) ∘ w.1, w.2)) '' Λ₂.figure.2 = ∅
    rw [Diagram.figure_snd_eq_empty h₁.1, Diagram.figure_snd_eq_empty h₂.1, image_empty,
      image_empty, union_empty]
  · rw [hGs, hΛs]
    refine disjoint_left.2 ?_
    rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
    · have hqp : q = p := Block.tube_const_injective hl0.ne' e
      subst hqp
      exact disjoint_left.1 h₁.2.1 hp hq
    · exact hsplit p q (R₁.graph.fst_mem_openSquare_of_mem_support hp)
        (Λ₂.fst_mem_openSquare_of_mem_support hq) e.symm
    · exact hsplit q p (Λ₁.fst_mem_openSquare_of_mem_support hq)
        (R₂.graph.fst_mem_openSquare_of_mem_support hp) e
    · have hqp : q = p := Block.tube_const_injective hr0.ne' e
      subst hqp
      exact disjoint_left.1 h₂.2.1 hp hq
  · rw [hΛ, Figure.bands_sup, Figure.bands_map_tube, Figure.bands_map_tube, h₁.2.2, h₂.2.2]

end ESRG.Rep

end RibbonGraphB
