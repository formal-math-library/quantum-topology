/-
The zigzag of a cap and a cup over an object of the category of ribbon diagrams over the square
is isotopic to a straight slide of the vertical ribbons (Cooke, Excision of skein categories
and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.ArcsPush
import Canon.Lemmas.RibbonGraph.PathHom
import Canon.Lemmas.RibbonGraph.StrandIsotopy
import Canon.Lemmas.RibbonGraph.ZigzagFamily
import Canon.Lemmas.RibbonGraph.ZigzagFigure
import Canon.Lemmas.RibbonGraph.ZigzagTangent

/-!
# The zigzag identities in standard position

In standard position the square is cut into three strips in the second coordinate. The zigzag
over an object is the stack of two diagrams: below, the arcs over the object with their ends on
the top, in the first two strips, beside the vertical ribbons over the object in the third
strip; above, the vertical ribbons in the first strip beside the arcs with their ends on the
bottom, in the last two strips. This file proves that the morphism of this stack is the
morphism of the vertical ribbons that slide straight from the third strip to the first, and the
same for the reflected zigzag over the dual object. These are the zigzag identities of the
duals of the category of ribbon diagrams, up to the slides that move the strips into place.

The proof applies the isotopy along a family of framed curves
(`RibbonGraphB.Diagram.exists_isotopic_of_curves`) to the family of curves `RibbonGraphB.zigCurve`,
which joins the slide to the zigzag.

## Main results

* `RibbonGraphB.Diagram.exists_isotopic_zigStrand`: a diagram of the straight slide is isotopic
  to a diagram whose ribbons are the ribbons of the zigzag.
* `RibbonGraphB.Diagram.isomorphic_zigzag`, `RibbonGraphB.Diagram.isomorphic_zigzag_dual`: every
  stack of the two diagrams of the zigzag is isomorphic to every diagram of the slide.
* `RibbonGraphB.stackHom_toHom_zigzag`, `RibbonGraphB.stackHom_toHom_zigzag_dual`: the two
  zigzag identities in standard position, as equalities of morphisms.
-/

open CategoryTheory Set
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The straightening of the zigzag as an isotopy of diagrams. Let `c` and `c'` be admissible
pushes for the object `P`, and let the figure of the diagram `S` be the union of the ribbons
along the curves of the straight slide, the curves `zigCurve mir c c'` at the time `0`, over the
points of `P`, with directions given by non-zero numbers `σ`. Then the union of the ribbons of
the zigzag over the points of `P`, along the curves `zigStrand mir c c'` framed by `zigFrame`,
with the same colours and directions, is the figure of a diagram, and `S` is isotopic to it. -/
theorem Diagram.exists_isotopic_zigStrand (mir : Bool) (P : Boundary C) {c c' : ℝ}
    (hc : P.IsPush c) (hc' : P.IsPush c') {X Y : Boundary C} (S : Diagram X Y)
    (σ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool → ℝ) (hσ : ∀ a, σ a ≠ 0)
    (hS : S.figure = ⨆ a ∈ P.pts,
      curveFigure (zigCurve mir c c' a.1 0) (zigFraming a.2.1 0) (σ a) a.2.2.1) :
    ∃ D' : Diagram X Y,
      D'.figure = (⨆ a ∈ P.pts,
        curveFigure (zigStrand mir c c' a.1) (zigFrame a.2.1) (σ a) a.2.2.1) ∧
      ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, S.IsIsotopy H D' := by
  have : Finite ↥P.pts := P.finite.to_subtype
  obtain ⟨D', hD', hiso⟩ := Diagram.exists_isotopic_of_curves (ι := ↥P.pts) S
    (fun i => σ i.1) (fun i => hσ i.1) (fun i => i.1.2.2.1)
    (fun i => zigCurve mir c c' i.1.1) (fun i => zigFraming i.1.2.1)
    (fun i => contDiff_zigCurve mir c c' i.1.1) (fun i => contDiff_zigFraming i.1.2.1)
    (by rw [hS, iSup_subtype'])
    (fun i τ => by rw [zigCurve_zero])
    (fun i => (i.1.2.1.1, i.1.2.1.2 / 3, 0)) (fun i => rfl)
    (fun i τ => zigFraming_zero i.1.2.1 τ)
    ⟨1 / 12, by norm_num, fun i u τ h =>
      have h' : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ := h.imp_right fun h => by linarith
      ⟨zigCurve_of_le_or_ge mir c c' i.1.1 u h', zigFraming_of_le_or_ge i.1.2.1 u h'⟩⟩
    (fun u _ i j τ _ τ' _ h => by
      obtain ⟨hpq, hτ⟩ := zigCurve_injective mir (P.mem_openSquare i.1 i.2).2
        (P.mem_openSquare j.1 j.2).2
        (fun w hw e => congrArg Prod.fst ((hc.combo hc' hw).injOn i.2 j.2 e)) h
      exact ⟨Subtype.ext (P.position_injective i.1 i.2 j.1 j.2 hpq), hτ⟩)
    (fun u _ i τ _ =>
      linearIndependent_deriv_zigCurve_zigFraming mir c c' i.1.1 (P.framing_ne_zero i.1 i.2) u τ)
    (fun u _ i τ hτ => zigCurve_mem_openCube mir (P.mem_openSquare i.1 i.2) hc.1 hc'.1
      (hc.2.1 i.1 i.2) (hc'.2.1 i.1 i.2) u hτ)
  refine ⟨D', ?_, hiso⟩
  rw [hD', iSup_subtype']
  exact iSup_congr fun i => curveFigure_zigCurve_one mir c c' i.1.1 i.1.2.1 (σ i.1) i.1.2.2.1

/-- **The zigzag of a cap and a cup is isotopic to a slide.** Let `c` and `c'` be admissible
pushes for the object `P`. Let `T₁` be a diagram of the arcs over `P` with their ends on the
top, pushed by `c`, in the strip `y < 2 / 3`, beside the vertical ribbons over `P` in the strip
`2 / 3 < y`, and `T₂` a diagram of the vertical ribbons over `P` in the strip `y < 1 / 3` beside
the arcs over `P` with their ends on the bottom, pushed by `c'`, in the strip `1 / 3 < y`. Every
stack of `T₁` below `T₂` is isomorphic to every diagram of the vertical ribbons over `P` that
slide straight from the strip `2 / 3 < y` to the strip `y < 1 / 3`. -/
theorem Diagram.isomorphic_zigzag (P : Boundary C) {c c' : ℝ} (hc : P.IsPush c)
    (hc' : P.IsPush c') {X₃ W X₁ : Boundary C} {T₁ : Diagram X₃ W} {T₂ : Diagram W X₁}
    {H S : Diagram X₃ X₁} (hH : T₁.IsStack T₂ H)
    (h₁ : T₁.figure = (P.arcsFigure true c).map (Block.tube fun _ => Block.lTwoThirds) ⊔
      P.cylinder.map (Block.tube fun _ => Block.rThird))
    (h₂ : T₂.figure = P.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
      (P.arcsFigure false c').map (Block.tube fun _ => Block.rTwoThirds))
    (hS : S.figure = P.tubeFigure (Block.slide Block.rThird Block.lThird)) :
    H.Isomorphic S := by
  have hfig : H.figure = ⨆ a ∈ P.pts,
      curveFigure (zigStrand false c c' a.1) (zigFrame a.2.1) (outward a.2.2.2) a.2.2.1 := by
    rw [← Boundary.zigzagFigure_eq P c c', ← h₁, ← h₂]
    exact Prod.ext hH.1 hH.2
  obtain ⟨D', hD', hiso⟩ := Diagram.exists_isotopic_zigStrand false P hc hc' S
    (fun a => outward a.2.2.2) (fun a => outward_ne_zero _)
    (hS.trans (Boundary.tubeFigure_slide_rThird_lThird P c c'))
  exact (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq (hD'.trans hfig.symm))).trans
    _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.inl hiso)))

/-- **The reflected zigzag of a cap and a cup is isotopic to a slide.** Let `c` and `c'` be
admissible pushes for the object `P`. Let `T₁` be a diagram of the vertical ribbons over the
dual of `P` in the strip `y < 1 / 3` beside the arcs over `P` with their ends on the top, pushed
by `c`, in the strip `1 / 3 < y`, and `T₂` a diagram of the arcs over `P` with their ends on the
bottom, pushed by `c'`, in the strip `y < 2 / 3`, beside the vertical ribbons over the dual of
`P` in the strip `2 / 3 < y`. Every stack of `T₁` below `T₂` is isomorphic to every diagram of
the vertical ribbons over the dual of `P` that slide straight from the strip `y < 1 / 3` to the
strip `2 / 3 < y`. -/
theorem Diagram.isomorphic_zigzag_dual (P : Boundary C) {c c' : ℝ} (hc : P.IsPush c)
    (hc' : P.IsPush c') {X₁ W X₃ : Boundary C} {T₁ : Diagram X₁ W} {T₂ : Diagram W X₃}
    {H S : Diagram X₁ X₃} (hH : T₁.IsStack T₂ H)
    (h₁ : T₁.figure = P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
      (P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds))
    (h₂ : T₂.figure = (P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds) ⊔
      P.dual.cylinder.map (Block.tube fun _ => Block.rThird))
    (hS : S.figure = P.dual.tubeFigure (Block.slide Block.lThird Block.rThird)) :
    H.Isomorphic S := by
  have hfig : H.figure = ⨆ a ∈ P.pts,
      curveFigure (zigStrand true c c' a.1) (zigFrame a.2.1) (-outward a.2.2.2) a.2.2.1 := by
    rw [← Boundary.zigzagFigure_mirror_eq P c c', ← h₁, ← h₂]
    exact Prod.ext hH.1 hH.2
  obtain ⟨D', hD', hiso⟩ := Diagram.exists_isotopic_zigStrand true P hc hc' S
    (fun a => -outward a.2.2.2) (fun a => neg_ne_zero.2 (outward_ne_zero _))
    (hS.trans (Boundary.dual_tubeFigure_slide_lThird_rThird P c c'))
  exact (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq (hD'.trans hfig.symm))).trans
    _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.inl hiso)))

variable (k : Type w) [CommRing k]

/-- **The zigzag identity in standard position.** Let `c` and `c'` be admissible pushes for the
object `P`. Stack the diagram of the arcs over `P` with their ends on the top, pushed by `c`, in
the strip `y < 2 / 3`, beside the vertical ribbons over `P` in the strip `2 / 3 < y`, below the
diagram of the vertical ribbons over `P` in the strip `y < 1 / 3` beside the arcs over `P` with
their ends on the bottom, pushed by `c'`, in the strip `1 / 3 < y`. The morphism of the stack is
the morphism of the vertical ribbons over `P` that slide straight from the strip `2 / 3 < y` to
the strip `y < 1 / 3`. -/
theorem stackHom_toHom_zigzag (P : Boundary C) {c c' : ℝ} (hc : P.IsPush c) (hc' : P.IsPush c')
    {X₃ W X₁ : Boundary C} (T₁ : Diagram X₃ W) (T₂ : Diagram W X₁) (S : Diagram X₃ X₁)
    (h₁ : T₁.figure = (P.arcsFigure true c).map (Block.tube fun _ => Block.lTwoThirds) ⊔
      P.cylinder.map (Block.tube fun _ => Block.rThird))
    (h₂ : T₂.figure = P.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
      (P.arcsFigure false c').map (Block.tube fun _ => Block.rTwoThirds))
    (hS : S.figure = P.tubeFigure (Block.slide Block.rThird Block.lThird)) :
    RibbonCat.stackHom k (T₁.toHom k) (T₂.toHom k) = S.toHom k := by
  obtain ⟨H, hH⟩ := T₁.exists_isStack T₂
  rw [RibbonCat.stackHom_toHom k hH]
  exact Diagram.toHom_eq_of_isomorphic k (Diagram.isomorphic_zigzag P hc hc' hH h₁ h₂ hS)

/-- **The reflected zigzag identity in standard position.** Let `c` and `c'` be admissible
pushes for the object `P`. Stack the diagram of the vertical ribbons over the dual of `P` in the
strip `y < 1 / 3` beside the arcs over `P` with their ends on the top, pushed by `c`, in the
strip `1 / 3 < y`, below the diagram of the arcs over `P` with their ends on the bottom, pushed
by `c'`, in the strip `y < 2 / 3`, beside the vertical ribbons over the dual of `P` in the strip
`2 / 3 < y`. The morphism of the stack is the morphism of the vertical ribbons over the dual of
`P` that slide straight from the strip `y < 1 / 3` to the strip `2 / 3 < y`. -/
theorem stackHom_toHom_zigzag_dual (P : Boundary C) {c c' : ℝ} (hc : P.IsPush c)
    (hc' : P.IsPush c') {X₁ W X₃ : Boundary C} (T₁ : Diagram X₁ W) (T₂ : Diagram W X₃)
    (S : Diagram X₁ X₃)
    (h₁ : T₁.figure = P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
      (P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds))
    (h₂ : T₂.figure = (P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds) ⊔
      P.dual.cylinder.map (Block.tube fun _ => Block.rThird))
    (hS : S.figure = P.dual.tubeFigure (Block.slide Block.lThird Block.rThird)) :
    RibbonCat.stackHom k (T₁.toHom k) (T₂.toHom k) = S.toHom k := by
  obtain ⟨H, hH⟩ := T₁.exists_isStack T₂
  rw [RibbonCat.stackHom_toHom k hH]
  exact Diagram.toHom_eq_of_isomorphic k (Diagram.isomorphic_zigzag_dual P hc hc' hH h₁ h₂ hS)

end RibbonGraphB

end
