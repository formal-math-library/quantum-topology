/-
The value of a family of ribbon diagrams is not changed when the diagrams are carried along a
path of block configurations.
-/
import Canon.Lemmas.RibbonGraph.SlideMaps
import Canon.Lemmas.RibbonGraph.Eval.Slides
import Canon.Lemmas.RibbonGraph.EvalLaws.IsomorphicVal
import Canon.Lemmas.RibbonGraph.EvalLaws.StackVal
import Canon.Lemmas.RibbonGraph.EvalLaws.TensorAnnular
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree

/-!
# The value of diagrams carried along a path of blocks

Let a finite family of ribbon diagrams between centred boundaries sit inside the blocks of the
start of a path of block configurations that keep the first coordinate, and inside the blocks
of its end. The vertical ribbons over the bottoms and over the tops of the diagrams, carried
along the path, are diagrams without coupons whose ribbons are nowhere horizontal; their values
are identities. The stack of the first family below the carried tops is isomorphic to the stack
of the carried bottoms below the second family. So the two families have the same value, up to
the equalities of the evaluations of their boundaries.

* `RibbonGraphB.Diagram.val_comp_eqToHom_of_tubes`: the value of a family of diagrams inside
  the blocks of the start of a path is the value of the family inside the blocks of its end.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

namespace Diagram

/-- **The value of a family of diagrams carried along a path of blocks.** Let `D` be a finite
family of diagrams between centred boundaries and `P` a path of block configurations that keep
the first coordinate. Let `T` be a diagram formed by the family inside the blocks of the start
of the path and `T'` a diagram formed by it inside the blocks of the end, both without annular
ribbons and between centred boundaries. Then `T` and `T'` have the same value, between the
equalities of the evaluations of their bottoms and of their tops. -/
theorem val_comp_eqToHom_of_tubes {κ : Type} [Fintype κ] {A B : κ → Boundary V}
    (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block} (hP : Block.IsPath P)
    (hx : ∀ t j p, ((P t j).app p).1 = p.1)
    (hA : ∀ j, (A j).IsCentred) (hB : ∀ j, (B j).IsCentred)
    {X₀ X₁ Y₀ Y₁ : Boundary V} (hX₀c : X₀.IsCentred) (hX₁c : X₁.IsCentred)
    (hY₀c : Y₀.IsCentred) (hY₁c : Y₁.IsCentred)
    (hX₀ : X₀.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hX₁ : X₁.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (hY₀ : Y₀.pts = ⋃ j, Boundary.movePt (P 0 j) '' (B j).pts)
    (hY₁ : Y₁.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts)
    {T : Diagram X₀ Y₀} {T' : Diagram X₁ Y₁}
    (hT : T.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 0 j))
    (hT' : T'.figure = ⨆ j, (D j).figure.map (Block.tube fun _ => P 1 j))
    (hann : ∀ r, T.graph.annular r = false) (hann' : ∀ r, T'.graph.annular r = false)
    (hwX : X₀.pointList.map Boundary.ptObj = X₁.pointList.map Boundary.ptObj)
    (hwY : Y₀.pointList.map Boundary.ptObj = Y₁.pointList.map Boundary.ptObj) :
    T.val hθ hX₀c hY₀c ≫ eqToHom (congrArg tensorList hwY) =
      eqToHom (congrArg tensorList hwX) ≫ T'.val hθ hX₁c hY₁c := by
  have hPj : ∀ j, ContDiff ℝ ∞ fun t => P t j := fun j => contDiff_pi.1 hP.contDiff j
  -- the carried vertical ribbons over the tops and over the bottoms
  obtain ⟨M, hM⟩ := exists_diagram_tubeFigure B hP Y₀ Y₁ hY₀ hY₁
  obtain ⟨M', hM'⟩ := exists_diagram_tubeFigure A hP X₀ X₁ hX₀ hX₁
  obtain ⟨L, hL⟩ := T.exists_isStack M
  obtain ⟨R, hR⟩ := M'.exists_isStack T'
  have hiso : L.Isomorphic R := isomorphic_stack_tubes_comm D hP hX₀ hY₁ hT hM hM' hT' hL hR
  -- they lie in the centre plane, are nowhere horizontal and are framed towards the viewer
  have hMup : ∀ z ∈ M.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
    intro z hz
    rw [hM, Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact (hB j).upright_tubeFigure (hPj j) (fun t p => hx t j p) z hj
  have hM'up : ∀ z ∈ M'.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
    intro z hz
    rw [hM', Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact (hA j).upright_tubeFigure (hPj j) (fun t p => hx t j p) z hj
  have hM0 : M.graph.coupons = 0 := M.coupons_eq_zero_of_figure (by
    rw [hM, Prod.snd_iSup]
    simp [Boundary.tubeFigure_snd])
  have hM'0 : M'.graph.coupons = 0 := M'.coupons_eq_zero_of_figure (by
    rw [hM', Prod.snd_iSup]
    simp [Boundary.tubeFigure_snd])
  have hMmono : M.IsMonotone := fun r _ hs => M.upright_of_figure hMup r hs
  have hM'mono : M'.IsMonotone := fun r _ hs => M'.upright_of_figure hM'up r hs
  -- the two stacks have no annular ribbon
  have hLann : ∀ r, L.graph.annular r = false :=
    hL.annular_eq_false_of_rising_right hann fun z hz => (hMup z hz).2.1
  have hRann : ∀ r, R.graph.annular r = false :=
    hR.annular_eq_false_of_rising_left hann' fun z hz => (hM'up z hz).2.1
  have e1 := hL.val_eq hθ hLann hX₀c hY₀c hY₁c
  have e2 := hR.val_eq hθ hRann hX₀c hX₁c hY₁c
  have e3 := hiso.val_eq hθ hX₀c hY₁c hLann
  rw [hMmono.val_eq hθ hM0 hY₀c hY₁c hwY] at e1
  rw [hM'mono.val_eq hθ hM'0 hX₀c hX₁c hwX] at e2
  rw [← e1, ← e2, e3]

end Diagram

end RibbonGraphB

end
