/-
Smooth families of ribbon diagrams inside the tubes of a path of block configurations.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Box.StraightFamily
import Canon.Lemmas.RibbonGraph.TubeMaps

/-!
# Smooth families of diagrams inside tubes

A smooth family of ribbon diagrams may be carried along a path of blocks, and two smooth families
of diagrams that never meet have a smooth family of unions. So a deformation of one diagram inside
the tubes of a path of block configurations deforms the whole.

## Main results

* `RibbonGraphB.Diagram.Family.exists_union`: the union of two families.
* `RibbonGraphB.Diagram.Family.exists_moveAlong`: a family carried along a path of blocks.
* `RibbonGraphB.exists_isDeformationStep_tubes`: a deformation of one diagram inside the tubes.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram.Family

variable {A B A' B' X Y : Boundary C} {I : Set ℝ}

/-- Two maps put together by cases and evaluated at given points. -/
private theorem addCases_apply {m n : ℕ} {α β γ : Type*} (f : Fin m → α → β) (g : Fin n → α → β)
    (φ : γ → α) : (fun r s => Fin.addCases f g r (φ s)) =
      Fin.addCases (fun r s => f r (φ s)) fun r s => g r (φ s) := by
  funext r
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;> simp

/-- **The union of two smooth families of diagrams** that have no point in common at any time. -/
theorem exists_union (F : Family A B I) (G : Family A' B' I)
    (hdisj : ∀ t ht, Disjoint (F.diagram t ht).support (G.diagram t ht).support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) :
    ∃ H : Family X Y I, ∀ t ht,
      (H.diagram t ht).figure = (F.diagram t ht).figure ⊔ (G.diagram t ht).figure := by
  let U : ∀ t ∈ I, Diagram X Y := fun t ht =>
    (F.diagram t ht).union (G.diagram t ht) (hdisj t ht) hX hY
  have hshape : ∀ t ht, (U t ht).shape = ⟨F.graph.sum G.graph, F.colouring.sum G.colouring,
      fun r s => Fin.addCases F.strand G.strand r (t, s),
      fun r s => Fin.addCases F.framing G.framing r (t, s),
      fun c q => Fin.addCases F.plaque G.plaque c (t, q)⟩ := fun t ht => by
    simp only [addCases_apply _ _ (Prod.mk t)]
    rfl
  let S : Family X Y I :=
    { graph := F.graph.sum G.graph
      colouring := F.colouring.sum G.colouring
      strand := Fin.addCases F.strand G.strand
      framing := Fin.addCases F.framing G.framing
      plaque := Fin.addCases F.plaque G.plaque
      strand_contDiffOn := Fin.addCases (by simpa using F.strand_contDiffOn)
        (by simpa using G.strand_contDiffOn)
      framing_contDiffOn := Fin.addCases (by simpa using F.framing_contDiffOn)
        (by simpa using G.framing_contDiffOn)
      plaque_contDiffOn := Fin.addCases (by simpa using F.plaque_contDiffOn)
        (by simpa using G.plaque_contDiffOn)
      exists_diagram := fun t ht => ⟨U t ht, hshape t ht⟩ }
  refine ⟨S, fun t ht => ?_⟩
  rw [← S.eq_diagram (D := U t ht) ht (hshape t ht)]
  exact figure_union _ _ _ _ _

/-- **A smooth family of diagrams carried along a path of blocks.** -/
theorem exists_moveAlong (F : Family A B I) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hdet : ∀ t, 0 < (P t).det) (hm : ∀ t, ∀ p ∈ openSquare, (P t).app p ∈ openSquare)
    (hc : ∀ top, ∀ᶠ t in nhds (level top), P t = P (level top)) :
    ∃ H : Family (A.moveBy (P 0) (hdet 0) (hm 0)) (B.moveBy (P 1) (hdet 1) (hm 1)) I, ∀ t ht,
      (H.diagram t ht).figure = (F.diagram t ht).figure.map (Block.tube P) := by
  let S : Family (A.moveBy (P 0) (hdet 0) (hm 0)) (B.moveBy (P 1) (hdet 1) (hm 1)) I :=
    { graph := F.graph
      colouring := F.colouring
      strand := fun r z => Block.tube P (F.strand r z)
      framing := fun r z => fderiv ℝ (Block.tube P) (F.strand r z) (F.framing r z)
      plaque := fun c z => Block.tube P (F.plaque c z)
      strand_contDiffOn := fun r => (Block.contDiff_tube hP).comp_contDiffOn (F.strand_contDiffOn r)
      framing_contDiffOn := fun r =>
        (((Block.contDiff_tube hP).fderiv_right (m := ∞) (by simp)).comp_contDiffOn
          (F.strand_contDiffOn r)).clm_apply (F.framing_contDiffOn r)
      plaque_contDiffOn := fun c => (Block.contDiff_tube hP).comp_contDiffOn (F.plaque_contDiffOn c)
      exists_diagram := fun t ht => ⟨(F.diagram t ht).moveAlong hP hdet hm hc, rfl⟩ }
  refine ⟨S, fun t ht => ?_⟩
  rw [← S.eq_diagram (D := (F.diagram t ht).moveAlong hP hdet hm hc) ht rfl]
  exact figure_moveAlong _ hP hdet hm hc

end Diagram.Family

/-- One member of a finite family, split off from its supremum. -/
private theorem iSup_eq_sup_compl {κ T : Type*} [Fintype κ] [DecidableEq κ] [CompleteLattice T]
    (f : κ → T) (j : κ) : ⨆ i, f i = (⨆ i ∈ ({j}ᶜ : Finset κ), f i) ⊔ f j := by
  rw [iSup_split_single _ j, sup_comm]
  simp

/-- **A deformation of one diagram inside the tubes deforms the whole**, up to diagrams with the
same figures. -/
theorem exists_isDeformationStep_tubes {κ : Type} [Fintype κ] [DecidableEq κ]
    {A B : κ → Boundary C} (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block}
    (hP : Block.IsPath P) (j : κ) {F F' : Diagram (A j) (B j)} (h : F.IsDeformationStep F')
    {X Y : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) (E E' : Diagram X Y)
    (hE : E.figure = ⨆ i, (Function.update D j F i).figure.map (Block.tube fun t => P t i))
    (hE' : E'.figure = ⨆ i, (Function.update D j F' i).figure.map (Block.tube fun t => P t i)) :
    ∃ Z Z' : Diagram X Y, Z.figure = E.figure ∧ Z.IsDeformationStep Z' ∧
      Z'.figure = E'.figure := by
  obtain ⟨Φ, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 h
  have hPj : ContDiff ℝ ∞ fun t => P t j := contDiff_pi.1 hP.contDiff j
  have hdet : ∀ t, 0 < (P t j).det := fun t => (hP.isConfig t).1 j
  have hm : ∀ t, ∀ p ∈ openSquare, (P t j).app p ∈ openSquare := fun t => (hP.isConfig t).2.1 j
  obtain ⟨M, hM⟩ := Φ.exists_moveAlong hPj hdet hm fun top => by
    filter_upwards [hP.eventually_eq top] with t ht
    rw [ht]
  -- the other tubes
  obtain ⟨X₁, hX₁⟩ := Boundary.exists_pts_eq_biUnion_movePt A (hP.isConfig 0) {j}ᶜ
  obtain ⟨Y₁, hY₁⟩ := Boundary.exists_pts_eq_biUnion_movePt B (hP.isConfig 1) {j}ᶜ
  obtain ⟨E₁, hE₁⟩ := exists_diagram_tubes_finset D hP {j}ᶜ X₁ Y₁ hX₁ hY₁
  obtain ⟨K, hK⟩ := LatticeConjectures.Skein.exists_family_const E₁
  -- the figure of the whole, with one diagram in the tube of the block `j`
  have hsplit : ∀ G : Diagram (A j) (B j), (⨆ i, (Function.update D j G i).figure.map
      (Block.tube fun t => P t i)) = E₁.figure ⊔ G.figure.map (Block.tube fun t => P t j) := by
    intro G
    rw [iSup_eq_sup_compl _ j, Function.update_self, hE₁]
    congr 1
    exact iSup_congr fun i => iSup_congr fun hi => by
      rw [Function.update_of_ne (by simpa using hi)]
  obtain ⟨S, hS⟩ := K.exists_union M (X := X) (Y := Y)
    (fun t ht => by
      rw [hK]
      exact Diagram.disjoint_support_of_tubes D hP (by simp) E₁ hE₁ _ _ (hM t ht))
    (by
      rw [hX, hX₁]
      exact iSup_eq_sup_compl (fun i => Boundary.movePt (P 0 i) '' (A i).pts) j)
    (by
      rw [hY, hY₁]
      exact iSup_eq_sup_compl (fun i => Boundary.movePt (P 1 i) '' (B i).pts) j)
  refine ⟨S.diagram 0 (left_mem_Icc.2 zero_le_one), S.diagram 1 (right_mem_Icc.2 zero_le_one), ?_,
    Diagram.isDeformationStep_iff_exists_family.2 ⟨S, rfl, rfl⟩, ?_⟩
  · rw [hS, hK, hM, ← Φ.eq_diagram (left_mem_Icc.2 zero_le_one) h₀, hE, hsplit]
  · rw [hS, hK, hM, ← Φ.eq_diagram (right_mem_Icc.2 zero_le_one) h₁, hE', hsplit]

end RibbonGraphB

end
