/-
Labelled ribbon graphs of two ribbon diagrams with surgery ribbons side by side.
-/
import Canon.SurgeredRibbon.Labelled
import Canon.RibbonDiagram.Figure
import Canon.Lemmas.SurgeredRibbon.Beside
import Canon.Lemmas.SurgeredRibbon.Recolour
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Labelled ribbon graphs of two ribbon diagrams with surgery ribbons side by side

The surgery ribbons of a juxtaposition of two ribbon diagrams with surgery ribbons are labelled
by the pairs of labellings of the two diagrams, the labelled ribbon graph is then the
juxtaposition of the two labelled ribbon graphs, and it is drawn by the juxtaposition of two
expressions in elementary graphs that draw the two.  With the formula for a weighted sum over
the labellings of a disjoint union, these are the steps of the proof that the bracket of a
juxtaposition is the tensor product of the brackets.

## Main results

* `sum_piFinset_prod_smul_sumEquiv`: a weighted sum over the labellings of a disjoint union.
* `CategoryTheory.sum_smul_tensorHom_sum_smul`: the tensor product of two linear combinations.
* `RibbonGraphB.Diagram.IsSurgeryLink.juxtapose`: closed ribbons beside two diagrams, side by
  side.
* `RibbonGraphB.Diagram.exists_juxtaposition_strand`: a juxtaposition of two diagrams without
  ends, with its ribbons.
* `RibbonGraphB.ESRG.Rep.exists_labelling_juxtaposition`: the labellings of a juxtaposition.
* `RibbonGraphB.ESRG.Rep.exists_figure_eq_tensor_juxtaposition`: the labelled ribbon graph of a
  juxtaposition is drawn by the juxtaposition of two expressions.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

/-- A sum over the assignments of a label to the members of a type that is the disjoint union of
two types, of the values of a map that is additive and homogeneous in each of two arguments,
weighted by the products of the weights of the labels: the value at the two sums over the
assignments on the two types. -/
theorem sum_piFinset_prod_smul_sumEquiv {ι₁ ι₂ ι β K M₁ M₂ M : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι] [CommSemiring K]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M] [Module K M₁] [Module K M₂]
    [Module K M] (e : ι₁ ⊕ ι₂ ≃ ι) (L : Finset β) (w : β → K) (T : M₁ → M₂ → M)
    (hT : ∀ (s : Finset (ι₁ → β)) (t : Finset (ι₂ → β)) (a : (ι₁ → β) → K) (b : (ι₂ → β) → K)
      (f : (ι₁ → β) → M₁) (g : (ι₂ → β) → M₂),
      T (∑ i ∈ s, a i • f i) (∑ j ∈ t, b j • g j) = ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • T (f i) (g j))
    (v₁ : (ι₁ → β) → M₁) (v₂ : (ι₂ → β) → M₂) :
    ∑ c ∈ Fintype.piFinset fun _ : ι => L,
        (∏ r, w (c r)) • T (v₁ fun r => c (e (Sum.inl r))) (v₂ fun r => c (e (Sum.inr r))) =
      T (∑ c ∈ Fintype.piFinset fun _ : ι₁ => L, (∏ r, w (c r)) • v₁ c)
        (∑ c ∈ Fintype.piFinset fun _ : ι₂ => L, (∏ r, w (c r)) • v₂ c) := by
  rw [hT, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun c => (fun r => c (e (Sum.inl r)), fun r => c (e (Sum.inr r))))
    (fun p r => Sum.elim p.1 p.2 (e.symm r)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [Fintype.mem_piFinset] at hc
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun r => hc _, fun r => hc _⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro r
    obtain ⟨x, rfl⟩ := e.surjective r
    rcases x with r₁ | r₂
    · simpa using hp.1 r₁
    · simpa using hp.2 r₂
  · intro c _
    funext r
    obtain ⟨x, rfl⟩ := e.surjective r
    rcases x with r₁ | r₂ <;> simp
  · intro p _
    simp
  · intro c _
    congr 1
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' X Y : Boundary C}

/-- Two points of the cube over the open square, moved into the two halves of the cube, are
different. -/
theorem tube_lHalf_ne_tube_rHalf {p q : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ openSquare)
    (hq : (q.1, q.2.1) ∈ openSquare) :
    Block.tube (fun _ => Block.lHalf) p ≠ Block.tube (fun _ => Block.rHalf) q := fun e =>
  Block.isConfig_halves.2.2 0 1 (by decide) _ hp _ hq
    (Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) e) (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e))

/-- The colours of a diagram whose figure is the union of the figures of two diagrams moved by
two maps of space are colours of the two diagrams. -/
theorem colour_mem_of_figure_eq_map_sup (F : Diagram A B) (G : Diagram A' B')
    {g g' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (E : Diagram X Y)
    (h : E.figure = F.figure.map g ⊔ G.figure.map g') {P : Set C}
    (hF : ∀ r, F.colouring.ribbon r ∈ P) (hG : ∀ r, G.colouring.ribbon r ∈ P)
    (r : Fin E.graph.ribbons) : E.colouring.ribbon r ∈ P := by
  have hr : E.colouring.ribbon r ∈ range E.colouring.ribbon := mem_range_self r
  rw [E.range_colouring_ribbon, h] at hr
  obtain ⟨w, hw, e⟩ := hr
  rcases hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩
  · have hc : w₀.2.2.2 ∈ range F.colouring.ribbon := by
      rw [F.range_colouring_ribbon]
      exact ⟨w₀, hw₀, rfl⟩
    obtain ⟨r₁, hr₁⟩ := hc
    rw [← e]
    show w₀.2.2.2 ∈ P
    rw [← hr₁]
    exact hF r₁
  · have hc : w₀.2.2.2 ∈ range G.colouring.ribbon := by
      rw [G.range_colouring_ribbon]
      exact ⟨w₀, hw₀, rfl⟩
    obtain ⟨r₂, hr₂⟩ := hc
    rw [← e]
    show w₀.2.2.2 ∈ P
    rw [← hr₂]
    exact hG r₂

/-- Closed ribbons beside two diagrams, side by side: if `Λ₁` puts directions and colours on
the surgery ribbons `S₁` beside `Γ₁`, and `Λ₂` on the surgery ribbons `S₂` beside `Γ₂`, then a
juxtaposition of `Λ₁` and `Λ₂` puts directions and colours, beside a juxtaposition of `Γ₁` and
`Γ₂`, on the surgery ribbons `S₁`, retracted into the half `y < 1 / 2` of the cube, and `S₂`,
retracted into the half `y > 1 / 2`. -/
theorem IsSurgeryLink.juxtapose {Γ₁ : Diagram A B} {Γ₂ : Diagram A' B'}
    {S₁ S₂ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {Λ₁ Λ₂ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h₁ : Γ₁.IsSurgeryLink S₁ Λ₁) (h₂ : Γ₂.IsSurgeryLink S₂ Λ₂)
    {G : Diagram (A.tensor A') (B.tensor B')} (hG : Γ₁.IsTensor Γ₂ G)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = Λ₁.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      Λ₂.figure.map (Block.tube fun _ => Block.rHalf)) :
    G.IsSurgeryLink (Block.lHalf.moveBands S₁ ∪ Block.rHalf.moveBands S₂) Λ := by
  have hl0 : 0 < Block.lHalf.det := Block.isConfig_halves.1 0
  have hr0 : 0 < Block.rHalf.det := Block.isConfig_halves.1 1
  have hlm : ∀ p ∈ openSquare, Block.lHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 0
  have hrm : ∀ p ∈ openSquare, Block.rHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 1
  have hGs := IsTensor.support_eq hG
  have hΛs := support_eq_of_figure_eq_map_sup Λ₁ Λ₂ hl0 hlm hr0 hrm Λ hΛ
  refine ⟨?_, ?_, ?_⟩
  · refine Λ.coupons_eq_zero_of_figure_snd ?_
    rw [hΛ]
    show (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
        (Block.tube (fun _ => Block.lHalf) ∘ w.1, w.2)) '' Λ₁.figure.2 ∪
      (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
        (Block.tube (fun _ => Block.rHalf) ∘ w.1, w.2)) '' Λ₂.figure.2 = ∅
    rw [figure_snd_eq_empty h₁.1, figure_snd_eq_empty h₂.1, image_empty, image_empty,
      union_empty]
  · rw [hGs, hΛs]
    refine disjoint_left.2 ?_
    rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
    · have hqp : q = p := Block.tube_const_injective hl0.ne' e
      subst hqp
      exact disjoint_left.1 h₁.2.1 hp hq
    · exact tube_lHalf_ne_tube_rHalf (Γ₁.fst_mem_openSquare_of_mem_support hp)
        (Λ₂.fst_mem_openSquare_of_mem_support hq) e.symm
    · exact tube_lHalf_ne_tube_rHalf (Λ₁.fst_mem_openSquare_of_mem_support hq)
        (Γ₂.fst_mem_openSquare_of_mem_support hp) e
    · have hqp : q = p := Block.tube_const_injective hr0.ne' e
      subst hqp
      exact disjoint_left.1 h₂.2.1 hp hq
  · rw [hΛ, Figure.bands_sup, Figure.bands_map_tube, Figure.bands_map_tube, h₁.2.2, h₂.2.2]

/-- Two diagrams without ends have a juxtaposition whose ribbons are the ribbons of the first,
retracted into the half `y < 1 / 2` of the cube, and the ribbons of the second, retracted into
the half `y > 1 / 2`, with their parametrisations. -/
theorem exists_juxtaposition_strand
    (Λ₁ Λ₂ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (e : Fin Λ₁.graph.ribbons ⊕ Fin Λ₂.graph.ribbons ≃ Fin Λ.graph.ribbons),
      Λ.figure = Λ₁.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        Λ₂.figure.map (Block.tube fun _ => Block.rHalf) ∧
      (∀ r s, Λ.strand (e (Sum.inl r)) s = Block.tube (fun _ => Block.lHalf) (Λ₁.strand r s)) ∧
      ∀ r s, Λ.strand (e (Sum.inr r)) s = Block.tube (fun _ => Block.rHalf) (Λ₂.strand r s) := by
  have hl0 : 0 < Block.lHalf.det := Block.isConfig_halves.1 0
  have hr0 : 0 < Block.rHalf.det := Block.isConfig_halves.1 1
  have hlm : ∀ p ∈ openSquare, Block.lHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 0
  have hrm : ∀ p ∈ openSquare, Block.rHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 1
  have hdisj : Disjoint (Λ₁.moveBy Block.lHalf hl0 hlm).support
      (Λ₂.moveBy Block.rHalf hr0 hrm).support := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨p₀, h₀, rfl⟩ := Λ₁.exists_of_mem_support_moveBy Block.lHalf hl0 hlm hp
    obtain ⟨q₀, h₀', hq⟩ := Λ₂.exists_of_mem_support_moveBy Block.rHalf hr0 hrm hp'
    exact tube_lHalf_ne_tube_rHalf (Λ₁.fst_mem_openSquare_of_mem_support h₀)
      (Λ₂.fst_mem_openSquare_of_mem_support h₀') hq
  have hX : (Boundary.empty : Boundary C).pts =
      ((Boundary.empty : Boundary C).moveBy Block.lHalf hl0 hlm).pts ∪
        ((Boundary.empty : Boundary C).moveBy Block.rHalf hr0 hrm).pts := by
    simp [Boundary.moveBy, Boundary.empty_pts]
  refine ⟨(Λ₁.moveBy Block.lHalf hl0 hlm).union (Λ₂.moveBy Block.rHalf hr0 hrm) hdisj hX hX,
    finSumFinEquiv, ?_, fun r s => ?_, fun r s => ?_⟩
  · rw [figure_union, figure_moveBy, figure_moveBy]
  · exact congrFun (Fin.addCases_left (motive := fun _ => ℝ → ℝ × ℝ × ℝ) r) s
  · exact congrFun (Fin.addCases_right (motive := fun _ => ℝ → ℝ × ℝ × ℝ) r) s

end Diagram

namespace ESRG.Rep

variable {P : Set C}

/-- Directions and labels on the surgery ribbons of two ribbon diagrams with surgery ribbons
give directions and labels on the surgery ribbons of a juxtaposition of the two: if the first
are the directions of the closed ribbons `Λ₁` and `Λ₂` with the labels that `c` gives to their
ribbons, the last are the directions of a juxtaposition `Λ` of `Λ₁` and `Λ₂`, with the labels
`c`. -/
theorem exists_labelling_juxtaposition {A B A' B' : Boundary C} {L : Set C}
    {R₁ : ESRG.Rep P A B} {R₂ : ESRG.Rep P A' B'} {R : ESRG.Rep P (A.tensor A') (B.tensor B')}
    (hG : R₁.graph.IsTensor R₂.graph R.graph)
    (hR : R.ribbons = Block.lHalf.moveBands R₁.ribbons ∪ Block.rHalf.moveBands R₂.ribbons)
    {Λ₁ Λ₂ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (e : Fin Λ₁.graph.ribbons ⊕ Fin Λ₂.graph.ribbons ≃ Fin Λ.graph.ribbons)
    (hΛ : Λ.figure = Λ₁.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      Λ₂.figure.map (Block.tube fun _ => Block.rHalf))
    (hl : ∀ r s, Λ.strand (e (Sum.inl r)) s = Block.tube (fun _ => Block.lHalf) (Λ₁.strand r s))
    (hr : ∀ r s, Λ.strand (e (Sum.inr r)) s = Block.tube (fun _ => Block.rHalf) (Λ₂.strand r s))
    (c : Fin Λ.graph.ribbons → C) {l₁ : R₁.Labelling L} {l₂ : R₂.Labelling L}
    (h₁ : l₁.link.figure.1 = {z | ∃ (Y : C) (r : Fin Λ₁.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
      (z.1, z.2.1, z.2.2.1, Y) ∈ Λ₁.figure.1 ∧ z.1 = Λ₁.strand r s ∧
        z.2.2.2 = c (e (Sum.inl r))})
    (h₂ : l₂.link.figure.1 = {z | ∃ (Y : C) (r : Fin Λ₂.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
      (z.1, z.2.1, z.2.2.1, Y) ∈ Λ₂.figure.1 ∧ z.1 = Λ₂.strand r s ∧
        z.2.2.2 = c (e (Sum.inr r))}) :
    ∃ l : R.Labelling L,
      l.link.figure.1 = {z | ∃ (Y : C) (r : Fin Λ.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
        (z.1, z.2.1, z.2.2.1, Y) ∈ Λ.figure.1 ∧ z.1 = Λ.strand r s ∧ z.2.2.2 = c r} ∧
      l.link.figure = l₁.link.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        l₂.link.figure.map (Block.tube fun _ => Block.rHalf) := by
  have hl0 : 0 < Block.lHalf.det := Block.isConfig_halves.1 0
  have hr0 : 0 < Block.rHalf.det := Block.isConfig_halves.1 1
  have hlm : ∀ p ∈ openSquare, Block.lHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 0
  have hrm : ∀ p ∈ openSquare, Block.rHalf.app p ∈ openSquare := Block.isConfig_halves.2.1 1
  obtain ⟨M, hM⟩ := exists_diagram_juxtapose (X := (Boundary.empty : Boundary C))
    (Y := (Boundary.empty : Boundary C)) l₁.link l₂.link hl0 hlm hr0 hrm
    (Block.isConfig_halves.2.2 0 1 (by decide))
    (by simp [Boundary.empty_pts]) (by simp [Boundary.empty_pts])
  have hlink : R.graph.IsSurgeryLink R.ribbons M := by
    rw [hR]
    exact Diagram.IsSurgeryLink.juxtapose l₁.2.1 l₂.2.1 hG hM
  refine ⟨⟨M, hlink, Diagram.colour_mem_of_figure_eq_map_sup l₁.link l₂.link M hM l₁.2.2
    l₂.2.2⟩, ?_, hM⟩
  show M.figure.1 = _
  rw [hM, hΛ]
  ext z
  constructor
  · rintro (⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩)
    · rw [h₁] at hz₀
      obtain ⟨Y, r, s, hs, hY, hz, hcol⟩ := hz₀
      refine ⟨Y, e (Sum.inl r), s, hs, Or.inl ⟨(z₀.1, z₀.2.1, z₀.2.2.1, Y), hY, rfl⟩, ?_, hcol⟩
      show Block.tube (fun _ => Block.lHalf) z₀.1 = Λ.strand (e (Sum.inl r)) s
      rw [hl, hz]
    · rw [h₂] at hz₀
      obtain ⟨Y, r, s, hs, hY, hz, hcol⟩ := hz₀
      refine ⟨Y, e (Sum.inr r), s, hs, Or.inr ⟨(z₀.1, z₀.2.1, z₀.2.2.1, Y), hY, rfl⟩, ?_, hcol⟩
      show Block.tube (fun _ => Block.rHalf) z₀.1 = Λ.strand (e (Sum.inr r)) s
      rw [hr, hz]
  · rintro ⟨Y, r, s, hs, hY, hz, hcol⟩
    obtain ⟨x, rfl⟩ := e.surjective r
    rcases x with r₁ | r₂
    · rcases hY with ⟨w, hw, hwe⟩ | ⟨w, hw, hwe⟩
      · refine Or.inl ⟨(w.1, w.2.1, w.2.2.1, z.2.2.2), ?_, ?_⟩
        · rw [h₁]
          refine ⟨w.2.2.2, r₁, s, hs, hw, ?_, hcol⟩
          apply Block.tube_const_injective hl0.ne'
          rw [← hl, ← hz]
          exact congrArg Prod.fst hwe
        · have e1 : Block.tube (fun _ => Block.lHalf) w.1 = z.1 := congrArg Prod.fst hwe
          have e2 : fderiv ℝ (Block.tube fun _ => Block.lHalf) w.1 w.2.1 = z.2.1 :=
            congrArg (fun a => a.2.1) hwe
          have e3 : fderiv ℝ (Block.tube fun _ => Block.lHalf) w.1 w.2.2.1 = z.2.2.1 :=
            congrArg (fun a => a.2.2.1) hwe
          exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 rfl))
      · exfalso
        obtain ⟨r', s', hs', hw1, -⟩ := Λ₂.exists_strand_colour_of_mem_figure hw
        refine Diagram.tube_lHalf_ne_tube_rHalf (p := Λ₁.strand r₁ s) (q := w.1)
          (Λ₁.fst_mem_openSquare_of_mem_support (Λ₁.strand_mem_support r₁ hs)) ?_ ?_
        · rw [hw1]
          exact Λ₂.fst_mem_openSquare_of_mem_support (Λ₂.strand_mem_support r' hs')
        · rw [← hl, ← hz]
          exact (congrArg Prod.fst hwe).symm
    · rcases hY with ⟨w, hw, hwe⟩ | ⟨w, hw, hwe⟩
      · exfalso
        obtain ⟨r', s', hs', hw1, -⟩ := Λ₁.exists_strand_colour_of_mem_figure hw
        refine Diagram.tube_lHalf_ne_tube_rHalf (p := w.1) (q := Λ₂.strand r₂ s) ?_
          (Λ₂.fst_mem_openSquare_of_mem_support (Λ₂.strand_mem_support r₂ hs)) ?_
        · rw [hw1]
          exact Λ₁.fst_mem_openSquare_of_mem_support (Λ₁.strand_mem_support r' hs')
        · rw [← hr, ← hz]
          exact congrArg Prod.fst hwe
      · refine Or.inr ⟨(w.1, w.2.1, w.2.2.1, z.2.2.2), ?_, ?_⟩
        · rw [h₂]
          refine ⟨w.2.2.2, r₂, s, hs, hw, ?_, hcol⟩
          apply Block.tube_const_injective hr0.ne'
          rw [← hr, ← hz]
          exact congrArg Prod.fst hwe
        · have e1 : Block.tube (fun _ => Block.rHalf) w.1 = z.1 := congrArg Prod.fst hwe
          have e2 : fderiv ℝ (Block.tube fun _ => Block.rHalf) w.1 w.2.1 = z.2.1 :=
            congrArg (fun a => a.2.1) hwe
          have e3 : fderiv ℝ (Block.tube fun _ => Block.rHalf) w.1 w.2.2.1 = z.2.2.1 :=
            congrArg (fun a => a.2.2.1) hwe
          exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 rfl))

/-- The labelled ribbon graph of a juxtaposition is drawn by the juxtaposition of two
expressions in elementary graphs: if the expressions `D₁` and `D₂` draw ribbon diagrams of the
labelled ribbon graphs of two ribbon diagrams with surgery ribbons, the expression
`D₁.tensor D₂` draws a ribbon diagram of the labelled ribbon graph of a juxtaposition of the
two, for the directions and labels of the two side by side. -/
theorem exists_figure_eq_tensor_juxtaposition {S₁ T₁ S₂ T₂ : FreeMonoidalCategory (C × Bool)}
    {L : Set C}
    {R₁ : ESRG.Rep P (RibbonDiagramB.boundary S₁) (RibbonDiagramB.boundary T₁)}
    {R₂ : ESRG.Rep P (RibbonDiagramB.boundary S₂) (RibbonDiagramB.boundary T₂)}
    {R : ESRG.Rep P (RibbonDiagramB.boundary (S₁.tensor S₂))
      (RibbonDiagramB.boundary (T₁.tensor T₂))}
    (hG : R₁.graph.IsTensor R₂.graph R.graph) {l₁ : R₁.Labelling L} {l₂ : R₂.Labelling L}
    {l : R.Labelling L}
    (hl : l.link.figure = l₁.link.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      l₂.link.figure.map (Block.tube fun _ => Block.rHalf))
    {D₁ : RibbonDiagramB C S₁ T₁}
    {E₁ : Diagram (RibbonDiagramB.boundary S₁) (RibbonDiagramB.boundary T₁)}
    (hE₁ : E₁.figure = D₁.figure) (hq₁ : Quot.mk _ E₁ = R₁.labelled l₁)
    {D₂ : RibbonDiagramB C S₂ T₂}
    {E₂ : Diagram (RibbonDiagramB.boundary S₂) (RibbonDiagramB.boundary T₂)}
    (hE₂ : E₂.figure = D₂.figure) (hq₂ : Quot.mk _ E₂ = R₂.labelled l₂) :
    ∃ E : Diagram (RibbonDiagramB.boundary (S₁.tensor S₂))
        (RibbonDiagramB.boundary (T₁.tensor T₂)),
      E.figure = (D₁.tensor D₂).figure ∧ Quot.mk _ E = R.labelled l := by
  obtain ⟨H, hH⟩ := E₁.exists_isTensor E₂
  obtain ⟨F₁, hF₁⟩ := R₁.graph.exists_figure_eq_sup l₁.link l₁.2.1.2.1
  obtain ⟨F₂, hF₂⟩ := R₂.graph.exists_figure_eq_sup l₂.link l₂.2.1.2.1
  obtain ⟨F, hF⟩ := R.graph.exists_figure_eq_sup l.link l.2.1.2.1
  rw [labelled_eq_mk R₁ l₁ F₁ hF₁] at hq₁
  rw [labelled_eq_mk R₂ l₂ F₂ hF₂] at hq₂
  have i₁ : E₁.Isomorphic F₁ :=
    (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence Diagram.IsotopicB)).1
      (Quot.eqvGen_exact hq₁)
  have i₂ : E₂.Isomorphic F₂ :=
    (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence Diagram.IsotopicB)).1
      (Quot.eqvGen_exact hq₂)
  have hT : F₁.IsTensor F₂ F := by
    have hG' : R.graph.figure = _ := hG
    show F.figure = _
    rw [hF, hF₁, hF₂, hG', hl, Figure.map_sup, Figure.map_sup]
    exact sup_sup_sup_comm _ _ _ _
  refine ⟨H, ?_, ?_⟩
  · refine (show H.figure = _ from hH).trans ?_
    rw [hE₁, hE₂]
    rfl
  · rw [labelled_eq_mk R l F hF]
    exact Quot.sound (Diagram.IsTensor.isomorphic_congr i₁ i₂ hH hT)

end ESRG.Rep

end RibbonGraphB

/-- The tensor product of two linear combinations of morphisms is the linear combination of the
tensor products, with the products of the coefficients. -/
theorem CategoryTheory.sum_smul_tensorHom_sum_smul (k : Type*) [CommSemiring k] {C : Type*}
    [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → k) (b : κ → k)
    {X₁ Y₁ X₂ Y₂ : C} (f : ι → (X₁ ⟶ Y₁)) (g : κ → (X₂ ⟶ Y₂)) :
    (∑ i ∈ s, a i • f i) ⊗ₘ (∑ j ∈ t, b j • g j) =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • (f i ⊗ₘ g j) := by
  rw [sum_tensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm (b j)]
