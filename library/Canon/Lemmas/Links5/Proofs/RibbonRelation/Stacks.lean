import Canon.Bridge.Proofs.CGP.SlicedModel
import Canon.Bridge.Proofs.Skein.Ribbon.RelationPictures
import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure
import Canon.Bridge.Proofs.Skein.Ribbon.SlabPersist
import Canon.Lemmas.RibbonGraph.Surface.CubeValues

/-!
# Stacks shown in neighbouring slabs

A graph that shows a stack of two diagrams shows them in the two halves of the slab.  When what it
shows in one slab is exchanged, the neighbouring slabs keep their figures.

## Main results

* `Links5.RibbonRelation.showsFigure_of_stack`: the two parts of a stack.
* `Links5.RibbonRelation.showsFigure_of_neighbour`: the neighbour of an exchanged slab.
* `Links5.RibbonRelation.showsFigure_of_stack_three`: the three parts of a stack of three.
* `Links5.RibbonRelation.showsFigure_stack_exchange`: exchanging the middle of a stack of three.
-/

universe u v w

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation)
open Canon.Skein (IsPositiveEmbedding RibbonPicture columnBox columnBox_subset)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)
open RibbonDiagramB.OtherBridge (stackFigure)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y X' Y' Z : FreeMonoidalCategory (V × Bool)}

/-- Every point of a row is a point of the figure of a diagram that ends there. -/
theorem exists_mem_figure_of_mem_pts
    (D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) (top : Bool)
    {p : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}
    (hp : p ∈ (RibbonDiagramB.boundary (if top then Y else X)).pts) :
    ∃ z ∈ D.figure.1, z.1 = (p.1.1, p.1.2, level top) := by
  obtain ⟨b, -, hb⟩ := D.boundary_covered top p (by cases top <;> exact hp)
  exact ⟨_, ⟨b.1, level b.2, by cases b.2 <;> simp [level], 1, one_pos, 1, one_pos, 0, rfl⟩, hb⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b a' b' : ℝ}
  {T R : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

/-- **The neighbour of an exchanged slab**: when a graph is changed only in one slab, where it
shows a diagram before or after, the neighbouring slab keeps its diagram. -/
theorem showsFigure_of_neighbour [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (top : Bool) {F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    {G : Diagram (RibbonDiagramB.boundary X') (RibbonDiagramB.boundary Y')}
    (hrow : (if top then Y else X) = if top then X' else Y') (hab : a < b) (hab' : a' < b')
    (hm : if top then b = a' else a = b') (hT : ShowsFigure φ a b T F.figure)
    (hR : ShowsFigure φ a' b' R G.figure)
    (h : (RibbonPicture.ofGraph R.1).restrict (φ '' columnBox a' b')ᶜ =
      (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox a' b')ᶜ) :
    ShowsFigure φ a b R F.figure := by
  have h1 : ∀ y ∈ Ioo a b, y ∉ Icc a' b' := fun y hy hy' => by
    cases top
    · have hm : a = b' := hm
      linarith [hy.1, hy'.2]
    · have hm : b = a' := hm
      linarith [hy.2, hy'.1]
  have h2 : ∀ y ∈ Icc a b, y ∉ Ioo a' b' := fun y hy hy' => by
    cases top
    · have hm : a = b' := hm
      linarith [hy.1, hy'.2]
    · have hm : b = a' := hm
      linarith [hy.2, hy'.1]
  refine hT.congr (restrict_spacePicture_eq_of_restrict_eq hφ h (fun q hq hq' hqS => ?_) ?_ ?_)
  · have hqT : q ∈ strandSet φ T := by
      rcases hqS with hqT | hqR
      · exact hqT
      have hm' : q ∈ (spacePicture φ R).ribbonSet ∩ columnBox a' b' :=
        ⟨(ribbonSet_spacePicture hφ).symm.subset hqR, hq'⟩
      rw [← restrict_ribbonSet, hR.ribbonSet_eq] at hm'
      obtain ⟨z, hz, rfl⟩ := hm'
      have hl : z.1.2.2 = level !top := by
        have h3 := hq.2.2
        have h4 := hq'.2.2
        rw [slabChart_height] at h3 h4
        refine mul_right_cancel₀ (sub_ne_zero.2 hab'.ne') ?_
        cases top
        · have hm : a = b' := hm
          have : a' + z.1.2.2 * (b' - a') = b' := le_antisymm h4.2 (hm ▸ h3.1)
          show _ = 1 * (b' - a')
          linarith
        · have hm : b = a' := hm
          have : a' + z.1.2.2 * (b' - a') = a' := le_antisymm (hm ▸ h3.2) h4.1
          show _ = 0 * (b' - a')
          linarith
      obtain ⟨p, hp, hzp⟩ := exists_mem_boundary_of_level G (!top) hz hl
      obtain ⟨z', hz', hzp'⟩ := exists_mem_figure_of_mem_pts F top (p := p) (by
        rw [hrow]
        cases top <;> exact hp)
      have heq : slabChart a b z'.1 = slabChart a' b' z.1 := by
        rw [hzp, hzp']
        cases top
        · have hm : a = b' := hm
          ext i
          fin_cases i <;> simp [slabChart, level, hm]
        · have hm : b = a' := hm
          ext i
          fin_cases i <;> simp [slabChart, level, hm]
      have hmem := hT.ribbonSet_eq.symm.subset (mem_image_of_mem _ hz')
      rw [restrict_ribbonSet] at hmem
      have hs := (ribbonSet_spacePicture hφ).subset hmem.1
      rw [heq] at hs
      exact hs
    have hsub : strandSet φ T ∩ {z | z 1 ∈ Ioo a b} ⊆ strandSet φ T \ columnBox a' b' :=
      fun z hz => ⟨hz.1, fun hzC => h1 _ hz.2 hzC.2.2⟩
    exact closure_mono hsub (hT.mem_closure hφ hab hqT hq)
  · exact fun c hc => ⟨⟨0, left_mem_Icc.2 zero_le_one⟩,
      fun hp => h1 _ (hT.coupon_inner hab hc _) hp.2.2⟩
  · rintro c ⟨hc, p, hp⟩
    by_contra hall
    push Not at hall
    exact h2 _ hp.2.2 (hR.coupon_inner hab' ⟨hc, p, hall p⟩ p)

omit [FiniteDimensional ℝ E] in
/-- What is shown in a half of a slab: the part of the figure that is squeezed into the half. -/
theorem showsFigure_of_squeeze {P F : Figure V} (top : Bool)
    (hchart : ∀ p, slabChart a b (squeeze top p) = slabChart a' b' p)
    (hlin : ∀ v, slabLinear a b (squeezeL v) = slabLinear a' b' v)
    (hsub : columnBox a' b' ⊆ columnBox a b) (h : ShowsFigure φ a b T P)
    (hFP : (F.map (squeeze top)).1 ⊆ P.1) (hFP' : (F.map (squeeze top)).2 ⊆ P.2)
    (hF : ∀ z ∈ F.1, slabChart a' b' z.1 ∈ columnBox a' b')
    (hF' : ∀ w ∈ F.2, ∀ q, slabChart a' b' (w.1 q) ∈ columnBox a' b')
    (hP : ∀ z ∈ P.1, slabChart a b z.1 ∈ columnBox a' b' →
      ∃ z' ∈ F.1, slabChart a' b' z'.1 = slabChart a b z.1)
    (hP' : ∀ w ∈ P.2, ∀ q, slabChart a b (w.1 q) ∈ columnBox a' b' →
      ∃ w' ∈ F.2, w = (squeeze top ∘ w'.1, w'.2)) :
    ShowsFigure φ a' b' T F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro c ⟨hc, p, hp⟩
    obtain ⟨w, hw, hcol, hsame⟩ := h.coupon_subset c ⟨hc, p, hsub hp⟩
    obtain ⟨q, hq⟩ := squarePoint_surjective p
    obtain ⟨q', hq'⟩ := hsame.range_eq ▸ mem_range_self (f := c.1 ∘ squarePoint) q
    obtain ⟨w', hw', rfl⟩ := hP' w hw q' (by
      rw [show slabChart a b (w.1 q') = c.1 p from hq'.trans (congrArg c.1 hq)]
      exact hp)
    refine ⟨w', hw', hcol, ?_⟩
    simpa only [Function.comp_apply, hchart] using hsame
  · intro w hw
    obtain ⟨c, ⟨hc, -⟩, hcol, hsame⟩ := h.coupon_covered _ (hFP' ⟨w, hw, rfl⟩)
    have hsame' : IsSameCoupon (fun q : unitSquare => slabChart a' b' (w.1 q))
        (c.1 ∘ squarePoint) := by
      simpa only [Function.comp_apply, hchart] using hsame
    refine ⟨c, ⟨hc, ?_⟩, hcol, hsame'⟩
    let q₀ : unitSquare := ⟨0, ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩
    obtain ⟨q, hq⟩ := hsame'.range_eq ▸ mem_range_self (f := c.1 ∘ squarePoint) q₀
    exact ⟨squarePoint q₀, (show slabChart a' b' (w.1 q) = c.1 (squarePoint q₀) from hq) ▸
      hF' w hw q⟩
  · ext x
    constructor
    · rintro ⟨d, ⟨hd, hx⟩, rfl⟩
      have hm : d.framed.proj ∈ ((spacePicture φ T).restrict (columnBox a b)).ribbonSet :=
        ⟨d, ⟨hd, hsub hx⟩, rfl⟩
      rw [h.ribbonSet_eq] at hm
      obtain ⟨z, hz, hzx⟩ := hm
      obtain ⟨z', hz', hzz⟩ := hP z hz (by rw [show slabChart a b z.1 = _ from hzx]; exact hx)
      exact ⟨z', hz', hzz.trans hzx⟩
    · rintro ⟨z, hz, rfl⟩
      have hm := h.ribbonSet_eq.symm.subset (mem_image_of_mem _ (hFP ⟨z, hz, rfl⟩))
      simp only [hchart] at hm
      rw [restrict_ribbonSet] at hm ⊢
      exact ⟨hm.1, hF z hz⟩
  · intro d hd z hz hdz
    rw [Figure.map_squeeze] at hFP
    obtain ⟨hcol, hdir, hdet⟩ := h.agree d hd _ (hFP ⟨z, hz, rfl⟩) (hdz.trans (hchart z.1).symm)
    simp only [fderiv_slabChart, hlin] at hdir hdet ⊢
    exact ⟨hcol, hdir, hdet⟩

omit [FiniteDimensional ℝ E] in
/-- **The two parts of a stack** are shown in the two halves of the slab. -/
theorem showsFigure_of_stack {m : ℝ} (hm : m = (a + b) / 2) (hab : a < b)
    {F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    {G : Diagram (RibbonDiagramB.boundary Y) (RibbonDiagramB.boundary Z)}
    (h : ShowsFigure φ a b T (stackFigure F.figure G.figure)) :
    ShowsFigure φ a m T F.figure ∧ ShowsFigure φ m b T G.figure := by
  subst hm
  have hcube : ∀ {a' b' : ℝ} {p : ℝ × ℝ × ℝ}, a' < b' → p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
      slabChart a' b' p ∈ columnBox a' b' := fun h hp =>
    image_slabChart_Icc h ▸ mem_image_of_mem _ hp
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  constructor
  · refine showsFigure_of_squeeze false (slabChart_squeeze_false a b)
      (slabLinear_squeezeL_false a b) (columnBox_subset le_rfl hmb.le) h
      (fun z hz => Or.inl hz) (fun w hw => Or.inl hw)
      (fun z hz => hcube ham (F.mem_Icc_of_mem_figure.1 z hz))
      (fun w hw q => hcube ham (F.mem_Icc_of_mem_figure.2 w hw q)) ?_ ?_
    · rintro z (⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩) hz
      · exact ⟨z₀, hz₀, (slabChart_squeeze_false a b _).symm⟩
      · have h0 := (G.mem_Icc_of_mem_figure.1 z₀ hz₀).1.2.2
        have h1 := hz.2.2.2
        rw [show slabChart a b (squeeze true z₀.1) = slabChart ((a + b) / 2) b z₀.1 from
          slabChart_squeeze_true a b _, slabChart_height] at h1
        have hl : z₀.1.2.2 = 0 := le_antisymm (by nlinarith) h0
        obtain ⟨p, hp, hzp⟩ := exists_mem_boundary_of_level G false hz₀ hl
        obtain ⟨z', hz', hzp'⟩ := exists_mem_figure_of_mem_pts F true hp
        refine ⟨z', hz', ?_⟩
        rw [slabChart_squeeze_true, hzp, hzp']
        ext i
        fin_cases i <;> simp [slabChart, level]
    · rintro w (⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩) q hq
      · exact ⟨w₀, hw₀, rfl⟩
      · have h0 := (coupon_height_mem G hw₀ q).1
        have h1 : slabChart a b (squeeze true (w₀.1 q)) 1 ≤ (a + b) / 2 := hq.2.2.2
        rw [show slabChart a b (squeeze true (w₀.1 q)) = slabChart ((a + b) / 2) b (w₀.1 q) from
          slabChart_squeeze_true a b _, slabChart_height] at h1
        nlinarith
  · refine showsFigure_of_squeeze true (slabChart_squeeze_true a b) (slabLinear_squeezeL_true a b)
      (columnBox_subset ham.le le_rfl) h (fun z hz => Or.inr hz) (fun w hw => Or.inr hw)
      (fun z hz => hcube hmb (G.mem_Icc_of_mem_figure.1 z hz))
      (fun w hw q => hcube hmb (G.mem_Icc_of_mem_figure.2 w hw q)) ?_ ?_
    · rintro z (⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩) hz
      · have h0 := (F.mem_Icc_of_mem_figure.1 z₀ hz₀).2.2.2
        have h1 := hz.2.2.1
        rw [show slabChart a b (squeeze false z₀.1) = slabChart a ((a + b) / 2) z₀.1 from
          slabChart_squeeze_false a b _, slabChart_height] at h1
        have hl : z₀.1.2.2 = 1 := le_antisymm h0 (by nlinarith)
        obtain ⟨p, hp, hzp⟩ := exists_mem_boundary_of_level F true hz₀ hl
        obtain ⟨z', hz', hzp'⟩ := exists_mem_figure_of_mem_pts G false hp
        refine ⟨z', hz', ?_⟩
        rw [slabChart_squeeze_false, hzp, hzp']
        ext i
        fin_cases i <;> simp [slabChart, level]
      · exact ⟨z₀, hz₀, (slabChart_squeeze_true a b _).symm⟩
    · rintro w (⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩) q hq
      · have h0 := (coupon_height_mem F hw₀ q).2
        have h1 : (a + b) / 2 ≤ slabChart a b (squeeze false (w₀.1 q)) 1 := hq.2.2.1
        rw [show slabChart a b (squeeze false (w₀.1 q)) = slabChart a ((a + b) / 2) (w₀.1 q) from
          slabChart_squeeze_false a b _, slabChart_height] at h1
        nlinarith
      · exact ⟨w₀, hw₀, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The three parts of a stack of three. -/
theorem showsFigure_of_stack_three {W : FreeMonoidalCategory (V × Bool)} {m q : ℝ}
    (hm : m = (a + b) / 2) (hq : q = (m + b) / 2) (hab : a < b)
    {S : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    {D : Diagram (RibbonDiagramB.boundary Y) (RibbonDiagramB.boundary Z)}
    {S' : Diagram (RibbonDiagramB.boundary Z) (RibbonDiagramB.boundary W)}
    (hT : ShowsFigure φ a b T (stackFigure S.figure (stackFigure D.figure S'.figure))) :
    ShowsFigure φ a m T S.figure ∧ ShowsFigure φ m q T D.figure ∧
      ShowsFigure φ q b T S'.figure := by
  obtain ⟨H, h₁, h₂⟩ := D.exists_isStack S'
  have hH : H.figure = stackFigure D.figure S'.figure := Prod.ext h₁ h₂
  rw [← hH] at hT
  obtain ⟨hS, hDS⟩ := showsFigure_of_stack hm hab hT
  rw [hH] at hDS
  exact ⟨hS, showsFigure_of_stack hq (by linarith) hDS⟩

/-- **Exchanging the middle of a stack of three.** A graph that shows a stack of three diagrams is
changed in the slab of the second one, where it then shows another diagram between the same rows:
it shows the stack with the second diagram exchanged. -/
theorem showsFigure_stack_exchange [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {W : FreeMonoidalCategory (V × Bool)} {m q : ℝ} (hm : m = (a + b) / 2) (hq : q = (m + b) / 2)
    (hab : a < b) {S : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}
    {D D' : Diagram (RibbonDiagramB.boundary Y) (RibbonDiagramB.boundary Z)}
    {S' : Diagram (RibbonDiagramB.boundary Z) (RibbonDiagramB.boundary W)}
    (hT : ShowsFigure φ a b T (stackFigure S.figure (stackFigure D.figure S'.figure)))
    (hR : ShowsFigure φ m q R D'.figure)
    (h : (RibbonPicture.ofGraph R.1).restrict (φ '' columnBox m q)ᶜ =
      (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox m q)ᶜ) :
    ShowsFigure φ a b R (stackFigure S.figure (stackFigure D'.figure S'.figure)) := by
  have ham : a < m := by linarith
  have hmq : m < q := by linarith
  have hqb : q < b := by linarith
  obtain ⟨hS, -, hS'⟩ := showsFigure_of_stack_three hm hq hab hT
  have hSR := showsFigure_of_neighbour hφ true (F := S) (G := D') rfl ham hmq rfl hS hR h
  have hSR' := showsFigure_of_neighbour hφ false (F := S') (G := D') rfl hqb hmq rfl hS' hR h
  exact hSR.stack hm hab.le (hR.stack hq (by linarith) hSR')

end Links5.RibbonRelation
