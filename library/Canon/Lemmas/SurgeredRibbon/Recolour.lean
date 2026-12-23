/-
Surgery ribbons with labels: the labelled ribbon graphs of the surgery ribbons drawn by the
closure of an expression in elementary graphs.
-/
import Canon.SurgeredRibbon.Labelled
import Canon.Lemmas.SurgeredRibbon.Isotopy
import Canon.Lemmas.SurgeredRibbon.Round
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.Data.Fintype.BigOperators

/-!
# Labels on surgery ribbons

* `RibbonGraphB.sum_piFinset_prod_smul_of_isEmpty`,
  `RibbonGraphB.sum_piFinset_prod_smul_of_subsingleton`: a sum over the families of labels, with
  the products of weights, for no ribbon and for one ribbon.
* `RibbonGraphB.ESRG.Rep.labelled_eq_mk`, `RibbonGraphB.ESRG.Rep.labelled_eq_of_figure_eq`,
  `RibbonGraphB.ESRG.Rep.labelled_eq_mk_graph`: the labelled ribbon graph is the class of every
  diagram of the graph with the closed ribbons adjoined, it depends only on the closed ribbons,
  and it is the class of the graph when there is no surgery ribbon.
* `RibbonGraphB.Diagram.IsSurgeryLink.ribbons_eq_zero`,
  `RibbonGraphB.Diagram.IsSurgeryLink.figure_fst_eq`: closed ribbons on no surgery ribbon.
* `RibbonGraphB.Diagram.paint_figure_fst_eq`: a diagram with one ribbon, recoloured.
* `RibbonGraphB.ESRG.Rep.exists_closure`: the empty graph with the surgery ribbon drawn by the
  closure of an expression.
* `RibbonGraphB.ESRG.Rep.exists_labelling_closure`: on the empty graph with the surgery ribbon
  drawn by the closure of an expression, every label gives a labelling, and the labelled ribbon
  graph is drawn by the closure of the expression with that label.
* `RibbonDiagramB.eval_closure_eq_ribbonTrace`: the closure of an expression is sent to a trace.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

/-- A sum over the families indexed by an empty type has one term, and an empty product of
weights. -/
theorem sum_piFinset_prod_smul_of_isEmpty {ι β M K : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] [CommSemiring K] [AddCommMonoid M] [Module K M] (s : ι → Finset β) (w : β → K)
    (v : (ι → β) → M) :
    ∑ c ∈ Fintype.piFinset s, (∏ r, w (c r)) • v c = v isEmptyElim := by
  rw [Fintype.piFinset_of_isEmpty, Fintype.sum_unique, Finset.prod_of_isEmpty, one_smul]
  exact congrArg v (Subsingleton.elim _ _)

/-- A sum over the families indexed by a type with one member is the sum over the members. -/
theorem sum_piFinset_prod_smul_of_subsingleton {ι β M K : Type*} [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] (r₀ : ι) [CommSemiring K] [AddCommMonoid M] [Module K M] (s : Finset β)
    (w : β → K) (v : (ι → β) → M) :
    ∑ c ∈ Fintype.piFinset (fun _ : ι => s), (∏ r, w (c r)) • v c =
      ∑ a ∈ s, w a • v fun _ => a := by
  refine Finset.sum_nbij' (fun c => c r₀) (fun a _ => a) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    exact Fintype.mem_piFinset.1 hc r₀
  · intro a ha
    exact Fintype.mem_piFinset.2 fun _ => ha
  · intro c _
    funext i
    rw [Subsingleton.elim i r₀]
  · intro a _
    rfl
  · intro c _
    rw [Fintype.prod_subsingleton _ r₀]
    congr 2
    funext i
    rw [Subsingleton.elim i r₀]

variable {C : Type u} [Category.{v} C]

/-- Recolouring a figure does not change its ribbons stripped of colours and directions. -/
theorem Figure.bands_paint (V : C) (T : Figure C) : (Figure.paint V T).bands = T.bands := by
  ext z
  constructor
  · rintro ⟨w, ⟨X, hX, -⟩, a, ha, rfl⟩
    exact ⟨(w.1, w.2.1, w.2.2.1, X), hX, a, ha, rfl⟩
  · rintro ⟨w, hw, a, ha, rfl⟩
    exact ⟨(w.1, w.2.1, w.2.2.1, V), ⟨w.2.2.2, hw, rfl⟩, a, ha, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {P L : Set C}

namespace Diagram

/-- A family of closed ribbons that puts directions on no surgery ribbon has no ribbon. -/
theorem IsSurgeryLink.ribbons_eq_zero {Γ : Diagram A B}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : Γ.IsSurgeryLink ∅ Λ) :
    Λ.graph.ribbons = 0 :=
  Λ.figure_fst_eq_empty_iff.1 ((Figure.bands_eq_empty_iff _).1 h.2.2)

/-- Every point of the figure of a diagram lies on a ribbon and has the colour of this
ribbon. -/
theorem exists_strand_colour_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    ∃ (r : Fin D.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
      z.1 = D.strand r s ∧ z.2.2.2 = D.colouring.ribbon r := by
  obtain ⟨r, s, hs, a, -, b, -, c, e⟩ := hz
  exact ⟨r, s, hs, congrArg Prod.fst e, congrArg (fun w => w.2.2.2) e⟩

/-- A family of closed ribbons without ribbons has no point to recolour. -/
theorem IsSurgeryLink.figure_fst_eq {Γ : Diagram A B}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : Γ.IsSurgeryLink ∅ Λ)
    (c : Fin Λ.graph.ribbons → C) :
    Λ.figure.1 = {z | ∃ (Y : C) (r : Fin Λ.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
      (z.1, z.2.1, z.2.2.1, Y) ∈ Λ.figure.1 ∧ z.1 = Λ.strand r s ∧ z.2.2.2 = c r} := by
  ext z
  constructor
  · intro hz
    rw [Λ.figure_fst_eq_empty_iff.2 h.ribbons_eq_zero] at hz
    exact hz.elim
  · rintro ⟨-, r, -⟩
    exact (Fin.cast h.ribbons_eq_zero r).elim0

/-- On a diagram with at most one ribbon, the points of the figure recoloured by the colour of
a ribbon `r₀` in a family `c` of colours are the points of its ribbons, each ribbon `r` with the
colour `c r`. -/
theorem paint_figure_fst_eq (Λ : Diagram A B) [Subsingleton (Fin Λ.graph.ribbons)]
    (c : Fin Λ.graph.ribbons → C) (r₀ : Fin Λ.graph.ribbons) :
    (Figure.paint (c r₀) Λ.figure).1 =
      {z | ∃ (Y : C) (r : Fin Λ.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
        (z.1, z.2.1, z.2.2.1, Y) ∈ Λ.figure.1 ∧ z.1 = Λ.strand r s ∧ z.2.2.2 = c r} := by
  ext z
  constructor
  · rintro ⟨X, hX, hV⟩
    obtain ⟨r, s, hs, e, -⟩ := Λ.exists_strand_colour_of_mem_figure hX
    exact ⟨X, r, s, hs, hX, e, by rw [hV, Subsingleton.elim r r₀]⟩
  · rintro ⟨X, r, s, -, hX, -, hV⟩
    exact ⟨X, hX, by rw [hV, Subsingleton.elim r r₀]⟩

end Diagram

namespace ESRG.Rep

/-- The labelled ribbon graph is the class of every ribbon diagram whose figure is the union
of the figure of the graph and of the figure of the closed ribbons. -/
theorem labelled_eq_mk (R : ESRG.Rep P A B) (l : R.Labelling L) (E : Diagram A B)
    (hE : E.figure = R.graph.figure ⊔ l.link.figure) : R.labelled l = Quot.mk _ E :=
  Quot.sound (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq
    (hE.trans (Classical.indefiniteDescription
      (fun E : Diagram A B => E.figure = R.graph.figure ⊔ l.link.figure)
      (R.graph.exists_figure_eq_sup l.link l.2.1.2.1)).2.symm)))

/-- Two choices of directions and labels with the same closed ribbons give the same labelled
ribbon graph. -/
theorem labelled_eq_of_figure_eq (R : ESRG.Rep P A B) (l l' : R.Labelling L)
    (h : l.link.figure = l'.link.figure) : R.labelled l = R.labelled l' := by
  obtain ⟨E, hE⟩ := R.graph.exists_figure_eq_sup l.link l.2.1.2.1
  rw [labelled_eq_mk R l E hE, labelled_eq_mk R l' E (h ▸ hE)]

/-- Without surgery ribbons the labelled ribbon graph is the class of the graph. -/
theorem labelled_eq_mk_graph (R : ESRG.Rep P A B) (h : R.ribbons = ∅) (l : R.Labelling L) :
    R.labelled l = Quot.mk _ R.graph := by
  refine labelled_eq_mk R l _ ?_
  rw [l.link.figure_eq_bot (l.2.1.2.2.trans h) l.2.1.1]
  exact (sup_bot_eq _).symm

/-- The points of the closed ribbons of a labelling have their colours among the labels. -/
theorem Labelling.colour_mem {R : ESRG.Rep P A B} (l : R.Labelling L)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ l.link.figure.1) :
    z.2.2.2 ∈ L := by
  have hm : z.2.2.2 ∈ range l.link.colouring.ribbon := by
    rw [l.link.range_colouring_ribbon]
    exact ⟨z, hz, rfl⟩
  obtain ⟨r, hr⟩ := hm
  rw [← hr]
  exact l.2.2 r

/-- The surgery ribbon drawn by a closure. For an expression `T` without coupons that is drawn
in the cube, there are a ribbon diagram `Λ` with the figure of the closure of `T` and a ribbon
diagram with surgery ribbons whose graph is empty and whose surgery ribbons are the ribbons of
`Λ`, stripped of their colours and directions. -/
theorem exists_closure {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (hT2 : T.figure.2 = ∅) (hTd : T.IsDrawn) (P : Set C) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty),
      Λ.figure = T.closure.figure ∧
      R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts ∧
      R.ribbons = Λ.figure.bands ∧ R.graph.IsSurgeryLink R.ribbons Λ := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Λ.figure = T.closure.figure := hTd.closure
  have hlink : (Diagram.void Boundary.empty_pts Boundary.empty_pts :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).IsSurgeryLink Λ.figure.bands Λ := by
    refine ⟨Λ.coupons_eq_zero_of_figure_snd ?_, ?_, rfl⟩
    · rw [hΛ]
      exact RibbonDiagramB.figure_closure_snd _ hT2
    · rw [Diagram.void_support]
      exact empty_disjoint _
  exact ⟨Λ, ⟨(Diagram.void Boundary.empty_pts Boundary.empty_pts, Λ.figure.bands),
    fun r => r.elim0, Λ, hlink⟩, hΛ, rfl, rfl, hlink⟩

/-- The surgery ribbon drawn by a closure, with labels. Let `T U` be a family of expressions,
one for each colour `U` of their two ends, which differ only by the colour, have no coupon and
no point with a horizontal tangent, and are drawn in the cube. Let the graph of `R` be empty and
let the closed ribbons `Λ`, with the figure of the closure of `T V₀`, put directions on the
surgery ribbons of `R`. Then for every family `c` of labels on the ribbons of `Λ` there are a
labelling of `R` whose closed ribbons are the ribbons of `Λ` with the labels `c`, and a ribbon
diagram with the figure of the closure of `T (c r₀)` in the class of the labelled ribbon graph,
where `r₀` is the ribbon of `Λ`. -/
theorem exists_labelling_closure
    (T : ∀ U : C, RibbonDiagramB C (FreeMonoidalCategory.of (U, true))
      (FreeMonoidalCategory.of (U, true)))
    (hT2 : ∀ U, (T U).figure.2 = ∅) (hTh : ∀ U, Figure.horizontal (T U).figure = ∅)
    (hTp : ∀ U X, (T U).figure = Figure.paint U (T X).figure) (hTd : ∀ U, (T U).IsDrawn)
    {V₀ : C} {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (T V₀).closure.figure)
    (R : ESRG.Rep P (Boundary.empty : Boundary C) Boundary.empty)
    (hg : R.graph = Diagram.void Boundary.empty_pts Boundary.empty_pts)
    (hΛR : R.graph.IsSurgeryLink R.ribbons Λ) (c : Fin Λ.graph.ribbons → C)
    (hc : ∀ r, c r ∈ L) :
    ∃ (r₀ : Fin Λ.graph.ribbons) (l : R.Labelling L)
      (E : Diagram (Boundary.empty : Boundary C) Boundary.empty),
      l.link.figure.1 = {z | ∃ (Y : C) (r : Fin Λ.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
        (z.1, z.2.1, z.2.2.1, Y) ∈ Λ.figure.1 ∧ z.1 = Λ.strand r s ∧ z.2.2.2 = c r} ∧
      E.figure = (T (c r₀)).closure.figure ∧ R.labelled l = Quot.mk _ E := by
  have := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure (T V₀) (hT2 V₀) (hTh V₀) Λ hΛ
  obtain ⟨r₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure (T V₀) Λ hΛ
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      Λ'.figure = (T (c r₀)).closure.figure := (hTd (c r₀)).closure
  have hp : Λ'.figure = Figure.paint (c r₀) Λ.figure := by
    rw [hΛ', hΛ]
    exact RibbonDiagramB.paint_figure_closure _ _ (hTp _ _)
  have hlink : R.graph.IsSurgeryLink R.ribbons Λ' := by
    refine ⟨Λ'.coupons_eq_zero_of_figure_snd ?_, ?_, ?_⟩
    · rw [hΛ']
      exact RibbonDiagramB.figure_closure_snd _ (hT2 _)
    · rw [hg, Diagram.void_support]
      exact empty_disjoint _
    · rw [hp, Figure.bands_paint]
      exact hΛR.2.2
  have hcol : ∀ r, Λ'.colouring.ribbon r ∈ L := by
    intro r
    have hm : Λ'.colouring.ribbon r ∈ range Λ'.colouring.ribbon := mem_range_self r
    rw [Λ'.range_colouring_ribbon, hp] at hm
    obtain ⟨w, ⟨X, -, hw⟩, e⟩ := hm
    have e' : w.2.2.2 = Λ'.colouring.ribbon r := e
    rw [← e', hw]
    exact hc r₀
  let l : R.Labelling L := ⟨Λ', hlink, hcol⟩
  refine ⟨r₀, l, Λ', ?_, hΛ', labelled_eq_mk R l Λ' ?_⟩
  · change Λ'.figure.1 = _
    rw [hp]
    exact Λ.paint_figure_fst_eq c r₀
  · change Λ'.figure = R.graph.figure ⊔ Λ'.figure
    have e1 : R.graph.figure = ⊥ := by rw [hg, Diagram.void_figure]; rfl
    rw [e1, bot_sup_eq]

end ESRG.Rep

end RibbonGraphB

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The functor of Reshetikhin and Turaev sends the closure of an expression with one incoming
and one outgoing end of the same colour to the trace of its image. -/
theorem eval_closure_eq_ribbonTrace (θ : 𝟭 C ≅ 𝟭 C) {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true))) :
    eval θ T.closure = TensorCat.ribbonTrace θ (eval θ T) := by
  rw [eval_closure, TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  rfl

end RibbonDiagramB
