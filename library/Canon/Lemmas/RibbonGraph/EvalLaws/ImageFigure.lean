/-
A diagram whose figure is the image of the figure of another diagram under a map of space:
what the second diagram says about the images of the ribbons and coupons of the first.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.TangleBridge.Isotopy
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFrame

/-!
# Images of ribbons and coupons under a map that carries a diagram onto a diagram

Let `D` and `E` be ribbon diagrams and `Θ` a differentiable map of space with
`E.figure = D.figure.map Θ`. The diagram `E` has its own graph and its own parametrisation, but
it constrains the images under `Θ` of the ribbons and coupons of `D`:

* `RibbonGraphB.Diagram.exists_plaque_eq_of_figure_eq_map`: the image of a coupon of `D` is a
  coupon of `E`, as a parametrised square, and the derivatives agree on the closed unit square
  (`RibbonGraphB.Diagram.fderiv_plaque_eq_of_eqOn`);
* `RibbonGraphB.Diagram.exists_strand_eq_of_figure_eq_map`: the image of a point of a ribbon of
  `D` is a point of a ribbon of `E`, with the image of the velocity a positive multiple of the
  velocity there, up to the directions, and the image of the framing vector a positive multiple
  of the framing vector there plus a multiple of the velocity;
* `RibbonGraphB.Diagram.linearIndependent_fderiv_of_figure_eq_map`: the images of the velocity
  and of the framing vector are independent;
* `RibbonGraphB.Diagram.apply_mem_openCube_of_figure_eq_map`: if `Θ` is injective on `D` and
  fixes the complement of the open cube, it keeps the points of `D` in the open cube there.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D E : Diagram A B} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The image of a coupon is a coupon of the image diagram, as a parametrised square, with the
same colour. -/
theorem exists_plaque_eq_of_figure_eq_map (hfig : E.figure = D.figure.map Θ)
    (c : Fin D.graph.coupons) :
    ∃ c' : Fin E.graph.coupons, (∀ q ∈ unitSquare, E.plaque c' q = Θ (D.plaque c q)) ∧
      Arrow.mk (E.colouring.coupon c') = Arrow.mk (D.colouring.coupon c) := by
  have h2 : E.couponFigure = (D.figure.map Θ).2 := congrArg Prod.snd hfig
  have hc : (Θ ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
      E.couponFigure := by
    rw [h2]
    exact ⟨_, mem_range_self c, rfl⟩
  obtain ⟨c', hc'⟩ := hc
  refine ⟨c', fun q hq => ?_, congrArg Prod.snd hc'⟩
  exact congrFun (congrArg Prod.fst hc') ⟨q, hq⟩

/-- Two differentiable maps of the plane that agree on the closed unit square have the same
derivative at its points. -/
theorem fderiv_eq_of_eqOn_unitSquare {f g : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : ∀ q ∈ unitSquare, f q = g q) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : fderiv ℝ f q = fderiv ℝ g q := by
  have hU : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have h1 : fderivWithin ℝ f unitSquare q = fderivWithin ℝ g unitSquare q :=
    fderivWithin_congr (fun y hy => h y hy) (h _ hq)
  rwa [hf.differentiableAt.fderivWithin hU, hg.differentiableAt.fderivWithin hU] at h1

/-- The derivative of a coupon of the image diagram is the derivative of the image of the
coupon, at the points of the closed unit square. -/
theorem fderiv_plaque_eq_of_eqOn (hΘ : Differentiable ℝ Θ) {c : Fin D.graph.coupons}
    {c' : Fin E.graph.coupons} (hκ : ∀ q ∈ unitSquare, E.plaque c' q = Θ (D.plaque c q))
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ (E.plaque c') q = fderiv ℝ (fun q => Θ (D.plaque c q)) q :=
  fderiv_eq_of_eqOn_unitSquare ((E.plaque_contDiff c').differentiable (by simp))
    (hΘ.comp ((D.plaque_contDiff c).differentiable (by simp))) hκ hq

/-- The image of a point of a ribbon is a point of a ribbon of the image diagram. The image of
the velocity, taken in the direction of the ribbon, is a positive multiple of the velocity there
in the direction of that ribbon, and the image of the framing vector is a positive multiple of
the framing vector there plus a multiple of the velocity. The colours agree. -/
theorem exists_strand_eq_of_figure_eq_map (hfig : E.figure = D.figure.map Θ)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ r' : Fin E.graph.ribbons, ∃ s' ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      Θ (D.strand r s) = E.strand r' s' ∧
      fderiv ℝ Θ (D.strand r s) (outward (D.graph.dir r) • deriv (D.strand r) s) =
        (a * outward (E.graph.dir r')) • deriv (E.strand r') s' ∧
      fderiv ℝ Θ (D.strand r s) (D.framing r s) =
        b • E.framing r' s' + c • deriv (E.strand r') s' ∧
      D.colouring.ribbon r = E.colouring.ribbon r' := by
  have h1 : E.strandFigure = (D.figure.map Θ).1 := congrArg Prod.fst hfig
  have hz : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
      D.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hz' : (Θ (D.strand r s),
      fderiv ℝ Θ (D.strand r s) ((1 * outward (D.graph.dir r)) • deriv (D.strand r) s),
      fderiv ℝ Θ (D.strand r s) ((1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s),
      D.colouring.ribbon r) ∈ E.strandFigure := by
    rw [h1]
    exact ⟨_, hz, rfl⟩
  obtain ⟨r', s', hs', a, ha, b, hb, c, h⟩ := hz'
  rw [one_mul, one_smul, zero_smul, add_zero] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨r', s', hs', a, ha, b, hb, c, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The derivative of the map carries the tangent vector and the framing vector of every point
of the figure to independent vectors. -/
theorem linearIndependent_fderiv_of_mem_figure (hfig : E.figure = D.figure.map Θ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1) :
    LinearIndependent ℝ ![fderiv ℝ Θ z.1 z.2.1, fderiv ℝ Θ z.1 z.2.2.1] := by
  have h1 : E.strandFigure = (D.figure.map Θ).1 := congrArg Prod.fst hfig
  have hz' : (Θ z.1, fderiv ℝ Θ z.1 z.2.1, fderiv ℝ Θ z.1 z.2.2.1, z.2.2.2) ∈ E.figure.1 := by
    show _ ∈ E.strandFigure
    rw [h1]
    exact ⟨z, hz, rfl⟩
  obtain ⟨h2, h3⟩ := E.ne_of_mem_figure hz'
  exact (LinearIndependent.pair_iff' h2).2 fun a ha => h3 a ha.symm

/-- The images of the velocity and of the framing vector of a ribbon under the derivative of the
map are independent, at the parameters of `[0, 1]`. -/
theorem linearIndependent_fderiv_of_figure_eq_map (hfig : E.figure = D.figure.map Θ)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s),
      fderiv ℝ Θ (D.strand r s) (D.framing r s)] :=
  D.linearIndependent_of_figure (L := fderiv ℝ Θ)
    (fun _ hz => linearIndependent_fderiv_of_mem_figure hfig hz) r hs

/-- For an annulus the images of the velocity and of the framing vector are independent at
every parameter. -/
theorem linearIndependent_fderiv_of_annular (hfig : E.figure = D.figure.map Θ)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) (s : ℝ) :
    LinearIndependent ℝ ![fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s),
      fderiv ℝ Θ (D.strand r s) (D.framing r s)] := by
  obtain ⟨n, hn⟩ := exists_fract_eq s
  have h := linearIndependent_fderiv_of_figure_eq_map hfig r (Ico_subset_Icc_self hn)
  rwa [D.strand_add_intCast hr, D.deriv_strand_add_intCast hr, D.framing_add_intCast hr] at h

/-- A point of a diagram outside the open cube is a point of its bottom or top, and is a point
of every diagram with the same bottom and top. -/
theorem mem_support_of_notMem_openCube (E : Diagram A B) (D : Diagram A B) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ E.support) (hcube : q ∉ openCube) : q ∈ D.support := by
  rcases hq with hq | hq
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
    by_cases hfree : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
    · exact absurd (E.strand_mem_openCube r s hs hfree) hcube
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      obtain ⟨top, a, ha, -, -, hv⟩ := E.free_end (r, e) he
      have h1 : E.strand r (level e) = (a.1.1, a.1.2, level top) := hv.1
      rw [h1]
      exact D.pt_mem_support top ha
  · obtain ⟨c, q', hq', rfl⟩ := mem_iUnion.1 hq
    exact absurd (E.plaque_mem_openCube c q' hq') hcube

/-- A map of space that is injective on a diagram, fixes the complement of the open cube and
carries the diagram onto a diagram keeps its points of the open cube in the open cube. -/
theorem apply_mem_openCube_of_figure_eq_map (hinj : InjOn Θ D.support)
    (hfix : ∀ p, p ∉ openCube → Θ p = p) (hfig : E.figure = D.figure.map Θ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) (hc : p ∈ openCube) : Θ p ∈ openCube := by
  by_contra hq
  have hE : Θ p ∈ E.support := by
    rw [D.support_eq_image_of_figure_eq E hfig]
    exact mem_image_of_mem _ hp
  have hD : Θ p ∈ D.support := mem_support_of_notMem_openCube E D hE hq
  have h := hinj hD hp (hfix _ hq)
  rw [h] at hq
  exact hq hc

end Diagram

end RibbonGraphB

end
