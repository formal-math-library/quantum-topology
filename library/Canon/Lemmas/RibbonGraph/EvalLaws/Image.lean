/-
The image of a ribbon diagram under a map of space that carries it onto a diagram, in the graph
and the parametrisation of the diagram itself.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageEnds

/-!
# The canonical image of a diagram

An isotopy of ribbon diagrams only says, at each time, that the map of space is injective on the
diagram `D` and that the image of the figure of `D` is the figure of some diagram, in an unknown
numbering and parametrisation. This file constructs that diagram in the graph and the
parametrisation of `D` itself, so that the images at different times can be compared.

## Main definitions

* `RibbonGraphB.Diagram.imageFraming D Θ r`: the framing of the image of the ribbon `r`, the
  unit normal part of the image of the framing of `r` under the derivative of `Θ`.
* `RibbonGraphB.Diagram.image`: for centred boundaries, the diagram with the graph and the
  colouring of `D` whose ribbons and coupons are those of `D` moved by `Θ`, when `Θ` is smooth,
  injective on the points of `D`, fixes the complement of the open cube and carries the figure
  of `D` onto the figure of a diagram.

## Main results

* `RibbonGraphB.Diagram.figure_image`: the figure of the image is the image of the figure.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The derivative of a function of period one has period one. -/
theorem deriv_add_one_of_periodic {f : ℝ → ℝ × ℝ × ℝ} (hf : Function.Periodic f 1) (s : ℝ) :
    deriv f (s + 1) = deriv f s := by
  have h : (fun x => f (x + 1)) = f := funext hf
  rw [← deriv_comp_add_const, h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The framing of the image of the ribbon `r` of `D` under the map `Θ` of space: the part of
the image of the framing vector under the derivative of `Θ` that is normal to the velocity of
the image of the ribbon, of length one at the parameters of `[0, 1]`. Outside `[0, 1]`, where
the two images need not be independent, the length is less than one, except for an annulus. -/
def imageFraming (D : Diagram A B) (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (r : Fin D.graph.ribbons)
    (s : ℝ) : ℝ × ℝ × ℝ :=
  imageFrame (deriv (fun s => Θ (D.strand r s)) s) (fderiv ℝ Θ (D.strand r s) (D.framing r s))
    (if D.graph.annular r = true then 0 else endGap s)

variable {D : Diagram A B} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- At the parameters of `[0, 1]` the framing of the image is the unit normal part of the image
of the framing. -/
theorem imageFraming_of_mem (D : Diagram A B) (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.imageFraming Θ r s = imageFrame (deriv (fun s => Θ (D.strand r s)) s)
      (fderiv ℝ Θ (D.strand r s) (D.framing r s)) 0 := by
  unfold imageFraming
  split_ifs
  · rfl
  · rw [endGap_eq_zero hs]

/-- The velocity of the image of a ribbon and the image of its framing vector are independent,
at the parameters of `[0, 1]`. -/
theorem linearIndependent_deriv_image {E : Diagram A B} (hΘ : Differentiable ℝ Θ)
    (hfig : E.figure = D.figure.map Θ) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun s => Θ (D.strand r s)) s,
      fderiv ℝ Θ (D.strand r s) (D.framing r s)] := by
  rw [deriv_comp_space hΘ.differentiableAt
    ((D.strand_contDiff r).differentiable (by simp)).differentiableAt]
  exact linearIndependent_fderiv_of_figure_eq_map hfig r hs

/-- The number under the square root in the framing of the image of a ribbon is positive. -/
theorem imageFraming_sqrt_pos {E : Diagram A B} (hΘ : Differentiable ℝ Θ)
    (hfig : E.figure = D.figure.map Θ) (r : Fin D.graph.ribbons) (s : ℝ) :
    0 < dot3 (normalPart (deriv (fun s => Θ (D.strand r s)) s)
          (fderiv ℝ Θ (D.strand r s) (D.framing r s)))
        (normalPart (deriv (fun s => Θ (D.strand r s)) s)
          (fderiv ℝ Θ (D.strand r s) (D.framing r s))) +
      if D.graph.annular r = true then 0 else endGap s := by
  by_cases hr : D.graph.annular r = true
  · rw [if_pos hr, add_zero]
    refine dot3_normalPart_self_pos ?_
    rw [deriv_comp_space hΘ.differentiableAt
      ((D.strand_contDiff r).differentiable (by simp)).differentiableAt]
    exact linearIndependent_fderiv_of_annular hfig hr s
  · rw [if_neg hr]
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [endGap_eq_zero hs, add_zero]
      exact dot3_normalPart_self_pos (linearIndependent_deriv_image hΘ hfig r hs)
    · exact add_pos_of_nonneg_of_pos (dot3_self_nonneg _) (endGap_pos hs)

/-- The framing of the image of a ribbon is smooth. -/
theorem contDiff_imageFraming {E : Diagram A B} (hΘ : ContDiff ℝ ∞ Θ)
    (hfig : E.figure = D.figure.map Θ) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (D.imageFraming Θ r) := by
  have hv : ContDiff ℝ ∞ fun s => deriv (fun s => Θ (D.strand r s)) s :=
    (contDiff_infty_iff_deriv.1 (hΘ.comp (D.strand_contDiff r))).2
  have hν : ContDiff ℝ ∞ fun s => fderiv ℝ Θ (D.strand r s) (D.framing r s) :=
    contDiff_fderiv_comp_apply hΘ (D.strand_contDiff r) (D.framing_contDiff r)
  have hg : ContDiff ℝ ∞ fun s => if D.graph.annular r = true then (0 : ℝ) else endGap s := by
    split_ifs
    · exact contDiff_const
    · exact contDiff_endGap
  exact contDiff_iff_contDiffAt.2 fun s => contDiffAt_imageFrame hv.contDiffAt hν.contDiffAt
    hg.contDiffAt (imageFraming_sqrt_pos (hΘ.differentiable (by simp)) hfig r s)

/-- The framing of the image of an annulus has period one. -/
theorem imageFraming_periodic (D : Diagram A B) (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) :
    Function.Periodic (D.imageFraming Θ r) 1 := by
  intro s
  have hp : Function.Periodic (fun s => Θ (D.strand r s)) 1 := fun s => by
    simp only [(D.annular_periodic r hr).1 s]
  simp only [imageFraming, if_pos hr]
  rw [deriv_add_one_of_periodic hp, (D.annular_periodic r hr).1 s,
    (D.annular_periodic r hr).2 s]

/-- A point of the bottom or top face of the cube is not in the open cube. -/
theorem face_notMem_openCube (p : ℝ × ℝ) (top : Bool) :
    ((p.1, p.2, level top) : ℝ × ℝ × ℝ) ∉ openCube := by
  rintro ⟨-, h1, h2⟩
  cases top <;> simp [level] at h1 h2

/-- **The canonical image of a diagram.** Let `D` be a diagram between centred boundaries and
`Θ` a smooth map of space that is injective on the points of `D`, fixes the complement of the
open cube and carries the figure of `D` onto the figure of some diagram. The image is the
diagram with the graph and the colouring of `D` whose ribbons and coupons are those of `D`
moved by `Θ`; the framing of a ribbon is the unit normal part of the image of its framing
(`RibbonGraphB.Diagram.imageFraming`). -/
def image (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred) {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand r s := Θ (D.strand r s)
  framing r s := D.imageFraming Θ r s
  plaque c q := Θ (D.plaque c q)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, by rw [hb']; exact hfix _ (face_notMem_openCube a.1 top)⟩
  plaque_upward c q hq := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨c', hκ, -⟩ := exists_plaque_eq_of_figure_eq_map hfig c
    rw [← fderiv_plaque_eq_of_eqOn (hΘ.differentiable (by simp)) hκ hq]
    exact E.plaque_upward c' q hq
  strand_contDiff r := hΘ.comp (D.strand_contDiff r)
  framing_contDiff r := by
    obtain ⟨E, hfig⟩ := hE
    exact contDiff_imageFraming hΘ hfig r
  plaque_contDiff c := hΘ.comp (D.plaque_contDiff c)
  framing_independent r s hs := by
    obtain ⟨E, hfig⟩ := hE
    rw [D.imageFraming_of_mem Θ r hs]
    exact linearIndependent_imageFrame
      (linearIndependent_deriv_image (hΘ.differentiable (by simp)) hfig r hs)
  plaque_immersion c q hq := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨c', hκ, -⟩ := exists_plaque_eq_of_figure_eq_map hfig c
    rw [← fderiv_plaque_eq_of_eqOn (hΘ.differentiable (by simp)) hκ hq]
    exact E.plaque_immersion c' q hq
  annular_periodic r hr :=
    ⟨fun s => by simp only [(D.annular_periodic r hr).1 s], D.imageFraming_periodic Θ hr⟩
  strand_injective r r' s s' hs hs' h :=
    D.strand_injective r r' s s' hs hs'
      (hinj (D.strand_mem_support r hs) (D.strand_mem_support r' hs') h)
  plaque_injective c c' q q' hq hq' h :=
    D.plaque_injective c c' q q' hq hq'
      (hinj (D.plaque_mem_support c hq) (D.plaque_mem_support c' hq') h)
  strand_plaque r c s q hs hq h :=
    D.strand_plaque r c s q hs hq
      (hinj (D.strand_mem_support r hs) (D.plaque_mem_support c hq) h)
  legs_attached c top := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    exact isLegAt_image (hΘ.differentiable (by simp)) hfig (h2 x (List.of_mem_zip hbx).2)
      (h3.2 hbx) (D.imageFraming_of_mem Θ b.1 (level_mem_Icc b.2))
  strand_mem_openCube r s hs h := by
    obtain ⟨E, hfig⟩ := hE
    exact apply_mem_openCube_of_figure_eq_map hinj hfix hfig (D.strand_mem_support r hs)
      (D.strand_mem_openCube r s hs h)
  plaque_mem_openCube c q hq := by
    obtain ⟨E, hfig⟩ := hE
    exact apply_mem_openCube_of_figure_eq_map hinj hfix hfig (D.plaque_mem_support c hq)
      (D.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨E, hfig⟩ := hE
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    have ha2 : a.2.1 = (1, 0) := by
      cases top
      · exact (hA a (by simpa using ha)).2
      · exact (hB a (by simpa using ha)).2
    exact ⟨top, a, ha, h1, h2, isVerticalEnd_image hΘ hfix hfig ha ha2 h3
      fun s hs => D.imageFraming_of_mem Θ b.1 hs⟩

/-- The image of a diagram under the map `Θ` has the graph of the diagram. -/
@[simp]
theorem image_graph (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred)
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) :
    (D.image hA hB hΘ hinj hfix hE).graph = D.graph := rfl

/-- The strands of the image of a diagram are the images under `Θ` of the strands of the diagram. -/
@[simp]
theorem image_strand (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred)
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) (r : Fin D.graph.ribbons) (s : ℝ) :
    (D.image hA hB hΘ hinj hfix hE).strand r s = Θ (D.strand r s) := rfl

/-- The framing of the image of a diagram is the image framing `D.imageFraming Θ`. -/
@[simp]
theorem image_framing (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred)
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) (r : Fin D.graph.ribbons) (s : ℝ) :
    (D.image hA hB hΘ hinj hfix hE).framing r s = D.imageFraming Θ r s := rfl

/-- The plaques of the image of a diagram are the images under `Θ` of the plaques of the diagram. -/
@[simp]
theorem image_plaque (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred)
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) (c : Fin D.graph.coupons) (q : ℝ × ℝ) :
    (D.image hA hB hΘ hinj hfix hE).plaque c q = Θ (D.plaque c q) := rfl

/-- **The figure of the canonical image of a diagram is the image of its figure.** -/
theorem figure_image (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred)
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hE : ∃ E : Diagram A B, E.figure = D.figure.map Θ) :
    (D.image hA hB hΘ hinj hfix hE).figure = D.figure.map Θ := by
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  obtain ⟨E, hfig⟩ := id hE
  -- on `[0, 1]` the framing of the image is a positive multiple of the image of the framing,
  -- up to a multiple of the velocity
  have key : ∀ (r : Fin D.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∃ β : ℝ, 0 < β ∧ ∃ γ : ℝ,
      D.imageFraming Θ r s = β • fderiv ℝ Θ (D.strand r s) (D.framing r s) +
        γ • fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s) := by
    intro r s hs
    obtain ⟨β, hβ, γ, hγ⟩ := imageFrame_eq_smul_add (linearIndependent_deriv_image hΘd hfig r hs)
    refine ⟨β, hβ, γ, ?_⟩
    rw [D.imageFraming_of_mem Θ r hs, hγ, deriv_comp_space hΘd.differentiableAt
      ((D.strand_contDiff r).differentiable (by simp)).differentiableAt]
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨β, hβ, γ, hγ⟩ := key r s hs
      refine ⟨(D.strand r s, (a * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (b * β) • D.framing r s + (b * γ + c) • deriv (D.strand r) s, D.colouring.ribbon r),
        ⟨r, s, hs, a, ha, b * β, mul_pos hb hβ, b * γ + c, rfl⟩, ?_⟩
      have hd : deriv ((D.image hA hB hΘ hinj hfix hE).strand r) s =
          fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s) :=
        deriv_comp_space hΘd.differentiableAt
          ((D.strand_contDiff r).differentiable (by simp)).differentiableAt
      rw [hd]
      simp only [hγ, map_add, map_smul, image, smul_add, smul_smul,
        add_smul]
      rw [add_assoc]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      obtain ⟨β, hβ, γ, hγ⟩ := key r s hs
      refine ⟨r, s, hs, a, ha, b / β, div_pos hb hβ, c - b / β * γ, ?_⟩
      have hd : deriv ((D.image hA hB hΘ hinj hfix hE).strand r) s =
          fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s) :=
        deriv_comp_space hΘd.differentiableAt
          ((D.strand_contDiff r).differentiable (by simp)).differentiableAt
      rw [hd]
      simp only [hγ, map_add, map_smul, image, smul_add, smul_smul,
        sub_smul]
      rw [div_mul_cancel₀ b hβ.ne']
      abel_nf
  · show (D.image hA hB hΘ hinj hfix hE).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

end Diagram

end RibbonGraphB

end
