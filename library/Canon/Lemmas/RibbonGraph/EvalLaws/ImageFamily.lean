/-
The canonical images of a ribbon diagram under a jointly smooth family of maps of space, and the
diagrams of an isotopy in the graph of its first diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Image
import Canon.Lemmas.RibbonGraph.TangleBridge.Family
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Families of canonical images of a diagram

For a jointly smooth family `Θ t` of maps of space the ribbons, the framings and the coupons of
the canonical images `D.image (Θ t)` of a diagram `D` are jointly smooth in the time and the
parameter. An isotopy from `D` to `D'` gives in this way a jointly smooth family of diagrams in
the graph and the parametrisation of `D`, defined at all times, that starts with the figure of
`D` and ends with the figure of `D'`, up to the parameters of the coupons.

## Main results

* `RibbonGraphB.Diagram.contDiff_strand_family`, `contDiff_plaque_family`,
  `contDiffAt_imageFraming_family`, `contDiffOn_imageFraming_family`: joint smoothness.
* `RibbonGraphB.Diagram.IsIsotopy.stage`: the diagram of an isotopy at a time, the time being
  clamped to `[0, 1]` by `Real.smoothTransition`.
* `RibbonGraphB.Diagram.IsIsotopy.figure_stage_zero`, `figure_stage_one`: the family starts with
  the figure of the first diagram and ends with the image of this figure under the last map.
* `RibbonGraphB.Diagram.IsIsotopy.contDiff_stage_strand`, `contDiff_stage_framing`,
  `contDiff_stage_plaque`: the family is jointly smooth.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

section Family

variable {D : Diagram A B} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The images of a ribbon under a jointly smooth family of maps of space are jointly smooth in
the time and the parameter. -/
theorem contDiff_strand_family (D : Diagram A B)
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 (D.strand r p.2) :=
  hΘ.comp (contDiff_fst.prodMk ((D.strand_contDiff r).comp contDiff_snd))

/-- The images of a coupon under a jointly smooth family of maps of space are jointly smooth in
the time and the point of the square. -/
theorem contDiff_plaque_family (D : Diagram A B)
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2) (c : Fin D.graph.coupons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Θ p.1 (D.plaque c p.2) :=
  hΘ.comp (contDiff_fst.prodMk ((D.plaque_contDiff c).comp contDiff_snd))

/-- The velocities of the images of a ribbon under a jointly smooth family of maps of space are
jointly smooth in the time and the parameter. -/
theorem contDiff_deriv_strand_family (D : Diagram A B)
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun s => Θ p.1 (D.strand r s)) p.2 := by
  have e : (fun p : ℝ × ℝ => deriv (fun s => Θ p.1 (D.strand r s)) p.2) =
      fun p => fderiv ℝ (Θ p.1) (D.strand r p.2) (deriv (D.strand r) p.2) :=
    funext fun p => deriv_comp_space
      ((contDiff_slice hΘ p.1).differentiable (by simp)).differentiableAt
      ((D.strand_contDiff r).differentiable (by simp)).differentiableAt
  rw [e]
  exact FramedTangleB.contDiff_fderiv_stage hΘ contDiff_fst
    ((D.strand_contDiff r).comp contDiff_snd)
    ((contDiff_infty_iff_deriv.1 (D.strand_contDiff r)).2.comp contDiff_snd)

/-- The images of the framing of a ribbon under the derivatives of a jointly smooth family of
maps of space are jointly smooth in the time and the parameter. -/
theorem contDiff_fderiv_framing_family (D : Diagram A B)
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (Θ p.1) (D.strand r p.2) (D.framing r p.2) :=
  FramedTangleB.contDiff_fderiv_stage hΘ contDiff_fst ((D.strand_contDiff r).comp contDiff_snd)
    ((D.framing_contDiff r).comp contDiff_snd)

/-- The framings of the images of a ribbon under a jointly smooth family of maps of space are
jointly smooth in the time and the parameter, near every time at which the map carries the
figure of the diagram onto the figure of a diagram. -/
theorem contDiffAt_imageFraming_family
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2) {t : ℝ} {E : Diagram A B}
    (hfig : E.figure = D.figure.map (Θ t)) (r : Fin D.graph.ribbons) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => D.imageFraming (Θ p.1) r p.2) (t, s) := by
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      if D.graph.annular r = true then (0 : ℝ) else endGap p.2 := by
    split_ifs
    · exact contDiff_const
    · exact contDiff_endGap.comp contDiff_snd
  exact contDiffAt_imageFrame (D.contDiff_deriv_strand_family hΘ r).contDiffAt
    (D.contDiff_fderiv_framing_family hΘ r).contDiffAt hg.contDiffAt
    (imageFraming_sqrt_pos ((contDiff_slice hΘ t).differentiable (by simp)) hfig r s)

/-- The framings of the images of a ribbon under a jointly smooth family of maps of space are
jointly smooth in the time and the parameter, on every set of times at which the maps carry the
figure of the diagram onto the figure of a diagram. -/
theorem contDiffOn_imageFraming_family
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2) {U : Set ℝ}
    (hE : ∀ t ∈ U, ∃ E : Diagram A B, E.figure = D.figure.map (Θ t))
    (r : Fin D.graph.ribbons) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.imageFraming (Θ p.1) r p.2) (U ×ˢ univ) := by
  rintro ⟨t, s⟩ ⟨ht, -⟩
  obtain ⟨E, hfig⟩ := hE t ht
  exact (contDiffAt_imageFraming_family hΘ hfig r s).contDiffWithinAt

/-- The framings of the images of a ribbon under a jointly smooth family of maps of space that
carry, at all times, the figure of the diagram onto the figure of a diagram are jointly smooth
in the time and the parameter. -/
theorem contDiff_imageFraming_family
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2)
    (hE : ∀ t, ∃ E : Diagram A B, E.figure = D.figure.map (Θ t)) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => D.imageFraming (Θ p.1) r p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨E, hfig⟩ := hE p.1
  exact contDiffAt_imageFraming_family hΘ hfig r p.2

end Family

namespace IsIsotopy

variable {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D D' : Diagram A B}

/-- The maps of an isotopy are smooth. -/
theorem contDiff_apply (hH : IsIsotopy H D D') (t : ℝ) : ContDiff ℝ ∞ (H t) :=
  contDiff_slice hH.1 t

/-- The maps of an isotopy fix the complement of the open cube. -/
theorem apply_of_notMem_openCube (hH : IsIsotopy H D D') (t : ℝ) (p : ℝ × ℝ × ℝ)
    (hp : p ∉ openCube) : H t p = p := by
  obtain ⟨K, -, hK, hfix⟩ := hH.2.2.1
  exact hfix t p fun hp' => hp (interior_cube_subset_openCube (interior_mono hK hp'))

/-- At the times of `[0, 1]` the maps of an isotopy are injective on the first diagram. -/
theorem injOn (hH : IsIsotopy H D D') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (H t) D.support :=
  (hH.2.2.2.1 t ht).1

/-- At the times of `[0, 1]` the maps of an isotopy carry the first diagram onto a diagram. -/
theorem exists_figure_eq (hH : IsIsotopy H D D') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ E : Diagram A B, E.figure = D.figure.map (H t) :=
  (hH.2.2.2.1 t ht).2

/-- The clamped time is a time of the isotopy. -/
theorem smoothTransition_mem (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- **The diagrams of an isotopy.** The diagram of an isotopy from `D` at the time `t`, in the
graph and the parametrisation of `D`: the canonical image of `D` under the map of the isotopy
at the time `Real.smoothTransition t`. Before the time `0` it is the diagram at the time `0` and
after the time `1` the diagram at the time `1`. -/
def stage (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) (t : ℝ) : Diagram A B :=
  D.image hA hB (hH.contDiff_apply (Real.smoothTransition t)) (hH.injOn (smoothTransition_mem t))
    (hH.apply_of_notMem_openCube _) (hH.exists_figure_eq (smoothTransition_mem t))

/-- Every diagram of an isotopy from `D` has the graph of `D`. -/
@[simp]
theorem stage_graph (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) (t : ℝ) :
    (hH.stage hA hB t).graph = D.graph := rfl

/-- The strands of the diagram of an isotopy at the time `t` are the images of the strands of `D`
under the map of the isotopy at the time `Real.smoothTransition t`. -/
@[simp]
theorem stage_strand (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) (t : ℝ)
    (r : Fin D.graph.ribbons) (s : ℝ) :
    (hH.stage hA hB t).strand r s = H (Real.smoothTransition t) (D.strand r s) := rfl

/-- The framing of the diagram of an isotopy at the time `t` is the image framing of `D` under the
map of the isotopy at the time `Real.smoothTransition t`. -/
@[simp]
theorem stage_framing (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) (t : ℝ)
    (r : Fin D.graph.ribbons) (s : ℝ) :
    (hH.stage hA hB t).framing r s = D.imageFraming (H (Real.smoothTransition t)) r s := rfl

/-- The plaques of the diagram of an isotopy at the time `t` are the images of the plaques of `D`
under the map of the isotopy at the time `Real.smoothTransition t`. -/
@[simp]
theorem stage_plaque (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) (t : ℝ)
    (c : Fin D.graph.coupons) (q : ℝ × ℝ) :
    (hH.stage hA hB t).plaque c q = H (Real.smoothTransition t) (D.plaque c q) := rfl

/-- The figure of the diagram of an isotopy at a time is the image of the figure of the first
diagram under the map of the isotopy at the clamped time. -/
theorem figure_stage (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) (t : ℝ) :
    (hH.stage hA hB t).figure = D.figure.map (H (Real.smoothTransition t)) :=
  D.figure_image hA hB _ _ _ _

/-- Up to the time `0` the diagrams of an isotopy have the figure of the first diagram. -/
theorem figure_stage_of_nonpos (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred)
    {t : ℝ} (ht : t ≤ 0) : (hH.stage hA hB t).figure = D.figure := by
  rw [figure_stage, Real.smoothTransition.zero_of_nonpos ht,
    show H 0 = id from funext hH.2.1, Figure.map_id]

/-- The family of the diagrams of an isotopy starts with the figure of the first diagram. -/
theorem figure_stage_zero (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) :
    (hH.stage hA hB 0).figure = D.figure :=
  figure_stage_of_nonpos hH hA hB le_rfl

/-- From the time `1` on the diagrams of an isotopy have the image of the first figure under the last
map as figure. -/
theorem figure_stage_of_one_le (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred)
    {t : ℝ} (ht : 1 ≤ t) : (hH.stage hA hB t).figure = D.figure.map (H 1) := by
  rw [figure_stage, Real.smoothTransition.one_of_one_le ht]

/-- The family of the diagrams of an isotopy ends with the image of the first figure under the last
map. -/
theorem figure_stage_one (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred) :
    (hH.stage hA hB 1).figure = D.figure.map (H 1) :=
  figure_stage_of_one_le hH hA hB le_rfl

/-- An isotopy with the time clamped to `[0, 1]` is jointly smooth. -/
theorem contDiff_clamp (hH : IsIsotopy H D D') :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H (Real.smoothTransition z.1) z.2 :=
  hH.1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)

/-- The ribbons of the diagrams of an isotopy are jointly smooth in the time and the
parameter. -/
theorem contDiff_stage_strand (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred)
    (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (hH.stage hA hB p.1).strand r p.2 :=
  D.contDiff_strand_family (Θ := fun t => H (Real.smoothTransition t)) hH.contDiff_clamp r

/-- The framings of the diagrams of an isotopy are jointly smooth in the time and the
parameter. -/
theorem contDiff_stage_framing (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred)
    (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (hH.stage hA hB p.1).framing r p.2 :=
  contDiff_imageFraming_family (Θ := fun t => H (Real.smoothTransition t)) hH.contDiff_clamp
    (fun t => hH.exists_figure_eq (smoothTransition_mem t)) r

/-- The coupons of the diagrams of an isotopy are jointly smooth in the time and the point of
the square. -/
theorem contDiff_stage_plaque (hH : IsIsotopy H D D') (hA : A.IsCentred) (hB : B.IsCentred)
    (c : Fin D.graph.coupons) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (hH.stage hA hB p.1).plaque c p.2 :=
  D.contDiff_plaque_family (Θ := fun t => H (Real.smoothTransition t)) hH.contDiff_clamp c

end IsIsotopy

end Diagram

end RibbonGraphB

end
