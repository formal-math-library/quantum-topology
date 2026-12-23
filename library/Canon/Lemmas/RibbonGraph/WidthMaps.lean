/-
Changes of the second coordinate of coloured ribbon diagrams over the square.
-/
import Canon.Lemmas.RibbonGraph.Centred
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.RibbonGraph.Deformation

/-!
# Changes of the widths of ribbon diagrams

A ribbon diagram between centred boundaries is moved by maps of space of the form
`(x, y, z) ↦ (x, w y, z)` which fix the points of its bottom and of its top, and is deformed into
its image.

## Main definitions

* `RibbonGraphB.widthMap`: the change of the second coordinate.
* `RibbonGraphB.Diagram.mapWidth`: the image of a diagram.

## Main results

* `RibbonGraphB.Diagram.figure_mapWidth`: its figure.
* `RibbonGraphB.Diagram.isDeformableTo_mapWidth`: the deformation.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The map of space that changes the second coordinate by `w`: `(x, y, z) ↦ (x, w y, z)`. -/
def widthMap (w : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, w p.2.1, p.2.2)

/-- A smooth change of the second coordinate is a smooth map of space. -/
theorem contDiff_widthMap {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (widthMap w) :=
  contDiff_fst.prodMk ((hw.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

/-- The derivative of a change of the second coordinate. -/
theorem fderiv_widthMap {w : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hw : DifferentiableAt ℝ w p.2.1)
    (d : ℝ × ℝ × ℝ) : fderiv ℝ (widthMap w) p d = (d.1, deriv w p.2.1 * d.2.1, d.2.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h4 := h1.prodMk ((hw.hasDerivAt.comp_hasFDerivAt p h2).prodMk h3)
  have h5 : fderiv ℝ (widthMap w) p = _ := h4.fderiv
  rw [h5]
  rfl

/-- A change of the second coordinate by an injective function is injective. -/
theorem widthMap_injective {w : ℝ → ℝ} (hw : Function.Injective w) :
    Function.Injective (widthMap w) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (Prod.ext (hw (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h))
    (congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h :))

/-- The derivative of a change of the second coordinate with positive derivative keeps the
orientation of space. -/
theorem det3_fderiv_widthMap_pos {w : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hw : DifferentiableAt ℝ w p.2.1)
    (hd : 0 < deriv w p.2.1) : 0 < det3 (fderiv ℝ (widthMap w) p (1, 0, 0))
      (fderiv ℝ (widthMap w) p (0, 1, 0)) (fderiv ℝ (widthMap w) p (0, 0, 1)) := by
  simpa [fderiv_widthMap hw, det3] using hd

/-- An increasing change of the second coordinate that fixes `0` and `1` carries the open cube into
itself. -/
theorem widthMap_mem_openCube {w : ℝ → ℝ} (hw : StrictMono w) (h0 : w 0 = 0) (h1 : w 1 = 1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : widthMap w p ∈ openCube :=
  ⟨⟨hp.1.1, by rw [← h0]; exact hw hp.1.2.1, by rw [← h1]; exact hw hp.1.2.2⟩, hp.2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A diagram between centred boundaries moved by a smooth change of the second coordinate with
positive derivative that fixes `0`, `1` and the points of the bottom and of the top. -/
def mapWidth (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hd : ∀ y, 0 < deriv w y) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (hfix : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, w a.1.2 = a.1.2) : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand r s := widthMap w (D.strand r s)
  framing r s := fderiv ℝ (widthMap w) (D.strand r s) (D.framing r s)
  plaque c q := widthMap w (D.plaque c q)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    refine ⟨b, hb, ?_⟩
    rw [hb', widthMap, hfix top a ha]
  plaque_upward c q hq := by
    have hw' := hw.differentiable (by simp)
    rw [fderiv_comp_space ((contDiff_widthMap hw).differentiable (by simp) _)
      ((D.plaque_contDiff c).differentiable (by simp) _), fderiv_widthMap (hw' _)]
    exact D.plaque_upward c q hq
  strand_contDiff r := (contDiff_widthMap hw).comp (D.strand_contDiff r)
  framing_contDiff r :=
    contDiff_fderiv_comp_apply (contDiff_widthMap hw) (D.strand_contDiff r) (D.framing_contDiff r)
  plaque_contDiff c := (contDiff_widthMap hw).comp (D.plaque_contDiff c)
  framing_independent r s hs := by
    rw [deriv_comp_space ((contDiff_widthMap hw).differentiable (by simp) _)
      ((D.strand_contDiff r).differentiable (by simp) _)]
    have hp := LinearIndependent.pair_iff.1 (D.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun a b hab => hp a b ?_
    apply injective_of_det3_pos _
      (det3_fderiv_widthMap_pos (hw.differentiable (by simp) (D.strand r s).2.1) (hd _))
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  plaque_immersion c q hq := by
    intro x y hxy
    rw [fderiv_comp_space ((contDiff_widthMap hw).differentiable (by simp) _)
      ((D.plaque_contDiff c).differentiable (by simp) _),
      fderiv_comp_space ((contDiff_widthMap hw).differentiable (by simp) _)
      ((D.plaque_contDiff c).differentiable (by simp) _)] at hxy
    exact D.plaque_immersion c q hq (injective_of_det3_pos _
      (det3_fderiv_widthMap_pos (hw.differentiable (by simp) _) (hd _)) hxy)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(D.annular_periodic r hr).1 s],
      fun s => by simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' e :=
    D.strand_injective r r' s s' hs hs'
      (widthMap_injective (strictMono_of_deriv_pos hd).injective e)
  plaque_injective c c' q q' hq hq' e :=
    D.plaque_injective c c' q q' hq hq'
      (widthMap_injective (strictMono_of_deriv_pos hd).injective e)
  strand_plaque r c s q hs hq e :=
    D.strand_plaque r c s q hs hq (widthMap_injective (strictMono_of_deriv_pos hd).injective e)
  legs_attached c top := by
    obtain ⟨xs, e1, e2, e3⟩ := D.legs_attached c top
    exact ⟨xs, e1, e2, e3.imp fun b x hb => hb.mapSpace
      ((contDiff_widthMap hw).differentiable (by simp))
      (det3_fderiv_widthMap_pos (hw.differentiable (by simp) _) (hd _))
      ((D.strand_contDiff b.1).differentiable (by simp))
      ((D.plaque_contDiff c).differentiable (by simp))⟩
  strand_mem_openCube r s hs e :=
    widthMap_mem_openCube (strictMono_of_deriv_pos hd) h0 h1 (D.strand_mem_openCube r s hs e)
  plaque_mem_openCube c q hq :=
    widthMap_mem_openCube (strictMono_of_deriv_pos hd) h0 h1 (D.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, e1, e2, e3, e4, e5⟩ := D.free_end b hb
    have hv : a.2.1 = (1, 0) := by
      cases top
      exacts [(hA a ha).2, (hB a ha).2]
    have hfr : ∀ p, fderiv ℝ (widthMap w) p (1, 0, 0) = (1, 0, 0) := fun p => by
      rw [fderiv_widthMap (hw.differentiable (by simp) _)]
      simp
    rw [hv] at e4
    refine ⟨top, a, ha, e1, e2, ?_, ?_, ?_⟩
    · beta_reduce
      rw [e3, widthMap, hfix top a ha]
    · beta_reduce
      rw [e4, hv, hfr]
    · filter_upwards [e5] with s hs
      refine ⟨hs.1, ?_, ?_⟩
      · rw [widthMap, hs.2.1, hfix top a ha]
      · rw [hs.2.2, e4, hfr, hfr]

/-- The figure of a diagram moved by a change of the second coordinate is the image of its
figure. -/
theorem figure_mapWidth (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hd : ∀ y, 0 < deriv w y) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (hfix : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, w a.1.2 = a.1.2) :
    (D.mapWidth hA hB hw hd h0 h1 hfix).figure = D.figure.map (widthMap w) := by
  have hs : ∀ r s, deriv (fun s => widthMap w (D.strand r s)) s =
      fderiv ℝ (widthMap w) (D.strand r s) (deriv (D.strand r) s) := fun r s =>
    deriv_comp_space ((contDiff_widthMap hw).differentiable (by simp) _)
      ((D.strand_contDiff r).differentiable (by simp) _)
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨r, s, hs', a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨r, s, hs', a, ha, b, hb, c, rfl⟩, ?_⟩
    simp only [mapWidth, map_add, map_smul]
    rw [hs r s]
  · rintro ⟨_, ⟨r, s, hs', a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, s, hs', a, ha, b, hb, c, ?_⟩
    simp only [mapWidth, map_add, map_smul, hs]
  · simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

/-- **Changes of the second coordinate deform a diagram** between centred boundaries. -/
theorem isDeformableTo_mapWidth (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hd : ∀ y, 0 < deriv w y) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (hfix : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, w a.1.2 = a.1.2) :
    D.IsDeformableTo (D.mapWidth hA hB hw hd h0 h1 hfix) := by
  have hwd : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 hw).2
  have ht : ∀ t y, HasDerivAt (fun y => y + t * (w y - y)) (1 + t * (deriv w y - 1)) y := fun t y =>
    (hasDerivAt_id' y).fun_add
      (((hw.differentiable (by simp) y).hasDerivAt.fun_sub (hasDerivAt_id' y)).const_mul t)
  have htc : ∀ t, ContDiff ℝ ∞ fun y => y + t * (w y - y) := fun t =>
    contDiff_id.add (contDiff_const.mul (hw.sub contDiff_id))
  have htp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, 0 < deriv (fun y => y + t * (w y - y)) y := fun t ht' y => by
    rw [(ht t y).deriv]
    rcases ht'.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h (hd y), ht'.2]
  have hfr : ∀ (t : ℝ) (p d : ℝ × ℝ × ℝ), fderiv ℝ (widthMap fun y => y + t * (w y - y)) p d =
      (d.1, (1 + t * (deriv w p.2.1 - 1)) * d.2.1, d.2.2) := fun t p d => by
    rw [fderiv_widthMap (ht t _).differentiableAt, (ht t _).deriv]
  refine Relation.EqvGen.rel _ _ (Or.inr
    ⟨fun r z => widthMap (fun y => y + z.1 * (w y - y)) (D.strand r z.2),
      fun r z => ((D.framing r z.2).1, (1 + z.1 * (deriv w (D.strand r z.2).2.1 - 1)) *
        (D.framing r z.2).2.1, (D.framing r z.2).2.2),
      fun c z => widthMap (fun y => y + z.1 * (w y - y)) (D.plaque c z.2),
      fun r => ?_, fun r => ?_, fun c => ?_, fun t ht' => ?_, ?_, ?_⟩)
  · have hs := (D.strand_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact (hs.fst.prodMk ((hs.snd.fst.add
      (contDiff_fst.mul ((hw.comp hs.snd.fst).sub hs.snd.fst))).prodMk hs.snd.snd)).contDiffOn
  · have hs := (D.strand_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hf := (D.framing_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact (hf.fst.prodMk (((contDiff_const.add (contDiff_fst.mul
      ((hwd.comp hs.snd.fst).sub contDiff_const))).mul hf.snd.fst).prodMk hf.snd.snd)).contDiffOn
  · have hs := (D.plaque_contDiff c).comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ))
    exact (hs.fst.prodMk ((hs.snd.fst.add
      (contDiff_fst.mul ((hw.comp hs.snd.fst).sub hs.snd.fst))).prodMk hs.snd.snd)).contDiffOn
  · refine ⟨D.mapWidth hA hB (htc t) (htp t ht') (by simp [h0]) (by simp [h1])
      fun top a ha => by rw [hfix top a ha]; ring, ?_⟩
    simp only [Diagram.data, Diagram.mapWidth, hfr]
  · simp [Diagram.data, widthMap]
  · have hw1 : (fun y => y + 1 * (w y - y)) = w := funext fun y => by ring
    have h2 := hfr 1
    rw [hw1] at h2
    simp only [Diagram.data, Diagram.mapWidth, hw1, h2]

end Diagram

end RibbonGraphB

end
