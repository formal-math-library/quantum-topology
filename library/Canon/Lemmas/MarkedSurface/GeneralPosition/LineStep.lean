/-
General position along a line of a chart: the step that replaces the axis by a transverse
crosscut.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.MarkedSurface.GeneralPosition.Crosscut
import Canon.Lemmas.MarkedSurface.GeneralPosition.CrosscutHomeomorph
import Canon.Lemmas.MarkedSurface.GeneralPosition.Implant
import Canon.Lemmas.MarkedSurface.GeneralPosition.TransverseArc

/-!
# General position along a line of a chart

Let `K` be the real axis in a planar chart `e` of a marked surface whose image contains the closed
square `|re z| + |im z| ≤ 1`, no marked point lying over the square, and let `L` be a curve
diagram which misses the two points of `K` over the corners `-1` and `1`.  The picture of `L` in
the square is a closed set which inside the open square is locally a line or two crossing lines.
A crosscut of the square from `-1` to `1` which is transverse to this picture is the image of the
horizontal diagonal under a homeomorphism `g` of the plane supported in the open square, and the
diagram whose picture is the preimage under `g` of the picture of `L` is in general position with
`K` at every point of `K` over the closed square.

The transverse crosscut is `MarkedSurface.exists_transverse_crosscut`, the homeomorphism that
straightens a crosscut is `MarkedSurface.exists_homeomorph_crosscut`, and the ambient isotopy that
implants a homeomorphism of the square in the surface is
`MarkedSurface.ambientIsotopic_implant`.

## Main results

* `MarkedSurface.IsCurveDiagram.isClosed_diamond_inter_preimage`,
  `MarkedSurface.IsCurveDiagram.planarAt_diamond_inter_preimage`: the picture of a curve diagram
  in the closed square of a chart is closed, and locally a line or a cross in the open square.
* `MarkedSurface.isGeneralAt_of_crosscut`: general position with the axis of the chart from a
  transverse crosscut.
* `MarkedSurface.exists_ambientIsotopic_isGeneralAt_of_line`: the step.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The open square `|re z| + |im z| < r` is open. -/
theorem isOpen_setOf_abs_re_add_abs_im_lt (r : ℝ) : IsOpen {z : ℂ | |z.re| + |z.im| < r} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The picture of a curve diagram in the closed unit square of a planar chart whose image
contains the square is a closed subset of the plane. -/
theorem IsCurveDiagram.isClosed_diamond_inter_preimage [T2Space S] {L : Set S}
    (hL : IsCurveDiagram M L) (e : OpenPartialHomeomorph S ℂ) (he : diamond 1 ⊆ e.target) :
    IsClosed (diamond 1 ∩ e.symm ⁻¹' L) :=
  (e.continuousOn_symm.mono he).preimage_isClosed_of_isClosed
    (isClosed_le (by fun_prop) continuous_const) hL.isCompact.isClosed

/-- The picture of a curve diagram in the closed unit square of a planar chart, no marked point
lying over the square, is a line or two crossing lines near each of its points in the open
square. -/
theorem IsCurveDiagram.planarAt_diamond_inter_preimage {L : Set S} (hL : IsCurveDiagram M L)
    (e : OpenPartialHomeomorph S ℂ) (he : diamond 1 ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1) {z : ℂ} (hz : z ∈ diamond 1 ∩ e.symm ⁻¹' L)
    (hz1 : |z.re| + |z.im| < 1) :
    PlanarAt (diamond 1 ∩ e.symm ⁻¹' L) z {w | w.im = 0} ∨
      PlanarAt (diamond 1 ∩ e.symm ⁻¹' L) z cross := by
  have hzt : z ∈ e.target := he hz.1
  have hxM : e.symm z ∉ M := fun hxM =>
    hM _ ⟨e.map_target hzt, hxM⟩ (by rw [e.right_inv hzt]; exact hz.1)
  -- a chart of the diagram at the point over `z` gives a chart of the picture at `z`
  have key : ∀ B : Set ℂ, PlanarAt L (e.symm z) B → PlanarAt (diamond 1 ∩ e.symm ⁻¹' L) z B := by
    rintro B ⟨f, hxf, hf0, hLf⟩
    rw [image_inter_source_eq_iff] at hLf
    refine ⟨(e.symm.trans f).restrOpen _ (isOpen_setOf_abs_re_add_abs_im_lt 1),
      ⟨⟨hzt, hxf⟩, hz1⟩, hf0, ?_⟩
    rw [image_inter_source_eq_iff]
    rintro w ⟨⟨-, hwf⟩, hw1⟩
    have hwd : w ∈ diamond 1 := show |w.re| + |w.im| ≤ 1 from hw1.le
    exact ⟨fun hw => (hLf _ hwf).1 hw.2, fun hw => ⟨hwd, (hLf _ hwf).2 hw⟩⟩
  exact (hL.unmarked _ hz.2 hxM).imp (key _) (key _)

/-- **General position from a transverse crosscut.**  Let `K` be the real axis in a planar chart
`e` whose image contains the closed unit square, no marked point lying over the square, and let
`g` be a homeomorphism of the plane, the identity off the open square, which carries the
horizontal diagonal of the square onto a crosscut `Γ` through the open square.  Suppose that the
set `L` misses the two points over the corners `-1` and `1`, that `Γ` meets the picture of `L` in
the square in transverse crossings only, and that the picture of `L'` in the chart is the
preimage under `g` of the picture of `L`.  Then `K` and `L'` are in general position at every
point of `K` over the closed square. -/
theorem isGeneralAt_of_crosscut {K L L' : Set S} (e : OpenPartialHomeomorph S ℂ)
    (he : diamond 1 ⊆ e.target) (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1)
    (hK : e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target)
    (h1 : e.symm 1 ∉ L) (h2 : e.symm (-1) ∉ L) {Γ : Set ℂ}
    (hin : Γ ⊆ {z | |z.re| + |z.im| < 1} ∪ {-1, 1})
    (hΓ : ∀ z ∈ Γ ∩ (diamond 1 ∩ e.symm ⁻¹' L), ∃ c : OpenPartialHomeomorph ℂ ℂ,
      z ∈ c.source ∧ c z = 0 ∧ c '' (Γ ∩ c.source) = {w | w.im = 0} ∩ c.target ∧
      c '' ((diamond 1 ∩ e.symm ⁻¹' L) ∩ c.source) = {w | w.re = 0} ∩ c.target)
    (g : ℂ ≃ₜ ℂ) (hg : ∀ z : ℂ, 1 ≤ |z.re| + |z.im| → g z = z)
    (hgΓ : g '' {z | z.im = 0 ∧ |z.re| ≤ 1} = Γ)
    (hL' : e '' (L' ∩ e.source) = g ⁻¹' (e '' (L ∩ e.source)) ∩ e.target) {x : S}
    (hx : x ∈ K ∩ e.symm '' diamond 1) : IsGeneralAt M K L' x := by
  by_cases hxL : x ∈ L'
  swap
  · exact isGeneralAt_of_notMem M K hxL
  rw [image_inter_source_eq_iff] at hK hL'
  obtain ⟨hxK, w, hw, rfl⟩ := hx
  have hwt : w ∈ e.target := he hw
  have hxs : e.symm w ∈ e.source := e.map_target hwt
  have hex : e (e.symm w) = w := e.right_inv hwt
  -- on the open square, `g` carries the real axis onto the crosscut
  have hline : ∀ u : ℂ, |(g u).re| + |(g u).im| < 1 → (u.im = 0 ↔ g u ∈ Γ) := by
    intro u hu
    constructor
    · intro hu0
      rw [← hgΓ]
      refine mem_image_of_mem g ⟨hu0, ?_⟩
      by_contra hre
      have h1u : 1 ≤ |u.re| + |u.im| := by
        rw [hu0, abs_zero, add_zero]
        exact le_of_lt (not_le.1 hre)
      rw [hg u h1u] at hu
      exact absurd hu (not_lt.2 h1u)
    · intro hgu
      rw [← hgΓ] at hgu
      obtain ⟨v, hv, hvu⟩ := hgu
      rw [← g.injective hvu]
      exact hv.1
  -- the picture of `L` on the open square
  have hpic : ∀ u : ℂ, |u.re| + |u.im| < 1 →
      (u ∈ e '' (L ∩ e.source) ↔ u ∈ diamond 1 ∩ e.symm ⁻¹' L) := by
    intro u hu
    have hud : u ∈ diamond 1 := show |u.re| + |u.im| ≤ 1 from hu.le
    constructor
    · rintro ⟨y, ⟨hyL, hys⟩, rfl⟩
      exact ⟨hud, by rwa [mem_preimage, e.left_inv hys]⟩
    · rintro ⟨-, huL⟩
      exact ⟨e.symm u, ⟨huL, e.map_target (he hud)⟩, e.right_inv (he hud)⟩
  -- the point `g w` lies on the crosscut and on the picture of `L`
  have hw0 : w.im = 0 := by
    have := (hK _ hxs).1 hxK
    rwa [hex] at this
  have hgw : g w ∈ e '' (L ∩ e.source) := by
    have := (hL' _ hxs).1 hxL
    rwa [hex] at this
  have hwΓ : g w ∈ Γ := by
    rw [← hgΓ]
    refine mem_image_of_mem g ⟨hw0, ?_⟩
    have : |w.re| + |w.im| ≤ 1 := hw
    rwa [hw0, abs_zero, add_zero] at this
  have hne : ∀ q : ℂ, e.symm q ∉ L → q ∈ e.target → g w ≠ q := by
    rintro q hq hqt hgq
    rw [hgq] at hgw
    obtain ⟨y, ⟨hyL, hys⟩, hyq⟩ := hgw
    rw [← hyq, e.left_inv hys] at hq
    exact hq hyL
  have hone : (1 : ℂ) ∈ diamond 1 := by simp [diamond]
  have hnegone : (-1 : ℂ) ∈ diamond 1 := by simp [diamond]
  have hgw1 : |(g w).re| + |(g w).im| < 1 := by
    rcases hin hwΓ with h | h | h
    · exact h
    · exact absurd h (hne _ h2 (he hnegone))
    · exact absurd h (hne _ h1 (he hone))
  obtain ⟨c, hc, hc0, hcΓ, hcL⟩ := hΓ (g w) ⟨hwΓ, (hpic _ hgw1).1 hgw⟩
  rw [image_inter_source_eq_iff] at hcΓ hcL
  -- the chart of the crossing, read on the surface through `g` and `e`
  refine Or.inr (Or.inl ⟨fun hxM => hM _ ⟨hxs, hxM⟩ (by rwa [hex]),
    (e.trans g.toOpenPartialHomeomorph).trans
      (c.restrOpen _ (isOpen_setOf_abs_re_add_abs_im_lt 1)), ?_, ?_, ?_, ?_⟩)
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, mem_inter_iff, mem_preimage, mem_univ, and_true,
      Function.comp_apply, mem_ofPred_eq, hex]
    exact ⟨hxs, hc, hgw1⟩
  · simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
      OpenPartialHomeomorph.coe_restrOpen, Function.comp_apply, hex, hc0]
  · rw [image_inter_source_eq_iff]
    intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, mem_inter_iff, mem_preimage, mem_univ, and_true,
      Function.comp_apply, mem_ofPred_eq] at hy
    obtain ⟨hys, hyc, hy1⟩ := hy
    simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
      OpenPartialHomeomorph.coe_restrOpen, Function.comp_apply]
    rw [hK y hys, mem_ofPred_eq, hline _ hy1, hcΓ _ hyc]
  · rw [image_inter_source_eq_iff]
    intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, mem_inter_iff, mem_preimage, mem_univ, and_true,
      Function.comp_apply, mem_ofPred_eq] at hy
    obtain ⟨hys, hyc, hy1⟩ := hy
    simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
      OpenPartialHomeomorph.coe_restrOpen, Function.comp_apply]
    rw [hL' y hys, mem_preimage, hpic _ hy1, hcL _ hyc]

/-- **The step along a line of a chart.**  Let `K` be the real axis in a planar chart whose
image contains the closed unit square, no marked point lying over the square, and let the curve
diagram `L` miss the two points of `K` over the corners `-1` and `1`.  Then `L` can be moved by
an ambient isotopy, inside the open square of the chart, into general position with `K` at every
point of `K` over the closed square: a crosscut of the square transverse to the picture of `L` is
straightened by a homeomorphism of the square, which is implanted in the surface. -/
theorem exists_ambientIsotopic_isGeneralAt_of_line [T2Space S] {K L : Set S}
    (hL : IsCurveDiagram M L) (e : OpenPartialHomeomorph S ℂ) (he : diamond 1 ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1)
    (hK : e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target)
    (h1 : e.symm 1 ∉ L) (h2 : e.symm (-1) ∉ L) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      L' \ e.symm '' {z | |z.re| + |z.im| < 1} = L \ e.symm '' {z | |z.re| + |z.im| < 1} ∧
      ∀ x ∈ K ∩ e.symm '' diamond 1, IsGeneralAt M K L' x := by
  have hA := hL.isClosed_diamond_inter_preimage e he
  obtain ⟨Γ, hΓ, hin, hΓA⟩ := exists_transverse_crosscut hA
    (fun z hz hz1 => hL.planarAt_diamond_inter_preimage e he hM hz hz1) (fun h => h1 h.2)
    (fun h => h2 h.2)
  obtain ⟨g, hg, hgΓ⟩ := exists_homeomorph_crosscut hΓ hin
  obtain ⟨L', hiso, hoff, hpic⟩ := ambientIsotopic_implant e he hM g hg L
  exact ⟨L', hiso, hoff, fun x hx => isGeneralAt_of_crosscut e he hM hK h1 h2 hin hΓA g hg hgΓ
    hpic hx⟩

end MarkedSurface
