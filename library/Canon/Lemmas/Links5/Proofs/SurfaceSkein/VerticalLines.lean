/-
Vertical lines and stacks in the two skein categories of a surface.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Reframe

/-!
# Vertical lines and stacks in the two skein categories of a surface

The identity of an object of either skein category of a surface is given by vertical ribbons over
its points, `Canon.SkeinDiagram.IsVerticalLines` and `RibbonGraphB.SurfaceDiagram.IsVertical`, and
composition by stacks, `Canon.SkeinDiagram.IsStack` and `RibbonGraphB.SurfaceDiagram.IsStack`. These
notions correspond to each other when a picture, given by band vectors, is compared with a figure,
given by normals, as in `Links5.SurfaceSkein.IsFigureOf`. A picture determines the normals only up
to turns about the ribbon, and a figure the band vectors; therefore the diagrams to which the figure
of vertical ribbons belongs are those isotopic to vertical lines with the same cores.

## Main results

* `Links5.SurfaceSkein.isFigureOf_of_isVerticalLines`, `Links5.SurfaceSkein.exists_isVerticalLines`:
  vertical lines.
* `Links5.SurfaceSkein.isFigureOf_of_isStack`: stacks.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped Manifold ContDiff

universe v u w

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram CouponColour)
open Canon.Skein (RibbonPicture)
open RibbonGraphB (SurfaceFigure outward det3 level surfaceSqueeze)
open FurtherNotions.CouponTurn

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {X Y Z : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M}

/-- **Stacks correspond to each other**: the figure of a stack belongs to the picture of a stack. -/
theorem isFigureOf_of_isStack {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z} {U : SkeinDiagram X Z}
    (h : T.IsStack T' U) {F F' : SurfaceFigure M V} (hF : IsFigureOf T.picture F)
    (hF' : IsFigureOf T'.picture F') : IsFigureOf U.picture
      (F.mapSpace (surfaceSqueeze false) ⊔ F'.mapSpace (surfaceSqueeze true)) := by
  have e : ∀ top, (surfaceSqueeze top : M × ℝ → M × ℝ) = fun z => (z.1, (z.2 + level top) / 2) :=
    fun top => funext fun z => Prod.ext rfl (by simp only [surfaceSqueeze, add_comm])
  have hU : U.picture = (T.picture.map (surfaceSqueeze false)).union
      (T'.picture.map (surfaceSqueeze true)) := by
    simp only [e, level, Bool.false_eq_true, if_false, if_true, add_zero]
    exact h
  rw [hU]
  exact (hF.squeeze false).union (hF'.squeeze true)

/-- The figure of vertical ribbons belongs to the picture of vertical lines. -/
theorem isFigureOf_of_isVerticalLines {T : SkeinDiagram X X} (h : T.IsVerticalLines) :
    IsFigureOf T.picture (boundaryOf X).cylinder := by
  rw [show T.picture = _ from h]
  exact isFigureOf_cylinder X

/-- The vector in the band of the vertical line over a point of an object. -/
def lineVector (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) (i : Fin X.size) : (ℝ × ℝ) × ℝ :=
  ((X.point i).2, 0)

/-- A diagram to which the figure of vertical ribbons belongs has no coupons. -/
theorem coupons_eq_empty {T : SkeinDiagram X X}
    (h : IsFigureOf T.picture (boundaryOf X).cylinder) : T.picture.coupons = ∅ :=
  image_eq_empty.1 ((snd_forgetParameters_eq_empty_iff
    (T := ((boundaryOf X).cylinder.1, couponsOf T.picture))).1
      ((congrArg Prod.snd h.coupons_eq).trans (snd_forgetParameters_eq_empty_iff.2 rfl)))

/-- At the parameter `t` the strand `e` runs vertically over the point `i` of the object, in its
direction, and its band vector makes an acute angle with the framing vector of the point. -/
structure IsAlong (T : SkeinDiagram X X) (e : T.graph.Strand) (t : ℝ) (i : Fin X.size) : Prop where
  fst_eq : (T.graph.curve e t).1 = (X.point i).proj
  snd_mem : (T.graph.curve e t).2 ∈ Icc (0 : ℝ) 1
  colour_eq : T.graph.strandColour e = X.colour i
  velocity_eq : ∃ x : ℝ, 0 < x ∧
    (T.graph.velocity e t : (ℝ × ℝ) × ℝ) = (0, if X.upward i then x else -x)
  acute : 0 < (bandVector T e t).1.1 * (lineVector X i).1.1 +
    (bandVector T e t).1.2 * (lineVector X i).1.2

/-- The strands of a diagram to which the figure of vertical ribbons belongs are vertical. -/
theorem exists_isAlong {T : SkeinDiagram X X} (h : IsFigureOf T.picture (boundaryOf X).cylinder)
    (e : T.graph.Strand) {t : ℝ} (ht : t ∈ T.graph.domain e) : ∃ i, IsAlong T e t i := by
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, τ, hτ, x, hx, y, hy, w, rfl⟩, h₁, h₂, h₃, h₄⟩ :=
    h.exists_normal _ ⟨e, t, ht, 1, one_pos, rfl⟩
  refine ⟨i, congrArg Prod.fst h₁, ?_, h₃, ⟨x, hx, ?_⟩, ?_⟩
  · rw [show (T.graph.curve e t).2 = τ from congrArg Prod.snd h₁]
    exact hτ
  · have hv : triple (T.graph.velocity e t) = (0, 0, x * outward (X.upward i)) :=
      (congrArg triple (one_smul ℝ (T.graph.velocity e t : (ℝ × ℝ) × ℝ))).symm.trans h₂
    refine (triple.eq_symm_apply.2 hv).trans (Prod.ext rfl ?_)
    show x * outward (X.upward i) = if X.upward i then x else -x
    cases X.upward i <;> simp [outward]
  · have hd : det3 (0, 0, x * outward (X.upward i)) (triple (bandVector T e t))
        (y * (normalOf (X.upward i) (X.point i).2).1, y * (normalOf (X.upward i) (X.point i).2).2,
          w) = x * y * ((bandVector T e t).1.1 * (lineVector X i).1.1 +
            (bandVector T e t).1.2 * (lineVector X i).1.2) := by
      cases X.upward i <;> simp [det3, normalOf, outward, triple, lineVector] <;> ring
    exact (pos_iff_pos_of_mul_pos (hd.symm ▸ h₄)).1 (mul_pos hx hy)

/-- Each strand of such a diagram runs over one point. -/
theorem exists_forall_isAlong [T2Space M] {T : SkeinDiagram X X}
    (h : IsFigureOf T.picture (boundaryOf X).cylinder) (e : T.graph.Strand) :
    ∃ i, ∀ t ∈ T.graph.domain e, IsAlong T e t i := by
  have h0 : (0 : ℝ) ∈ T.graph.domain e := by
    rcases e with i | i
    exacts [mem_univ _, left_mem_Icc.2 zero_le_one]
  have hpre : _root_.IsPreconnected (T.graph.domain e) := by
    rcases e with i | i
    exacts [isPreconnected_univ, isPreconnected_Icc]
  obtain ⟨i, hi⟩ := exists_isAlong h e h0
  refine ⟨i, fun t ht => ?_⟩
  obtain ⟨j, hj⟩ := exists_isAlong h e ht
  have hc := hpre.constant_of_mapsTo (finite_range fun i => (X.point i).proj).isDiscrete
    (f := fun t => (T.graph.curve e t).1)
    (continuous_fst.comp_continuousOn (T.graph.contMDiffOn_curve e).continuousOn) (fun s hs => by
      obtain ⟨k, hk⟩ := exists_isAlong h e hs
      exact ⟨k, hk.fst_eq.symm⟩) h0 ht
  obtain rfl : i = j := X.injective_proj (hi.fst_eq.symm.trans (hc.trans hj.fst_eq))
  exact hj

/-- The framing vectors of the points may replace the band vectors of such a diagram. -/
theorem isFraming_of_isAlong {T : SkeinDiagram X X}
    (h : IsFigureOf T.picture (boundaryOf X).cylinder) {i : T.graph.Strand → Fin X.size}
    (hi : ∀ e, ∀ t ∈ T.graph.domain e, IsAlong T e t (i e)) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsFraming T fun e t => (1 - l) • bandVector T e t + l • lineVector X (i e) where
  smooth e := fun t ht => by
    have hw : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
        (fun t => (⟨T.graph.curve e t, lineVector X (i e)⟩ :
          TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) (T.graph.domain e) :=
      (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
        ((contMDiffOn_const (c := X.point (i e))).prodMk
          ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) (M := ℝ))).comp_contMDiffOn
            (contMDiff_snd.comp_contMDiffOn (T.graph.contMDiffOn_curve e))))).congr fun t ht =>
        TotalSpace.ext (Prod.ext (hi e t ht).fst_eq rfl) HEq.rfl
    exact Canon.contMDiffWithinAt_smul_add_smul (T.graph.contMDiffOn_band e t ht) (hw t ht)
      contMDiffWithinAt_const contMDiffWithinAt_const
  periodic j t := by
    have hb : bandVector T (.inl j) (t + 1) = bandVector T (.inl j) t :=
      congrArg (fun b : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) => (b.2 : (ℝ × ℝ) × ℝ))
        (T.graph.isFramedLinkBand.periodic j t)
    simp only [hb]
  independent e t ht := by
    obtain ⟨-, -, -, ⟨x, hx, hv⟩, hb⟩ := hi e t ht
    rw [hv]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hf : 0 < (lineVector X (i e)).1.1 ^ 2 + (lineVector X (i e)).1.2 ^ 2 := by
      have : (lineVector X (i e)).1.1 ≠ 0 ∨ (lineVector X (i e)).1.2 ≠ 0 := by
        by_contra! h0
        exact X.framing_ne_zero (i e) (Prod.ext h0.1 h0.2)
      rcases this with h0 | h0 <;> positivity
    have h₁ : b * ((1 - l) * (bandVector T e t).1.1) + b * (l * (lineVector X (i e)).1.1) = 0 := by
      simpa using congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) hab
    have h₂ : b * ((1 - l) * (bandVector T e t).1.2) + b * (l * (lineVector X (i e)).1.2) = 0 := by
      simpa using congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) hab
    have hpos := (convex_Ioi (0 : ℝ)) hb hf (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l)
    obtain rfl : b = 0 := (mul_eq_zero.1 (show b * _ = 0 by
      simp only [smul_eq_mul]
      linear_combination (lineVector X (i e)).1.1 * h₁ +
        (lineVector X (i e)).1.2 * h₂)).resolve_right (ne_of_gt hpos)
    have h₃ : a * (if X.upward (i e) then x else -x) = 0 := by
      simpa using congrArg (fun v : (ℝ × ℝ) × ℝ => v.2) hab
    refine ⟨(mul_eq_zero.1 h₃).resolve_right ?_, rfl⟩
    split_ifs <;> simpa using hx.ne'
  port j b x hx := (range_eq_empty_iff.1 (coupons_eq_empty h)).elim x.1
  collar := by
    obtain ⟨η, hη⟩ := T.collar
    refine ⟨η, hη.1, fun e t ht hh => ?_⟩
    have hp : ∃ j, T.IsOverPoint X j e t :=
      (SkeinDiagram.IsCollarWidth.exists_isOverPoint hη e ht hh).elim And.right And.right
    obtain ⟨j, h₁, h₂, -⟩ := hp
    obtain rfl : j = i e := X.injective_proj (h₁.symm.trans (hi e t ht).fst_eq)
    rw [show bandVector T e t = lineVector X (i e) from h₂, ← add_smul, sub_add_cancel, one_smul]

/-- **A diagram to which the figure of vertical ribbons belongs is isotopic to vertical lines.** -/
theorem exists_isVerticalLines [T2Space M] {T : SkeinDiagram X X}
    (h : IsFigureOf T.picture (boundaryOf X).cylinder) :
    ∃ T' : SkeinDiagram X X, T.IsIsotopic T' ∧ T'.IsVerticalLines := by
  choose i hi using exists_forall_isAlong h
  have h₁ : IsFraming T fun e _ => lineVector X (i e) := by
    simpa using isFraming_of_isAlong h hi (right_mem_Icc.2 zero_le_one)
  refine ⟨h₁.diagram, h₁.isIsotopic_diagram fun l hl => isFraming_of_isAlong h hi hl, ?_⟩
  refine h₁.ofGraph_graph.trans (Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (coupons_eq_empty h))
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨h₁, h₂, h₃, ⟨x, hx, hv⟩, -⟩ := hi e t ht
    refine ⟨i e, _, h₂, r * x, mul_pos hr hx, Prod.ext (TotalSpace.ext (Prod.ext h₁ rfl) HEq.rfl)
      (Prod.ext (TotalSpace.ext (Prod.ext h₁ rfl) (heq_of_eq ?_)) h₃)⟩
    show r • (T.graph.velocity e t : (ℝ × ℝ) × ℝ) = (0, if X.upward (i e) then r * x else -(r * x))
    rw [hv]
    refine Prod.ext (smul_zero r) ?_
    show r * (if X.upward (i e) then x else -x) = _
    split_ifs <;> ring
  · rintro ⟨j, s, hs, r, hr, rfl⟩
    obtain ⟨_, ⟨e, t, ht, r', hr', rfl⟩, h₁, h₂, h₃, -⟩ := h.exists_ribbon _
      ⟨_, ⟨j, rfl⟩, s, hs, r, hr, 1, one_pos, 0, rfl⟩
    have h₁' : T.graph.curve e t = ((X.point j).proj, s) := h₁
    obtain rfl : j = i e := X.injective_proj
      ((congrArg Prod.fst h₁').symm.trans (hi e t ht).fst_eq)
    refine ⟨e, t, ht, r', hr', Prod.ext (TotalSpace.ext h₁'.symm HEq.rfl)
      (Prod.ext (TotalSpace.ext h₁'.symm (heq_of_eq ?_)) h₃.symm)⟩
    refine (triple.injective (h₂.trans ?_)).symm
    show ((0 : ℝ), (0 : ℝ), r * outward (X.upward (i e))) = (0, 0, if X.upward (i e) then r else -r)
    cases X.upward (i e) <;> simp [outward]

end Links5.SurfaceSkein

end
