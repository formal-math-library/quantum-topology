/-
A coupon-free ribbon diagram whose figure lies in the figure of a diagram of arcs has that figure.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# A figure inside a figure of arcs

Let `Y` and `F` be ribbon diagrams between the same boundaries, both without coupons, and let
`F` have no annuli. If the ribbons of `Y`, with their directions, framings and colours, lie in
those of `F`, then the two diagrams have the same figure: the ribbon of `Y` that starts at an
end of an arc of `F` is connected and stays in that arc, its other end lies on a face of the
cube and so is the other end of the arc, and therefore it fills the arc.

## Main results

* `RibbonGraphB.Diagram.exists_image_strand_subset_of_subset`: a ribbon whose points lie in the
  ribbons of a second diagram lies in one of them.
* `RibbonGraphB.Diagram.exists_image_strand_eq_of_figure_subset`: every arc of `F` is filled by
  a ribbon of `Y`.
* `RibbonGraphB.Diagram.figure_fst_eq_of_subset`, `RibbonGraphB.Diagram.figure_eq_of_subset`:
  the figures agree.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {Y F : Diagram A B}

/-- A ribbon whose points lie in the ribbons of a second diagram lies in one of them: a ribbon
is connected, and the ribbons of the second diagram are finitely many disjoint closed sets. -/
theorem exists_image_strand_subset_of_subset {r : Fin Y.graph.ribbons}
    (hsub : Y.strand r '' Icc (0 : ℝ) 1 ⊆ ⋃ r', F.strand r' '' Icc (0 : ℝ) 1) :
    ∃ r', Y.strand r '' Icc (0 : ℝ) 1 ⊆ F.strand r' '' Icc (0 : ℝ) 1 := by
  have h0 : Y.strand r 0 ∈ Y.strand r '' Icc (0 : ℝ) 1 :=
    mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  obtain ⟨r', hr'⟩ := mem_iUnion.1 (hsub h0)
  refine ⟨r', ?_⟩
  have hconn : IsPreconnected (Y.strand r '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (Y.strand_contDiff r).continuous.continuousOn
  have hcl : ∀ r'', IsClosed (F.strand r'' '' Icc (0 : ℝ) 1) := fun r'' =>
    (isCompact_Icc.image (F.strand_contDiff r'').continuous).isClosed
  have hv : IsClosed (⋃ r'' : {r'' // r'' ≠ r'}, F.strand r'' '' Icc (0 : ℝ) 1) :=
    isClosed_iUnion_of_finite fun r'' => hcl r''
  have hcover : Y.strand r '' Icc (0 : ℝ) 1 ⊆ F.strand r' '' Icc (0 : ℝ) 1 ∪
      ⋃ r'' : {r'' // r'' ≠ r'}, F.strand r'' '' Icc (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨r'', hr''⟩ := mem_iUnion.1 (hsub hp)
    by_cases hne : r'' = r'
    · exact Or.inl (hne ▸ hr'')
    · exact Or.inr (mem_iUnion.2 ⟨⟨r'', hne⟩, hr''⟩)
  have hdisj : Y.strand r '' Icc (0 : ℝ) 1 ∩ (F.strand r' '' Icc (0 : ℝ) 1 ∩
      ⋃ r'' : {r'' // r'' ≠ r'}, F.strand r'' '' Icc (0 : ℝ) 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨-, hp1, hp2⟩
    obtain ⟨⟨r'', hne⟩, hr''⟩ := mem_iUnion.1 hp2
    exact hne (F.eq_of_mem_image_strand hr'' hp1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (hcl r') hv hcover hdisj
    with h1 | h1
  · exact h1
  · obtain ⟨⟨r'', hne⟩, hr''⟩ := mem_iUnion.1 (h1 h0)
    exact absurd (F.eq_of_mem_image_strand hr'' hr') hne

/-- The points of the ribbons of a diagram whose figure lies in the figure of a second diagram
are points of the ribbons of the second. -/
theorem iUnion_image_strand_subset_of_figure_subset (h : Y.figure.1 ⊆ F.figure.1) :
    (⋃ r, Y.strand r '' Icc (0 : ℝ) 1) ⊆ ⋃ r, F.strand r '' Icc (0 : ℝ) 1 := by
  rw [← image_fst_strandFigure, ← image_fst_strandFigure]
  exact image_mono h

/-- A connected set of points of an arc that contains its two ends is the whole arc. -/
theorem image_strand_subset_of_isPreconnected {r' : Fin F.graph.ribbons}
    (hr' : F.graph.annular r' = false) {K : Set (ℝ × ℝ × ℝ)} (hK : IsPreconnected K)
    (hsub : K ⊆ F.strand r' '' Icc (0 : ℝ) 1) (h0 : F.strand r' 0 ∈ K) (h1 : F.strand r' 1 ∈ K) :
    F.strand r' '' Icc (0 : ℝ) 1 ⊆ K := by
  have hinj : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      F.strand r' u = F.strand r' v → u = v := fun hu hv huv =>
    (F.strand_injective r' r' _ _ hu hv huv).2.resolve_right (by simp [hr'])
  rintro _ ⟨s₀, hs₀, rfl⟩
  by_contra hnot
  have hcl : ∀ a b : ℝ, IsClosed (F.strand r' '' Icc a b) := fun a b =>
    (isCompact_Icc.image (F.strand_contDiff r').continuous).isClosed
  have hcover : K ⊆ F.strand r' '' Icc 0 s₀ ∪ F.strand r' '' Icc s₀ 1 := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := hsub hp
    rcases le_total s s₀ with hle | hle
    · exact Or.inl (mem_image_of_mem _ ⟨hs.1, hle⟩)
    · exact Or.inr (mem_image_of_mem _ ⟨hle, hs.2⟩)
  have hdisj : K ∩ (F.strand r' '' Icc 0 s₀ ∩ F.strand r' '' Icc s₀ 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp, ⟨u, hu, rfl⟩, v, hv, huv⟩
    have huv' : v = u := hinj ⟨hs₀.1.trans hv.1, hv.2⟩ ⟨hu.1, hu.2.trans hs₀.2⟩ huv
    have : u = s₀ := le_antisymm hu.2 (huv' ▸ hv.1)
    exact hnot (this ▸ hp)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (hcl 0 s₀) (hcl s₀ 1) hcover hdisj
    with h2 | h2
  · obtain ⟨u, hu, hu1⟩ := h2 h1
    have : u = 1 := hinj ⟨hu.1, hu.2.trans hs₀.2⟩ ⟨zero_le_one, le_rfl⟩ hu1
    have hs1 : s₀ = 1 := le_antisymm hs₀.2 (this ▸ hu.2)
    exact hnot (hs1 ▸ h1)
  · obtain ⟨v, hv, hv0⟩ := h2 h0
    have : v = 0 := hinj ⟨hs₀.1.trans hv.1, hv.2⟩ ⟨le_rfl, zero_le_one⟩ hv0
    have hs0 : s₀ = 0 := le_antisymm (this ▸ hv.1) hs₀.1
    exact hnot (hs0 ▸ h0)

/-- Every arc of a coupon-free diagram `F` without annuli is filled by a ribbon of a coupon-free
diagram `Y` between the same boundaries whose figure lies in the figure of `F`. The ribbon of
`Y` at the point of the boundary where the arc starts stays in the arc, and its other end lies
on a face of the cube, where the arc has only its ends. -/
theorem exists_image_strand_eq_of_figure_subset (h0Y : Y.graph.coupons = 0)
    (h0F : F.graph.coupons = 0) (hann : ∀ r, F.graph.annular r = false)
    (h : Y.figure.1 ⊆ F.figure.1) (r' : Fin F.graph.ribbons) :
    ∃ r, Y.strand r '' Icc (0 : ℝ) 1 = F.strand r' '' Icc (0 : ℝ) 1 := by
  have hfreeF : ∀ e, F.graph.IsFree (r', e) := fun e =>
    ⟨hann r', fun c => (Fin.cast h0F c).elim0⟩
  obtain ⟨top, a, ha, -, -, hv, -⟩ := F.free_end (r', false) (hfreeF false)
  obtain ⟨b, hb, hbp⟩ := Y.boundary_covered top a ha
  have hsubY : Y.strand b.1 '' Icc (0 : ℝ) 1 ⊆ ⋃ r'', F.strand r'' '' Icc (0 : ℝ) 1 :=
    (subset_iUnion (fun r => Y.strand r '' Icc (0 : ℝ) 1) b.1).trans
      (iUnion_image_strand_subset_of_figure_subset h)
  have hstart : F.strand r' 0 ∈ Y.strand b.1 '' Icc (0 : ℝ) 1 :=
    ⟨level b.2, level_mem b.2, hbp.trans hv.symm⟩
  obtain ⟨r'', hr''⟩ := exists_image_strand_subset_of_subset hsubY
  obtain rfl : r'' = r' :=
    F.eq_of_mem_image_strand (hr'' hstart) (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
  -- the other end of the ribbon of `Y` is the other end of the arc
  have hfreeY : Y.graph.IsFree (b.1, !b.2) := ⟨hb.1, fun c => (Fin.cast h0Y c).elim0⟩
  obtain ⟨top₂, a₂, -, -, -, hv₂, -⟩ := Y.free_end (b.1, !b.2) hfreeY
  obtain ⟨s₂, hs₂, hp₂⟩ := hr'' (mem_image_of_mem (Y.strand b.1) (level_mem (!b.2)))
  have hnot : F.strand r'' s₂ ∉ openCube := by
    rw [hp₂, hv₂]
    intro hc
    have := hc.2
    cases top₂ <;> simp [level] at this
  have h1 : ¬ ∀ e, F.graph.IsFree (r'', e) → s₂ ≠ level e := fun hall =>
    hnot (F.strand_mem_openCube _ s₂ hs₂ hall)
  push Not at h1
  obtain ⟨e, -, rfl⟩ := h1
  have he : e = true := by
    by_contra hne
    obtain rfl : e = false := by simpa using hne
    have h2 : Y.strand b.1 (level (!b.2)) = Y.strand b.1 (level b.2) :=
      hp₂.symm.trans (hv.trans hbp.symm)
    have h3 := (Y.strand_injective b.1 b.1 _ _ (level_mem _) (level_mem _) h2).2.resolve_right
      (by simp [hb.1])
    have := level_inj h3
    cases hb2 : b.2 <;> simp [hb2] at this
  subst he
  have hend : F.strand r'' 1 ∈ Y.strand b.1 '' Icc (0 : ℝ) 1 :=
    ⟨level (!b.2), level_mem _, hp₂.symm⟩
  exact ⟨b.1, Subset.antisymm hr'' (image_strand_subset_of_isPreconnected (hann r'')
    (isPreconnected_Icc.image _ (Y.strand_contDiff b.1).continuous.continuousOn) hr'' hstart hend)⟩

/-- **A figure inside a figure of arcs.** Let `Y` and `F` be ribbon diagrams between the same
boundaries, both without coupons, `F` without annuli. If the figure of the ribbons of `Y` lies
in that of `F`, the two are equal: over a common point the directed velocities and the framing
vectors of the two ribbons are proportional, so the vectors allowed for `F` there are those
allowed for `Y`. -/
theorem figure_fst_eq_of_subset (hY : Y.graph.coupons = 0) (hF : F.graph.coupons = 0)
    (hann : ∀ r, F.graph.annular r = false) (h : Y.figure.1 ⊆ F.figure.1) :
    Y.figure.1 = F.figure.1 := by
  refine Subset.antisymm h ?_
  rintro z ⟨r', s', hs', a, ha, b, hb, c, rfl⟩
  obtain ⟨r, hr⟩ := exists_image_strand_eq_of_figure_subset hY hF hann h r'
  obtain ⟨s, hs, hp⟩ : F.strand r' s' ∈ Y.strand r '' Icc (0 : ℝ) 1 :=
    hr ▸ mem_image_of_mem _ hs'
  have hz : (Y.strand r s, (1 * outward (Y.graph.dir r)) • deriv (Y.strand r) s,
      (1 : ℝ) • Y.framing r s + (0 : ℝ) • deriv (Y.strand r) s, Y.colouring.ribbon r) ∈
      F.strandFigure := h ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨r'', s'', hs'', a', ha', b', hb', c', heq⟩ := hz
  have hp' : F.strand r'' s'' = F.strand r' s' := (congrArg Prod.fst heq).symm.trans hp
  obtain ⟨rfl, hss⟩ := F.strand_injective r'' r' s'' s' hs'' hs' hp'
  obtain rfl : s'' = s' := hss.resolve_right (by simp [hann])
  have hτ : outward (Y.graph.dir r) • deriv (Y.strand r) s =
      (a' * outward (F.graph.dir r'')) • deriv (F.strand r'') s'' := by
    have := congrArg (fun z => z.2.1) heq
    simpa only [one_mul] using this
  have hν : Y.framing r s = b' • F.framing r'' s'' + c' • deriv (F.strand r'') s'' := by
    have := congrArg (fun z => z.2.2.1) heq
    simpa only [one_smul, zero_smul, add_zero] using this
  have hcol : Y.colouring.ribbon r = F.colouring.ribbon r'' := congrArg (fun z => z.2.2.2) heq
  have hY' : deriv (Y.strand r) s =
      (outward (Y.graph.dir r) * a' * outward (F.graph.dir r'')) • deriv (F.strand r'') s'' := by
    calc deriv (Y.strand r) s
        = (outward (Y.graph.dir r) * outward (Y.graph.dir r)) • deriv (Y.strand r) s := by
          rw [outward_mul_self, one_smul]
      _ = _ := by rw [mul_smul, hτ, smul_smul, mul_assoc]
  refine ⟨r, s, hs, a / a', div_pos ha ha', b / b', div_pos hb hb',
    (c - b * c' / b') * (outward (F.graph.dir r'') * outward (Y.graph.dir r) / a'), ?_⟩
  have hoF := outward_mul_self (F.graph.dir r'')
  have hoY := outward_mul_self (Y.graph.dir r)
  have ha'0 : a' ≠ 0 := ha'.ne'
  have hb'0 : b' ≠ 0 := hb'.ne'
  refine Prod.ext hp.symm (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
  · show (a * outward (F.graph.dir r'')) • deriv (F.strand r'') s'' =
      (a / a' * outward (Y.graph.dir r)) • deriv (Y.strand r) s
    rw [mul_smul (a / a'), hτ, smul_smul]
    congr 1
    field_simp
  · show b • F.framing r'' s'' + c • deriv (F.strand r'') s'' =
      (b / b') • Y.framing r s + ((c - b * c' / b') *
        (outward (F.graph.dir r'') * outward (Y.graph.dir r) / a')) • deriv (Y.strand r) s
    rw [hν, hY', smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
    congr 2
    · field_simp
    · have : (c - b * c' / b') * (outward (F.graph.dir r'') * outward (Y.graph.dir r) / a') *
          (outward (Y.graph.dir r) * a' * outward (F.graph.dir r'')) =
          (c - b * c' / b') * ((outward (F.graph.dir r'') * outward (F.graph.dir r'')) *
            (outward (Y.graph.dir r) * outward (Y.graph.dir r))) := by
        field_simp
      rw [this, hoF, hoY]
      ring

/-- A diagram without coupons has no squares in its figure. -/
theorem figure_snd_eq_empty {D : Diagram A B} (h0 : D.graph.coupons = 0) : D.figure.2 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro w ⟨c, -⟩
  exact (Fin.cast h0 c).elim0

/-- Two diagrams between the same boundaries, both without coupons, the second without annuli,
have the same figure as soon as the ribbons of the first, with their directions, framings and
colours, lie in those of the second. -/
theorem figure_eq_of_subset (hY : Y.graph.coupons = 0) (hF : F.graph.coupons = 0)
    (hann : ∀ r, F.graph.annular r = false) (h : Y.figure.1 ⊆ F.figure.1) :
    Y.figure = F.figure :=
  Prod.ext (figure_fst_eq_of_subset hY hF hann h)
    ((figure_snd_eq_empty hY).trans (figure_snd_eq_empty hF).symm)

end Diagram

end RibbonGraphB
