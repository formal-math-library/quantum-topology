/-
Simple tangle diagrams of the bigon: arcs across it, and their intersection with its core.
-/
import Canon.Skein.SimpleTangleDiagram
import Canon.Surface.Intersection
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.CurveSchoenflies

/-!
# Simple tangle diagrams of the bigon

A simple tangle diagram of the bigon `[0, 1] × ℝ` consists of arcs that join its two edges.  A
closed curve bounds a disc in the bigon, by the Schoenflies theorem.  An arc with both ends on one
edge cuts off a disc with the segment of the edge between its ends; when this segment is shortest
no other component of the diagram meets the disc, so the arc is trivial.

An isotopy of the bigon keeps each edge, so every one of the arcs meets every curve isotopic to
a line `{c} × ℝ` with `c ∈ [0, 1]`: the geometric intersection index of the diagram with the line
is at least the number of its arcs.

## Main statements

* `Skein.Bigon.exists_arcs_of_isSimpleTangleDiagram`: a simple tangle diagram of the bigon is a
  union of disjoint arcs, each with one end on either edge.
* `Skein.Bigon.encard_right_le_geometricIntersection`: it has at most as many points on the right
  edge as its geometric intersection index with a line parallel to the edges.
-/

open scoped Manifold
open Set Topology Jordan

noncomputable section

namespace Skein.Bigon

/-! ### The bigon in the complex plane -/

/-- The bigon as a closed subset of the complex plane. -/
def toPlane (z : Icc (0 : ℝ) 1 × ℝ) : ℂ :=
  ⟨z.1, z.2⟩

@[simp]
theorem toPlane_re (z : Icc (0 : ℝ) 1 × ℝ) : (toPlane z).re = z.1 := rfl

@[simp]
theorem toPlane_im (z : Icc (0 : ℝ) 1 × ℝ) : (toPlane z).im = z.2 := rfl

theorem toPlane_injective : Function.Injective toPlane := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Complex.re h)) (congrArg Complex.im h)

theorem continuous_toPlane : Continuous toPlane := by
  have h : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  exact h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- A point of the plane, its real part cut off to `[0, 1]`, as a point of the bigon. -/
def ofPlane (w : ℂ) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one w.re, w.im)

theorem continuous_ofPlane : Continuous ofPlane :=
  (continuous_projIcc.comp Complex.continuous_re).prodMk Complex.continuous_im

@[simp]
theorem ofPlane_toPlane (z : Icc (0 : ℝ) 1 × ℝ) : ofPlane (toPlane z) = z :=
  Prod.ext (projIcc_val zero_le_one z.1) rfl

theorem toPlane_ofPlane {w : ℂ} (h : w.re ∈ Icc (0 : ℝ) 1) : toPlane (ofPlane w) = w :=
  Complex.ext (by rw [toPlane_re, ofPlane, projIcc_of_mem _ h]) rfl

/-! ### The inside of a curve in the bigon -/

/-- A compact set of the bigon has its inside in the open strip. -/
theorem inside_subset_strip {J : Set ℂ} (hK : IsCompact J)
    (h : ∀ w ∈ J, w.re ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : w ∈ inside J) :
    w.re ∈ Ioo (0 : ℝ) 1 := by
  have hside : ∀ H : Set ℂ, Convex ℝ H → Disjoint H J → ¬ Bornology.IsBounded H →
      Disjoint H (inside J) := by
    intro H hH hHJ hHb
    refine disjoint_left.2 fun x hx hxi => hHb ?_
    exact hxi.2.subset (hH.isPreconnected.subset_connectedComponentIn hx
      fun y hy => disjoint_left.1 hHJ hy)
  have hunb : ∀ (c : ℝ) (H : Set ℂ), (∀ y : ℝ, (⟨c, y⟩ : ℂ) ∈ H) → ¬ Bornology.IsBounded H := by
    intro c H hH hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    have := (Complex.abs_im_le_norm _).trans (hM _ (hH (|M| + 1)))
    rw [abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self M]
  have h1 : Disjoint {z : ℂ | z.re < 0} (inside J) :=
    hside _ (convex_halfSpace_re_lt 0) (disjoint_left.2 fun z hz hzJ => by
      have := (h z hzJ).1; simp only [mem_ofPred_eq] at hz; linarith)
      (hunb (-1) _ fun y => by simp)
  have h2 : Disjoint {z : ℂ | 1 < z.re} (inside J) :=
    hside _ (convex_halfSpace_re_gt 1) (disjoint_left.2 fun z hz hzJ => by
      have := (h z hzJ).2; simp only [mem_ofPred_eq] at hz; linarith)
      (hunb 2 _ fun y => by simp)
  have hsub : inside J ⊆ Complex.re ⁻¹' Icc 0 1 := fun z hz =>
    ⟨not_lt.1 fun hlt => disjoint_left.1 h1 hlt hz, not_lt.1 fun hlt => disjoint_left.1 h2 hlt hz⟩
  have := interior_maximal hsub (isOpen_inside hK.isClosed) hw
  rwa [Complex.interior_preimage_re, interior_Icc] at this

/-- Every simple closed curve of the bigon bounds a disc in it. -/
theorem boundsDisk_strip {C : Set (Icc (0 : ℝ) 1 × ℝ)} (hC : Surface.IsSimpleClosedCurve C) :
    Surface.BoundsDisk C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  have hc : Continuous (toPlane ∘ γ) := continuous_toPlane.comp hγ.continuous
  obtain ⟨f, hf, himg, hrange⟩ :=
    Jordan.exists_isEmbedding_closedBall hc (toPlane_injective.comp hγ.injective)
  have hstrip : ∀ z, (f z).re ∈ Icc (0 : ℝ) 1 := by
    intro z
    have hz : f z ∈ cell (range (toPlane ∘ γ)) := hrange ▸ mem_range_self z
    rcases hz with hz | ⟨t, ht⟩
    · exact Ioo_subset_Icc_self (inside_subset_strip (isCompact_range hc)
        (by rintro _ ⟨t, rfl⟩; exact (γ t).1.2) hz)
    · rw [← ht]
      exact (γ t).1.2
  refine ⟨ofPlane ∘ f, IsEmbedding.of_comp (continuous_ofPlane.comp hf.continuous)
    continuous_toPlane ?_, ?_⟩
  · have e : toPlane ∘ ofPlane ∘ f = f := funext fun z => toPlane_ofPlane (hstrip z)
    rwa [e]
  · rw [image_comp, himg, ← range_comp]
    exact congrArg range (funext fun t => ofPlane_toPlane (γ t))

/-! ### Returning arcs -/

variable {D : Set (Icc (0 : ℝ) 1 × ℝ)} {m : ℕ}
  {γ : Fin m → unitInterval → Icc (0 : ℝ) 1 × ℝ}

/-- An arc with both ends on one edge, shortest among the arcs of the diagram with this property,
is trivial. -/
theorem isTrivialArcOf_of_minimal (hemb : ∀ j, IsEmbedding (γ j))
    (hb : ∀ j t, γ j t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ t = 0 ∨ t = 1)
    (hdis : Pairwise (Function.onFun Disjoint fun j => range (γ j)))
    (hD : D = ⋃ j, range (γ j)) {j : Fin m} (hj : (γ j 0).1 = (γ j 1).1)
    (hmin : ∀ k, (γ k 0).1 = (γ k 1).1 →
      |(γ j 1).2 - (γ j 0).2| ≤ |(γ k 1).2 - (γ k 0).2|) :
    IsTrivialArcOf ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) D (γ j) := by
  set e : Icc (0 : ℝ) 1 := (γ j 0).1 with he
  set a : ℝ := (γ j 0).2 with ha
  set b : ℝ := (γ j 1).2 with hb'
  have hp0 : γ j 0 = (e, a) := rfl
  have hp1 : γ j 1 = (e, b) := Prod.ext hj.symm rfl
  have hab : a ≠ b := fun h => zero_ne_one ((hemb j).injective (by rw [hp0, hp1, h]) :
    (0 : unitInterval) = 1)
  have he01 : (e : ℝ) = 0 ∨ (e : ℝ) = 1 := (mem_boundary_strip_iff _).1 ((hb j 0).2 (Or.inl rfl))
  have hedge : ∀ y : ℝ, (e, y) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    fun y => (mem_boundary_strip_iff _).2 he01
  -- the segment of the edge and the closed curve
  set seg : Set ℂ := (fun y : ℝ => toPlane (e, y)) '' uIcc a b with hseg
  set A : Set ℂ := toPlane '' range (γ j) with hA
  have hline : Continuous fun y : ℝ => toPlane (e, y) :=
    continuous_toPlane.comp (continuous_const.prodMk continuous_id)
  have hinter : A ∩ seg = {toPlane (γ j 0), toPlane (γ j 1)} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨_, ⟨t, rfl⟩, rfl⟩, y, -, hy⟩
      have ht := toPlane_injective hy
      rcases (hb j t).1 (ht ▸ hedge y) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro _ (rfl | rfl)
      · exact ⟨⟨_, mem_range_self _, rfl⟩, a, left_mem_uIcc, by rw [hp0]⟩
      · exact ⟨⟨_, mem_range_self _, rfl⟩, b, right_mem_uIcc, by rw [hp1]⟩
  have hA_arc : IsArc A (toPlane (γ j 0)) (toPlane (γ j 1)) := by
    refine ⟨fun t => toPlane (γ j (projIcc 0 1 zero_le_one t)),
      (continuous_toPlane.comp ((hemb j).continuous.comp continuous_projIcc)).continuousOn,
      fun s hs t ht hst => ?_, ?_, by simp, by simp⟩
    · have := (hemb j).injective (toPlane_injective hst)
      rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht, Subtype.mk.injEq] at this
    · rw [hA, ← range_comp]
      ext w
      constructor
      · rintro ⟨t, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨(t : ℝ), t.2, by simp⟩
  have hseg_arc : IsArc seg (toPlane (γ j 1)) (toPlane (γ j 0)) := by
    refine ⟨fun t => toPlane (e, b + t * (a - b)),
      (hline.comp (by fun_prop)).continuousOn, fun s _ t _ hst => ?_, ?_, by simp [hp1],
      by simp [hp0]⟩
    · have h : b + s * (a - b) = b + t * (a - b) := congrArg Prod.snd (toPlane_injective hst)
      exact mul_right_cancel₀ (sub_ne_zero.2 hab) (by linarith)
    · rw [hseg, uIcc_comm, ← segment_eq_uIcc, segment_eq_image']
      simp only [image_image, smul_eq_mul]
  set J : Set ℂ := A ∪ seg with hJdef
  have hJ : IsJordanCurve J := hA_arc.isJordanCurve_union hseg_arc hinter
  have hAc : IsCompact A := (isCompact_range (hemb j).continuous).image continuous_toPlane
  have hJstrip : ∀ w ∈ J, w.re ∈ Icc (0 : ℝ) 1 := by
    rintro _ (⟨z, -, rfl⟩ | ⟨y, -, rfl⟩)
    · exact z.1.2
    · exact e.2
  have hinside : ∀ w ∈ inside J, w.re ∈ Ioo (0 : ℝ) 1 := fun w =>
    inside_subset_strip hJ.isCompact hJstrip
  -- the boundary points of the closed disc lie on the segment
  have hcell_edge : ∀ z : Icc (0 : ℝ) 1 × ℝ, toPlane z ∈ cell J →
      z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      z.1 = e ∧ z.2 ∈ uIcc a b := by
    intro z hz hzb
    rcases hz with hz | hz | hz
    · have := hinside _ hz
      rcases (mem_boundary_strip_iff z).1 hzb with h | h <;>
        simp only [toPlane_re, h, mem_Ioo, lt_self_iff_false, and_false, false_and] at this
    · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hz
      obtain rfl := toPlane_injective ht
      rcases (hb j t).1 hzb with rfl | rfl
      · exact ⟨rfl, left_mem_uIcc⟩
      · exact ⟨hj.symm, right_mem_uIcc⟩
    · obtain ⟨y, hy, hy'⟩ := hz
      obtain rfl := toPlane_injective hy'
      exact ⟨rfl, hy⟩
  have hclosed : IsClosed (cell J) := hJ.isCompact_cell.isClosed
  -- the interior of an arc
  have hIoo : ∀ k, ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (toPlane (γ k t)).re ∈ Ioo (0 : ℝ) 1 := by
    intro k t h0 h1
    have hnb : ¬ (((γ k t).1 : ℝ) = 0 ∨ ((γ k t).1 : ℝ) = 1) := fun h =>
      not_or.2 ⟨h0, h1⟩ ((hb k t).1 ((mem_boundary_strip_iff _).2 h))
    exact ⟨(γ k t).1.2.1.lt_of_ne fun h => hnb (Or.inl h.symm),
      (γ k t).1.2.2.lt_of_ne fun h => hnb (Or.inr h)⟩
  have hne : ∀ k, k ≠ j → ∀ t t', γ k t ≠ γ j t' := fun k hk t t' h =>
    disjoint_left.1 (hdis hk) (mem_range_self t) ⟨t', h.symm⟩
  -- an arc whose interior meets the inside would be shorter
  have hins : ∀ k, k ≠ j → ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      toPlane (γ k t) ∉ inside J := by
    intro k hk t ht0 ht1 htin
    set F : unitInterval → ℂ := fun s => toPlane (γ k s) with hF
    have hFc : Continuous F := continuous_toPlane.comp (hemb k).continuous
    have hsub : F '' Ioo 0 1 ⊆ Jᶜ := by
      rintro _ ⟨s, hs, rfl⟩ (⟨_, ⟨t', rfl⟩, h⟩ | ⟨y, -, h⟩)
      · exact hne k hk s t' (toPlane_injective h).symm
      · have := hIoo k s hs.1.ne' hs.2.ne
        rw [show (toPlane (γ k s)).re = (e : ℝ) from (congrArg Complex.re h).symm] at this
        rcases he01 with h' | h' <;> rw [h'] at this <;> simp at this
    have htmem : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.2 ht0, unitInterval.lt_one_iff_ne_one.2 ht1⟩
    have hin : F '' Ioo 0 1 ⊆ inside J :=
      ((isPreconnected_Ioo.image F hFc.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem F htmem) hsub).trans (connectedComponentIn_subset_inside htin)
    have hcl : ∀ s, F s ∈ cell J := by
      intro s
      have hs : s ∈ closure (Ioo (0 : unitInterval) 1) := by
        rw [closure_Ioo (zero_ne_one : (0 : unitInterval) ≠ 1)]
        exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
      exact closure_minimal (hin.trans subset_union_left) hclosed
        (image_closure_subset_closure_image hFc (mem_image_of_mem F hs))
    obtain ⟨h0e, h0y⟩ := hcell_edge _ (hcl 0) ((hb k 0).2 (Or.inl rfl))
    obtain ⟨h1e, h1y⟩ := hcell_edge _ (hcl 1) ((hb k 1).2 (Or.inr rfl))
    have hk01 : (γ k 0).1 = (γ k 1).1 := h0e.trans h1e.symm
    have hend : ∀ t t', (γ k t).1 = e → (γ j t').1 = e → (γ k t).2 ≠ (γ j t').2 :=
      fun t t' h h' h'' => hne k hk t t' (Prod.ext (h.trans h'.symm) h'')
    have n0a := hend 0 0 h0e rfl
    have n0b := hend 0 1 h0e hj.symm
    have n1a := hend 1 0 h1e rfl
    have n1b := hend 1 1 h1e hj.symm
    have hle := hmin k hk01
    rcases le_total a b with hle' | hle'
    · rw [uIcc_of_le hle'] at h0y h1y
      have := h0y.1.lt_of_ne' n0a
      have := h0y.2.lt_of_ne n0b
      have := h1y.1.lt_of_ne' n1a
      have := h1y.2.lt_of_ne n1b
      rw [abs_of_nonneg (sub_nonneg.2 hle')] at hle
      rcases abs_cases ((γ k 1).2 - (γ k 0).2) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    · rw [uIcc_of_ge hle'] at h0y h1y
      have := h0y.1.lt_of_ne' n0b
      have := h0y.2.lt_of_ne n0a
      have := h1y.1.lt_of_ne' n1b
      have := h1y.2.lt_of_ne n1a
      rw [abs_of_nonpos (sub_nonpos.2 hle')] at hle
      rcases abs_cases ((γ k 1).2 - (γ k 0).2) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  -- no other arc ends on the segment
  have hends : ∀ k, k ≠ j → ∀ t : unitInterval, toPlane (γ k t) ∉ seg := by
    rintro k hk t ⟨y, hy, hyeq⟩
    have hyeq' : γ k t = (e, y) := (toPlane_injective hyeq).symm
    have ht : t = 0 ∨ t = 1 := (hb k t).1 (hyeq' ▸ hedge y)
    have hqA : toPlane (e, y) ∉ A := by
      rintro ⟨_, ⟨t', rfl⟩, h⟩
      exact hne k hk t t' (hyeq'.trans (toPlane_injective h).symm)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hAc.isClosed.isOpen_compl.mem_nhds hqA)
    set B : Set ℂ := Metric.ball (toPlane (e, y)) ε ∩ {w | 0 < w.re} ∩ {w | w.re < 1} with hB
    have hBc : Convex ℝ B :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).inter (convex_halfSpace_re_lt 1)
    have hBJ : B ⊆ Jᶜ := by
      rintro w ⟨⟨hwb, hw0⟩, hw1⟩ (hwA | ⟨y', -, rfl⟩)
      · exact hball hwb hwA
      · simp only [mem_ofPred_eq, toPlane_re] at hw0 hw1
        rcases he01 with h' | h' <;> rw [h'] at hw0 hw1 <;> linarith
    have hqf : toPlane (e, y) ∈ closure (inside J) :=
      frontier_subset_closure (hJ.frontier_inside.symm ▸ Or.inr ⟨y, hy, rfl⟩)
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 hqf ε hε
    have hwB : w ∈ B := ⟨⟨by rwa [Metric.mem_ball, dist_comm], (hinside w hw).1⟩,
      (hinside w hw).2⟩
    have hBin : B ⊆ inside J := (hBc.isPreconnected.subset_connectedComponentIn hwB hBJ).trans
      (connectedComponentIn_subset_inside hw)
    have hcont : Continuous fun s => toPlane (γ k s) := continuous_toPlane.comp (hemb k).continuous
    have hnhds : (fun s => toPlane (γ k s)) ⁻¹' Metric.ball (toPlane (e, y)) ε ∈ 𝓝 t := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [hyeq']
      exact Metric.ball_mem_nhds _ hε
    have htcl : t ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : unitInterval) ≠ 1)]
      exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    obtain ⟨s, hsball, hs⟩ := mem_closure_iff_nhds.1 htcl _ hnhds
    have hsre := hIoo k s hs.1.ne' hs.2.ne
    exact hins k hk s hs.1.ne' hs.2.ne (hBin ⟨⟨hsball, hsre.1⟩, hsre.2⟩)
  -- the homotopy through the closed disc
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hcell : Ψ '' cell J = Metric.closedBall 0 1 := by
    rw [Jordan.cell, image_union, ← inside_image, hΨ, inside_sphere one_pos,
      Metric.ball_union_sphere]
  have hcellre : ∀ w ∈ cell J, w.re ∈ Icc (0 : ℝ) 1 := fun w hw =>
    hw.elim (fun h => Ioo_subset_Icc_self (hinside w h)) (hJstrip w)
  set P : unitInterval × unitInterval → ℂ := fun p =>
    Ψ.symm ((1 - (p.1 : ℝ)) • Ψ (toPlane (γ j p.2)) +
      (p.1 : ℝ) • Ψ (toPlane (e, (1 - (p.2 : ℝ)) * a + (p.2 : ℝ) * b))) with hP
  have hPc : Continuous P := by
    refine Ψ.symm.continuous.comp ?_
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (Ψ.continuous.comp (continuous_toPlane.comp ((hemb j).continuous.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).smul (Ψ.continuous.comp (hline.comp ?_)))
    fun_prop
  have hsegmem : ∀ t : unitInterval, (1 - (t : ℝ)) * a + (t : ℝ) * b ∈ uIcc a b := fun t => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, by simp⟩
  have hPcell : ∀ p, P p ∈ cell J := by
    intro p
    have h1 : Ψ (toPlane (γ j p.2)) ∈ Metric.closedBall (0 : ℂ) 1 := hcell ▸
      mem_image_of_mem Ψ (Or.inr (Or.inl ⟨_, mem_range_self _, rfl⟩))
    have h2 : Ψ (toPlane (e, (1 - (p.2 : ℝ)) * a + (p.2 : ℝ) * b)) ∈
        Metric.closedBall (0 : ℂ) 1 :=
      hcell ▸ mem_image_of_mem Ψ (Or.inr (Or.inr ⟨_, hsegmem _, rfl⟩))
    have h3 := convex_closedBall (0 : ℂ) 1 h1 h2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
    rw [← hcell] at h3
    obtain ⟨w, hw, hw'⟩ := h3
    simp only [hP]
    rw [← hw', Ψ.symm_apply_apply]
    exact hw
  refine ⟨fun p => ofPlane (P p), continuous_ofPlane.comp hPc, fun t => ?_, fun s => ⟨?_, ?_⟩,
    fun p hp => ?_, γ j 0, fun t => ?_⟩
  · simp [hP]
  · simp [hP, hp0, ← add_mul]
  · simp [hP, hp1, ← add_mul]
  · rw [hD] at hp
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 hp
    rcases eq_or_ne k j with rfl | hk
    · exact ⟨s, hs⟩
    exfalso
    have hcs : toPlane (γ k s) ∈ cell J := by
      rw [hs, toPlane_ofPlane (hcellre _ (hPcell p))]
      exact hPcell p
    rcases hcs with hin | ⟨_, ⟨t', rfl⟩, h⟩ | hseg'
    · have hre := hinside _ hin
      refine hins k hk s (fun h0 => ?_) (fun h1 => ?_) hin
      · rcases (mem_boundary_strip_iff _).1 ((hb k s).2 (Or.inl h0)) with h | h <;>
          simp [h] at hre
      · rcases (mem_boundary_strip_iff _).1 ((hb k s).2 (Or.inr h1)) with h | h <;>
          simp [h] at hre
    · exact hne k hk s t' (toPlane_injective h).symm
    · exact hends k hk s hseg'
  · have e1 : ofPlane (P (1, t)) = (e, (1 - (t : ℝ)) * a + (t : ℝ) * b) := by simp [hP]
    simp only [e1]
    rw [connectedComponentIn_boundary_strip ((hb j 0).2 (Or.inl rfl))]
    exact rfl

/-! ### The arcs of a simple diagram -/

/-- **A simple tangle diagram of the bigon consists of arcs across it**: it is a union of
finitely many disjoint arcs, each with one end on either edge. -/
theorem exists_arcs_of_isSimpleTangleDiagram
    (hD : IsSimpleTangleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) D) :
    ∃ (m : ℕ) (γ : Fin m → unitInterval → Icc (0 : ℝ) 1 × ℝ),
      (∀ j, IsEmbedding (γ j) ∧ (∀ t, γ j t ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ t = 0 ∨ t = 1) ∧
        (γ j 0).1 ≠ (γ j 1).1) ∧
      Pairwise (Function.onFun Disjoint fun j => range (γ j)) ∧ D = ⋃ j, range (γ j) := by
  obtain ⟨n, m, c, γ, hc, hγ, -, hdis, -, hDeq⟩ := hD
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn =>
    (hc ⟨0, hn⟩).2.2 (boundsDisk_strip (hc ⟨0, hn⟩).1)
  rw [iUnion_of_empty, empty_union] at hDeq
  refine ⟨m, γ, fun j => ⟨(hγ j).1, (hγ j).2.1, fun hj => ?_⟩, hdis, hDeq⟩
  classical
  obtain ⟨j₀, hj₀, hmin⟩ := (Finset.univ.filter fun k => (γ k 0).1 = (γ k 1).1).exists_min_image
    (fun k => |(γ k 1).2 - (γ k 0).2|) ⟨j, by simpa using hj⟩
  exact (hγ j₀).2.2 (isTrivialArcOf_of_minimal (fun k => (hγ k).1) (fun k => (hγ k).2.1) hdis
    hDeq (Finset.mem_filter.1 hj₀).2 fun k hk => hmin k (by simpa using hk))

/-! ### The intersection with a line parallel to the edges -/

/-- A motion of the bigon that starts at the identity keeps each of its edges. -/
theorem isotopy_apply_fst {h : unitInterval → Icc (0 : ℝ) 1 × ℝ ≃ₜ Icc (0 : ℝ) 1 × ℝ}
    (hc : Continuous fun p : unitInterval × (Icc (0 : ℝ) 1 × ℝ) => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl _) {z : Icc (0 : ℝ) 1 × ℝ}
    (hz : (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = 1) : ((h 1 z).1 : ℝ) = z.1 := by
  have hsub : range (fun t => h t z) ⊆
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
    rintro _ ⟨t, rfl⟩
    rw [← Brouwer.image_boundary_of_homeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (h t)]
    exact mem_image_of_mem _ ((mem_boundary_strip_iff z).2 hz)
  have hpre : IsPreconnected (range fun t => h t z) :=
    isPreconnected_range (hc.comp (continuous_id.prodMk continuous_const))
  have hz0 : z ∈ range fun t => h t z := ⟨0, by simp [h0]⟩
  have := hpre.subset_connectedComponentIn hz0 hsub ⟨1, rfl⟩
  rwa [connectedComponentIn_boundary_strip ((mem_boundary_strip_iff z).2 hz)] at this

/-- **At most as many points on the right edge as intersections with a parallel line**: the
geometric intersection index of a simple tangle diagram of the bigon with a line `{c} × ℝ` bounds
the number of its points on the right edge. -/
theorem encard_right_le_geometricIntersection
    (hD : IsSimpleTangleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) D) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    {z ∈ D | (z.1 : ℝ) = 1}.encard ≤
      Surface.geometricIntersection {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = c} D := by
  obtain ⟨m, γ, hγ, hdis, rfl⟩ := exists_arcs_of_isSimpleTangleDiagram hD
  have hends : ∀ j, ((γ j 0).1 : ℝ) = 0 ∧ ((γ j 1).1 : ℝ) = 1 ∨
      ((γ j 0).1 : ℝ) = 1 ∧ ((γ j 1).1 : ℝ) = 0 := by
    intro j
    have hne : ((γ j 0).1 : ℝ) ≠ ((γ j 1).1 : ℝ) := fun h => (hγ j).2.2 (Subtype.ext h)
    rcases (mem_boundary_strip_iff _).1 (((hγ j).2.1 0).2 (Or.inl rfl)) with h | h <;>
      rcases (mem_boundary_strip_iff _).1 (((hγ j).2.1 1).2 (Or.inr rfl)) with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hne
  have hleft : {z ∈ ⋃ j, range (γ j) | (z.1 : ℝ) = 1}.encard ≤ m := by
    let p : Fin m → Icc (0 : ℝ) 1 × ℝ := fun j => if ((γ j 0).1 : ℝ) = 1 then γ j 0 else γ j 1
    have hsub : {z ∈ ⋃ j, range (γ j) | (z.1 : ℝ) = 1} ⊆ p '' univ := by
      rintro z ⟨hz, hz1⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
      refine ⟨j, mem_univ j, ?_⟩
      rcases ((hγ j).2.1 t).1 ((mem_boundary_strip_iff _).2 (Or.inr hz1)) with rfl | rfl
      · exact if_pos hz1
      · refine if_neg fun h => ?_
        rcases hends j with ⟨h0, -⟩ | ⟨-, h0⟩
        · exact zero_ne_one (h0.symm.trans h)
        · exact zero_ne_one (h0.symm.trans hz1)
    exact (encard_le_encard hsub).trans ((encard_image_le _ _).trans (by simp))
  refine hleft.trans (le_iInf fun α' => le_iInf fun β' => le_iInf fun hα => le_iInf fun hβ => ?_)
  obtain ⟨e, hec, he0, -, rfl⟩ := hα
  obtain ⟨f, hfc, hf0, -, rfl⟩ := hβ
  have hcross : ∀ j, ∃ t, ((((e 1).symm (f 1 (γ j t)))).1 : ℝ) = c := by
    intro j
    set g : unitInterval → ℝ := fun t => (((e 1).symm (f 1 (γ j t))).1 : ℝ) with hg
    have hgc : Continuous g := (continuous_subtype_val.comp continuous_fst).comp
      ((e 1).symm.continuous.comp ((f 1).continuous.comp (hγ j).1.continuous))
    have hkeep : ∀ z : Icc (0 : ℝ) 1 × ℝ, (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = 1 →
        (((e 1).symm (f 1 z)).1 : ℝ) = z.1 := by
      intro z hz
      have hw : (((e 1).symm (f 1 z)).1 : ℝ) = 0 ∨ (((e 1).symm (f 1 z)).1 : ℝ) = 1 := by
        rw [← mem_boundary_strip_iff] at hz ⊢
        rw [← Brouwer.image_boundary_of_homeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((f 1).trans (e 1).symm)]
        exact mem_image_of_mem _ hz
      rw [← isotopy_apply_fst hec he0 hw, (e 1).apply_symm_apply, isotopy_apply_fst hfc hf0 hz]
    have h01 := hends j
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have g0 : g 0 = 0 := (hkeep _ (Or.inl h0)).trans h0
      have g1 : g 1 = 1 := (hkeep _ (Or.inr h1)).trans h1
      exact intermediate_value_univ 0 1 hgc ⟨by rw [g0]; exact hc.1, by rw [g1]; exact hc.2⟩
    · have g0 : g 0 = 1 := (hkeep _ (Or.inr h0)).trans h0
      have g1 : g 1 = 0 := (hkeep _ (Or.inl h1)).trans h1
      exact intermediate_value_univ 1 0 hgc ⟨by rw [g1]; exact hc.1, by rw [g0]; exact hc.2⟩
  choose t ht using hcross
  have hinj : InjOn (fun j => f 1 (γ j (t j))) univ := by
    intro j _ k _ hjk
    by_contra hne
    exact disjoint_left.1 (hdis hne) (mem_range_self (t j)) ⟨t k, ((f 1).injective hjk).symm⟩
  calc (m : ℕ∞) = ((fun j => f 1 (γ j (t j))) '' univ).encard := by
        rw [hinj.encard_image]
        simp
    _ ≤ _ := encard_le_encard fun z ⟨j, _, hz⟩ => hz ▸
        ⟨⟨_, ht j, (e 1).apply_symm_apply _⟩,
          mem_image_of_mem _ (mem_iUnion.2 ⟨j, mem_range_self _⟩)⟩

end Skein.Bigon
