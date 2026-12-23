/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.HalfPlaneSqueeze

/-!
# The trivial arc at the boundary, squeezed off a wall

A trivial arc at the boundary of a surface sits in a chart at a boundary point.  A closed set
`W` which does not meet the boundary, such as a wall curve, may cross this chart.  This file
squeezes the chart towards the boundary until its half-disc misses `W`; the arc follows by an
isotopy, and its two ends do not move.

## Main definitions

* `Skein.returnBand ψ f`: the band of the trivial arc of the chart `ψ` and the change of heights
  `f`, as a map of the plane.

## Main statements

* `Skein.isTangleParam_returnBand`: it is a boundary tangle with one component.
* `Skein.bandSystemSet_returnBand`, `Skein.bandEnds_returnBand`: its points are the image of the
  standard trivial arc, its ends the images of the upper and of the lower end.
* `Skein.StatedTangle.IsTrivialArcUnion.exists_isotopicB_off`: the union of a stated tangle with
  a trivial arc at the boundary is isotopic to its union with a trivial arc whose half-disc does
  not meet a given closed set off the boundary; the tangle, the two ends and the heights are
  the same.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The band of a trivial arc -/

section Band

variable {S : Type*} {L : Type*}

/-- The band of the trivial arc at the boundary given by the chart `ψ` and the change of heights
`f`: the standard vertical band over the arc of parabola of the half-plane, carried to the
thickened surface by `ψ` and `f`.  The end `t = 0` is the upper end and the end `t = 1` the
lower one.  The half-plane is first compressed into the standard half-disc, which does not move
the points of the arc. -/
def returnBand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) : ℝ × ℝ → S × ℝ :=
  Prod.map (ψ ∘ halfDiscCompress) f ∘
    verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4)

/-- The points of the standard trivial arc lie in the standard half-ball, over points which the
compression of the half-plane does not move. -/
theorem abs_le_of_mem_returnArc {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ returnArc) :
    (∀ k, |p.1.val k| ≤ 2) ∧ p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
  obtain ⟨h1, h2⟩ := hp
  have hx0 : 0 ≤ p.1.val 0 := p.1.2
  have hx1 : |p.1.val 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hb := abs_le.1 hx1
  have hh := abs_le.1 h2
  refine ⟨fun k => ?_, ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
  fin_cases k
  · change |p.1.val 0| ≤ 2
    rw [abs_of_nonneg hx0]
    nlinarith
  · change |p.1.val 1| ≤ 2
    linarith

/-- The standard trivial arc lies in the standard half-ball. -/
theorem returnArc_subset_standardHalfBall : returnArc ⊆ standardHalfBall := by
  intro p hp
  obtain ⟨h1, h2⟩ := abs_le_of_mem_returnArc hp
  exact ⟨fun k => (h1 k).trans (by norm_num), ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- The band of a trivial arc sweeps out the image of the standard trivial arc. -/
theorem image_returnBand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    returnBand ψ f '' bandRect = Prod.map ψ f '' returnArc := by
  have h1 : verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4) ''
      bandRect = returnArc := by
    rw [← arcTangle_bands isTangleParam_returnArc (0 : Unit) 0]
    exact returnTangle_bands (0 : Unit) 0
  rw [returnBand, image_comp, h1]
  refine image_congr fun p hp => ?_
  exact Prod.ext (congrArg ψ (halfDiscCompress_of_abs_le (abs_le_of_mem_returnArc hp).1)) rfl

/-- The points of the band of a trivial arc, as a system of bands with one rectangle. -/
theorem bandSystemSet_returnBand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) (fun _ : Fin 1 => returnBand ψ f) =
      Prod.map ψ f '' returnArc := by
  rw [bandSystemSet_fin_zero_one, image_returnBand]

/-- The ends of the band of a trivial arc whose end `t = 0` has the label `μ` and whose end
`t = 1` has the label `ν`: the image of the upper end with the label `μ` and the image of the
lower end with the label `ν`. -/
theorem bandEnds_returnBand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (μ ν : L) :
    bandEnds (fun _ : Fin 1 => returnBand ψ f) (fun _ b => bif b then ν else μ) =
      addEnds (fun _ => ∅) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν := by
  funext l
  have h1 : bandEnds (fun _ : Fin 1 => returnBand ψ f) (fun _ b => bif b then ν else μ) l =
      Prod.map (ψ ∘ halfDiscCompress) f '' (returnTangle μ ν).1.2 l :=
    TangleStack.bandEnds_comp (Prod.map (ψ ∘ halfDiscCompress) f)
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t)
        (1 / 4)) (fun _ b => bif b then ν else μ) l
  have hfix : ∀ p : EuclideanHalfSpace 2 × ℝ, p.1.val 0 = 0 → |p.1.val 1| ≤ 1 →
      Prod.map (ψ ∘ halfDiscCompress) f p = Prod.map ψ f p := by
    intro p h0 h1
    refine Prod.ext (congrArg ψ (halfDiscCompress_of_abs_le fun k => ?_)) rfl
    fin_cases k
    · change |p.1.val 0| ≤ 2
      rw [h0, abs_zero]
      norm_num
    · change |p.1.val 1| ≤ 2
      linarith
  rw [h1]
  ext q
  simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_returnTangle_ends μ ν l p).1 hp with ⟨hu, hl⟩ | ⟨hu, hl⟩
    · exact Or.inl ⟨⟨p, hu, (hfix p hu.1 (by rw [hu.2.1]; norm_num)).symm⟩, hl⟩
    · exact Or.inr ⟨⟨p, hu, (hfix p hu.1 (by rw [hu.2.1]; norm_num)).symm⟩, hl⟩
  · rintro (⟨⟨p, hu, rfl⟩, hl⟩ | ⟨⟨p, hu, rfl⟩, hl⟩)
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inl ⟨hu, hl⟩),
        hfix p hu.1 (by rw [hu.2.1]; norm_num)⟩
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inr ⟨hu, hl⟩),
        hfix p hu.1 (by rw [hu.2.1]; norm_num)⟩

end Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The band of a trivial arc at the boundary is a boundary tangle with one component. -/
theorem isTangleParam_returnBand {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) {f : ℝ → ℝ} (hf : IsHeightChange f) :
    IsTangleParam I (I.boundary S) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ))
      (fun _ : Fin 1 => returnBand ψ f) := by
  have key := hψ.isMarkedEmbedding_comp_halfDiscCompress.isTangleParam_height hf.1 hf.2
    isTangleParam_returnArc
  have e : (fun i : Fin 0 => Prod.map (ψ ∘ halfDiscCompress) f ∘
      (i.elim0 : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)) =
      fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ) := funext fun i => i.elim0
  rw [e] at key
  exact key

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The bands of the trivial arcs of the charts `ψ ∘ halfPlaneSqueeze (ρ u)` depend smoothly on
the time `u` and the parameters of the band together. -/
theorem contMDiffOn_returnBand_squeeze {ψ : EuclideanHalfSpace 2 → S} (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ × ℝ => returnBand (ψ ∘ halfPlaneSqueeze (ρ p.1)) f p.2)
      (univ ×ˢ bandRect) := by
  -- the standard band, with the time beside it
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ∞
      (fun p : ℝ × ℝ × ℝ => (p.1,
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4) p.2))
      (univ ×ˢ bandRect) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((isTangleParam_returnArc.1.2.1 0).comp contDiff_snd.contMDiff.contMDiffOn
        fun p hp => hp.2)
  -- the chart and the change of heights, with the squeeze of the time
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
      fun q : ℝ × EuclideanHalfSpace 2 × ℝ => (q.1, halfDiscCompress q.2.1) :=
    contMDiff_fst.prodMk (contMDiff_halfDiscCompress.comp (contMDiff_fst.comp contMDiff_snd))
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × EuclideanHalfSpace 2 × ℝ =>
        (ψ (halfPlaneSqueeze (ρ q.1) (halfDiscCompress q.2.1)), f q.2.2) :=
    (hψ.comp ((contMDiff_halfPlaneSqueeze_family hρ).comp h2)).prodMk
      (hf.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))
  exact h3.comp_contMDiffOn h1

namespace StatedTangle

/-- **A trivial arc at the boundary is squeezed off a closed set.**  Let `W` be a closed subset
of the surface which does not meet the boundary, and let `T'` be the union of the stated tangle
`T` with a trivial arc at the boundary.  Then `T'` is isotopic to the union `T''` of `T` with a
trivial arc, with the same labels, whose chart maps the standard half-disc off `W`.  The chart
is squeezed towards the boundary, which moves no boundary point: the two ends of the arc stay
where they are, and the arc stays in the half-ball of the given one. -/
theorem IsTrivialArcUnion.exists_isotopicB_off [T2Space S] {o : Manifold.Orientation I S}
    {W : Set S} (hW : IsClosed W) (hWb : Disjoint W (I.boundary S)) {μ ν : ℤˣ}
    {T T' : StatedSurfaceTangle I S} (h : IsTrivialArcUnion o μ ν T T') :
    ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (T'' : StatedSurfaceTangle I S),
      IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧ Disjoint (ψ '' standardHalfDisc) W ∧
      Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1 ∧
      NoEndBetween I T.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
      T''.1.1 = T.1.1 ∪ Prod.map ψ f '' returnArc ∧
      T''.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
      T'.IsotopicB T'' := by
  obtain ⟨ψ₀, f, hψ₀, hf, hdisj, hno, hB, he⟩ := h
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf.2
  -- a squeeze whose half-disc misses `W`
  obtain ⟨ε, hε, hε1, hεW⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ x ∈ standardHalfDisc, ψ₀ (halfPlaneSqueeze ε x) ∉ W := by
    have hG : Continuous fun p : ℝ × EuclideanHalfSpace 2 => ψ₀ (halfPlaneSqueeze p.1 p.2) :=
      hψ₀.1.continuous.comp (contMDiff_halfPlaneSqueeze_family contDiff_id).continuous
    have hU : IsOpen ((fun p : ℝ × EuclideanHalfSpace 2 => ψ₀ (halfPlaneSqueeze p.1 p.2)) ⁻¹'
        Wᶜ) := hW.isOpen_compl.preimage hG
    have hsub : ({0} : Set ℝ) ×ˢ standardHalfDisc ⊆
        (fun p : ℝ × EuclideanHalfSpace 2 => ψ₀ (halfPlaneSqueeze p.1 p.2)) ⁻¹' Wᶜ := by
      rintro ⟨r, x⟩ ⟨hr, -⟩ hxW
      rw [mem_singleton_iff] at hr
      subst hr
      have h0 : (halfPlaneSqueeze 0 x).val 0 = 0 := by
        rw [halfPlaneSqueeze_val_zero]
        norm_num
      exact disjoint_left.1 hWb hxW ((hψ₀.2.2.2 _).2 h0)
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
      TwoPunctures.isCompact_standardHalfDisc hU hsub
    obtain ⟨η, hη, hηu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
    refine ⟨min 1 (η / 2), lt_min one_pos (by positivity), min_le_left _ _, fun x hx => ?_⟩
    have hmem : min 1 (η / 2) ∈ u := hηu (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min one_pos (by positivity))]
      linarith [min_le_right 1 (η / 2)])
    exact huv (mk_mem_prod hmem (hv hx))
  -- the charts of the squeeze
  have hρ0 : ∀ r : ℝ, 0 < r → r ≤ 1 → r ≠ 0 ∧ r ^ 2 ≤ 1 := fun r hr hr1 =>
    ⟨hr.ne', by nlinarith⟩
  have hchart : ∀ r : ℝ, 0 < r → r ≤ 1 → IsOrientedHalfDisc o (ψ₀ ∘ halfPlaneSqueeze r) :=
    fun r hr hr1 => hψ₀.comp_halfPlaneSqueeze (hρ0 r hr hr1).1 (hρ0 r hr hr1).2
  have hbd : ∀ (r : ℝ) (x : EuclideanHalfSpace 2), x.val 0 = 0 →
      (ψ₀ ∘ halfPlaneSqueeze r) x = ψ₀ x := fun r x hx =>
    congrArg ψ₀ (halfPlaneSqueeze_of_val_zero r hx)
  have hupper : ∀ r : ℝ, Prod.map (ψ₀ ∘ halfPlaneSqueeze r) f '' upperEnd =
      Prod.map ψ₀ f '' upperEnd := fun r =>
    image_congr fun p hp => Prod.ext (hbd r p.1 hp.1) rfl
  have hlower : ∀ r : ℝ, Prod.map (ψ₀ ∘ halfPlaneSqueeze r) f '' lowerEnd =
      Prod.map ψ₀ f '' lowerEnd := fun r =>
    image_congr fun p hp => Prod.ext (hbd r p.1 hp.1) rfl
  have hball : ∀ r : ℝ, 0 < r → r ≤ 1 →
      Prod.map (ψ₀ ∘ halfPlaneSqueeze r) f '' standardHalfBall ⊆
        Prod.map ψ₀ f '' standardHalfBall := by
    rintro r hr hr1 _ ⟨p, hp, rfl⟩
    exact ⟨(halfPlaneSqueeze r p.1, p.2),
      ⟨halfPlaneSqueeze_mem_standardHalfDisc (hρ0 r hr hr1).2 hp.1, hp.2⟩, rfl⟩
  -- no end of `T` over the boundary component of the arc has its height in `[f (-1/4), f (5/4)]`
  have hlow : Prod.map ψ₀ f (HalfPlaneBoundary.bpt 1, (-1 / 4 : ℝ)) ∈ Prod.map ψ₀ f '' lowerEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1, HalfPlaneBoundary.bpt_val_one 1,
      by norm_num [abs_le]⟩
  have hupp : Prod.map ψ₀ f (HalfPlaneBoundary.bpt (-1), (5 / 4 : ℝ)) ∈
      Prod.map ψ₀ f '' upperEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1), HalfPlaneBoundary.bpt_val_one (-1),
      by norm_num [abs_le]⟩
  -- the boundary points of the chart lie over the boundary component of `ψ₀ 0`
  have hcomp : ∀ x : EuclideanHalfSpace 2, x.val 0 = 0 →
      connectedComponentIn (I.boundary S) (ψ₀ x) = connectedComponentIn (I.boundary S) (ψ₀ 0) := by
    intro x hx
    have hpre : IsPreconnected (ψ₀ '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
      isPreconnected_boundary_halfPlane.image _ hψ₀.1.continuous.continuousOn
    have hsubF : ψ₀ '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ⊆ I.boundary S := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hψ₀.2.2.2 y).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff y).1 hy)
    have hzero : (0 : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
      (Manifold.mem_boundary_euclideanHalfSpace_iff 0).2 rfl
    have hxb : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
      (Manifold.mem_boundary_euclideanHalfSpace_iff x).2 hx
    exact (connectedComponentIn_eq (hpre.subset_connectedComponentIn (mem_image_of_mem _ hzero)
      hsubF (mem_image_of_mem _ hxb))).symm
  -- a parametrisation of `T`, and the family of the squeezed arcs beside it
  obtain ⟨n, m, c, a, σ, hp, hTB, hTe⟩ := T.2
  set τ : Fin 1 → Bool → ℤˣ := fun _ b => bif b then ν else μ with hτ
  set ρ : ℝ → ℝ := KRel.widthPath ε with hρ
  have hρpos : ∀ u, 0 < ρ u := KRel.widthPath_pos hε hε1
  have hρle : ∀ u, ρ u ≤ 1 := KRel.widthPath_le_one hε1
  have hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S)
      (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ))
      (Fin.append a fun _ : Fin 1 => returnBand (ψ₀ ∘ halfPlaneSqueeze (ρ u)) f) := by
    intro u _
    refine TangleStack.isTangleParam_append_of_ends hp
      (isTangleParam_returnBand (hchart (ρ u) (hρpos u) (hρle u)) hf) ?_ ?_
    · rw [bandSystemSet_returnBand, ← hTB]
      exact (hdisj.mono_left ((image_mono returnArc_subset_standardHalfBall).trans
        (hball (ρ u) (hρpos u) (hρle u)))).symm
    · rw [bandSystemSet_returnBand, ← hTB]
      rintro p hpT _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
      have hq0 : q.1.val 0 = 0 :=
        ((hchart (ρ u) (hρpos u) (hρle u)).2.2.2 q.1).1
          (TangleStack.mem_boundary_prod_real_iff.1 hqb)
      have hpc : connectedComponentIn (I.boundary S) p.1 =
          connectedComponentIn (I.boundary S) (ψ₀ 0) := by
        rw [hpq]
        change connectedComponentIn (I.boundary S) ((ψ₀ ∘ halfPlaneSqueeze (ρ u)) q.1) = _
        rw [hbd (ρ u) q.1 hq0]
        exact hcomp q.1 hq0
      refine hno p hpT (TangleStack.mem_boundary_prod_real_iff.1 hpb) hpc _ hlow _ hupp ?_
      have hq2 := (abs_le_of_mem_returnArc hq).2
      change p.2 ∈ Icc (f (-1 / 4)) (f (5 / 4))
      rw [hheight]
      exact ⟨hfmono.monotone hq2.1, hfmono.monotone hq2.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hval : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), (ofParam (hpar u hu) (Fin.append σ τ)).1 =
      (T.1.1 ∪ Prod.map (ψ₀ ∘ halfPlaneSqueeze (ρ u)) f '' returnArc,
        addEnds T.1.2 (Prod.map ψ₀ f '' upperEnd) (Prod.map ψ₀ f '' lowerEnd) μ ν) := by
    intro u hu
    rw [ofParam_val]
    refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSystemSet _ _ = T.1.1 ∪ _
      rw [TangleStack.bandSystemSet_append, bandSystemSet_returnBand, hTB]
    · change bandEnds _ (Fin.append σ τ) l = addEnds T.1.2 _ _ μ ν l
      rw [TangleStack.bandEnds_append, hτ, bandEnds_returnBand, hupper, hlower, hTe]
      simp only [addEnds, empty_union, union_assoc]
  have hsq1 : ψ₀ ∘ halfPlaneSqueeze (ρ 0) = ψ₀ := by
    funext x
    rw [hρ, KRel.widthPath_zero, Function.comp_apply, halfPlaneSqueeze_one]
  have hρ1 : ρ 1 = ε := by rw [hρ, KRel.widthPath_one]
  refine ⟨ψ₀ ∘ halfPlaneSqueeze ε, f, ofParam (hpar 1 h1) (Fin.append σ τ), hchart ε hε hε1, hf,
    ?_, (hdisj.mono_left (hball ε hε hε1)), ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact hεW x hx
  · rw [hupper, hlower, hbd ε 0 rfl]
    exact hno
  · rw [hval 1 h1, hρ1]
  · rw [hval 1 h1, hupper, hlower]
  · refine ⟨n + 0, m + 1, fun _ => Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ),
      fun u => Fin.append a fun _ : Fin 1 => returnBand (ψ₀ ∘ halfPlaneSqueeze (ρ u)) f,
      Fin.append σ τ, ?_, hpar, ?_, ?_⟩
    · exact TangleStack.isSmoothBandDeformation_append
        (TangleStack.isSmoothBandDeformation_const hp.1)
        ⟨fun i => i.elim0, fun _ => contMDiffOn_returnBand_squeeze hψ₀.1 hf.1
          (KRel.contDiff_widthPath ε)⟩
    · have e := hval 0 h0
      rw [ofParam_val] at e
      refine Eq.trans ?_ e.symm
      rw [hsq1]
      exact Prod.ext hB he
    · exact (ofParam_val (hpar 1 h1) (Fin.append σ τ))

end StatedTangle

end Skein
