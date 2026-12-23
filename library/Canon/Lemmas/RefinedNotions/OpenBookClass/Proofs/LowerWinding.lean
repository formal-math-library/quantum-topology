/-
Circles on the surface of a book are wound below the page.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageFold
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.AdmissiblePosition

/-!
# Winding below the page

On the surface of a book the page and the longitude bound a part below the page.  Circles that do
not disconnect it are wound there: an isotopy that fixes the rest of the surface and the circle of
the meridian gives every other circle tips of fingers at a point of the longitude.

## Main results

* `RefinedNotions.OpenBookClass.exists_rimPoint_eq`: the longitude lies on the torus of the binding.
* `RefinedNotions.OpenBookClass.mem_closure_lowerPart`: it is in the boundary of the part below the
  page.
* `RefinedNotions.OpenBookClass.exists_isotopy_hasTips`: the isotopy.
-/

open Set Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Isotopy FurtherProofs.ContactClass
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The longitude lies on the torus of the binding. -/
theorem exists_rimPoint_eq (hF : B.IsFrame F) {w : B.Surface} (hw : w ∈ range F.long) :
    ∃ c, B.inclusion w = rimPoint B.tube (c, -B.angle) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  obtain ⟨c, hc⟩ : ∃ c : ℝ, backTube B.tube 0 (c, (Circle.exp F.s₀ : ℂ)) = B.inclusion w :=
    hT.level_long.le (hw.imp fun u hu => congrArg B.inclusion hu)
  exact ⟨c, by rw [← hc, B.backTube_eq_rimPoint, hF.s₀_eq]⟩

/-- The longitude is in the boundary of the part below the page. -/
theorem mem_closure_lowerPart (hF : B.IsFrame F) {w : B.Surface} (hw : w ∈ range F.long) :
    w ∈ closure {p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0} := by
  have h := B.isPageTunnels
  have hπ := Real.pi_pos
  have hs := B.isUpperBands.angle_mem
  obtain ⟨c, hc⟩ := exists_rimPoint_eq hF hw
  rw [B.isEmbedding_inclusion.isInducing.closure_eq_preimage_closure_image, mem_preimage, hc]
  have hlim : Continuous fun s : ℝ => rimPoint B.tube (c, -s) :=
    continuous_rimPoint.comp (by fun_prop)
  refine mem_closure_of_tendsto (b := 𝓝[<] B.angle) (hlim.tendsto _ |>.mono_left nhdsWithin_le_nhds)
    ?_
  filter_upwards [Ioo_mem_nhdsLT hs.1] with s hs'
  have hmem : (c, -s).2 ∈ Ioc (-π) π := ⟨by linarith [hs'.2, hs.2], by linarith [hs'.1]⟩
  have hfr : rimPoint B.tube (c, -s) ∈ frontier (tunnelBody B.tube B.tunnel) := by
    rw [frontier_tunnelBody h.isTunnelCharts]
    refine Or.inl ⟨B.tube.apply_mem_boundaryTorus_iff.2 ⟨rfl, by rw [norm_neg, Circle.norm_coe]⟩,
      fun hm => ?_⟩
    obtain ⟨i, q, -, e⟩ := mem_iUnion.1 hm
    have h1 := (eq_of_pageTunnel_eq_rimPoint h hmem e).1
    linarith [Real.neg_pi_div_two_lt_arctan (q 0), hs'.1, show Real.arctan (q 0) = -s from h1]
  rw [← show tunnelBody (backTube B.tube) B.tunnel = tunnelBody B.tube B.tunnel by
    rw [tunnelBody, tunnelBody, closedTube_backTube], ← B.isCollar.range_level] at hfr
  obtain ⟨y, hy⟩ := hfr
  have hy' : B.inclusion (B.toLevel.symm y) = rimPoint B.tube (c, -s) :=
    (congrArg _ (B.toLevel.apply_symm_apply y)).trans hy
  refine ⟨B.toLevel.symm y, ?_, hy'⟩
  rw [mem_ofPred_eq, hy', pageAngle_rimPoint h hmem]
  exact ⟨neg_lt_neg hs'.2, by linarith [hs'.1]⟩

/-- **Winding below the page.** -/
theorem exists_isotopy_hasTips (hF : B.IsFrame F) {V : Fin (B.number + 1) → Circle → B.Surface}
    (hV : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i))
    (hdis : Pairwise fun i j => Disjoint (range (V i)) (range (V j)))
    (hlow : Crosses V F.lower) (hcore : Crosses V F.core)
    (hno : Disjoint (circleSet V) (circleSet F.lower ∩ circleSet F.core))
    (hconn : IsPreconnected ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0} \ circleSet V))
    (hmeet : ∀ i, i ≠ F.μ → ∃ u, pageAngle ρ (B.inclusion (V i u)) ∈ Ioo (-B.angle) 0)
    {w : B.Surface} (hw : w ∈ range F.long) (hwV : w ∉ circleSet V) {U : Set B.Surface}
    (hU : IsOpen U) (hwU : w ∈ U) (N : ℕ) :
    ∃ D : AmbientIsotopy 𝓘(ℝ, ℂ)
        ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0}ᶜ ∪ range (V F.μ)),
      Crosses (fun i => D.map 1 ∘ V i) F.lower ∧ Crosses (fun i => D.map 1 ∘ V i) F.core ∧
      Disjoint (circleSet fun i => D.map 1 ∘ V i) (circleSet F.lower ∩ circleSet F.core) ∧
      HasTips (fun i => D.map 1 ∘ V i) F.μ U w N := by
  have : CompactSpace B.Surface := B.toLevel.symm.toHomeomorph.compactSpace
  set Q : Set B.Surface := {p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0}
  have hQ : IsOpen Q := isOpen_iff_mem_nhds.2 fun p hp =>
    (ContinuousAt.comp (g := Complex.arg) (f := fun q => -ρ (B.inclusion q))
      (Complex.continuousAt_arg (Or.inr (Complex.arg_neg_iff.1 hp.2).ne))
      B.continuous_angle.neg.continuousAt).preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have hcl : ∀ i, IsClosed (range (V i)) := fun i =>
    (isCompact_range (hV i).isEmbedding.continuous).isClosed
  have hwi : ∀ i, w ∉ range (V i) := fun i h => hwV (mem_iUnion.2 ⟨i, h⟩)
  -- the curves to cross
  let b : (Fin (B.number + 1) ⊕ Fin (B.number + 1)) ⊕ ↥(circleSet F.lower ∩ circleSet F.core) →
      Circle → B.Surface := Sum.elim (Sum.elim F.lower F.core) fun p _ => p
  have : Finite ↥(circleSet F.lower ∩ circleSet F.core) :=
    (finite_curves_inter F.isCurveFamily_lower F.isCurveFamily_core F.crosses_lower_core).to_subtype
  have hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j) := by
    rintro ((j | j) | p)
    exacts [(F.lower_isSmoothEmbedding j).contMDiff, (F.isSmoothEmbedding_core j).contMDiff,
      contMDiff_const]
  have hx : ∀ i j s t, V i s = b j t →
      (conj (velocity (V i) s) * velocity (b j) t).im ≠ 0 := by
    rintro i ((j | j) | p) s t h
    exacts [hlow i j s t h, hcore i j s t h,
      absurd p.2 (disjoint_left.1 hno (mem_iUnion.2 ⟨i, s, h⟩))]
  have hset : (Qᶜ ∪ range (V F.μ) ∪ ⋃ i, range (V i))ᶜ = Q \ circleSet V := by
    rw [union_assoc, union_eq_self_of_subset_left (subset_iUnion (fun i => range (V i)) F.μ),
      compl_union, compl_compl]
    rfl
  have hcut : ∀ i, i ≠ F.μ → ¬range (V i) ⊆ Qᶜ ∪ range (V F.μ) := fun i hi hsub => by
    obtain ⟨u, hu⟩ := hmeet i hi
    exact (hsub (mem_range_self u)).elim (fun h => h hu)
      (disjoint_left.1 (hdis hi) (mem_range_self u))
  have hwQ : w ∉ Q := fun h : pageAngle ρ (B.inclusion w) ∈ Ioo (-B.angle) 0 => by
    obtain ⟨c, hc⟩ := exists_rimPoint_eq hF hw
    have hs := B.isUpperBands.angle_mem
    rw [hc, pageAngle_rimPoint B.isPageTunnels ⟨neg_lt_neg hs.2, by
      linarith [hs.1, Real.pi_pos]⟩] at h
    exact h.1.ne rfl
  have hwC : w ∈ closure (Qᶜ ∪ range (V F.μ))ᶜ := by
    rw [compl_union, compl_compl]
    exact (hcl F.μ).isOpen_compl.closure_inter ⟨mem_closure_lowerPart hF hw, hwi F.μ⟩
  obtain ⟨D, htr, ht⟩ := exists_tips_fixing hV hdis hb hx (hQ.isClosed_compl.union (hcl _))
    subset_union_right hcut (hset ▸ hconn) ⟨Or.inl hwQ, hwC⟩ hwi hU hwU N
  refine ⟨D, fun i j => htr i (Sum.inl (Sum.inl j)), fun i j => htr i (Sum.inl (Sum.inr j)),
    disjoint_left.2 fun x hx hx' => ?_, ht⟩
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 hx
  exact htr i (Sum.inr ⟨x, hx'⟩) u 1 hu (by simp [b, velocity])

end RefinedNotions.OpenBookClass

end
