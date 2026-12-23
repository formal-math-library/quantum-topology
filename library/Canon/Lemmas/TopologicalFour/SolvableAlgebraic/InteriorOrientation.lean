/-
The orientation on chains of the interior of an oriented topological manifold.
-/
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.TopManifold.Orientation

/-!
# The interior of an oriented manifold is oriented on chains

An orientation of a topological manifold gives consistent generators of the local homology of its
interior.  The chains with these classes form an orientation on chains, in a chart composed with
a reflection where the generator is opposite to that of the chart.  So the duality theorems
apply to the interior.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_isOrientation_interior`.
-/

open CategoryTheory Simplicial Opposite Set Topology
open AlgebraicTopology

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- **The interior of an oriented manifold is oriented on chains.** -/
theorem exists_isOrientation_interior {n : ℕ} (hn : n ≠ 0) {W : Type} [TopologicalSpace W]
    [T2Space W] (μ : TopManifold.Orientation n W) :
    ∃ O : singularChain ↥(TopManifold.manifoldInterior n W) n →
      ↥(TopManifold.manifoldInterior n W) → Prop, IsOrientation O := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun z y => singularChainBoundary _ (d + 1) z ∈ singularChainsIn _ {y}ᶜ d ∧
    relChainClass ({y}ᶜ) (d + 1) z = (μ.toFun y).val, fun x => ?_⟩
  obtain ⟨e, hx, he, r, hr, κ, -, hκ⟩ := μ.locally_consistent x
  obtain ⟨zB, hzB, hzBκ⟩ := exists_relChainClass_eq (e.symm '' Metric.ball (e x) r)ᶜ d κ
  have hB : ∀ y ∈ e.symm '' Metric.ball (e x) r, singularChainBoundary _ (d + 1) zB ∈ singularChainsIn _ {y}ᶜ d ∧
      relChainClass {y}ᶜ (d + 1) zB = (μ.toFun y).val := fun y hy =>
    ⟨singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hzB, by
      rw [← hκ y hy, ← hzBκ]
      exact (restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hy) hzB).symm⟩
  have hxB : x ∈ e.symm '' Metric.ball (e x) r := ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  obtain ⟨N, hN, hNe, z₀, hz₀, hz₀o⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
  have hz₀y : ∀ y ∈ N, singularChainBoundary _ (d + 1) z₀ ∈ singularChainsIn _ {y}ᶜ d :=
    fun y hy => singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hz₀
  have hxN : x ∈ N := mem_of_mem_nhds hN
  -- at `x` the chain of the chart is the orientation up to a sign
  obtain ⟨m, hm⟩ := (hz₀o x hxN).2.exists_homologousRel_zsmul hn zB (hB x hxB).1
  obtain ⟨m', hm'⟩ := (Submodule.mem_span_singleton).1
    (show relChainClass {x}ᶜ (d + 1) z₀ ∈ Submodule.span ℤ {(μ.toFun x).val} by
      rw [(μ.toFun x).span_eq_top]; exact Submodule.mem_top)
  have hm'' : HomologousRel {x}ᶜ z₀ (m' • zB) := by
    refine homologousRel_of_relChainClass_eq (hz₀y x hxN)
      (by rw [map_zsmul]; exact zsmul_mem (hB x hxB).1 _) ?_
    rw [relChainClass_zsmul (n := d + 1) (hB x hxB).1, (hB x hxB).2]
    exact hm'.symm.trans (int_smul_eq_zsmul _ _ _)
  have hunit : m' * m = 1 := by
    have h2 := (hm''.trans (hm.zsmul m')).symm.sub_zero
    have h3 : z₀ - m' • m • z₀ = (1 - m' * m) • z₀ := by rw [sub_smul, one_smul, mul_smul]
    rw [h3] at h2
    have := (hz₀o x hxN).2.eq_zero_of_homologousRel_zsmul hn h2
    omega
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, (u : ℤ) = m := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at hunit) with h | h
    exacts [⟨1, h.symm⟩, ⟨-1, h.symm⟩]
  subst hu
  -- nearby the same comparison holds
  have hBo : IsOpen (e.symm '' Metric.ball (e x) r) :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by simp [he])
  obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
  set T : Set _ := N' ∩ e.symm '' Metric.ball (e x) r ∩ {y | HomologousRel {y}ᶜ zB ((u : ℤ) • z₀)}
  have hT : IsOpen T :=
    (hN'o.inter hBo).inter (isOpen_setOf_homologousRel_compl_singleton zB _)
  have hxT : x ∈ T := ⟨⟨hxN', hxB⟩, hm⟩
  -- on this set the orientation is that of the chart, up to the sign
  have key : ∀ y ∈ T, ∀ w, (singularChainBoundary _ (d + 1) w ∈ singularChainsIn _ {y}ᶜ d ∧
      relChainClass {y}ᶜ (d + 1) w = (μ.toFun y).val) ↔ IsOrientationCycleAt (⇑e) (u • w) y := by
    rintro y ⟨⟨hyN, hyB⟩, hy⟩ w
    have hz := (hz₀o y (hN'N hyN)).2
    have huu : ∀ c : singularChain ↥(TopManifold.manifoldInterior (d + 1) W) (d + 1), (u : ℤ) • (u : ℤ) • c = c := fun c => by
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    constructor
    · rintro ⟨hw, hwc⟩
      refine hz.of_homologousRel ?_
      have h1 : HomologousRel {y}ᶜ w zB :=
        homologousRel_of_relChainClass_eq hw (hB y hyB).1 (hwc.trans (hB y hyB).2.symm)
      have h2 := ((h1.trans hy).zsmul (u : ℤ)).symm
      rwa [huu] at h2
    · intro hw
      have h1 : HomologousRel {y}ᶜ zB w := by
        refine hy.trans ?_
        have h3 := (hz.homologousRel hw).zsmul (u : ℤ)
        rwa [show (u • w : singularChain _ (d + 1)) = (u : ℤ) • w from rfl, huu] at h3
      refine ⟨?_, ((relChainClass_eq_of_homologousRel (n := d + 1) (hB y hyB).1 h1).symm.trans
        (hB y hyB).2)⟩
      obtain ⟨v, a, ha, hv⟩ := h1
      have hv0 := congrArg (singularChainBoundary _ (d + 1)) hv
      rw [singularChainBoundary_singularChainBoundary d v, map_sub, map_sub, sub_sub,
        eq_comm, sub_eq_zero] at hv0
      rw [hv0]
      exact add_mem (hB y hyB).1 (singularChainBoundary_mem_singularChainsIn (n := d + 1) ha)
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨e.restr T, ⟨hx, by rwa [hT.interior_eq]⟩, fun y hy w => ?_⟩
    have h := key y (interior_subset hy.2) w
    rw [one_smul] at h
    exact h
  · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
    refine ⟨(e.transHomeomorph R.toHomeomorph).restr T, ⟨hx, by rwa [hT.interior_eq]⟩,
      fun y hy w => ?_⟩
    have h := key y (interior_subset hy.2) w
    rw [Units.neg_smul, one_smul] at h
    exact h.trans (isOrientationCycleAt_transHomeomorph_iff_neg (e := e) hRR hdet hy.1 w).symm

end TopologicalFour.SolvableAlgebraic
