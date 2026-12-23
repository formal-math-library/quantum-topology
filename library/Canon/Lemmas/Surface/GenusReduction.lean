/-
A surface obtained from a closed surface by removing open discs and points determines the closed
surface up to homeomorphism; with the two general facts on which this rests, the extension of
homeomorphisms over punctures and the collapse of a closed disc to a point.
-/
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Canon.Lemmas.Surface.BoundaryCount

/-!
# Recovering the closed surface from a surface with boundary circles and punctures

Let `M` be a compact Hausdorff space that is planar at every point (a closed surface), let `D j`
be open embeddings of the plane into `M` whose images of the closed unit disc are pairwise
disjoint, and `P` a finite set of points off these images.  Remove from `M` the images of the
open unit disc and the points of `P`.  This file shows that the space that is left determines `M`
up to homeomorphism:

* its planar points form the complement of the closed discs and of `P`
  (`Surface.planarHomeomorphComplClosedDiscs`);
* collapsing each closed disc to its centre turns this into the complement of a finite set
  (`Surface.nonempty_homeomorph_compl_closedDiscs`);
* a homeomorphism between complements of finite sets in closed surfaces extends over the removed
  points (`PunctureExtension.exists_homeomorph_extending_of_charts`).

Hence `Surface.nonempty_homeomorph_of_homeomorph_compl_discs`: if what is left of `M` is
homeomorphic to what is left of `N`, then `M` is homeomorphic to `N`.

The first two parts of the file are general topology: the extension of homeomorphisms over
finitely many punctures (namespace `PunctureExtension`) and the collapse of a collared closed
disc to its centre (namespace `RadialCollapse`).
-/

section

/-!
## Extending homeomorphisms over finitely many punctures

Let `M` and `N` be compact Hausdorff spaces and `Q ⊆ M`, `R ⊆ N` finite sets whose points have
arbitrarily small neighbourhoods that stay preconnected when the finite set is removed (as in a
surface).  Then a homeomorphism between the complements of `Q` and `R` extends to a
homeomorphism from `M` onto `N`: at a point of `Q` the cluster values of the homeomorphism form
a connected subset of the finite set `R`, hence a single point.

### Main statements

* `PunctureExtension.exists_tendsto`: the homeomorphism has a limit at every point of `M`.
* `PunctureExtension.exists_homeomorph_extending`: the extension theorem.
* `PunctureExtension.exists_homeomorph_extending_of_charts`: the extension theorem for finite
  sets of points that lie in charts with values in a normed space of dimension at least two.
-/

open Topology Set Filter

namespace PunctureExtension

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Let `h` be a homeomorphism from the complement of `Q` in `M` onto the complement of `R` in
`N`, let `K` be a compact subset of `N` that does not meet `R`, and let `b` be a point of `Q`.
Then near `b` the map `h` takes no value in `K`. -/
theorem eventually_notMem_of_isCompact [T2Space M] {Q : Set M} {R : Set N} (h : ↥Qᶜ ≃ₜ ↥Rᶜ)
    {K : Set N} (hK : IsCompact K) (hKR : K ⊆ Rᶜ) {b : M} (hb : b ∈ Q) :
    ∀ᶠ x : ↥Qᶜ in comap Subtype.val (𝓝 b), (h x : N) ∉ K := by
  have h1 : IsCompact ((Subtype.val : ↥Rᶜ → N) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKR]
    exact hK
  have h2 : IsCompact ((Subtype.val : ↥Qᶜ → M) '' (h.symm '' (Subtype.val ⁻¹' K))) :=
    (h1.image h.symm.continuous).image continuous_subtype_val
  have h3 : b ∉ (Subtype.val : ↥Qᶜ → M) '' (h.symm '' (Subtype.val ⁻¹' K)) := by
    rintro ⟨x, -, rfl⟩
    exact x.2 hb
  have h4 : ((Subtype.val : ↥Qᶜ → M) '' (h.symm '' (Subtype.val ⁻¹' K)))ᶜ ∈ 𝓝 b :=
    h2.isClosed.isOpen_compl.mem_nhds h3
  refine eventually_comap.2 (Filter.mem_of_superset h4 ?_)
  rintro _ hy x rfl hx
  exact hy ⟨x, ⟨h x, hx, h.symm_apply_apply x⟩, rfl⟩

/-- Let `h` be a homeomorphism from the complement of a set `Q` in a Hausdorff space `M` onto
the complement of a finite set `R` in a compact Hausdorff space `N`.  If the point `b` of `Q`
lies in the closure of the complement of `Q` and has arbitrarily small neighbourhoods whose part
off `Q` is preconnected, then `h` has a limit in `N` at `b`. -/
theorem exists_tendsto_of_mem [T2Space M] [CompactSpace N] [T2Space N] {Q : Set M} {R : Set N}
    (hR : R.Finite) (h : ↥Qᶜ ≃ₜ ↥Rᶜ) {b : M} (hb : b ∈ Q) (hcl : b ∈ closure Qᶜ)
    (hconn : ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝 b, U ⊆ V ∧ IsPreconnected (U \ Q)) :
    ∃ c : N, Tendsto (fun x : ↥Qᶜ => (h x : N)) (comap Subtype.val (𝓝 b)) (𝓝 c) := by
  have hne : NeBot (comap (Subtype.val : ↥Qᶜ → M) (𝓝 b)) := mem_closure_iff_comap_neBot.1 hcl
  have hcont : Continuous (fun x : ↥Qᶜ => (h x : N)) := continuous_subtype_val.comp h.continuous
  -- every cluster point lies in `R`
  have hmemR : ∀ y : N, MapClusterPt y (comap (Subtype.val : ↥Qᶜ → M) (𝓝 b))
      (fun x : ↥Qᶜ => (h x : N)) → y ∈ R := by
    intro y hy
    by_contra hyR
    obtain ⟨K, hK, hyK, hKR⟩ := exists_compact_subset hR.isClosed.isOpen_compl hyR
    have h1 := eventually_notMem_of_isCompact h hK hKR hb
    have h2 := mapClusterPt_iff_frequently.1 hy K (mem_interior_iff_mem_nhds.1 hyK)
    exact h2 h1
  -- two cluster points coincide
  have huniq : ∀ y₁ y₂ : N, MapClusterPt y₁ (comap (Subtype.val : ↥Qᶜ → M) (𝓝 b))
      (fun x : ↥Qᶜ => (h x : N)) → MapClusterPt y₂ (comap (Subtype.val : ↥Qᶜ → M) (𝓝 b))
      (fun x : ↥Qᶜ => (h x : N)) → y₂ = y₁ := by
    intro y₁ y₂ h1 h2
    by_contra hne12
    have hy₂ : y₂ ∈ R \ {y₁} := ⟨hmemR y₂ h2, hne12⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, hy₁W, hRW, hdisj⟩ :=
      SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := y₁))
        (hR.subset sdiff_subset).isCompact (disjoint_sdiff_right)
    have hy₁W' : y₁ ∈ W₁ := hy₁W rfl
    have hK : IsCompact (W₁ ∪ W₂)ᶜ := (hW₁.union hW₂).isClosed_compl.isCompact
    have hKR : (W₁ ∪ W₂)ᶜ ⊆ Rᶜ := by
      intro z hz hzR
      apply hz
      by_cases hz1 : z = y₁
      · exact Or.inl (hz1 ▸ hy₁W')
      · exact Or.inr (hRW ⟨hzR, hz1⟩)
    have h3 := eventually_notMem_of_isCompact h hK hKR hb
    have hV := eventually_comap.1 h3
    obtain ⟨U, hU, hUV, hUconn⟩ := hconn _ hV
    have hpre : IsPreconnected ((fun x : ↥Qᶜ => (h x : N)) '' (Subtype.val ⁻¹' U)) := by
      refine IsPreconnected.image ?_ _ hcont.continuousOn
      refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rw [Subtype.image_preimage_coe]
      rwa [inter_comm, ← sdiff_eq]
    have hUmem : (Subtype.val : ↥Qᶜ → M) ⁻¹' U ∈ comap (Subtype.val : ↥Qᶜ → M) (𝓝 b) :=
      preimage_mem_comap hU
    have hsub : (fun x : ↥Qᶜ => (h x : N)) '' (Subtype.val ⁻¹' U) ⊆ W₁ ∪ W₂ := by
      rintro _ ⟨x, hx, rfl⟩
      exact not_notMem.1 (hUV hx x rfl)
    have hn1 : ((fun x : ↥Qᶜ => (h x : N)) '' (Subtype.val ⁻¹' U) ∩ W₁).Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := ((mapClusterPt_iff_frequently.1 h1 W₁
        (hW₁.mem_nhds hy₁W')).and_eventually hUmem).exists
      exact ⟨_, ⟨x, hx2, rfl⟩, hx1⟩
    have hn2 : ((fun x : ↥Qᶜ => (h x : N)) '' (Subtype.val ⁻¹' U) ∩ W₂).Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := ((mapClusterPt_iff_frequently.1 h2 W₂
        (hW₂.mem_nhds (hRW hy₂))).and_eventually hUmem).exists
      exact ⟨_, ⟨x, hx2, rfl⟩, hx1⟩
    obtain ⟨z, -, hz1, hz2⟩ := hpre W₁ W₂ hW₁ hW₂ hsub hn1 hn2
    exact (Set.disjoint_left.1 hdisj) hz1 hz2
  obtain ⟨c, hc⟩ := exists_clusterPt_of_compactSpace
    (map (fun x : ↥Qᶜ => (h x : N)) (comap (Subtype.val : ↥Qᶜ → M) (𝓝 b)))
  exact ⟨c, tendsto_nhds_of_unique_mapClusterPt fun y hy => huniq c y hc hy⟩

/-- Let `h` be a homeomorphism from the complement of a set `Q` in a Hausdorff space `M` onto
the complement of a finite set `R` in a compact Hausdorff space `N`.  If the complement of `Q` is
dense and every point of `Q` has arbitrarily small neighbourhoods whose part off `Q` is
preconnected, then `h` has a limit in `N` at every point of `M`. -/
theorem exists_tendsto [T2Space M] [CompactSpace N] [T2Space N] {Q : Set M} {R : Set N}
    (hR : R.Finite) (h : ↥Qᶜ ≃ₜ ↥Rᶜ) (hQd : Dense Qᶜ)
    (hQc : ∀ b ∈ Q, ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝 b, U ⊆ V ∧ IsPreconnected (U \ Q)) (b : M) :
    ∃ c : N, Tendsto (fun x : ↥Qᶜ => (h x : N)) (comap Subtype.val (𝓝 b)) (𝓝 c) := by
  by_cases hb : b ∈ Q
  · exact exists_tendsto_of_mem hR h hb (hQd b) (hQc b hb)
  · refine ⟨h ⟨b, hb⟩, ?_⟩
    have h1 : comap (Subtype.val : ↥Qᶜ → M) (𝓝 b) = 𝓝 (⟨b, hb⟩ : ↥Qᶜ) := by
      rw [nhds_subtype_eq_comap]
    rw [h1]
    exact (continuous_subtype_val.comp h.continuous).tendsto _

/-- **Extension over punctures.**  Let `M` and `N` be compact Hausdorff spaces and `Q ⊆ M`,
`R ⊆ N` finite sets with dense complements, such that every point of `Q` (of `R`) has arbitrarily
small neighbourhoods whose part off `Q` (off `R`) is preconnected.  Then every homeomorphism from
the complement of `Q` onto the complement of `R` extends to a homeomorphism from `M` onto `N`,
which maps `Q` onto `R`. -/
theorem exists_homeomorph_extending [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
    {Q : Set M} {R : Set N} (hQ : Q.Finite) (hR : R.Finite) (hQd : Dense Qᶜ) (hRd : Dense Rᶜ)
    (hQc : ∀ b ∈ Q, ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝 b, U ⊆ V ∧ IsPreconnected (U \ Q))
    (hRc : ∀ b ∈ R, ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝 b, U ⊆ V ∧ IsPreconnected (U \ R))
    (h : ↥Qᶜ ≃ₜ ↥Rᶜ) :
    ∃ H : M ≃ₜ N, (∀ x : ↥Qᶜ, H x = h x) ∧ H '' Q = R := by
  have diQ : IsDenseInducing (Subtype.val : ↥Qᶜ → M) := hQd.isDenseInducing_val
  have diR : IsDenseInducing (Subtype.val : ↥Rᶜ → N) := hRd.isDenseInducing_val
  have hf : Continuous (fun x : ↥Qᶜ => (h x : N)) := continuous_subtype_val.comp h.continuous
  have hg : Continuous (fun y : ↥Rᶜ => (h.symm y : M)) :=
    continuous_subtype_val.comp h.symm.continuous
  have hFc : Continuous (diQ.extend fun x : ↥Qᶜ => (h x : N)) :=
    diQ.continuous_extend (exists_tendsto hR h hQd hQc)
  have hGc : Continuous (diR.extend fun y : ↥Rᶜ => (h.symm y : M)) :=
    diR.continuous_extend (exists_tendsto hQ h.symm hRd hRc)
  have hF : ∀ x : ↥Qᶜ, diQ.extend (fun x : ↥Qᶜ => (h x : N)) x = h x := fun x =>
    diQ.extend_eq hf x
  have hG : ∀ y : ↥Rᶜ, diR.extend (fun y : ↥Rᶜ => (h.symm y : M)) y = h.symm y := fun y =>
    diR.extend_eq hg y
  have hGF : ∀ x : M, diR.extend (fun y : ↥Rᶜ => (h.symm y : M))
      (diQ.extend (fun x : ↥Qᶜ => (h x : N)) x) = x := by
    have := Continuous.ext_on hQd (hGc.comp hFc) continuous_id (fun x hx => by
      have h1 := hF ⟨x, hx⟩
      have h2 := hG (h ⟨x, hx⟩)
      simp only [Function.comp_apply, id_eq]
      simp only at h1
      rw [h1, h2, h.symm_apply_apply])
    exact fun x => congrFun this x
  have hFG : ∀ y : N, diQ.extend (fun x : ↥Qᶜ => (h x : N))
      (diR.extend (fun y : ↥Rᶜ => (h.symm y : M)) y) = y := by
    have := Continuous.ext_on hRd (hFc.comp hGc) continuous_id (fun y hy => by
      have h1 := hG ⟨y, hy⟩
      have h2 := hF (h.symm ⟨y, hy⟩)
      simp only [Function.comp_apply, id_eq]
      simp only at h1
      rw [h1, h2, h.apply_symm_apply])
    exact fun y => congrFun this y
  refine ⟨⟨⟨_, _, hGF, hFG⟩, hFc, hGc⟩, hF, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    change diQ.extend (fun x : ↥Qᶜ => (h x : N)) q ∈ R
    by_contra hqR
    have h1 := hG ⟨_, hqR⟩
    simp only at h1
    rw [hGF q] at h1
    exact (h.symm ⟨_, hqR⟩).2 (h1 ▸ hq)
  · intro r hr
    refine ⟨diR.extend (fun y : ↥Rᶜ => (h.symm y : M)) r, ?_, hFG r⟩
    by_contra hqQ
    have h1 := hF ⟨_, hqQ⟩
    simp only at h1
    rw [hFG r] at h1
    exact (h ⟨_, hqQ⟩).2 (h1 ▸ hr)

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space of dimension at least two, a ball with its centre removed is
preconnected. -/
theorem isPreconnected_ball_diff_center (hE : 1 < Module.rank ℝ E) (c : E) (δ : ℝ) :
    IsPreconnected (Metric.ball c δ \ {c}) := by
  have h1 : Metric.ball c δ \ {c} =
      (fun p : ℝ × E => c + p.1 • p.2) '' (Ioo 0 δ ×ˢ Metric.sphere (0 : E) 1) := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      have hxc' : x - c ≠ 0 := sub_ne_zero.2 hxc
      have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 hxc'
      refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨⟨hpos, ?_⟩, ?_⟩, ?_⟩
      · rwa [Metric.mem_ball, dist_eq_norm] at hx
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · simp only
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
    · rintro ⟨⟨t, u⟩, ⟨⟨ht0, htδ⟩, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      simp only
      have hnorm : ‖t • u‖ = t := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
        exact htδ
      · intro h
        have h0 : t • u = 0 := by simpa using h
        rw [h0, norm_zero] at hnorm
        exact ht0.ne hnorm
  rw [h1]
  refine (isPreconnected_Ioo.prod (isPreconnected_sphere hE 0 1)).image _ ?_
  fun_prop

/-- Let `Q` be a finite set in a T₁ space and `q` a point of `Q` lying in the source of a chart
with values in a real normed space of dimension at least two.  Then every neighbourhood of `q`
contains a neighbourhood of `q` whose part off `Q` is preconnected and nonempty. -/
theorem exists_nhds_isPreconnected_diff [T1Space M] (hE : 1 < Module.rank ℝ E) {Q : Set M}
    (hQ : Q.Finite) (e : OpenPartialHomeomorph M E) {q : M} (hqQ : q ∈ Q) (hq : q ∈ e.source)
    {V : Set M} (hV : V ∈ 𝓝 q) :
    ∃ U ∈ 𝓝 q, U ⊆ V ∧ IsPreconnected (U \ Q) ∧ (U \ Q).Nonempty := by
  have hV' : V ∩ e.source ∩ (Q \ {q})ᶜ ∈ 𝓝 q :=
    inter_mem (inter_mem hV (e.open_source.mem_nhds hq))
      ((hQ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (e.image_mem_nhds hq hV')
  have hsymm : ∀ y ∈ Metric.ball (e q) δ, e.symm y ∈ V ∩ e.source ∩ (Q \ {q})ᶜ ∧
      e (e.symm y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hball hy
    rw [e.left_inv hx.1.2]
    exact ⟨hx, rfl⟩
  have hUdiff : e.symm '' Metric.ball (e q) δ \ Q =
      e.symm '' (Metric.ball (e q) δ \ {e q}) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxQ⟩
      refine ⟨y, ⟨hy, fun hyq => hxQ ?_⟩, rfl⟩
      rw [mem_singleton_iff.1 hyq, e.left_inv hq]
      exact hqQ
    · rintro ⟨y, ⟨hy, hyq⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun hxQ => ?_⟩
      have h1 := (hsymm y hy).1.2
      have h2 : e.symm y = q := by
        by_contra hne
        exact h1 ⟨hxQ, hne⟩
      have h3 := (hsymm y hy).2
      rw [h2] at h3
      exact hyq h3.symm
  refine ⟨e.symm '' Metric.ball (e q) δ, ?_, ?_, ?_, ?_⟩
  · have hopen : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e q) δ) :=
      e.isOpen_inter_preimage Metric.isOpen_ball
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨hq, Metric.mem_ball_self hδ⟩) ?_
    rintro x ⟨hx, hxb⟩
    exact ⟨e x, hxb, e.left_inv hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hsymm y hy).1.1.1
  · rw [hUdiff]
    refine (isPreconnected_ball_diff_center hE (e q) δ).image _ (e.continuousOn_symm.mono ?_)
    intro y hy
    have h1 := (hsymm y hy.1).2
    rw [← h1]
    exact e.map_source (hsymm y hy.1).1.1.2
  · rw [hUdiff]
    have hE' : Nontrivial E := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have := rank_subsingleton' ℝ E
      rw [this] at hE
      exact absurd hE (by simp)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨_, ⟨e q + (δ / 2 / ‖v‖) • v, ⟨?_, ?_⟩, rfl⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hδ) (norm_pos_iff.2 hv)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
      exact half_lt_self hδ
    · intro h
      have h0 : (δ / 2 / ‖v‖) • v = 0 := by simpa using h
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact (div_pos (half_pos hδ) (norm_pos_iff.2 hv)).ne' h1
      · exact hv h1

/-- In a T₁ space, a finite set each of whose points lies in the source of a chart with values in
a real normed space of dimension at least two has dense complement. -/
theorem dense_compl_of_charts [T1Space M] (hE : 1 < Module.rank ℝ E) {Q : Set M} (hQ : Q.Finite)
    (hQe : ∀ q ∈ Q, ∃ e : OpenPartialHomeomorph M E, q ∈ e.source) : Dense Qᶜ := by
  intro x
  by_cases hx : x ∈ Q
  · obtain ⟨e, he⟩ := hQe x hx
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨U, -, hUV, -, y, hyU, hyS⟩ := exists_nhds_isPreconnected_diff hE hQ e hx he hV
    exact ⟨y, hUV hyU, hyS⟩
  · exact subset_closure hx

/-- **Extension over punctures in surfaces.**  Let `M` and `N` be compact Hausdorff spaces and
`Q ⊆ M`, `R ⊆ N` finite sets each of whose points lies in the source of a chart with values in a
real normed space of dimension at least two.  Then every homeomorphism from the complement of `Q`
onto the complement of `R` extends to a homeomorphism from `M` onto `N`, which maps `Q` onto
`R`. -/
theorem exists_homeomorph_extending_of_charts [CompactSpace M] [T2Space M] [CompactSpace N]
    [T2Space N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : 1 < Module.rank ℝ E) (hF : 1 < Module.rank ℝ F) {Q : Set M} {R : Set N}
    (hQ : Q.Finite) (hR : R.Finite)
    (hQe : ∀ q ∈ Q, ∃ e : OpenPartialHomeomorph M E, q ∈ e.source)
    (hRe : ∀ r ∈ R, ∃ e : OpenPartialHomeomorph N F, r ∈ e.source) (h : ↥Qᶜ ≃ₜ ↥Rᶜ) :
    ∃ H : M ≃ₜ N, (∀ x : ↥Qᶜ, H x = h x) ∧ H '' Q = R := by
  refine exists_homeomorph_extending hQ hR (dense_compl_of_charts hE hQ hQe)
    (dense_compl_of_charts hF hR hRe) ?_ ?_ h
  · intro b hb V hV
    obtain ⟨e, he⟩ := hQe b hb
    obtain ⟨U, hU, hUV, hUc, -⟩ := exists_nhds_isPreconnected_diff hE hQ e hb he hV
    exact ⟨U, hU, hUV, hUc⟩
  · intro b hb V hV
    obtain ⟨e, he⟩ := hRe b hb
    obtain ⟨U, hU, hUV, hUc, -⟩ := exists_nhds_isPreconnected_diff hF hR e hb he hV
    exact ⟨U, hU, hUV, hUc⟩

end Charts

end PunctureExtension

end

section

/-!
## Collapsing a collared closed disc to its centre

Let `D` be an open embedding of a finite-dimensional normed space `E` into a Hausdorff space `M`.
The complement in `M` of the image of the closed unit ball is homeomorphic to the complement of
the single point `D 0`, by a radial map that is the identity outside the image of a slightly
larger ball; so the homeomorphism can be chosen to fix any given closed set off the closed disc.

### Main definitions and statements

* `RadialCollapse.pushMap`, `RadialCollapse.pullMap`: the mutually inverse radial maps between
  the complement of the closed unit ball and the complement of the origin.
* `RadialCollapse.transport`: transport of a self-map of `E` along an open embedding.
* `RadialCollapse.nonempty_homeomorph_compl_image`: transport of a compactly supported
  homeomorphism between open subsets of `E` to a homeomorphism between open subsets of `M`.
* `RadialCollapse.nonempty_homeomorph_compl_closedBall`: the collapse.
-/

open Topology Set Metric

namespace RadialCollapse

/-- The radial profile `(1, ∞) → (0, ∞)` that stretches `(1, 1 + ε]` linearly onto `(0, 1 + ε]`
and is the identity from `1 + ε` on. -/
noncomputable def push (ε t : ℝ) : ℝ := min t ((1 + ε) * (t - 1) / ε)

/-- The radial profile `(0, ∞) → (1, ∞)` that squeezes `(0, 1 + ε]` linearly onto `(1, 1 + ε]`
and is the identity from `1 + ε` on; the inverse of `push ε`. -/
noncomputable def pull (ε s : ℝ) : ℝ := max s (1 + ε * s / (1 + ε))

/-- The profile `push ε` is continuous. -/
theorem continuous_push (ε : ℝ) : Continuous (push ε) := by
  unfold push
  fun_prop

/-- The profile `pull ε` is continuous. -/
theorem continuous_pull (ε : ℝ) : Continuous (pull ε) := by
  unfold pull
  fun_prop

/-- The profile `push ε` is positive on `(1, ∞)`. -/
theorem push_pos {ε t : ℝ} (hε : 0 < ε) (ht : 1 < t) : 0 < push ε t := by
  unfold push
  refine lt_min (by linarith) ?_
  have : 0 < (1 + ε) * (t - 1) := mul_pos (by linarith) (by linarith)
  exact div_pos this hε

/-- The profile `push ε` does not increase its argument. -/
theorem push_le (ε t : ℝ) : push ε t ≤ t := min_le_left _ _

/-- The profile `pull ε` takes values above `1` on `(0, ∞)`. -/
theorem one_lt_pull {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) : 1 < pull ε s := by
  unfold pull
  refine lt_max_of_lt_right ?_
  have : 0 < ε * s / (1 + ε) := div_pos (mul_pos hε hs) (by linarith)
  linarith

/-- The profile `pull ε` stays below `1 + ε` on `(-∞, 1 + ε]`. -/
theorem pull_le {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ 1 + ε) : pull ε s ≤ 1 + ε := by
  unfold pull
  refine max_le hs ?_
  have h1 : ε * s / (1 + ε) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The profile `push ε` is the identity from `1 + ε` on. -/
theorem push_of_le {ε t : ℝ} (hε : 0 < ε) (ht : 1 + ε ≤ t) : push ε t = t := by
  unfold push
  refine min_eq_left ?_
  rw [le_div_iff₀ hε]
  nlinarith

/-- The profile `pull ε` is the identity from `1 + ε` on. -/
theorem pull_of_le {ε s : ℝ} (hε : 0 < ε) (hs : 1 + ε ≤ s) : pull ε s = s := by
  unfold pull
  refine max_eq_left ?_
  have h1 : ε * s / (1 + ε) ≤ s - 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The profile `pull ε` undoes `push ε`. -/
theorem pull_push {ε : ℝ} (hε : 0 < ε) (t : ℝ) : pull ε (push ε t) = t := by
  rcases le_total (1 + ε) t with h | h
  · rw [push_of_le hε h, pull_of_le hε h]
  · have h1 : push ε t = (1 + ε) * (t - 1) / ε := by
      unfold push
      refine min_eq_right ?_
      rw [div_le_iff₀ hε]
      nlinarith
    have h2 : 1 + ε * ((1 + ε) * (t - 1) / ε) / (1 + ε) = t := by
      field_simp
      ring
    rw [h1]
    unfold pull
    rw [h2]
    refine max_eq_right ?_
    rw [div_le_iff₀ hε]
    nlinarith

/-- The profile `push ε` undoes `pull ε`. -/
theorem push_pull {ε : ℝ} (hε : 0 < ε) (s : ℝ) : push ε (pull ε s) = s := by
  rcases le_total (1 + ε) s with h | h
  · rw [pull_of_le hε h, push_of_le hε h]
  · have h0 : ε * s / (1 + ε) ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : s - 1 ≤ ε * s / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h1 : pull ε s = 1 + ε * s / (1 + ε) := by
      unfold pull
      refine max_eq_right ?_
      linarith
    have h2 : (1 + ε) * (1 + ε * s / (1 + ε) - 1) / ε = s := by
      field_simp
      ring
    rw [h1]
    unfold push
    rw [h2]
    refine min_eq_right ?_
    linarith

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map of a normed space that moves the complement of the closed unit ball onto the
complement of the origin, changing norms by `push ε`; it is the identity off the ball of radius
`1 + ε`. -/
noncomputable def pushMap (ε : ℝ) (x : E) : E := (push ε ‖x‖ / ‖x‖) • x

/-- The radial map of a normed space that moves the complement of the origin onto the complement
of the closed unit ball, changing norms by `pull ε`; it is the identity off the ball of radius
`1 + ε`. -/
noncomputable def pullMap (ε : ℝ) (x : E) : E := (pull ε ‖x‖ / ‖x‖) • x

/-- The norm of `pushMap ε x` is `push ε ‖x‖`. -/
theorem norm_pushMap {ε : ℝ} (hε : 0 < ε) {x : E} (hx : 1 < ‖x‖) :
    ‖pushMap ε x‖ = push ε ‖x‖ := by
  have h0 : 0 < ‖x‖ := by linarith
  rw [pushMap, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (push_pos hε hx) h0),
    div_mul_cancel₀ _ h0.ne']

/-- The norm of `pullMap ε x` is `pull ε ‖x‖`. -/
theorem norm_pullMap {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    ‖pullMap ε x‖ = pull ε ‖x‖ := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [pullMap, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith [one_lt_pull hε h0]) h0), div_mul_cancel₀ _ h0.ne']

/-- Off the closed unit ball, `pullMap ε` undoes `pushMap ε`. -/
theorem pullMap_pushMap {ε : ℝ} (hε : 0 < ε) {x : E} (hx : 1 < ‖x‖) :
    pullMap ε (pushMap ε x) = x := by
  have h0 : 0 < ‖x‖ := by linarith
  have h1 : 0 < push ε ‖x‖ := push_pos hε hx
  have h2 : pullMap ε (pushMap ε x) = (pull ε ‖pushMap ε x‖ / ‖pushMap ε x‖) • pushMap ε x := rfl
  rw [h2, norm_pushMap hε hx, pull_push hε, pushMap, smul_smul]
  have h3 : ‖x‖ / push ε ‖x‖ * (push ε ‖x‖ / ‖x‖) = 1 := by
    field_simp
  rw [h3, one_smul]

/-- Off the origin, `pushMap ε` undoes `pullMap ε`. -/
theorem pushMap_pullMap {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    pushMap ε (pullMap ε x) = x := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : 1 < pull ε ‖x‖ := one_lt_pull hε h0
  have h2 : pushMap ε (pullMap ε x) = (push ε ‖pullMap ε x‖ / ‖pullMap ε x‖) • pullMap ε x := rfl
  rw [h2, norm_pullMap hε hx, push_pull hε, pullMap, smul_smul]
  have h3 : ‖x‖ / pull ε ‖x‖ * (pull ε ‖x‖ / ‖x‖) = 1 := by
    have : pull ε ‖x‖ ≠ 0 := by linarith
    field_simp
  rw [h3, one_smul]

/-- The map `pushMap ε` fixes the points of norm at least `1 + ε`. -/
theorem pushMap_of_le {ε : ℝ} (hε : 0 < ε) {x : E} (hx : 1 + ε ≤ ‖x‖) : pushMap ε x = x := by
  have h0 : ‖x‖ ≠ 0 := by linarith
  rw [pushMap, push_of_le hε hx, div_self h0, one_smul]

/-- The map `pullMap ε` fixes the points of norm at least `1 + ε`. -/
theorem pullMap_of_le {ε : ℝ} (hε : 0 < ε) {x : E} (hx : 1 + ε ≤ ‖x‖) : pullMap ε x = x := by
  have h0 : ‖x‖ ≠ 0 := by linarith
  rw [pullMap, pull_of_le hε hx, div_self h0, one_smul]

/-- The map `pushMap ε` is continuous off the origin. -/
theorem continuousOn_pushMap (ε : ℝ) : ContinuousOn (pushMap ε : E → E) {x | x ≠ 0} := by
  unfold pushMap
  refine ContinuousOn.smul (ContinuousOn.div ?_ continuous_norm.continuousOn ?_) continuousOn_id
  · exact ((continuous_push ε).comp continuous_norm).continuousOn
  · intro x hx
    exact norm_ne_zero_iff.2 hx

/-- The map `pullMap ε` is continuous off the origin. -/
theorem continuousOn_pullMap (ε : ℝ) : ContinuousOn (pullMap ε : E → E) {x | x ≠ 0} := by
  unfold pullMap
  refine ContinuousOn.smul (ContinuousOn.div ?_ continuous_norm.continuousOn ?_) continuousOn_id
  · exact ((continuous_pull ε).comp continuous_norm).continuousOn
  · intro x hx
    exact norm_ne_zero_iff.2 hx

end Radial

section Transport

variable {E M : Type*} [TopologicalSpace E] [Nonempty E] [TopologicalSpace M]

open Classical in
/-- Transport of a self-map `f` of `E` along an open embedding `D : E → M`: on the range of `D`
it is `D ∘ f ∘ D⁻¹`, elsewhere it is the identity. -/
noncomputable def transport {D : E → M} (hD : IsOpenEmbedding D) (f : E → E) (y : M) : M :=
  if y ∈ range D then D (f ((hD.toOpenPartialHomeomorph D).symm y)) else y

/-- On the range of the embedding the transported map is `D ∘ f ∘ D⁻¹`. -/
theorem transport_apply {D : E → M} (hD : IsOpenEmbedding D) (f : E → E) (x : E) :
    transport hD f (D x) = D (f x) := by
  rw [transport, if_pos (mem_range_self x), hD.toOpenPartialHomeomorph_left_inv]

/-- Off the range of the embedding the transported map is the identity. -/
theorem transport_of_notMem {D : E → M} (hD : IsOpenEmbedding D) (f : E → E) {y : M}
    (hy : y ∉ range D) : transport hD f y = y := by
  rw [transport, if_neg hy]

/-- The transported map fixes every point outside the image of a set off which `f` is the
identity. -/
theorem transport_of_notMem_image {D : E → M} (hD : IsOpenEmbedding D) {f : E → E} {K : Set E}
    (hf : ∀ x, x ∉ K → f x = x) {y : M} (hy : y ∉ D '' K) : transport hD f y = y := by
  by_cases h : y ∈ range D
  · obtain ⟨x, rfl⟩ := h
    rw [transport_apply, hf x fun hx => hy (mem_image_of_mem D hx)]
  · exact transport_of_notMem hD f h

/-- If `f` is continuous on the open set `A` and is the identity off the compact set `K`, then
its transport along an open embedding `D` into a Hausdorff space is continuous on the complement
of `D '' Aᶜ`. -/
theorem continuousOn_transport [T2Space M] {D : E → M} (hD : IsOpenEmbedding D) {f : E → E}
    {A K : Set E} (hA : IsOpen A) (hK : IsCompact K) (hf : ContinuousOn f A)
    (hfK : ∀ x, x ∉ K → f x = x) : ContinuousOn (transport hD f) (D '' Aᶜ)ᶜ := by
  have h1 : ContinuousOn (transport hD f) (D '' A) := by
    have h2 : ContinuousOn (fun y => D (f ((hD.toOpenPartialHomeomorph D).symm y))) (D '' A) := by
      refine hD.continuous.comp_continuousOn (hf.comp
        ((hD.toOpenPartialHomeomorph D).continuousOn_symm.mono ?_) ?_)
      · rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact image_subset_range D A
      · rintro _ ⟨x, hx, rfl⟩
        rwa [hD.toOpenPartialHomeomorph_left_inv]
    refine h2.congr ?_
    rintro _ ⟨x, -, rfl⟩
    rw [transport_apply]
    exact (congrArg (fun z => D (f z)) hD.toOpenPartialHomeomorph_left_inv).symm
  have h3 : ContinuousOn (transport hD f) (D '' K)ᶜ :=
    continuousOn_id.congr fun y hy => transport_of_notMem_image hD hfK hy
  refine (h1.union_of_isOpen h3 (hD.isOpenMap _ hA) (hK.image hD.continuous).isClosed.isOpen_compl).mono
    ?_
  intro y hy
  by_cases h : y ∈ range D
  · obtain ⟨x, rfl⟩ := h
    refine Or.inl (mem_image_of_mem D ?_)
    by_contra hx
    exact hy (mem_image_of_mem D hx)
  · exact Or.inr fun ⟨x, _, hx⟩ => h ⟨x, hx⟩

/-- Two subsets are homeomorphic when maps continuous on them restrict to mutually inverse maps
between them. -/
def homeomorphOfContinuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}
    {t : Set Y} (f : X → Y) (g : Y → X) (hf : ContinuousOn f s) (hg : ContinuousOn g t)
    (hst : MapsTo f s t) (hts : MapsTo g t s) (hl : ∀ x ∈ s, g (f x) = x)
    (hr : ∀ y ∈ t, f (g y) = y) : s ≃ₜ t where
  toFun x := ⟨f x, hst x.2⟩
  invFun y := ⟨g y, hts y.2⟩
  left_inv x := Subtype.ext (hl x x.2)
  right_inv y := Subtype.ext (hr y y.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _

/-- **Transport of a compactly supported homeomorphism.**  Let `D : E → M` be an open embedding
into a Hausdorff space, let `f` and `g` restrict to mutually inverse homeomorphisms between open
subsets `A` and `B` of `E`, both maps being the identity off a compact set `K`, and let `C` be a
subset of `M` that does not meet `D '' K`.  Then the complement of `D '' Aᶜ ∪ C` in `M` is
homeomorphic to the complement of `D '' Bᶜ ∪ C`. -/
theorem nonempty_homeomorph_compl_image [T2Space M] {D : E → M} (hD : IsOpenEmbedding D)
    {f g : E → E} {A B K : Set E} (hA : IsOpen A) (hB : IsOpen B) (hK : IsCompact K)
    (hf : ContinuousOn f A) (hg : ContinuousOn g B) (hAB : MapsTo f A B) (hBA : MapsTo g B A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ x ∈ B, f (g x) = x) (hfK : ∀ x, x ∉ K → f x = x)
    (hgK : ∀ x, x ∉ K → g x = x) {C : Set M} (hC : Disjoint (D '' K) C) :
    Nonempty (↥(D '' Aᶜ ∪ C)ᶜ ≃ₜ ↥(D '' Bᶜ ∪ C)ᶜ) := by
  have key : ∀ (f g : E → E) (A B : Set E), MapsTo f A B → (∀ x ∈ A, g (f x) = x) →
      (∀ x, x ∉ K → f x = x) → (∀ x, x ∉ K → g x = x) →
      MapsTo (transport hD f) (D '' Aᶜ ∪ C)ᶜ (D '' Bᶜ ∪ C)ᶜ := by
    intro f g A B hAB hgf hfK hgK y hy
    rw [mem_compl_iff, mem_union, not_or] at hy ⊢
    by_cases h : y ∈ range D
    · obtain ⟨x, rfl⟩ := h
      have hxA : x ∈ A := by
        by_contra hx
        exact hy.1 (mem_image_of_mem D hx)
      rw [transport_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, hzx⟩
        rw [hD.injective hzx] at hz
        exact hz (hAB hxA)
      · by_cases hxK : x ∈ K
        · have hfx : f x ∈ K := by
            by_contra hfx
            have h1 := hgf x hxA
            rw [hgK _ hfx] at h1
            exact hfx (h1.symm ▸ hxK)
          exact fun hc => (Set.disjoint_left.1 hC) (mem_image_of_mem D hfx) hc
        · rw [hfK x hxK]
          exact hy.2
    · rw [transport_of_notMem hD f h]
      exact ⟨fun ⟨z, _, hz⟩ => h ⟨z, hz⟩, hy.2⟩
  have inv : ∀ (f g : E → E) (A : Set E), (∀ x ∈ A, g (f x) = x) →
      ∀ y ∈ (D '' Aᶜ ∪ C)ᶜ, transport hD g (transport hD f y) = y := by
    intro f g A hgf y hy
    rw [mem_compl_iff, mem_union, not_or] at hy
    by_cases h : y ∈ range D
    · obtain ⟨x, rfl⟩ := h
      have hxA : x ∈ A := by
        by_contra hx
        exact hy.1 (mem_image_of_mem D hx)
      rw [transport_apply, transport_apply, hgf x hxA]
    · rw [transport_of_notMem hD f h, transport_of_notMem hD g h]
  exact ⟨homeomorphOfContinuousOn (transport hD f) (transport hD g)
    ((continuousOn_transport hD hA hK hf hfK).mono (compl_subset_compl.2 subset_union_left))
    ((continuousOn_transport hD hB hK hg hgK).mono (compl_subset_compl.2 subset_union_left))
    (key f g A B hAB hgf hfK hgK) (key g f B A hBA hfg hgK hfK) (inv f g A hgf) (inv g f B hfg)⟩

end Transport

section Collapse

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

/-- **Collapsing a collared disc.**  Let `D` be an open embedding of a finite-dimensional normed
space into a Hausdorff space `M` and `C` a closed subset of `M` that does not meet the image of
the closed unit ball.  Then the complement of that image and of `C` is homeomorphic to the
complement of the centre `D 0` and of `C`. -/
theorem nonempty_homeomorph_compl_closedBall [FiniteDimensional ℝ E] [T2Space M] {D : E → M}
    (hD : IsOpenEmbedding D) {C : Set M} (hC : IsClosed C)
    (hDC : Disjoint (D '' closedBall 0 1) C) :
    Nonempty (↥(D '' closedBall 0 1 ∪ C)ᶜ ≃ₜ ↥({D 0} ∪ C)ᶜ) := by
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open
    (hC.preimage hD.continuous).isOpen_compl (fun x hx hxC =>
      (Set.disjoint_left.1 hDC) (mem_image_of_mem D hx) hxC)
  rw [cthickening_closedBall hε.le zero_le_one, add_comm] at hsub
  have hdisj : Disjoint (D '' closedBall 0 (1 + ε)) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxC
    exact hsub hx hxC
  have h := nonempty_homeomorph_compl_image hD (f := pushMap ε) (g := pullMap ε)
    (A := (closedBall (0 : E) 1)ᶜ) (B := {0}ᶜ) (K := closedBall 0 (1 + ε))
    isClosed_closedBall.isOpen_compl isClosed_singleton.isOpen_compl (isCompact_closedBall _ _)
    ((continuousOn_pushMap ε).mono ?_) ((continuousOn_pullMap ε).mono ?_) ?_ ?_ ?_ ?_ ?_ ?_ hdisj
  · rwa [compl_compl, compl_compl, image_singleton] at h
  · intro x hx hx0
    rw [hx0] at hx
    simp at hx
  · intro x hx
    exact hx
  · intro x hx
    have hx1 : 1 < ‖x‖ := by simpa using hx
    have h1 := norm_pushMap hε hx1
    have h2 := push_pos hε hx1
    rw [mem_compl_iff, mem_singleton_iff, ← norm_eq_zero]
    linarith
  · intro x hx
    have hx0 : x ≠ 0 := hx
    have h1 := norm_pullMap hε hx0
    have h2 := one_lt_pull hε (norm_pos_iff.2 hx0)
    rw [mem_compl_iff, mem_closedBall_zero_iff]
    linarith
  · intro x hx
    exact pullMap_pushMap hε (by simpa using hx)
  · intro x hx
    exact pushMap_pullMap hε hx
  · intro x hx
    refine pushMap_of_le hε ?_
    rw [mem_closedBall_zero_iff] at hx
    linarith
  · intro x hx
    refine pullMap_of_le hε ?_
    rw [mem_closedBall_zero_iff] at hx
    linarith

end Collapse

end RadialCollapse

end

section

open Topology Set Metric

namespace Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M]

section Collapse

variable {ι : Type*} [Finite ι] (D : ι → EuclideanSpace ℝ (Fin 2) → M) (P : Set M)

/-- Let `D j` be open embeddings of the plane into a Hausdorff space `M` whose images of the
closed unit disc are pairwise disjoint, and `P` a finite set off these images.  For every finite
set `s` of indices, the complement of all the closed discs and of `P` is homeomorphic to the
complement of the closed discs with index outside `s`, of `P` and of the centres `D j 0` with
`j ∈ s`. -/
theorem nonempty_homeomorph_compl_closedDiscs_finset (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) (s : Finset ι) :
    Nonempty (↥((⋃ j, D j '' closedBall 0 1) ∪ P)ᶜ ≃ₜ
      ↥((⋃ j ∈ (↑s : Set ι)ᶜ, D j '' closedBall 0 1) ∪ (P ∪ (fun j => D j 0) '' ↑s))ᶜ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.setCongr ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨φ⟩ := ih
    have h0 : ∀ j, D j 0 ∈ D j '' closedBall 0 1 := fun j =>
      mem_image_of_mem _ (mem_closedBall_self zero_le_one)
    have hC : IsClosed ((⋃ j ∈ (↑(insert a s) : Set ι)ᶜ, D j '' closedBall 0 1) ∪
        (P ∪ (fun j => D j 0) '' ↑s)) := by
      refine IsClosed.union ?_ (hP.isClosed.union (s.finite_toSet.image _).isClosed)
      exact (Set.toFinite _).isClosed_biUnion fun j _ =>
        ((isCompact_closedBall _ _).image (hD j).continuous).isClosed
    have hDC : Disjoint (D a '' closedBall 0 1)
        ((⋃ j ∈ (↑(insert a s) : Set ι)ᶜ, D j '' closedBall 0 1) ∪
          (P ∪ (fun j => D j 0) '' ↑s)) := by
      rw [Set.disjoint_left]
      rintro x hx (hx' | hx' | hx')
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
        have hja : a ≠ j := by
          rintro rfl
          exact hj (by simp)
        exact (hdisj hja).le_bot ⟨hx, hxj⟩
      · exact (hDP a).le_bot ⟨hx, hx'⟩
      · obtain ⟨j, hj, rfl⟩ := hx'
        have hja : a ≠ j := by
          rintro rfl
          exact ha (Finset.mem_coe.1 hj)
        exact (hdisj hja).le_bot ⟨hx, h0 j⟩
    obtain ⟨ψ⟩ := RadialCollapse.nonempty_homeomorph_compl_closedBall (hD a) hC hDC
    have h1 : (⋃ j ∈ (↑s : Set ι)ᶜ, D j '' closedBall 0 1) ∪ (P ∪ (fun j => D j 0) '' ↑s) =
        D a '' closedBall 0 1 ∪ ((⋃ j ∈ (↑(insert a s) : Set ι)ᶜ, D j '' closedBall 0 1) ∪
          (P ∪ (fun j => D j 0) '' ↑s)) := by
      have h2 : (↑s : Set ι)ᶜ = insert a (↑(insert a s) : Set ι)ᶜ := by
        ext j
        simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_insert, mem_insert_iff, not_or]
        constructor
        · intro hj
          by_cases hja : j = a
          · exact Or.inl hja
          · exact Or.inr ⟨hja, hj⟩
        · rintro (rfl | hj)
          · exact ha
          · exact hj.2
      rw [h2, biUnion_insert, union_assoc]
    have h3 : (⋃ j ∈ (↑(insert a s) : Set ι)ᶜ, D j '' closedBall 0 1) ∪
        (P ∪ (fun j => D j 0) '' ↑(insert a s)) =
        {D a 0} ∪ ((⋃ j ∈ (↑(insert a s) : Set ι)ᶜ, D j '' closedBall 0 1) ∪
          (P ∪ (fun j => D j 0) '' ↑s)) := by
      rw [Finset.coe_insert, image_insert_eq]
      ext x
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    exact ⟨φ.trans ((Homeomorph.setCongr (congrArg compl h1)).trans
      (ψ.trans (Homeomorph.setCongr (congrArg compl h3.symm))))⟩

/-- **Collapsing the discs.**  Let `D j` be finitely many open embeddings of the plane into a
Hausdorff space `M` whose images of the closed unit disc are pairwise disjoint, and `P` a finite
set off these images.  The complement of the closed discs and of `P` is homeomorphic to the
complement of the finite set consisting of `P` and of the centres `D j 0`. -/
theorem nonempty_homeomorph_compl_closedDiscs (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) :
    Nonempty (↥((⋃ j, D j '' closedBall 0 1) ∪ P)ᶜ ≃ₜ ↥(P ∪ range fun j => D j 0)ᶜ) := by
  cases nonempty_fintype ι
  obtain ⟨φ⟩ := nonempty_homeomorph_compl_closedDiscs_finset D P hD hdisj hP hDP Finset.univ
  refine ⟨φ.trans (Homeomorph.setCongr ?_)⟩
  simp

end Collapse

section Planar

variable {n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (P : Set M)

/-- Let `M` be a Hausdorff space all of whose points are planar, let `D j` be continuous maps of
the plane into `M` and `P` a finite set of points.  A point of the complement of the images of
the open unit disc and of `P` is planar exactly when it lies off the images of the closed unit
disc. -/
theorem isPlanarAt_compl_discs_iff (hM : ∀ x : M, IsPlanarAt x) (hD : ∀ j, Continuous (D j))
    (hP : P.Finite) (x : ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ) :
    IsPlanarAt x ↔ (x : M) ∈ ((⋃ j, D j '' closedBall 0 1) ∪ P)ᶜ := by
  have h1 := x.2
  have h2 := not_isPlanarAt_compl_discs_iff D P hM hD hP x
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at h1 h2 ⊢
  constructor
  · intro hx
    refine ⟨fun j => ?_, h1.2⟩
    rintro ⟨u, hu, hub⟩
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h | h
    · exact h1.1 j ⟨u, mem_ball_zero_iff.2 h, hub⟩
    · exact (h2.2 ⟨j, u, mem_sphere_zero_iff_norm.2 h, hub⟩) hx
  · intro hx
    by_contra hc
    obtain ⟨j, u, hu, hub⟩ := h2.1 hc
    exact hx.1 j ⟨u, sphere_subset_closedBall hu, hub⟩

/-- Let `M` be a Hausdorff space all of whose points are planar, let `D j` be continuous maps of
the plane into `M` and `P` a finite set of points.  The planar points of the complement of the
images of the open unit disc and of `P` form the complement of the images of the closed unit disc
and of `P`. -/
def planarHomeomorphComplClosedDiscs (hM : ∀ x : M, IsPlanarAt x) (hD : ∀ j, Continuous (D j))
    (hP : P.Finite) :
    {x : ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ // IsPlanarAt x} ≃ₜ
      ↥((⋃ j, D j '' closedBall 0 1) ∪ P)ᶜ where
  toFun b := ⟨b.1.1, (isPlanarAt_compl_discs_iff D P hM hD hP b.1).1 b.2⟩
  invFun c := ⟨⟨c.1, fun h => c.2 (h.imp_left fun h' => iUnion_mono
      (fun _ => image_mono ball_subset_closedBall) h')⟩,
    (isPlanarAt_compl_discs_iff D P hM hD hP _).2 c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Planar

/-- **The closed surface is determined by the surface with boundary circles and punctures.**
Let `M` and `N` be compact Hausdorff spaces all of whose points are planar.  Remove from `M` the
images of the open unit disc under finitely many open embeddings `D j` of the plane, whose images
of the closed unit disc are pairwise disjoint, and a finite set `P` of points off the closed
discs; likewise from `N` with `D' j` and `P'`.  If what is left of `M` is homeomorphic to what is
left of `N`, then `M` is homeomorphic to `N`. -/
theorem nonempty_homeomorph_of_homeomorph_compl_discs [CompactSpace M] {N : Type*}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] (hM : ∀ x : M, IsPlanarAt x)
    (hN : ∀ y : N, IsPlanarAt y) {n n' : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin 2) → M)
    (P : Set M) (D' : Fin n' → EuclideanSpace ℝ (Fin 2) → N) (P' : Set N)
    (hD : ∀ j, IsOpenEmbedding (D j)) (hD' : ∀ j, IsOpenEmbedding (D' j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hdisj' : Pairwise (fun i j =>
      Disjoint (D' i '' closedBall 0 1) (D' j '' closedBall 0 1)))
    (hP : P.Finite) (hP' : P'.Finite) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P)
    (hDP' : ∀ j, Disjoint (D' j '' closedBall 0 1) P')
    (e : ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ ≃ₜ ↥((⋃ j, D' j '' ball 0 1) ∪ P')ᶜ) :
    Nonempty (M ≃ₜ N) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    simp
  have e₁ : {x : ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ // IsPlanarAt x} ≃ₜ
      {y : ↥((⋃ j, D' j '' ball 0 1) ∪ P')ᶜ // IsPlanarAt y} :=
    e.subtype fun _ => (isPlanarAt_homeomorph_iff e).symm
  obtain ⟨c⟩ := nonempty_homeomorph_compl_closedDiscs D P hD hdisj hP hDP
  obtain ⟨c'⟩ := nonempty_homeomorph_compl_closedDiscs D' P' hD' hdisj' hP' hDP'
  have e₂ : ↥(P ∪ range fun j => D j 0)ᶜ ≃ₜ ↥(P' ∪ range fun j => D' j 0)ᶜ :=
    c.symm.trans ((planarHomeomorphComplClosedDiscs D P hM (fun j => (hD j).continuous) hP).symm.trans
      (e₁.trans ((planarHomeomorphComplClosedDiscs D' P' hN
        (fun j => (hD' j).continuous) hP').trans c')))
  obtain ⟨H, -, -⟩ := PunctureExtension.exists_homeomorph_extending_of_charts hrank hrank
    (hP.union (finite_range _)) (hP'.union (finite_range _)) (fun q _ => hM q)
    (fun r _ => hN r) e₂
  exact ⟨H⟩

/-- Let `M` and `N` be compact Hausdorff spaces all of whose points are planar.  If one
topological space `S` is homeomorphic both to what is left of `M` after removing open discs and
points, and to what is left of `N` after removing open discs and points (as in
`Surface.nonempty_homeomorph_of_homeomorph_compl_discs`), then `M` is homeomorphic to `N`. -/
theorem nonempty_homeomorph_of_homeomorph_compl_discs_of_homeomorph [CompactSpace M] {N : Type*}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] {S : Type*} [TopologicalSpace S]
    (hM : ∀ x : M, IsPlanarAt x) (hN : ∀ y : N, IsPlanarAt y) {n n' : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (P : Set M)
    (D' : Fin n' → EuclideanSpace ℝ (Fin 2) → N) (P' : Set N)
    (hD : ∀ j, IsOpenEmbedding (D j)) (hD' : ∀ j, IsOpenEmbedding (D' j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hdisj' : Pairwise (fun i j =>
      Disjoint (D' i '' closedBall 0 1) (D' j '' closedBall 0 1)))
    (hP : P.Finite) (hP' : P'.Finite) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P)
    (hDP' : ∀ j, Disjoint (D' j '' closedBall 0 1) P')
    (e : S ≃ₜ ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ) (e' : S ≃ₜ ↥((⋃ j, D' j '' ball 0 1) ∪ P')ᶜ) :
    Nonempty (M ≃ₜ N) :=
  nonempty_homeomorph_of_homeomorph_compl_discs hM hN D P D' P' hD hD' hdisj hdisj' hP hP' hDP
    hDP' (e.symm.trans e')

end Surface

end
