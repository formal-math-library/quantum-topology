/-
Orientations given by cycles, and the degree of a homeomorphism.
-/
import Canon.Lemmas.Duality.OrientationExistence

/-!
# Orientations given by cycles

On a connected manifold a cycle in the top degree that generates the local homology at one point
generates it at all points, so it is a fundamental chain of an orientation.  Between closed
connected manifolds with fundamental chains a homeomorphism multiplies the classes by a sign.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_isOrientation_of_cycle`: the orientation of a cycle.
* `LowDimensionalTopology.BoundarySign.exists_degree`: the degree of a homeomorphism.
-/

open AlgebraicTopology Set
open scoped Topology

namespace LowDimensionalTopology.BoundarySign

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}

/-- A chain without boundary has boundary off each point. -/
theorem boundary_mem_of_cycle {z : singularChain M n} (hz : singularChainBoundary M n z = 0)
    (S : Set M) : singularChainBoundary M n z ∈ singularChainsIn M S (n - 1) :=
  hz ▸ Submodule.zero_mem _

/-- A local orientation class that is a multiple of a cycle makes the multiple a sign. -/
theorem eq_one_or_neg_one_of_homologousRel [T2Space M] (hn : n ≠ 0)
    {π : M → EuclideanSpace ℝ (Fin n)} {z z₀ : singularChain M n} {x : M}
    (h₀ : IsOrientationCycleAt π z₀ x) {a b : ℤ} (ha : HomologousRel {x}ᶜ z (a • z₀))
    (hb : HomologousRel {x}ᶜ z₀ (b • z)) : a = 1 ∨ a = -1 := by
  have h := (hb.trans (ha.zsmul b)).sub_zero
  have h'' : b • a • z₀ - z₀ = (b * a - 1) • z₀ := by rw [sub_smul, one_smul, mul_smul]
  have h1 : b * a = 1 := by
    rw [h''] at h
    have := h₀.eq_zero_of_homologousRel_zsmul hn h
    omega
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] at h1)

/-- **A cycle that generates the local homology at one point orients a connected manifold.** -/
theorem exists_isOrientation_of_cycle [T2Space M] [PreconnectedSpace M] (hn : n ≠ 0)
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {z : singularChain M n} (hz : singularChainBoundary M n z = 0) {p : M}
    (hp : ∀ c : singularChain M n, singularChainBoundary M n c ∈
      singularChainsIn M {p}ᶜ (n - 1) → ∃ m : ℤ, HomologousRel {p}ᶜ c (m • z)) :
    ∃ O : singularChain M n → M → Prop, IsOrientation O ∧
      IsOrientedFundamentalChain O univ z := by
  let S : M → Prop := fun x => ∀ c : singularChain M n, singularChainBoundary M n c ∈
    singularChainsIn M {x}ᶜ (n - 1) → ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z)
  -- near every point the cycle is one multiple of the class of a chart
  have key : ∀ x, ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (a : ℤ),
      x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ (S y ↔ (a = 1 ∨ a = -1)) ∧
        ∃ z₀, IsOrientationCycleAt (⇑e) z₀ y ∧ HomologousRel {y}ᶜ z (a • z₀) := by
    intro x
    obtain ⟨e, hx⟩ := hchart x
    obtain ⟨U, hU, hUe, z₀, hz₀, h₀⟩ :=
      exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
    obtain ⟨a, ha⟩ := (h₀ x (mem_of_mem_nhds hU)).1.exists_homologousRel_zsmul hn z
      (boundary_mem_of_cycle hz _)
    refine ⟨e, a, hx, ?_⟩
    filter_upwards [hU, (isOpen_setOf_homologousRel_compl_singleton z (a • z₀)).mem_nhds ha]
      with y hy hya
    refine ⟨hUe hy, ⟨fun hS => ?_, fun h c hc => ?_⟩, z₀, (h₀ y hy).1, hya⟩
    · obtain ⟨b, hb⟩ := hS z₀ (singularChainsIn_mono
        (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hz₀)
      exact eq_one_or_neg_one_of_homologousRel hn (h₀ y hy).1 hya hb
    · obtain ⟨k, hk⟩ := (h₀ y hy).1.exists_homologousRel_zsmul hn c hc
      refine ⟨k * a, hk.trans ?_⟩
      have h2 := (hya.zsmul (k * a)).symm
      rwa [smul_smul, mul_assoc, (Int.isUnit_mul_self (Int.isUnit_iff.2 h)), mul_one] at h2
  -- so it generates everywhere
  have hall : ∀ x, S x := by
    have hloc : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq S).2 fun x => by
      obtain ⟨e, a, hx, h⟩ := key x
      have hxiff := h.self_of_nhds.2.1
      filter_upwards [h] with y hy
      exact propext (hy.2.1.trans hxiff.symm)
    exact fun x => (hloc.apply_eq_of_preconnectedSpace x p).mpr hp
  refine ⟨fun z' x => HomologousRel {x}ᶜ z z', fun x => ?_, boundary_mem_of_cycle hz _,
    fun x _ => HomologousRel.refl _ _⟩
  obtain ⟨e, a, hx, h⟩ := key x
  have ha : a = 1 ∨ a = -1 := (h.self_of_nhds.2.1).1 (hall x)
  -- a chart in which the cycle is the positive class
  obtain ⟨e', hxe', he', hrep⟩ : ∃ e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      x ∈ e'.source ∧ e'.source = e.source ∧ ∀ y ∈ e.source, ∀ z₀,
        IsOrientationCycleAt (⇑e) z₀ y → HomologousRel {y}ᶜ z (a • z₀) →
          IsOrientationCycleAt (⇑e') z y := by
    rcases ha with rfl | rfl
    · refine ⟨e, hx, rfl, fun y _ z₀ h0 h1 => h0.of_homologousRel ?_⟩
      rw [one_smul] at h1
      exact h1.symm
    · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
      refine ⟨e.transHomeomorph R.toHomeomorph, hx, rfl, fun y hy z₀ h0 h1 =>
        (isOrientationCycleAt_transHomeomorph_iff_neg hRR hdet hy z).2 (h0.of_homologousRel ?_)⟩
      simpa using (h1.zsmul (-1)).symm
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 h
  refine ⟨e'.restr V, ⟨hxe', by rwa [hVo.interior_eq]⟩, fun y hy z' => ?_⟩
  obtain ⟨hye, -, z₀, h0, h1⟩ := hV y (interior_subset hy.2)
  have hzy := hrep y hye z₀ h0 h1
  exact ⟨fun h => hzy.of_homologousRel h, fun h => hzy.homologousRel h⟩

/-- **The degree of a homeomorphism**: it carries a fundamental chain to a sign times one. -/
theorem exists_degree [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [PreconnectedSpace M] [PreconnectedSpace N] [Nonempty M] (hn : n ≠ 0)
    {O : singularChain M n → M → Prop} {O' : singularChain N n → N → Prop}
    (hO : IsOrientation O) (hO' : IsOrientation O') {z : singularChain M n}
    {z' : singularChain N n} (hz : IsOrientedFundamentalChain O univ z)
    (hz' : IsOrientedFundamentalChain O' univ z') (h : M ≃ₜ N) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ HomologousRel (∅ : Set N)
      (singularChainPush n (h : C(M, N)) z) (d • z') ∧
      ∀ (x : M) (k : ℤ), HomologousRel {h x}ᶜ (singularChainPush n (h : C(M, N)) z) (k • z') →
        k = d := by
  have hb : ∀ (f : C(M, N)), singularChainBoundary N n (singularChainPush n f z) ∈
      singularChainsIn N univᶜ (n - 1) := fun f => by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn (n - 1) f (fun _ hx => hx) hz.1
  have hb' : ∀ (f : C(N, M)), singularChainBoundary M n (singularChainPush n f z') ∈
      singularChainsIn M univᶜ (n - 1) := fun f => by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn (n - 1) f (fun _ hx => hx) hz'.1
  obtain ⟨d, hd⟩ := hz'.exists_homologousRel_zsmul hO' hn isCompact_univ
    PreconnectedSpace.isPreconnected_univ _ (hb (h : C(M, N)))
  obtain ⟨d', hd'⟩ := hz.exists_homologousRel_zsmul hO hn isCompact_univ
    PreconnectedSpace.isPreconnected_univ _ (hb' (h.symm : C(N, M)))
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hpush : HomologousRel ((∅ : Set M)) (singularChainPush n (h.symm : C(N, M))
      (singularChainPush n (h : C(M, N)) z)) (d • singularChainPush n (h.symm : C(N, M)) z') := by
    rw [← map_smul]
    simpa [Set.image_univ] using
      hd.singularChainPush_compl (f := (h.symm : C(N, M))) h.symm.injective
  have hid : singularChainPush n (h.symm : C(N, M)) (singularChainPush n (h : C(M, N)) z) = z := by
    rw [← singularChainPush_comp, Homeomorph.symm_comp_toContinuousMap]
    have hid : singularSimplexMap n (ContinuousMap.id M) = id :=
      funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, hid, Finsupp.mapDomain_id]
  rw [hid] at hpush
  rw [compl_univ] at hd'
  have hdd := ((hpush.trans (hd'.zsmul d)).mono (empty_subset {x₀}ᶜ)).sub_zero
  refine ⟨d, Int.eq_one_or_neg_one_of_mul_eq_one (v := d') ?_, by rwa [compl_univ] at hd,
    fun x k hk => ?_⟩
  · have e : d • d' • z - z = (d * d' - 1) • z := by rw [sub_smul, one_smul, mul_smul]
    rw [e] at hdd
    have := hO.eq_zero_of_homologousRel_zsmul hn (hz.2 x₀ trivial) hdd
    omega
  · rw [compl_univ] at hd
    have h1 := (hk.symm.trans (hd.mono (empty_subset _))).sub_zero
    rw [← sub_smul] at h1
    have := hO'.eq_zero_of_homologousRel_zsmul hn (hz'.2 (h x) trivial) h1
    omega

end LowDimensionalTopology.BoundarySign
