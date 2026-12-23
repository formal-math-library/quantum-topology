/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Canon.Lemmas.Skein.Wall.CoreCrossing
import Canon.Lemmas.Skein.Wall.Straighten

/-!
# The straightening of a wall crossing of a band

Where the core of a band of a boundary tangle crosses the wall transversally, the points of the
band over the wall form a curve across the band, the *trace* of the wall.  Read in a wall chart,
the band is a piece of surface in `ℝ³` which crosses the plane `x = 0`, and the straightening of
the trace in `ℝ³` (`Skein.KRel.exists_wallStraightening`) is implanted in the thickened surface:
an interior diffeotopy supported near the crossing point, which preserves the set of the points
over the wall and makes the trace a vertical segment.

## Main results

* `Skein.IsTangleParam.contMDiffOn_elim`, `Skein.IsTangleParam.injective_mfderiv_elim`: a band
  of a parametrisation of a boundary tangle is smooth, with injective differential along the
  core, at the interior parameters.
* `Skein.KRel.IsWallChart.fst_mem_wall_iff`: in a wall chart the points over the wall are the
  points of the plane `x = 0`.
* `Skein.KRel.IsWallChart.exists_straightening`: the straightening of a wall crossing of a
  band.
* `Skein.KRel.IsWallChart.exists_straightening_small`: the same on an arbitrarily small box,
  which the band carries into the given neighbourhood of the crossing point.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A band of a parametrisation of a boundary tangle is smooth on the open set of the parameters
whose lengthwise variable is interior and whose transverse variable lies strictly between `-1`
and `1`. -/
theorem IsTangleParam.contMDiffOn_elim (hp : IsTangleParam I X c a) (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k)
      (interior (KRel.coreDom (n := n) (m := m) k) ×ˢ Ioo (-1 : ℝ) 1) := by
  rcases k with i | j
  · exact (hp.1.1.1 i).contMDiffOn
  · exact (hp.1.2.1 j).mono (prod_mono interior_subset Ioo_subset_Icc_self)

/-- The differential of a band of a parametrisation of a boundary tangle is injective at the
interior parameters of its core. -/
theorem IsTangleParam.injective_mfderiv_elim (hp : IsTangleParam I X c a) {k : Fin n ⊕ Fin m}
    {s : ℝ} (hs : s ∈ interior (KRel.coreDom (n := n) (m := m) k)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (s, 0)) := by
  rcases k with i | j
  · exact hp.1.1.2.2.1 i s 0 (by simp)
  · have hs' : s ∈ Ioo (0 : ℝ) 1 := by simpa using hs
    have hmem : ((s, 0) : ℝ × ℝ) ∈ bandRect := ⟨Ioo_subset_Icc_self hs', by norm_num⟩
    have hnhds : bandRect ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hs'.1 hs'.2) (Icc_mem_nhds (by norm_num) (by norm_num))
    have h := hp.1.2.2.1 j (s, 0) hmem
    rwa [mfderivWithin_of_mem_nhds hnhds] at h

namespace KRel

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- In a wall chart the points over the wall are the points of the plane `x = 0`. -/
theorem IsWallChart.fst_mem_wall_iff (hψ : IsWallChart o W e ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    (ψ q).1 ∈ W ↔ q 0 = 0 := by
  rw [hψ.mem_wall_iff _ (hψ.isFibreChart.proj_mem_source q), hψ.isFibreChart.chart_proj,
    Reidemeister.shadowL_apply_zero]

/-- **Straightening of a wall crossing of a band.**  Let the core of the component `k` of a
parametrisation of a boundary tangle cross the wall transversally at the interior parameter
`s₀`, over a wall chart, and let `N` be a neighbourhood of the crossing point `x`.  Then on a
box about `(s₀, 0)` the parameters of the band whose points lie over the wall form the graph
`s = τ t` of a smooth function, and there is an interior diffeotopy `Θ` of the thickened
surface, supported in `N`, fixing `x`, which carries points over the wall to points over the
wall and the others to the others, and whose end carries the trace `t ↦ b (τ t, t)`,
`|t| ≤ t₀`, into the vertical line through `x`, upwards; the lengthwise curves of the band
still cross the wall transversally there. -/
theorem IsWallChart.exists_straightening [T2Space S] (hψ : IsWallChart o W e ψ)
    (hp : IsTangleParam I X c a) {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (hs₀ : s₀ ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core c a k s₀).1 ∈ e.source) (hwall : e (core c a k s₀).1 0 = 0)
    (htr : deriv (fun s => e (core c a k s).1 0) s₀ ≠ 0) {N : Set (S × ℝ)}
    (hN : N ∈ 𝓝 (core c a k s₀)) :
    ∃ (Θ : ℝ → S × ℝ → S × ℝ) (τ : ℝ → ℝ) (δ₀ t₀ : ℝ), 0 < δ₀ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Θ ∧ (∀ u y, y ∉ N → Θ u y = y) ∧
      (∀ u y, (Θ u y).1 ∈ W ↔ y.1 ∈ W) ∧ (∀ u, Θ u (core c a k s₀) = core c a k s₀) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = s₀ ∧
      Icc (s₀ - δ₀) (s₀ + δ₀) ⊆ interior (coreDom (n := n) (m := m) k) ∧
      (∀ t ∈ Icc (-t₀) t₀, τ t ∈ Ioo (s₀ - δ₀) (s₀ + δ₀)) ∧
      (∀ s ∈ Icc (s₀ - δ₀) (s₀ + δ₀), ∀ t ∈ Icc (-t₀) t₀,
        ((Sum.elim c a k (s, t)).1 ∈ W ↔ s = τ t)) ∧
      (∀ t ∈ Icc (-t₀) t₀, (Θ 1 (Sum.elim c a k (τ t, t))).1 = (core c a k s₀).1 ∧
        IsTransverseAtB I W (fun s => (Θ 1 (Sum.elim c a k (s, t))).1) (τ t)) ∧
      StrictMonoOn (fun t => (Θ 1 (Sum.elim c a k (τ t, t))).2) (Icc (-t₀) t₀) := by
  -- the band, read in the wall chart on an open set of parameters about `(s₀, 0)`
  set b : ℝ × ℝ → S × ℝ := Sum.elim c a k with hb
  have hcore : ∀ s, core c a k s = b (s, 0) := fun s => by cases k <;> rfl
  set Ω : Set (ℝ × ℝ) := interior (coreDom (n := n) (m := m) k) ×ˢ Ioo (-1 : ℝ) 1 with hΩ
  have hΩo : IsOpen Ω := isOpen_interior.prod isOpen_Ioo
  have hbΩ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b Ω := hp.contMDiffOn_elim k
  set U : Set (ℝ × ℝ) := Ω ∩ b ⁻¹' range ψ with hU
  have hUo : IsOpen U :=
    hbΩ.continuousOn.isOpen_inter_preimage hΩo hψ.isFibreChart.isOpen_range
  have hxr : b (s₀, 0) ∈ range ψ := by
    rw [← hcore]
    exact hψ.mem_range_iff.2 hsrc
  have hs₀U : (s₀, (0 : ℝ)) ∈ U := ⟨⟨hs₀, by norm_num⟩, hxr⟩
  set β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => Fibred.fibreInv ψ (b p) with hβ
  have hψβ : ∀ p ∈ U, ψ (β p) = b p := fun p hp' => hψ.isFibreChart.apply_fibreInv hp'.2
  have hβU : ContDiffOn ℝ ∞ β U := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro p hp'
    exact ContMDiffAt.comp_contMDiffWithinAt (g := Fibred.fibreInv ψ) p
      (hψ.isFibreChart.contMDiffAt_fibreInv hp'.2) ((hbΩ p hp'.1).mono inter_subset_left)
  have hβd : ∀ p ∈ U, DifferentiableAt ℝ β p := fun p hp' =>
    (hβU.contDiffAt (hUo.mem_nhds hp')).differentiableAt (by simp)
  -- the derivative of the first coordinate along the band
  have hderiv : ∀ p ∈ U, HasDerivAt (fun s => β (s, p.2) 0) (fderiv ℝ β p (1, 0) 0) p.1 := by
    intro p hp'
    have h1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h2 : HasDerivAt (β ∘ fun s : ℝ => (s, p.2)) (fderiv ℝ β p (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt p.1
        (show HasFDerivAt β (fderiv ℝ β p) ((fun s : ℝ => (s, p.2)) p.1) from
          (hβd p hp').hasFDerivAt) h1
    exact (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt p.1 h2
  -- the hypotheses of the straightening in `ℝ³`
  have himm : Injective (fderiv ℝ β (s₀, 0)) := by
    have h1 : b =ᶠ[𝓝 ((s₀, 0) : ℝ × ℝ)] ψ ∘ β := by
      filter_upwards [hUo.mem_nhds hs₀U] with p hp'
      exact (hψβ p hp').symm
    have h2 := hp.injective_mfderiv_elim hs₀
    rw [← hb, h1.mfderiv_eq, mfderiv_comp (s₀, 0)
      ((hψ.isFibreChart.contMDiff (β (s₀, 0))).mdifferentiableAt (by simp))
      (hβd _ hs₀U).mdifferentiableAt, mfderiv_eq_fderiv] at h2
    exact Injective.of_comp h2
  have h0 : β (s₀, 0) 0 = 0 := by
    have h1 := hψ.chart_fst_apply_zero (x := b (s₀, 0)) (by rw [← hcore]; exact hsrc)
    rw [hcore] at hwall
    exact h1 ▸ hwall
  have hd : fderiv ℝ β (s₀, 0) (1, 0) 0 ≠ 0 := by
    have h1 : (fun s => e (core c a k s).1 0) =ᶠ[𝓝 s₀] fun s => β (s, 0) 0 := by
      have hc : ContinuousAt (fun s : ℝ => (s, (0 : ℝ))) s₀ := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (hUo.mem_nhds hs₀U)] with s hs
      rw [hcore, hψ.chart_fst_apply_zero (hψ.mem_range_iff.1 hs.2)]
    rw [h1.deriv_eq] at htr
    rwa [(hderiv _ hs₀U).deriv] at htr
  -- a ball about the crossing point whose image lies in `N`
  have hN' : ψ ⁻¹' N ∈ 𝓝 (β (s₀, 0)) := by
    refine hψ.isFibreChart.contMDiff.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hψβ _ hs₀U, ← hcore]
    exact hN
  obtain ⟨ε, hε, hεN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN'
  obtain ⟨h, τ, δ₀, t₁, hδ₀, ht₁, hh, hτ, hτ0, hbox, hh0, hhid, hhx, hhz, hhbij, hhinv, hτmem,
    htrace, hvert, hmono⟩ := exists_wallStraightening hUo hβU hs₀U himm h0 hd hε
  -- the implanted diffeotopy
  have hinj : InjOn ψ univ := hψ.isFibreChart.injective.injOn
  set Θ : ℝ → S × ℝ → S × ℝ := fun u => Manifold.implantOn ψ univ fun z => h (u, z) with hΘ
  have hΘψ : ∀ u z, Θ u (ψ z) = ψ (h (u, z)) := fun u z =>
    Manifold.implantOn_apply hinj _ (mem_univ z)
  have hΘd : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Θ := by
    refine isInteriorDiffeotopy_implantOn isOpen_univ
      (fun z _ => hψ.isFibreChart.isLocalDiffeomorph z) hinj
      (isCompact_closedBall (β (s₀, 0)) ε) (subset_univ _) hh hhid (fun _ _ _ => mem_univ _) hh0
      (fun v _ => (hhbij v).injective) fun v _ z => ?_
    have hv : ContDiff ℝ ∞ fun z => h (v, z) := hh.comp (contDiff_const.prodMk contDiff_id)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hv.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    obtain ⟨A, hA⟩ := hhinv v z
    rw [← hA]
    exact A.bijective
  -- the box of parameters
  have hboxU : ∀ s ∈ Icc (s₀ - δ₀) (s₀ + δ₀), ∀ t ∈ Icc (-t₁) t₁, ((s, t) : ℝ × ℝ) ∈ U :=
    fun s hs t ht => hbox ⟨hs, ht⟩
  have hτU : ∀ t ∈ Icc (-t₁) t₁, ((τ t, t) : ℝ × ℝ) ∈ U := fun t ht =>
    hboxU _ (Ioo_subset_Icc_self (hτmem t ht)) t ht
  have hτ0' : ∀ t ∈ Icc (-t₁) t₁, β (τ t, t) 0 = 0 := fun t ht =>
    ((htrace _ (Ioo_subset_Icc_self (hτmem t ht)) t ht).1).2 rfl
  have hΘτ : ∀ t ∈ Icc (-t₁) t₁, Θ 1 (b (τ t, t)) = ψ (h (1, β (τ t, t))) := fun t ht => by
    rw [← hψβ _ (hτU t ht), hΘψ]
  have hsub : Icc (-(min t₁ 1)) (min t₁ 1) ⊆ Icc (-t₁) t₁ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨Θ, τ, δ₀, min t₁ 1, hδ₀, lt_min ht₁ one_pos, min_le_right _ _, hΘd, fun u y hy => ?_,
    fun u y => ?_, fun u => ?_, hτ, hτ0, fun s hs => ?_, fun t ht => hτmem t (hsub ht),
    fun s hs t ht => ?_, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · -- the support
    refine Manifold.implantOn_of_notMem_image hinj (hhid u) fun hy' => hy ?_
    obtain ⟨z, hz, rfl⟩ := hy'
    exact hεN hz
  · -- the points over the wall
    by_cases hy : y ∈ ψ '' univ
    · obtain ⟨z, -, rfl⟩ := hy
      rw [hΘψ, hψ.fst_mem_wall_iff, hψ.fst_mem_wall_iff, hhz]
    · rw [show Θ u y = y from Manifold.implantOn_of_notMem _ hy]
  · -- the crossing point
    rw [hcore, ← hψβ _ hs₀U, hΘψ, hhx]
  · -- the window of the lengthwise variable
    exact (hboxU s hs 0 ⟨by linarith, ht₁.le⟩).1.1
  · -- the trace
    rw [← hψβ _ (hboxU s hs t (hsub ht)), hψ.fst_mem_wall_iff]
    exact (htrace s hs t (hsub ht)).1
  · -- the trace is carried over the crossing point
    rw [hΘτ t (hsub ht), hcore, ← hψβ _ hs₀U, hψ.apply_eq, hψ.apply_eq, hhz,
      hτ0' t (hsub ht), hvert t (hsub ht), h0]
  · -- the lengthwise curves cross the wall transversally
    have hmem : ((τ t, t) : ℝ × ℝ) ∈ U := hτU t (hsub ht)
    have hγ : (Θ 1 (b (τ t, t))).1 ∈ e.source := by
      rw [hΘτ t (hsub ht)]
      exact hψ.isFibreChart.proj_mem_source _
    refine ⟨e.source, e.open_source.mem_nhds hγ, fun z => e z 0, hψ.contMDiffOn_chart_zero, ?_,
      fderiv ℝ β (τ t, t) (1, 0) 0,
      (htrace _ (Ioo_subset_Icc_self (hτmem t (hsub ht))) t (hsub ht)).2, ?_⟩
    · ext z
      exact ⟨fun hz => ⟨hz.2, (hψ.mem_wall_iff z hz.2).1 hz.1⟩,
        fun hz => ⟨(hψ.mem_wall_iff z hz.1).2 hz.2, hz.1⟩⟩
    · refine (hderiv _ hmem).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun s : ℝ => (s, t)) (τ t) := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (hUo.mem_nhds hmem)] with s hs
      change e (Θ 1 (b (s, t))).1 0 = β (s, t) 0
      rw [← hψβ _ hs, hΘψ, hψ.isFibreChart.chart_proj, Reidemeister.shadowL_apply_zero, hhz]
  · -- the heights along the trace
    refine (hmono.mono hsub).congr fun t ht => ?_
    change h (1, β (τ t, t)) 2 = (Θ 1 (b (τ t, t))).2
    rw [hΘτ t (hsub ht), hψ.height]

/-- **Straightening of a wall crossing of a band, on a small box.**  The straightening of
`Skein.KRel.IsWallChart.exists_straightening` exists on arbitrarily small boxes: for every
`η > 0` the half sides `δ₀`, `t₀` of the box may be taken at most `η`, and so small that the
band carries the box into the given neighbourhood `N` of the crossing point. -/
theorem IsWallChart.exists_straightening_small [T2Space S] (hψ : IsWallChart o W e ψ)
    (hp : IsTangleParam I X c a) {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (hs₀ : s₀ ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core c a k s₀).1 ∈ e.source) (hwall : e (core c a k s₀).1 0 = 0)
    (htr : deriv (fun s => e (core c a k s).1 0) s₀ ≠ 0) {N : Set (S × ℝ)}
    (hN : N ∈ 𝓝 (core c a k s₀)) {η : ℝ} (hη : 0 < η) :
    ∃ (Θ : ℝ → S × ℝ → S × ℝ) (τ : ℝ → ℝ) (δ₀ t₀ : ℝ), 0 < δ₀ ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      δ₀ ≤ η ∧ t₀ ≤ η ∧
      (∀ s ∈ Icc (s₀ - δ₀) (s₀ + δ₀), ∀ t ∈ Icc (-t₀) t₀, Sum.elim c a k (s, t) ∈ N) ∧
      IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Θ ∧ (∀ u y, y ∉ N → Θ u y = y) ∧
      (∀ u y, (Θ u y).1 ∈ W ↔ y.1 ∈ W) ∧ (∀ u, Θ u (core c a k s₀) = core c a k s₀) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = s₀ ∧
      Icc (s₀ - δ₀) (s₀ + δ₀) ⊆ interior (coreDom (n := n) (m := m) k) ∧
      (∀ t ∈ Icc (-t₀) t₀, τ t ∈ Ioo (s₀ - δ₀) (s₀ + δ₀)) ∧
      (∀ s ∈ Icc (s₀ - δ₀) (s₀ + δ₀), ∀ t ∈ Icc (-t₀) t₀,
        ((Sum.elim c a k (s, t)).1 ∈ W ↔ s = τ t)) ∧
      (∀ t ∈ Icc (-t₀) t₀, (Θ 1 (Sum.elim c a k (τ t, t))).1 = (core c a k s₀).1 ∧
        IsTransverseAtB I W (fun s => (Θ 1 (Sum.elim c a k (s, t))).1) (τ t)) ∧
      StrictMonoOn (fun t => (Θ 1 (Sum.elim c a k (τ t, t))).2) (Icc (-t₀) t₀) := by
  obtain ⟨Θ, τ, δ₀, t₀, hδ₀, ht₀, ht₀1, hΘ, hsupp, hW, hfix, hτ, hτ0, hbox, hτmem, hiff, hvert,
    hmono⟩ := hψ.exists_straightening hp hs₀ hsrc hwall htr hN
  -- the band carries a square about `(s₀, 0)` into `N`
  have hcore : core c a k s₀ = Sum.elim c a k (s₀, 0) := by cases k <;> rfl
  have hcont : ContinuousAt (Sum.elim c a k) (s₀, 0) :=
    ((hp.contMDiffOn_elim k).continuousOn.continuousAt
      ((isOpen_interior.prod isOpen_Ioo).mem_nhds ⟨hs₀, by norm_num⟩))
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (hcore ▸ hN))
  -- the trace function stays near `s₀` for small `t`
  set δ₁ : ℝ := min δ₀ (min η (r / 2)) with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min hδ₀ (lt_min hη (by positivity))
  have hδ₁δ₀ : δ₁ ≤ δ₀ := min_le_left _ _
  have hδ₁η : δ₁ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁r : δ₁ ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ, hρτ⟩ := Metric.continuousAt_iff.1 hτ.continuous.continuousAt δ₁ hδ₁pos
  set t₁ : ℝ := min t₀ (min η (min (r / 2) (ρ / 2))) with ht₁
  have ht₁pos : 0 < t₁ := lt_min ht₀ (lt_min hη (lt_min (by positivity) (by positivity)))
  have ht₁t₀ : t₁ ≤ t₀ := min_le_left _ _
  have ht₁η : t₁ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have ht₁r : t₁ ≤ r / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₁ρ : t₁ ≤ ρ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsubs : Icc (s₀ - δ₁) (s₀ + δ₁) ⊆ Icc (s₀ - δ₀) (s₀ + δ₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsubt : Icc (-t₁) t₁ ⊆ Icc (-t₀) t₀ := Icc_subset_Icc (by linarith) ht₁t₀
  refine ⟨Θ, τ, δ₁, t₁, hδ₁pos, ht₁pos, ht₁t₀.trans ht₀1, hδ₁η, ht₁η, fun s hs t ht => ?_, hΘ,
    hsupp, hW, hfix, hτ, hτ0, hsubs.trans hbox, fun t ht => ?_,
    fun s hs t ht => hiff s (hsubs hs) t (hsubt ht), fun t ht => hvert t (hsubt ht),
    hmono.mono hsubt⟩
  · refine hrN ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    refine max_lt ?_ ?_
    · rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    · rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  · have h1 : dist t 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have h2 := hρτ h1
    rw [hτ0, Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

end KRel

end Skein
