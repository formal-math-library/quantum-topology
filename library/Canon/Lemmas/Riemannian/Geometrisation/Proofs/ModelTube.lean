/-
A tube in a non-negatively curved model with infinite cyclic fundamental group.
-/
import Canon.Bridge.Proofs.Manifold3.CoreExterior.Irreducible
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.NonnegFundamentalGroup
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.AxisComplement
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.AxisCurve
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.AxisKnot
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CyclicSplitting
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.ModelGroup
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.PlaneFactor
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# A tube in a model with infinite cyclic group

A complete non-compact non-negatively curved three-manifold with infinite cyclic fundamental
group, whose compact pieces embed smoothly in a closed oriented manifold, has a tube whose core
generates the group, whose complement is connected and whose exterior has a finitely generated
fundamental group with an abelian subgroup of finite index (`Geometrisation.exists_tube_of_cyclic_model`).  The universal cover is
a line times a plane and the tube is about the projection of a smooth axis.
-/

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff
open Canon (SolidTorus IsTube tubeCore knotExterior)
open Manifold3.CoreExterior (coreLoop)

namespace Geometrisation

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The transformations over a smooth map with injective differentials are smooth. -/
theorem contMDiff_of_comp_eq_localDiffeomorph {Y H : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace H]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
    [IsManifold (𝓡 3) ∞ H] {q : Y → H} (hq : ContMDiff (𝓡 3) (𝓡 3) ∞ q)
    (hqd : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) q y)) {k : Y → Y} (hk : Continuous k)
    (hqk : ∀ y, q (k y) = q y) : ContMDiff (𝓡 3) (𝓡 3) ∞ k := fun y => by
  obtain ⟨Φ, hΦ, hΦq⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun z => hq z)
    (⟨hqd (k y), (LinearMap.injective_iff_surjective
      (f := (show (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) from mfderiv (𝓡 3)
        (𝓡 3) q (k y)).toLinearMap)).1 (hqd (k y))⟩)
  have hev : ∀ᶠ z in 𝓝 y, k z = Φ.symm (q z) := by
    filter_upwards [hk.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)] with z hz
    rw [← hqk z, hΦq hz]
    exact (Φ.left_inv hz).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ?_)).comp y (hq y)
  rw [← hqk y, hΦq hΦ]
  exact Φ.map_source hΦ

/-- **The tube of a model with infinite cyclic group.** -/
theorem exists_tube_of_cyclic_model {H : Type} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
    [NoncompactSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x))
    (hg : IsComplete g)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) H, ∀ y ∈ e.target, ∀ u v : EuclideanSpace ℝ (Fin 3),
      LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    (x : H) [IsCyclic (FundamentalGroup H x)] [Infinite (FundamentalGroup H x)]
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (hemb : ∀ K : Set H, IsCompact K → ∃ e : OpenPartialHomeomorph H M, K ⊆ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    ∃ (τ : SolidTorus → H) (hτ : IsTube τ),
      Surjective (FundamentalGroup.map (coreLoop hτ) 1) ∧ IsPathConnected (tubeCore τ)ᶜ ∧
      ∀ z : knotExterior τ, Group.FG (FundamentalGroup (knotExterior τ) z) ∧
        ∃ A : Subgroup (FundamentalGroup (knotExterior τ) z), A.FiniteIndex ∧
          ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  obtain ⟨Y, _, _, _, h, q, _, _, hqs, hq, _, hh, hd⟩ := exists_simplyConnected_cover_metric g hg
  have hY := isNonnegCurved_of_sectionalCurvature_nonneg h hd fun e he z hz u v huv =>
    le_sectionalCurvature_comap hqs hh hK he hz huv
  obtain ⟨y₀, hy₀⟩ := hq.surjective x
  let φ : FundamentalGroup H x ≃* Port.deckTransformations q :=
    (hq.fundamentalGroupEquiv ⟨y₀, hy₀⟩).trans (MulEquiv.inv' _).symm
  have : IsCyclic (Port.deckTransformations q) := φ.isCyclic.1 inferInstance
  have : Infinite (Port.deckTransformations q) := Infinite.of_injective _ φ.injective
  obtain ⟨b, P, hbo, hbP, hP, hsq, hsurj, heq, hne⟩ :=
    _root_.LocalModels.exists_splitting_translated hY y₀
      (_root_.LocalModels.finite_setOf_dist_smul_le hq y₀)
  have hqd : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) q y) := fun y => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne'
    have := h.pos y v hne'
    rw [hh, hv, map_zero] at this
    exact (lt_irrefl 0) this
  have hsmooth : ∀ k : Port.deckTransformations q,
      ContMDiff (𝓡 3) (𝓡 3) ∞ (k • · : Y → Y) := fun k =>
    contMDiff_of_comp_eq_localDiffeomorph hqs hqd (hq.continuous_const_smul k)
      fun y => hq.map_smul k
  obtain ⟨a, c, ha, hc, hbc, hper, hinv⟩ :=
    _root_.LocalModels.exists_smooth_axis h hd hsq hsurj hbo heq hne hsmooth
  obtain ⟨k, hk⟩ := hper 0
  have hka : b (k • y₀) ≠ 0 := fun h0 => ha.ne' (by
    have := congrArg b hk
    rwa [heq, hbc, hbc, zero_add, zero_add, h0] at this)
  have hnc : ¬ IsCompact {y | b y = 0} := not_isCompact_zero_of_translated hqs.continuous
    hq.surjective (fun k y => hq.map_smul k) hbP hP hsq hsurj heq hka
  obtain ⟨Θ, hΘ⟩ := _root_.LocalModels.exists_homeomorph_real_prod_complex h hd
    finrank_euclideanSpace_fin hbP hP hsq hsurj hnc
  obtain ⟨κ, hκ, hκper, hκd, hκinj, hrange, hgen⟩ := _root_.LocalModels.exists_knot_of_axis hq hqs
    hqd (contMDiff_of_splitting h hd hsq hsurj) ha hc hbc hper hinv
  obtain ⟨e, hKe, he, he'⟩ := hemb (range κ)
    (hκper.compact_of_continuous (by positivity) hκ.continuous)
  obtain ⟨f, hf, -, hfκ⟩ := _root_.LocalModels.exists_tube_of_partialDiffeomorph o e he he' hκ
    hκper hκd hκinj e.open_source subset_rfl hKe
  let τ : SolidTorus → H := fun r => f (r.1, r.2)
  have hτ : IsTube τ := ⟨f, hf, fun _ => rfl⟩
  have hcore : ∀ t, coreLoop hτ (Circle.exp t) = κ t := hfκ
  have htc : tubeCore τ = q '' range c := by
    rw [← hrange]
    exact Subset.antisymm
      (range_subset_iff.2 fun z => ⟨Complex.arg (z : ℂ), by
        rw [← hcore, Circle.exp_arg]; rfl⟩)
      (range_subset_iff.2 fun t => ⟨Circle.exp t, hcore t⟩)
  refine ⟨τ, hτ, fun α => ?_, ?_, fun z => ?_⟩
  · have h1 : coreLoop hτ 1 = κ 0 := by rw [← hcore, Circle.exp_zero]
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective α
    obtain ⟨n, r, hr, hlr⟩ := hgen (l.cast h1.symm h1.symm)
    let w : Path (1 : Circle) 1 :=
      { toFun := fun t => Circle.exp (2 * Real.pi * n * (t : ℝ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by
          simp only [Set.Icc.coe_one, mul_one]
          rw [mul_comm]
          exact Circle.exp_eq_one.2 ⟨n, rfl⟩ }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w), ?_⟩
    refine Path.Homotopic.Quotient.eq.2 ?_
    show (w.map (coreLoop hτ).continuous).Homotopic l
    rw [show w.map (coreLoop hτ).continuous = r.cast h1 h1 from Path.ext (funext fun t =>
      (hcore _).trans (hr t).symm)]
    exact (hlr.symm).map (ContinuousMap.id H)
  · have hlev : ∀ t, (Θ (c t)).1 = t := fun t => (hΘ _).trans (hbc t)
    have himage : (fun u : ℝ × ℂ => q (Θ.symm (u.1, u.2 + (Θ (c u.1)).2))) ''
        (univ ×ˢ {(0 : ℂ)}ᶜ) = (tubeCore τ)ᶜ := by
      rw [htc]
      refine Subset.antisymm ?_ fun z hz => ?_
      · rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, ht⟩
        obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 ht.symm
        obtain ⟨n, hn⟩ := hinv k t
        have := congrArg Θ (hn.symm.trans hk)
        rw [Θ.apply_symm_apply] at this
        obtain rfl : t + n * a = s := (hlev _).symm.trans (congrArg Prod.fst this)
        exact hw (show w = 0 by simpa using congrArg Prod.snd this)
      · obtain ⟨y, rfl⟩ := hq.surjective z
        refine ⟨((Θ y).1, (Θ y).2 - (Θ (c (Θ y).1)).2), ⟨mem_univ _, fun h0 => hz
          ⟨c (Θ y).1, mem_range_self _, congrArg q (Θ.injective (Prod.ext (hlev _)
            (sub_eq_zero.1 h0).symm))⟩⟩, by simp⟩
    rw [← himage]
    exact (isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) 0)).image (hqs.continuous.comp
        (Θ.symm.continuous.comp (continuous_fst.prodMk (continuous_snd.add
          ((Θ.continuous.comp (hc.continuous.comp continuous_fst)).snd)))))
  · have hcl := hτ.bijective_map_knotExteriorToCompl z
    let Ψ : FundamentalGroup (knotExterior τ) z →*
        FundamentalGroup ↥(q '' range c)ᶜ (Homeomorph.setCongr (congrArg compl htc)
          (Canon.knotExteriorToCompl τ z)) :=
      (FundamentalGroup.map (Homeomorph.setCongr (congrArg compl htc) :
        C(↥(tubeCore τ)ᶜ, ↥(q '' range c)ᶜ)) _).comp
          (FundamentalGroup.map (Canon.knotExteriorToCompl τ) z)
    have hΨ : Bijective Ψ := (FundamentalGroup.map_homeomorph_bijective _ _).comp hcl
    obtain ⟨hfg, A, hA, hAc⟩ := _root_.LocalModels.exists_abelian_finiteIndex_compl_axis hq Θ
      hc.continuous (fun t => (hΘ _).trans (hbc t))
      (fun k t => by obtain ⟨n, hn⟩ := hinv k t; exact hn ▸ mem_range_self _)
      (Homeomorph.setCongr (congrArg compl htc) (Canon.knotExteriorToCompl τ z))
    let ψ := MulEquiv.ofBijective Ψ hΨ
    exact ⟨Group.fg_of_surjective (hG := hfg) (f := ψ.symm.toMonoidHom) ψ.symm.surjective,
      A.comap Ψ, ⟨by rw [Subgroup.index_comap_of_surjective _ hΨ.2]; exact hA.index_ne_zero⟩,
      fun u hu v hv => hΨ.1 (by rw [map_mul, map_mul]; exact hAc _ hu _ hv)⟩

end Geometrisation
