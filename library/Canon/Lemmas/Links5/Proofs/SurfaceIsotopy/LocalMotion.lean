/-
Local families of maps that follow a moving patch in a manifold with boundary.
-/
import Canon.Lemmas.TangleGeneral.SmoothGraph
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Local families of maps that follow a moving patch

A patch of a submanifold, such as a piece of a curve or of a surface, moves in a manifold with
boundary.  Near a point of the patch, at which it is not singular, there is a smooth family of maps
of the manifold that moves the points of the patch as they go, and a smooth map that gives their
parameters.  This also holds at a boundary point of the patch that stays in the boundary of the
manifold, if the patch is transverse to the boundary there.

## Main results

* `Links5.exists_localMotion_patch`: the local family.
* `Links5.exists_localMotion`: the local family that follows a curve on a surface.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

/-- A patch `C` with parameters in the vector space `P` moves in a chart of a manifold with
boundary.  Near a point at which the linear map `ℓ` tells the tangent vectors of the patch apart, a
smooth family `g` of maps of the manifold moves the points of the patch, and a smooth map `τ` gives
their parameters.  On the boundary `ℓ` is to determine the distance from it, and each point of the
patch is to stay on its side of the boundary. -/
theorem exists_localMotion_patch {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {x₀ : M} {C : ℝ × P → EuclideanSpace ℝ (Fin n)} {O : Set (ℝ × P)}
    (hO : IsOpen O) (hC : ContDiffOn ℝ ∞ C O) {q₀ : ℝ × P} (h₀ : q₀ ∈ O)
    (hx : C q₀ = extChartAt (𝓡∂ n) x₀ x₀) (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] P)
    (hℓ : ∀ v, ℓ (fderiv ℝ C q₀ (0, v)) = 0 → v = 0)
    (hR : range (𝓡∂ n) ∈ 𝓝 (C q₀) ∨
      (∀ y, ℓ y = 0 → y 0 = 0) ∧ ∀ q ∈ O, ∀ q' ∈ O, q.2 = q'.2 → 0 ≤ C q 0 → 0 ≤ C q' 0) :
    ∃ (g : ℝ → ℝ → M → M) (τ : ℝ × M → P), ∃ V ∈ 𝓝 q₀, ∀ᶠ q : ℝ × M in 𝓝 (q₀.1, x₀),
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) (𝓡∂ n) ∞
        (fun p : (ℝ × ℝ) × M => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧
      g q.1 0 q.2 = q.2 ∧ ContMDiffAt (𝓘(ℝ).prod (𝓡∂ n)) 𝓘(ℝ, P) ∞ τ q ∧
      ∀ t, (q.1, t) ∈ V → C (q.1, t) = extChartAt (𝓡∂ n) x₀ q.2 → τ q = t ∧
        ∀ᶠ v in 𝓝 0, (extChartAt (𝓡∂ n) x₀).symm (C (q.1 + v, t)) = g q.1 v q.2 := by
  set φ := extChartAt (𝓡∂ n) x₀ with hφ
  have hCd : ∀ q ∈ O, ContDiffAt ℝ ∞ C q := fun q hq => hC.contDiffAt (hO.mem_nhds hq)
  -- the parameter as a function of the time and the value of `ℓ`
  have hbij : Function.Bijective (fderiv ℝ (fun q : ℝ × P => (q.1, ℓ (C q))) q₀) := by
    have hd : fderiv ℝ (fun q : ℝ × P => (q.1, ℓ (C q))) q₀ =
        (ContinuousLinearMap.fst ℝ ℝ P).prod (ℓ.comp (fderiv ℝ C q₀)) :=
      (hasFDerivAt_fst.prodMk (ℓ.hasFDerivAt.comp q₀
        ((hCd q₀ h₀).differentiableAt (by simp)).hasFDerivAt)).fderiv
    have hinj : Function.Injective (fderiv ℝ (fun q : ℝ × P => (q.1, ℓ (C q))) q₀) := by
      rw [hd]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v.1 = 0 := congrArg Prod.fst hv
      have h2 : ℓ (fderiv ℝ C q₀ v) = 0 := congrArg Prod.snd hv
      have h3 : v = (0, v.2) := Prod.ext h1 rfl
      rw [h3] at h2
      exact Prod.ext h1 (hℓ _ h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := (fderiv ℝ _ q₀).toLinearMap).1 hinj⟩
  obtain ⟨V, W, h, hV, hqV, hVO, hW, hqW, hh, hleft, hright⟩ :=
    TangleGeneral.exists_smoothLocalInverse hO (contDiff_fst.contDiffOn.prodMk
      (ℓ.contDiff.comp_contDiffOn hC)) h₀ hbij
  have hfst : ∀ w ∈ W, (h w).1 = w.1 := fun w hw => (Prod.ext_iff.1 (hright w hw).2).1
  have hsnd : ∀ w ∈ W, ℓ (C (h w)) = w.2 := fun w hw => (Prod.ext_iff.1 (hright w hw).2).2
  -- the motion in the chart
  set m : (ℝ × ℝ) × M → EuclideanSpace ℝ (Fin n) := fun p =>
    φ p.2 + C (p.1.1 + p.1.2, (h (p.1.1, ℓ (φ p.2))).2) - C (h (p.1.1, ℓ (φ p.2))) with hm
  have hh₀ : h (q₀.1, ℓ (φ x₀)) = q₀ := by
    rw [← hx]
    exact (hleft q₀ hqV).2
  have hW₀ : (q₀.1, ℓ (φ x₀)) ∈ W := by
    rw [← hx]
    exact hqW
  -- it is smooth where it is defined
  have hw : ∀ p : (ℝ × ℝ) × M, p.2 ∈ φ.source →
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) 𝓘(ℝ, ℝ × P) ∞
        (fun p : (ℝ × ℝ) × M => (p.1.1, ℓ (φ p.2))) p := fun p hp =>
    (contMDiff_fst.comp contMDiff_fst).contMDiffAt.prodMk_space
      (ℓ.contDiff.contMDiff.contMDiffAt.comp p
        ((contMDiffAt_extChartAt' (by simpa [hφ] using hp)).comp p contMDiffAt_snd))
  have hhw : ∀ p : (ℝ × ℝ) × M, p.2 ∈ φ.source → (p.1.1, ℓ (φ p.2)) ∈ W →
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) 𝓘(ℝ, ℝ × P) ∞
        (fun p : (ℝ × ℝ) × M => h (p.1.1, ℓ (φ p.2))) p := fun p hp hpW =>
    (hh.contDiffAt (hW.mem_nhds hpW)).contMDiffAt.comp p (hw p hp)
  have hmv : ∀ p : (ℝ × ℝ) × M, p.2 ∈ φ.source → (p.1.1, ℓ (φ p.2)) ∈ W →
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) 𝓘(ℝ, ℝ × P) ∞
        (fun p : (ℝ × ℝ) × M => (p.1.1 + p.1.2, (h (p.1.1, ℓ (φ p.2))).2)) p := fun p hp hpW =>
    ((contDiff_fst.add contDiff_snd).contMDiff.comp ((contMDiff_fst.comp
      contMDiff_fst).prodMk_space (contMDiff_snd.comp contMDiff_fst))).contMDiffAt.prodMk_space
        (contDiff_snd.contMDiff.contMDiffAt.comp p (hhw p hp hpW))
  have hms : ∀ p : (ℝ × ℝ) × M, p.2 ∈ φ.source → (p.1.1, ℓ (φ p.2)) ∈ W →
      (p.1.1 + p.1.2, (h (p.1.1, ℓ (φ p.2))).2) ∈ O →
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ m p :=
    fun p hp hpW hpO =>
      (((contMDiffAt_extChartAt' (by simpa [hφ] using hp)).comp p contMDiffAt_snd).add
        ((hCd _ hpO).contMDiffAt.comp p (hmv p hp hpW))).sub
        ((hCd _ (hVO (hright _ hpW).1)).contMDiffAt.comp p (hhw p hp hpW))
  have hs₀ : x₀ ∈ φ.source := mem_extChartAt_source x₀
  have hm₀ : m ((q₀.1, 0), x₀) = φ x₀ := by simp [hm, hh₀]
  have key : ∀ᶠ p in 𝓝 ((q₀.1, (0 : ℝ)), x₀), p.2 ∈ φ.source ∧ (p.1.1, ℓ (φ p.2)) ∈ W ∧
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ m p ∧
        m p ∈ φ.target := by
    have hpO₀ : (q₀.1 + 0, (h (q₀.1, ℓ (φ x₀))).2) ∈ O := by simpa [hh₀] using h₀
    have hmc := (hms ((q₀.1, 0), x₀) hs₀ hW₀ hpO₀).continuousAt
    have hmt : Tendsto m (𝓝 ((q₀.1, (0 : ℝ)), x₀)) (𝓝 (φ x₀)) := by
      have := hmc.tendsto
      rwa [hm₀] at this
    have hmr : ∀ᶠ p in 𝓝 ((q₀.1, (0 : ℝ)), x₀), p.2 ∈ φ.source → (p.1.1, ℓ (φ p.2)) ∈ W →
        (p.1.1 + p.1.2, (h (p.1.1, ℓ (φ p.2))).2) ∈ O → m p ∈ range (𝓡∂ n) := by
      rcases hR with hR | ⟨hR0, hR⟩
      · exact (hmt.eventually (hx ▸ hR)).mono fun p hp _ _ _ => hp
      · refine Eventually.of_forall fun p hp hpW hpO => ?_
        have h1 : (φ p.2 - C (h (p.1.1, ℓ (φ p.2)))) 0 = 0 :=
          hR0 _ (by rw [map_sub, hsnd _ hpW, sub_self])
        have h2 : φ p.2 ∈ range (𝓡∂ n) :=
          extChartAt_target_subset_range x₀ (φ.map_source hp)
        rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] at h2 ⊢
        rw [PiLp.sub_apply, sub_eq_zero] at h1
        have h3 := hR _ (hVO (hright _ hpW).1) _ hpO rfl (h1 ▸ h2)
        simpa only [hm, PiLp.sub_apply, PiLp.add_apply, h1, add_sub_cancel_left] using h3
    filter_upwards [continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ n) x₀),
      (hw ((q₀.1, 0), x₀) hs₀).continuousAt.eventually (hW.mem_nhds hW₀),
      (hmv ((q₀.1, 0), x₀) hs₀ hW₀).continuousAt.eventually (hO.mem_nhds hpO₀), hmr,
      hmt.eventually (mem_nhdsWithin_iff_eventually.1 (extChartAt_target_mem_nhdsWithin x₀))]
      with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, hms p h1 h2 h3, h5 (h4 h1 h2 h3)⟩
  refine ⟨fun s v x => φ.symm (m ((s, v), x)), fun q => (h (q.1, ℓ (φ q.2))).2, V,
    hV.mem_nhds hqV, ?_⟩
  have hι : Tendsto (fun q : ℝ × M => ((q.1, (0 : ℝ)), q.2)) (𝓝 (q₀.1, x₀))
      (𝓝 ((q₀.1, 0), x₀)) :=
    Continuous.tendsto (f := fun q : ℝ × M => ((q.1, (0 : ℝ)), q.2)) (by fun_prop) _
  filter_upwards [hι.eventually key.eventually_nhds] with q hq
  obtain ⟨hqs, hqW, hqm, hqt⟩ := hq.self_of_nhds
  refine ⟨?_, ?_, ?_, fun t ht hCt => ?_⟩
  · exact ((contMDiffOn_extChartAt_symm x₀ _ hqt).comp _ hqm.contMDiffWithinAt
      fun p hp => hp).contMDiffAt (hq.mono fun p hp => hp.2.2.2)
  · have h1 : h (q.1, ℓ (φ q.2)) = (q.1, (h (q.1, ℓ (φ q.2))).2) := Prod.ext (hfst _ hqW) rfl
    refine (congrArg φ.symm ?_).trans (φ.left_inv hqs)
    simp only [hm, add_zero, ← h1, add_sub_cancel_right]
  · exact contDiff_snd.contMDiff.contMDiffAt.comp q (ContMDiffAt.comp q
      (g := fun p : (ℝ × ℝ) × M => h (p.1.1, ℓ (φ p.2))) (f := fun q : ℝ × M => ((q.1, 0), q.2))
      (hhw _ hqs hqW) ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd).contMDiffAt)
  · have h1 : h (q.1, ℓ (φ q.2)) = (q.1, t) := by
      rw [← hCt]
      exact (hleft _ ht).2
    refine ⟨congrArg Prod.snd h1, Eventually.of_forall fun v => congrArg φ.symm ?_⟩
    simp only [hm, h1, hCt]
    abel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A curve `C` moves in a chart of a surface.  Near a point at which a coordinate `ℓ` increases or
decreases along the curve, a smooth family `g` of maps of the surface moves the points of the curve,
and a smooth function `τ` gives their parameters.  On the boundary `ℓ` is to be the distance from
it, and the curve is to start there at all times. -/
theorem exists_localMotion {x₀ : F} {C : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hC : ContDiffOn ℝ ∞ C O) {q₀ : ℝ × ℝ} (h₀ : q₀ ∈ O)
    (hx : C q₀ = extChartAt (𝓡∂ 2) x₀ x₀) (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hℓ : ℓ (fderiv ℝ C q₀ (0, 1)) ≠ 0)
    (hR : range (𝓡∂ 2) ∈ 𝓝 (C q₀) ∨
      (∀ y, ℓ y = y 0) ∧ ∀ q ∈ O, 0 ≤ ℓ (C q) ↔ q₀.2 ≤ q.2) :
    ∃ (g : ℝ → ℝ → F → F) (τ : ℝ × F → ℝ), ∃ V ∈ 𝓝 q₀, ∀ᶠ q : ℝ × F in 𝓝 (q₀.1, x₀),
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : (ℝ × ℝ) × F => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧
      g q.1 0 q.2 = q.2 ∧ ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞ τ q ∧
      ∀ t, (q.1, t) ∈ V → C (q.1, t) = extChartAt (𝓡∂ 2) x₀ q.2 → τ q = t ∧
        ∀ᶠ v in 𝓝 0, (extChartAt (𝓡∂ 2) x₀).symm (C (q.1 + v, t)) = g q.1 v q.2 := by
  refine exists_localMotion_patch hO hC h₀ hx ℓ (fun v hv => ?_) (hR.imp_right fun h =>
    ⟨fun y hy => (h.1 y).symm.trans hy, fun q hq q' hq' e h0 => ?_⟩)
  · have h1 : ((0, v) : ℝ × ℝ) = v • (0, 1) := by simp
    rw [h1, map_smul, map_smul, smul_eq_mul] at hv
    exact (mul_eq_zero.1 hv).resolve_right hℓ
  · rw [← h.1] at h0 ⊢
    exact (h.2 q' hq').2 (e ▸ (h.2 q hq).1 h0)

end Links5
