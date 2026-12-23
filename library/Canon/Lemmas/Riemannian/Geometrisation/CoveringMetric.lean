/-
Simply connected coverings of complete Riemannian manifolds.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Port.Manifold.LocalHomeomorphPullback
import Canon.Lemmas.Port.Topology.DeckGroup
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Toponogov

/-!
# Simply connected coverings of complete manifolds

The simply connected covering of a connected complete Riemannian manifold, with the pulled-back
metric, is a proper metric space in its Riemannian distance, and its deck transformations are
isometries.

## Main results

* `Riemannian.riemannianEDist_le_of_comap_le`: maps that do not stretch vectors do not increase
  distances.
* `Riemannian.IsComplete.of_isCoveringMap`: pullbacks along coverings are complete.
* `Riemannian.riemannianEDist_deckTransformation_le`: deck transformations are isometries.
* `Riemannian.exists_simplyConnected_cover_metric`: the covering.
-/

open Set Filter Bundle Function Manifold
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y] {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : Y => TangentSpace (𝓡 n) x))
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x))

/-- A map that does not stretch tangent vectors does not increase Riemannian distances. -/
theorem riemannianEDist_le_of_comap_le {f : Y → H} (hf : ContMDiff (𝓡 n) (𝓡 n) 1 f)
    (hle : ∀ x v, g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤
      h.inner x v v) (x y : Y) :
    (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
     riemannianEDist (𝓡 n) (f x) (f y)) ≤
      (letI : RiemannianBundle (fun x : Y => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
       riemannianEDist (𝓡 n) x y) := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Y => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hL
  have hσ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 (f ∘ γ) (Icc 0 1) := hf.comp_contMDiffOn hγ
  refine ((riemannianEDist_le_pathELength hσ (by simp [hγ0]) (by simp [hγ1]) zero_le_one).trans
    ?_).trans hlen.le
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have hd : mfderiv 𝓘(ℝ) (𝓡 n) (f ∘ γ) t =
      (mfderiv (𝓡 n) (𝓡 n) f (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡 n) γ t) :=
    mfderiv_comp t (hf.mdifferentiable one_ne_zero _)
      ((hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero)
  rw [enorm_tangentSpace_eq g, enorm_tangentSpace_eq h, hd]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hle _ _))

variable {q : Y → H}
  (hh : ∀ x v w, h.inner x v w =
    g.inner (q x) (mfderiv (𝓡 n) (𝓡 n) q x v) (mfderiv (𝓡 n) (𝓡 n) q x w))

include hh in
/-- The pullback of a complete metric along a covering map is complete. -/
theorem IsComplete.of_isCoveringMap [T2Space H] (hq : IsCoveringMap q)
    (hqd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ q) (hg : IsComplete g) : IsComplete h := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Y => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  have : LocallyCompactSpace H :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  have hq1 : ContMDiff (𝓡 n) (𝓡 n) 1 q := hqd.contMDiff.of_le (by simp)
  have hle := riemannianEDist_le_of_comap_le h g hq1 fun x v => (hh x v v).ge
  intro u hu
  obtain ⟨z, hz⟩ := hg (q ∘ u) fun ε hε => by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm k hk => (hle _ _).trans_lt (hN m hm k hk)⟩
  obtain ⟨hI, U, hzU, hU, hqU, Φ, hΦ⟩ := hq z
  obtain ⟨c, hc, hcU⟩ := setOfPred_riemannianEDist_lt_subset_nhds' (𝓡 n) (hU.mem_nhds hzU)
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r + ENNReal.ofReal r ≤ c := by
    obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    have : (0 : ℝ) < s := by exact_mod_cast hs0
    refine ⟨s / 2, by positivity, ?_⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]
    exact hs.le
  obtain ⟨N₁, hN₁⟩ := hu r hr
  obtain ⟨N₂, hN₂⟩ := hz r hr
  set N := max N₁ N₂
  have hmemU : ∀ m ≥ N, q (u m) ∈ U := fun m hm => hcU
    ((Manifold.riemannianEDist_comm.trans_lt (hN₂ m (le_trans (le_max_right _ _) hm))).trans_le
      (le_self_add.trans hrc))
  -- the sheet does not change along the sequence
  have hsheet : ∀ m (hm : N ≤ m),
      (Φ ⟨u m, hmemU m hm⟩).2 = (Φ ⟨u N, hmemU N le_rfl⟩).2 := by
    intro m hm
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt
      (hN₁ N (le_max_left _ _) m (le_trans (le_max_left _ _) hm))
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, q (γ t) ∈ U := fun t ht => hcU (by
      refine lt_of_le_of_lt (riemannianEDist_triangle (y := q (u N))) ?_
      refine (ENNReal.add_lt_add (Manifold.riemannianEDist_comm.trans_lt
        (hN₂ N (le_max_right _ _))) ((hle _ _).trans_lt ?_)).trans_le hrc
      exact ((riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl
        ht.1).trans (pathELength_mono le_rfl ht.2)).trans_lt hlen)
    let s : Icc (0 : ℝ) 1 → q ⁻¹' {z} := fun t => (Φ ⟨γ t, hin t t.2⟩).2
    have hs : Continuous s := continuous_snd.comp (Φ.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn).subtype_mk _))
    have h01 := PreconnectedSpace.constant (α := Icc (0 : ℝ) 1) inferInstance hs
      (x := ⟨1, right_mem_Icc.2 zero_le_one⟩) (y := ⟨0, left_mem_Icc.2 zero_le_one⟩)
    simpa only [s, hγ0, hγ1] using h01
  set a := (Φ ⟨u N, hmemU N le_rfl⟩).2
  refine ⟨(Φ.symm (⟨z, hzU⟩, a) : Y), tendsto_riemannianEDist_of_tendsto h ?_⟩
  have hzu : Tendsto (fun m => q (u m)) atTop (𝓝 z) := tendsto_of_tendsto_riemannianEDist g hz
  let v : ℕ → U := fun m => if hm : N ≤ m then ⟨q (u m), hmemU m hm⟩ else ⟨z, hzU⟩
  have hv : Tendsto v atTop (𝓝 ⟨z, hzU⟩) := by
    rw [tendsto_subtype_rng]
    refine hzu.congr' ((eventually_ge_atTop N).mono fun m hm => ?_)
    simp only [v, dif_pos hm]
  refine ((((continuous_subtype_val.comp Φ.symm.continuous).tendsto _).comp
    (hv.prodMk_nhds tendsto_const_nhds))).congr' ((eventually_ge_atTop N).mono fun m hm => ?_)
  have h1 : Φ ⟨u m, hmemU m hm⟩ = (v m, a) :=
    Prod.ext (Subtype.ext (by simp only [v, dif_pos hm]; exact hΦ _)) (hsheet m hm)
  simp only [comp_apply, ← h1, Homeomorph.symm_apply_apply]

include hh in
/-- Deck transformations are isometries of the pulled-back metric. -/
theorem riemannianEDist_deckTransformation_le (hqd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ q)
    {σ : Y → Y} (hσc : Continuous σ) (hσ : ∀ y, q (σ y) = q y) (x y : Y) :
    letI : RiemannianBundle (fun x : Y => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    riemannianEDist (𝓡 n) (σ x) (σ y) ≤ riemannianEDist (𝓡 n) x y := by
  have hsm : ContMDiff (𝓡 n) (𝓡 n) ∞ σ := fun y => by
    have hL := hqd (σ y)
    refine ContMDiffAt.congr_of_eventuallyEq (f := hL.localInverse ∘ q) ?_ ?_
    · exact (hσ y ▸ hL.localInverse_contMDiffAt).comp y (hqd.contMDiff y)
    · filter_upwards [hσc.continuousAt.eventually hL.localInverse_eventuallyEq_left] with w hw
      simpa [hσ] using hw.symm
  refine riemannianEDist_le_of_comap_le h h (hsm.of_le (by simp)) (fun x v => le_of_eq ?_) x y
  have hd : mfderiv (𝓡 n) (𝓡 n) q x =
      (mfderiv (𝓡 n) (𝓡 n) q (σ x)).comp (mfderiv (𝓡 n) (𝓡 n) σ x) := by
    rw [← mfderiv_comp x ((hqd (σ x)).mdifferentiableAt (by simp))
      ((hsm x).mdifferentiableAt (by simp))]
    exact EventuallyEq.mfderiv_eq (Eventually.of_forall fun w => (hσ w).symm)
  rw [hh, hh, hd]
  have key : ∀ a b : H, a = b → ∀ w : EuclideanSpace ℝ (Fin n), g.inner a w w = g.inner b w w := by
    rintro a _ rfl w
    rfl
  exact key _ _ (hσ x) _

omit [IsManifold (𝓡 n) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] in
/-- **The simply connected covering of a complete manifold.** -/
theorem exists_simplyConnected_cover_metric {H : Type} [TopologicalSpace H] [T2Space H]
    [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x)) (hg : IsComplete g) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y)
      (_ : IsManifold (𝓡 n) ∞ Y)
      (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : Y => TangentSpace (𝓡 n) x)) (q : Y → H),
      ProperSpace Y ∧ SimplyConnectedSpace Y ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ q ∧
        IsQuotientCoveringMap q (Port.deckTransformations q) ∧
        IsIsometricSMul (Port.deckTransformations q) Y ∧
        (∀ x v w, h.inner x v w =
          g.inner (q x) (mfderiv (𝓡 n) (𝓡 n) q x v) (mfderiv (𝓡 n) (𝓡 n) q x w)) ∧
        letI : RiemannianBundle (fun x : Y => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
        ∀ x y : Y, riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y) := by
  have : LocallyPathConnectedSpace H :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) H
  have : PathConnectedSpace H := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨Y, _, q, hq, hs, _⟩ := (ChartedSpace.semilocallySimplyConnected
    (EuclideanSpace ℝ (Fin n)) H).exists_isCoveringMap_simplyConnectedSpace
  have : LocallyPathConnectedSpace Y := hq.isLocalHomeomorph.locallyPathConnectedSpace
  have : T2Space Y := by
    refine ⟨fun y y' hne => ?_⟩
    by_cases he : q y = q y'
    · exact hq.isSeparatedMap y y' he hne
    · obtain ⟨u, v, hu, hv, hyu, hyv, huv⟩ := t2_separation he
      exact ⟨q ⁻¹' u, q ⁻¹' v, hu.preimage hq.continuous, hv.preimage hq.continuous, hyu, hyv,
        huv.preimage q⟩
  obtain ⟨_, _, hqd⟩ := hq.isLocalHomeomorph.exists_isManifold_pullback' (I := 𝓡 n)
  obtain ⟨h, hh⟩ := exists_metric_comap g hqd.contMDiff fun x =>
    (hqd.mfderivToContinuousLinearEquiv (by simp) x).injective
  let _ : RiemannianBundle (fun x : Y => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : Y => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle h
  have : LocallyCompactSpace Y :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) Y
  let emY := EMetricSpace.ofRiemannianMetric (𝓡 n) Y
  let mY : MetricSpace Y := EMetricSpace.toMetricSpace fun a b =>
    riemannianEDist_ne_top_of_preconnected h a b
  have hd : ∀ x y : Y, riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y) := fun x y =>
    (ENNReal.ofReal_toReal (riemannianEDist_ne_top_of_preconnected h x y)).symm
  refine ⟨Y, mY, inferInstance, inferInstance, h, q,
    properSpace_of_isComplete h (IsComplete.of_isCoveringMap h g hh hq hqd hg) hd, inferInstance,
    hqd.contMDiff, Port.isQuotientCoveringMap_deckTransformations hq hs,
    ⟨fun σ => fun x y => le_antisymm ?_ ?_⟩, hh, hd⟩
  · exact riemannianEDist_deckTransformation_le h g hh hqd σ.1.continuous σ.2 x y
  · refine le_trans (le_of_eq ?_) (riemannianEDist_deckTransformation_le h g hh hqd
      σ⁻¹.1.continuous σ⁻¹.2 (σ • x) (σ • y))
    show edist x y = edist (σ⁻¹ • σ • x) (σ⁻¹ • σ • y)
    rw [inv_smul_smul, inv_smul_smul]

end Riemannian
