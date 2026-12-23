/-
The uniform curvature bound of a limit of blow-ups at earlier times.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.HarnackBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.InvolutionSet
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SliceBound

/-!
# The curvature of a limit at earlier times

A limit of blow-ups is a flow on `[-T, 0]` of complete metrics of non-negative curvature with a
fixed slice at the time `0`. Suppose it obeys the trace Harnack inequality, a bound on `R` at a
point bounds it at bounded distance, and where `R` is large a point is within `c / √R` of a narrow
separating set that is deep on both sides, as at necks and caps. Then `R` is bounded on all of
`[-T, 0]` by a number that depends on the slice at the time `0`, on `T` and on these bounds alone,
and so do the flows of all shorter lengths, so the flow can be continued by a time that does
not depend on the limit.

* `Riemannian.inner_antitone_of_nonneg`: the metrics shrink.
* `Riemannian.Surgery.exists_scal_le_backward`: the bound.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- Along a flow of non-negative curvature the metrics shrink. -/
theorem inner_antitone_of_nonneg {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} (hg : IsRicciFlowOn g I)
    (hnn : ∀ t ∈ I, KappaSolutions.HasNonnegSectionalCurvature (g t)) (x : M)
    (v : TangentSpace (𝓡 n) x) : AntitoneOn (fun t => (g t).inner x v v) I :=
  antitoneOn_of_hasDerivWithinAt_nonpos hg.ordConnected.convex
    (f' := fun t => -2 * ricciTensor (g t) x v v)
    (fun t ht => (hg.hasDerivWithinAt_inner t ht x v v).continuousWithinAt)
    (fun t ht => (hg.hasDerivWithinAt_inner t (interior_subset ht) x v v).mono interior_subset)
    fun t ht => mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      ((hnn t (interior_subset ht)).ricciTensor_nonneg x v)

namespace Surgery

open KappaSolutions

universe u

/-- A set of width less than `δ` with a point at distance less than `η` from `x`, in terms of
`diam` and `infDist`. -/
theorem separator_data {X : Type*} [MetricSpace X] {S : Set X} {x : X} {δ η : ℝ}
    (hS : ∀ p ∈ S, ∀ p' ∈ S, dist p p' < δ) (hx : ∃ q ∈ S, dist q x < η) :
    Bornology.IsBounded S ∧ diam S ≤ δ ∧ infDist x S ≤ η ∧
      ∀ d, (∀ p ∈ S, 2 * δ ≤ dist p d) → diam S < infDist d S := by
  obtain ⟨q, hq, hxq⟩ := hx
  have hδ : 0 < δ := dist_nonneg.trans_lt (hS q hq q hq)
  have hd : diam S ≤ δ := diam_le_of_forall_dist_le hδ.le fun p hp p' hp' => (hS p hp p' hp').le
  refine ⟨isBounded_iff.2 ⟨δ, fun p hp p' hp' => (hS p hp p' hp').le⟩, hd,
    (infDist_le_dist_of_mem hq).trans ((dist_comm x q).trans_le hxq.le), fun d hfar => ?_⟩
  exact hd.trans_lt ((show δ < 2 * δ by linarith).trans_le
    ((le_infDist ⟨q, hq⟩).2 fun p hp => (hfar p hp).trans_eq (dist_comm p d)))

variable {M : Type u} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [NoncompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The curvature at earlier times.** -/
theorem exists_scal_le_backward
    (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hc₀ : IsComplete g₀) (hnn₀ : HasNonnegSectionalCurvature g₀) {K₀ : ℝ} (hK₀0 : 0 ≤ K₀)
    (hK₀ : ∀ x, Global.scal g₀ x ≤ K₀) {T : ℝ} (hT : 0 < T) (c Q₀ : ℝ) (K : ℝ → ℝ → ℝ) :
    ∃ B : ℝ, ∀ T' ∈ Ioc 0 T, ∀ g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x),
      IsRicciFlowOn g (Icc (-T') 0) → g 0 = g₀ → (∀ t ∈ Icc (-T') 0, IsComplete (g t)) →
      (∀ t ∈ Icc (-T') 0, HasNonnegSectionalCurvature (g t)) →
      (∀ x, ∀ t ∈ Ioo (-T') 0, 0 ≤ Global.lap (g t) (Global.scal (g t)) x +
        2 * Global.ricNormSq (g t) x + Global.scal (g t) x / (t + T')) →
      (∀ t ∈ Icc (-T') 0, ∀ y A B', Global.scal (g t) y ≤ B' →
        ∀ z ∈ Riemannian.ball (g t) y A, Global.scal (g t) z ≤ K B' A) →
      (∀ t ∈ Icc (-T') 0, ∀ x, Q₀ ≤ Global.scal (g t) x → ∃ (S A A' : Set M) (δ : ℝ), IsOpen A ∧
        IsOpen A' ∧ Disjoint A A' ∧ A ∪ A' = Sᶜ ∧ δ ≤ c / √(Global.scal (g t) x) ∧
        (∀ p ∈ S, ∀ q ∈ S, q ∈ Riemannian.ball (g t) p δ) ∧
        (∃ q ∈ S, x ∈ Riemannian.ball (g t) q (c / √(Global.scal (g t) x))) ∧
        (∃ a ∈ A, ∀ q ∈ S, a ∉ Riemannian.ball (g t) q (2 * δ)) ∧
        ∃ b ∈ A', ∀ q ∈ S, b ∉ Riemannian.ball (g t) q (2 * δ)) →
      ∀ t ∈ Icc (-T') 0, ∀ x, Global.scal (g t) x ≤ B := by
  obtain ⟨m₀, htop₀, hd₀⟩ := exists_metricSpace g₀
  subst htop₀
  have := properSpace_of_isComplete g₀ hc₀ hd₀
  have hX := hnn₀.isNonnegCurved hc₀ hd₀
  rcases isEmpty_or_nonempty M with hM | hM
  · exact absurd (inferInstance : CompactSpace M) (not_compactSpace_iff.2 ‹_›)
  have o : M := Classical.arbitrary M
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, LocalModels.farFunction o m ≤ LocalModels.farFunction o x := by
    refine (LocalModels.lipschitzWith_farFunction o).continuous.exists_forall_le
      (tendsto_atTop.2 fun C => mem_cocompact.2
        ⟨_, hX.isCompact_setOf_farFunction_le o C,
          fun x (hx : ¬LocalModels.farFunction o x ≤ C) => le_of_not_ge hx⟩)
  obtain ⟨W, ι, s, ρ, hW, hι, hmaps, hinv, hs0, hs, hWm⟩ :=
    Manifold.exists_involution_set (n := 3) (by norm_num) m
  set D := 12 * (3 * √3 / 2 * (K₀ * T) + 1) * √(0 - -T) with hDdef
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨B, hB⟩ := LocalModels.IsNonnegCurved.exists_le_of_separators.{u} hX hm hW hι hmaps hinv
    hs0 hs hWm c D Q₀ fun B' A => K B' (A + 1)
  refine ⟨B, fun T' hT' g hg hg0 hc hnn hH hK hsep => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (-T') 0 := ⟨by linarith [hT'.1], le_rfl⟩
  have hmain : ∀ t ∈ Ioc (-T') 0, ∀ x, Global.scal (g t) x ≤ B := by
    intro t ht
    have htI := Ioc_subset_Icc_self ht
    have hKT : ∀ u ∈ Ioc (-T') 0, ∀ y, Global.scal (g u) y * (u - -T') ≤ K₀ * T := fun u hu y => by
      have h1 := scal_mul_sub_le hg (fun v hv => by
        simpa only [sub_neg_eq_add] using hH y v hv) (Ioc_subset_Icc_self hu)
      refine h1.trans ?_
      rw [hg0, zero_sub, neg_neg]
      exact mul_le_mul (hK₀ y) hT'.2 hT'.1.le hK₀0
    have hdist := riemannianEDist_le_add_of_scal_mul_le hg
      (fun u hu => hc u (Ioc_subset_Icc_self hu)) (fun u hu => hnn u (Ioc_subset_Icc_self hu))
      (mul_nonneg hK₀0 hT.le) hKT ht
    have hDle : 12 * (3 * √3 / 2 * (K₀ * T) + 1) * √(0 - -T') ≤ D :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hT'.2])) (by positivity)
    rw [hg0] at hdist
    obtain ⟨mt, htop, hdt⟩ := exists_metricSpace (g t)
    -- the distance and topology in use stay those of the slice at the last time
    let _ : MetricSpace M := m₀
    have hle : ∀ p q, dist p q ≤ mt.dist p q := fun p q => by
      have h1 := riemannianEDist_le_mul_of_inner_le (g t) g₀ one_pos (fun z v => by
        rw [one_pow, one_mul, ← hg0]
        exact inner_antitone_of_nonneg hg hnn z v htI h0 ht.2) p q
      rw [hd₀, hdt, ENNReal.ofReal_one, one_mul] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (@dist_nonneg M mt.toPseudoMetricSpace p q)).1 h1
    have hge : ∀ p q, mt.dist p q ≤ dist p q + D := fun p q => by
      have h1 := hdist p q
      rw [hd₀, hdt, ← ENNReal.ofReal_add dist_nonneg (by positivity)] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg dist_nonneg (by positivity))).1 h1
      linarith
    have hball : ∀ p q r, q ∈ Riemannian.ball (g t) p r ↔ mt.dist p q < r := fun p q r => by
      rw [Riemannian.ball, mem_ofPred_eq, hdt, ENNReal.ofReal_lt_ofReal_iff']
      exact ⟨fun h => h.1, fun h => ⟨h, (@dist_nonneg M mt.toPseudoMetricSpace p q).trans_lt h⟩⟩
    -- the topology is the one of the slice at the last time
    have hcont : Continuous[mt.toUniformSpace.toTopologicalSpace,
        m₀.toUniformSpace.toTopologicalSpace] (id : M → M) := by
      rw [htop]; exact continuous_id
    have hcont' : Continuous[m₀.toUniformSpace.toTopologicalSpace,
        mt.toUniformSpace.toTopologicalSpace] (id : M → M) := by
      rw [htop]; exact continuous_id
    have hopen : ∀ U : Set M, IsOpen U → IsOpen[mt.toUniformSpace.toTopologicalSpace] U :=
      fun U hU => by rw [htop]; exact hU
    have hproper : @ProperSpace M mt.toPseudoMetricSpace ∧ @LocalModels.IsNonnegCurved M mt := by
      have key : ∀ (inst : TopologicalSpace M) (mi : MetricSpace M),
          mi.toUniformSpace.toTopologicalSpace = inst →
          ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
            (gi : ContMDiffRiemannianMetric (𝓡 3) ∞
            (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x)),
          IsComplete gi → HasNonnegSectionalCurvature gi →
          (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨gi.toRiemannianMetric⟩
          ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (mi.dist x y)) →
          @ProperSpace M mi.toPseudoMetricSpace ∧ @LocalModels.IsNonnegCurved M mi := by
        intro inst mi hi _ _ gi hci hni hdi
        subst hi
        exact ⟨properSpace_of_isComplete gi hci hdi, hni.isNonnegCurved hci hdi⟩
      exact key _ mt htop (g t) (hc t htI) (hnn t htI) hdt
    have hnc : @NoncompactSpace M mt.toUniformSpace.toTopologicalSpace := by
      rw [htop]; infer_instance
    refine @hB M mt hproper.1 hnc hproper.2
      (@Homeomorph.mk M M mt.toUniformSpace.toTopologicalSpace m₀.toUniformSpace.toTopologicalSpace
        (Equiv.refl M) hcont hcont')
      hle hge (fun x => Global.scal (g t) x) (fun y z A B' hy hz => ?_) fun x hx => ?_
    · refine hK t htI y (A + 1) B' hy z ((hball y z _).2 ?_)
      rw [@dist_comm M mt.toPseudoMetricSpace]
      linarith
    obtain ⟨S, A, A', δ, hA, hA', hAA', hcov, hδ, hS, ⟨q, hq, hxq⟩, ⟨a, ha, had⟩, b, hb, hbd⟩ :=
      hsep t htI x hx
    obtain ⟨h1, h2, h3, h4⟩ := @separator_data M mt S x δ (c / √(Global.scal (g t) x))
      (fun p hp p' hp' => (hball p p' δ).1 (hS p hp p' hp')) ⟨q, hq, (hball q x _).1 hxq⟩
    exact ⟨S, A, A', hopen A hA, hopen A' hA', hAA', hcov, h1, ⟨q, hq⟩, h2.trans hδ, h3,
      ⟨a, ha, h4 a fun p hp => not_lt.1 fun h => had p hp ((hball p a _).2 h)⟩,
      b, hb, h4 b fun p hp => not_lt.1 fun h => hbd p hp ((hball p b _).2 h)⟩
  intro t ht x
  rcases ht.1.eq_or_lt with heq | hlt
  · -- by continuity
    subst heq
    have hc' : ContinuousWithinAt (fun u => Global.scal (g u) x) (Ioc (-T') 0) (-T') :=
      ((hg.continuousOn_scal.comp (f := fun u : ℝ => (u, x))
        (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, mem_univ x⟩) (-T')
          ht).mono Ioc_subset_Icc_self
    have : (𝓝[Ioc (-T') 0] (-T')).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT (by linarith [hT'.1])]
      infer_instance
    exact le_of_tendsto hc' (eventually_nhdsWithin_of_forall fun u hu => hmain u hu x)
  · exact hmain t ⟨hlt, ht.2⟩ x

end Surgery

end Riemannian
