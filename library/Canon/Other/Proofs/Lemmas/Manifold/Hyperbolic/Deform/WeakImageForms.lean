import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.PeriodicLimit
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakStokes

/-!
# Weak images in the frame are weak exterior derivatives

If an operator in the frame is the exterior derivative on smooth fields, read through pointwise
linear maps, then a weak image under it is a weak exterior derivative: near the support of a test
function the field is approximated by test fields together with its image.

## Main results

* `Canon.FrameOperator.IsWeakImage.isWeakPrimitive`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace Filter
open scoped ContDiff RealInnerProductSpace

namespace Canon

open EquivariantForm

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Convergence in a finite-dimensional space is convergence of all pairings. -/
theorem tendsto_of_forall_inner {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] {a : ℕ → G} {l : G}
    (h : ∀ e, Tendsto (fun n => ⟪a n, e⟫) atTop (𝓝 ⟪l, e⟫)) : Tendsto a atTop (𝓝 l) := by
  set b := stdOrthonormalBasis ℝ G
  rw [← b.sum_repr l, funext fun n => (b.sum_repr (a n)).symm]
  refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const ?_ _
  simpa only [b.repr_apply_apply, real_inner_comm (b i)] using h (b i)

/-- A test function equal to one near a compact subset of the half-space. -/
theorem exists_test_eq_one {S : Set Space} (hS : IsCompact S) (hSu : S ⊆ upperHalf) :
    ∃ θ : Space → ℝ, IsTest θ ∧ ∀ v ∈ S, θ =ᶠ[𝓝 v] fun _ => 1 := by
  obtain ⟨B, hB, hB1, hB2⟩ := exists_compact_between hS isOpen_upperHalf hSu
  obtain ⟨f, hf, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ Space) (n := ⊤) hS.isClosed hB1
  have hs : tsupport f ⊆ B :=
    closure_minimal (fun v hv => by_contra fun h => Function.mem_support.1 hv (hf0 v h)) hB.isClosed
  exact ⟨f, ⟨contMDiff_iff_contDiff.1 f.contMDiff, hB.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hB2⟩, fun v hv => (eventually_nhdsSet_iff_forall.1 hf v hv).mono fun x hx => hx⟩

/-- Integrals against a compactly supported continuous family of linear maps pass to limits in the
mean square. -/
theorem tendsto_integral_smul_apply {w : ℕ → Space → E} {f : Space → E} {K : Set Space}
    (hK : IsCompact K) (hKu : K ⊆ upperHalf) (hw : ∀ n, MemLp (w n) 2 halfMeasure)
    (hwi : ∀ n, IntegrableOn (w n) K) (hf : MemLp f 2 halfMeasure) (hfi : IntegrableOn f K)
    (h : Tendsto (fun n => eLpNorm (w n - f) 2 halfMeasure) atTop (𝓝 0)) {φ : Space → ℝ}
    (hφ : Continuous φ) (hφ0 : ∀ v ∉ K, φ v = 0) {L : Space → E →L[ℝ] Sl2}
    (hL : ContinuousOn L upperHalf) :
    Tendsto (fun n => ∫ v, φ v • L v (w n v)) atTop (𝓝 (∫ v, φ v • L v (f v))) := by
  have hint : ∀ {a : Space → E}, IntegrableOn a K → Integrable fun v => φ v • L v (a v) := by
    intro a ha
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφ.continuousOn.smul (hL.mono hKu))
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) ?_
      fun v hv => by simp [hφ0 v hv]
    refine (ha.norm.const_mul M).mono' ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := Sl2)
      ).continuous.comp_aestronglyMeasurable (((hφ.continuousOn.smul (hL.mono hKu)
        ).aestronglyMeasurable hK.measurableSet).prodMk ha.1)) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
    exact ((φ v • L v).le_opNorm (a v)).trans (mul_le_mul_of_nonneg_right (hM v hv) (norm_nonneg _))
  refine tendsto_of_forall_inner fun e => ?_
  set b : Space → E := fun v => (v 2 ^ 3 * φ v) • ContinuousLinearMap.adjoint (L v) e
  have hb0 : ∀ v ∉ K, b v = 0 := fun v hv => by simp [b, hφ0 v hv]
  have hbc : ContinuousOn b upperHalf :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.pow 3).mul hφ).continuousOn).smul
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := Sl2)).continuous.comp_continuousOn
        hL).clm_apply continuousOn_const)
  have hbs : tsupport b ⊆ K := closure_minimal
    (fun v hv => by_contra fun h => Function.mem_support.1 hv (hb0 v h)) hK.isClosed
  have hb : MemLp b 2 halfMeasure := by
    have hbm := (continuous_of_tsupport_subset_upperHalf hbc (hbs.trans hKu))
    refine (memLp_two_iff_integrable_sq_norm hbm.aestronglyMeasurable).2 ?_
    exact integrable_halfMeasure (hbm.norm.pow 2).continuousOn
      ((closure_minimal (fun v hv => by_contra fun h => Function.mem_support.1 hv (by simp [hb0 v h]))
        hK.isClosed).trans hKu)
      (hK.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal
          (fun v hv => by_contra fun h => Function.mem_support.1 hv
            (by simp [hb0 v h])) hK.isClosed))
  have heq : ∀ {a : Space → E}, IntegrableOn a K →
      ⟪∫ v, φ v • L v (a v), e⟫ = ∫ v, ⟪a v, b v⟫ ∂halfMeasure := by
    intro a ha
    rw [real_inner_comm, ← integral_inner (hint ha),
      integral_halfMeasure fun v hv => by simp [hb0 v fun h => hv (hKu h)]]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ K
    · have hv2 : v 2 ≠ 0 := ne_of_gt (hKu hv)
      simp [b, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm (L v (a v))]
      field_simp
    · simp [b, hφ0 v hv]
  rw [funext fun n => heq (hwi n), heq hfi]
  exact tendsto_integral_inner hw hf hb h

/-- A weak image under an operator that is the exterior derivative on smooth fields is a weak
exterior derivative. -/
theorem FrameOperator.IsWeakImage.isWeakPrimitive {q : ℕ} {T : FrameOperator E F}
    {L : (Fin q → Space) → Space → E →L[ℝ] Sl2}
    {M : (Fin (q + 1) → Space) → Space → F →L[ℝ] Sl2}
    (hL : ∀ u, ContinuousOn (L u) upperHalf) (hM : ∀ u, ContinuousOn (M u) upperHalf)
    (hd : ∀ f : Space → E, ContDiffOn ℝ ∞ f upperHalf → ∃ β : Form q, ContDiffOn ℝ 1 β upperHalf ∧
      ∀ v ∈ upperHalf, (∀ u, β v u = L u v (f v)) ∧ ∀ u, extDeriv β v u = M u v (T.apply f v))
    {η : Space → E} {α : Space → F} (h : T.IsWeakImage η α)
    (hη : ∀ K : Set Space, IsCompact K → K ⊆ upperHalf → MemLp (K.indicator η) 2 halfMeasure)
    (hα : ∀ K : Set Space, IsCompact K → K ⊆ upperHalf → MemLp (K.indicator α) 2 halfMeasure)
    {η' : Form q} {α' : Form (q + 1)} (hη' : ∀ v ∈ upperHalf, ∀ u, η' v u = L u v (η v))
    (hα' : ∀ v ∈ upperHalf, ∀ u, α' v u = M u v (α v)) : IsWeakPrimitive upperHalf α' η' := by
  have hsupp : ∀ {G : Type} [NormedAddCommGroup G] {g : Space → G},
      (∀ K : Set Space, IsCompact K → K ⊆ upperHalf → MemLp (K.indicator g) 2 halfMeasure) →
      ∀ K : Set Space, IsCompact K → K ⊆ upperHalf → IntegrableOn g K := by
    intro G _ g hg K hK hKu
    exact (integrable_indicator_iff hK.measurableSet).1 (integrable_of_memLp_halfMeasure hK hKu
      (hg K hK hKu) fun v hv => indicator_of_notMem hv g)
  refine ⟨fun u => ?_, fun φ hφ hφc hφs u => ?_⟩
  · refine (locallyIntegrableOn_iff isOpen_upperHalf.isLocallyClosed).2 fun K hKu hK => ?_
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hL u).mono hKu)
    have hK' := hsupp hη K hK hKu
    refine ((hK'.norm.const_mul C).mono' ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := Sl2)
      ).continuous.comp_aestronglyMeasurable ((((hL u).mono hKu).aestronglyMeasurable
        hK.measurableSet).prodMk hK'.1)) ?_).congr ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
      exact ((L u v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC v hv) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
      exact (hη' v (hKu hv) u).symm
  obtain ⟨θ, hθt, hθ1⟩ := exists_test_eq_one hφc hφs
  set K := tsupport θ
  have hK : IsCompact K := hθt.hasCompactSupport
  have hKu : K ⊆ upperHalf := hθt.tsupport_subset
  have h0 : ∀ v ∉ K, θ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  have hd0 : ∀ j, ∀ v ∉ K, frameDeriv j θ v = 0 := fun j v hv => by
    simp [frameDeriv, image_eq_zero_of_notMem_tsupport fun h =>
      hv (tsupport_fderiv_subset ℝ h)]
  have hmul : ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {c : Space → ℝ}
      {g : Space → G}, ContinuousOn c upperHalf → (∀ v ∉ K, c v = 0) →
      MemLp (K.indicator g) 2 halfMeasure → MemLp (fun v => c v • g v) 2 halfMeasure := by
    intro G _ _ c g hc hc0 hg
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKu)
    have hcm : AEStronglyMeasurable c halfMeasure := by
      rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_upperHalf]
      exact hc.aestronglyMeasurable isOpen_upperHalf.measurableSet
    have heq : (fun v => c v • g v) = fun v => c v • K.indicator g v := funext fun v => by
      by_cases hv : v ∈ K <;> simp [hv, hc0]
    rw [heq]
    refine hg.of_le_mul (c := B) (hcm.smul hg.1) (ae_of_all _ fun v => ?_)
    by_cases hv : v ∈ K
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB v hv) (norm_nonneg _)
    · simp [hc0 v hv, indicator_of_notMem hv]
  set f : Space → E := fun v => θ v • η v
  set g : Space → F := fun v => θ v • α v + ∑ j, frameDeriv j θ v • T.lead j (η v)
  have hf : MemLp f 2 halfMeasure := hmul hθt.contDiff.continuous.continuousOn h0 (hη K hK hKu)
  have hθd : ∀ j, ContinuousOn (frameDeriv j θ) upperHalf := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn.smul
      ((hθt.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hg : MemLp g 2 halfMeasure :=
    (hmul hθt.contDiff.continuous.continuousOn h0 (hα K hK hKu)).add
      (memLp_finsetSum _ fun j _ => by
      simpa only [Function.comp_def, map_smul] using
        (T.lead j).comp_memLp' (hmul (hθd j) (hd0 j) (hη K hK hKu)))
  have hloc : ∀ {G : Type} [NormedAddCommGroup G] {a : Space → G},
      (∀ K : Set Space, IsCompact K → K ⊆ upperHalf → MemLp (K.indicator a) 2 halfMeasure) →
      ∀ K : Set Space, IsCompact K → K ⊆ upperHalf → IntegrableOn a K halfMeasure := by
    intro G _ a ha K hK hKu
    have : IsFiniteMeasure (halfMeasure.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact halfMeasure_lt_top_of_isCompact hK hKu⟩
    exact ((memLp_indicator_iff_restrict hK.measurableSet).1 (ha K hK hKu)).integrable one_le_two
  obtain ⟨K', w, hK', hK'u, hw, hwf, hwT⟩ :=
    exists_test_tendsto hf hK hKu fun v hv => by simp [f, h0 v hv]
  have hwg := hwT T g hg (fun v hv => by simp [g, h0 v hv, hd0 _ v hv])
    (h.smul hθt.contDiff.contDiffOn (hloc hη) (hloc hα))
  choose β hβd hβ using fun n => hd (w n) (hw n).1.contDiff.contDiffOn
  set S := tsupport φ
  have hS0 : ∀ v ∉ S, φ v = 0 := fun v hv => image_eq_zero_of_notMem_tsupport hv
  have hS1 : ∀ v ∈ S, θ v = 1 ∧ ∀ j, frameDeriv j θ v = 0 := fun v hv =>
    ⟨(hθ1 v hv).self_of_nhds, fun j => by
      simp [frameDeriv, Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) (hθ1 v hv)]⟩
  have hfS : IntegrableOn f S := (integrable_of_memLp_halfMeasure hK hKu hf
    fun v hv => by simp [f, h0 v hv]).integrableOn
  have hgS : IntegrableOn g S := (integrable_of_memLp_halfMeasure hK hKu hg
    fun v hv => by simp [g, h0 v hv, hd0 _ v hv]).integrableOn
  have hTw := fun n => (T.isTest_apply (hw n).1).1
  have hl := tendsto_integral_smul_apply hφc hφs (fun n => (hTw n).memLp)
    (fun n => ((hTw n).contDiff.continuous.integrable_of_hasCompactSupport
      (hTw n).hasCompactSupport).integrableOn) hg hgS hwg hφ.continuous hS0 (hM u)
  have hder : ∀ j : Fin (q + 1), ∀ v ∉ S, fderiv ℝ φ v (u j) = 0 := fun j v hv => by
    simp [image_eq_zero_of_notMem_tsupport fun h => hv (tsupport_fderiv_subset ℝ h)]
  have hr := fun j : Fin (q + 1) => tendsto_integral_smul_apply hφc hφs
    (fun n => (hw n).1.memLp)
      (fun n => ((hw n).1.contDiff.continuous.integrable_of_hasCompactSupport
      (hw n).1.hasCompactSupport).integrableOn) hf hfS hwf
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hder j) (hL (u ∘ j.succAbove))
  have e1 : ∫ v, φ v • α' v u = ∫ v, φ v • M u v (g v) := integral_congr_ae (ae_of_all _ fun v => by
    by_cases hv : v ∈ S
    · simp [g, hS1 v hv, hα' v (hφs hv)]
    · simp [hS0 v hv])
  have e2 : ∀ j : Fin (q + 1), ∫ v, fderiv ℝ φ v (u j) • η' v (u ∘ j.succAbove) =
      ∫ v, fderiv ℝ φ v (u j) • L (u ∘ j.succAbove) v (f v) := fun j =>
    integral_congr_ae (ae_of_all _ fun v => by
      by_cases hv : v ∈ S
      · simp [f, (hS1 v hv).1, hη' v (hφs hv)]
      · simp [hder j v hv])
  rw [e1, Finset.sum_congr rfl fun j _ => by rw [e2 j]]
  refine tendsto_nhds_unique hl ((tendsto_finsetSum _ fun j _ =>
    (hr j).const_smul ((-1 : ℝ) ^ (j : ℕ))).neg.congr fun n => ?_)
  have hst := (isWeakPrimitive_extDeriv isOpen_upperHalf (hβd n)).2 φ hφ hφc hφs u
  calc _ = -∑ j : Fin (q + 1), (-1 : ℝ) ^ (j : ℕ) •
        ∫ v, fderiv ℝ φ v (u j) • β n v (u ∘ j.succAbove) :=
        congrArg Neg.neg (Finset.sum_congr rfl fun j _ => congrArg _ (integral_congr_ae
          (ae_of_all _ fun v => by
            by_cases hv : v ∈ S
            · simp only [(hβ n v (hφs hv)).1]
            · simp [hder j v hv])))
    _ = _ := hst.symm.trans (integral_congr_ae (ae_of_all _ fun v => by
        by_cases hv : v ∈ S
        · simp only [(hβ n v (hφs hv)).2]
        · simp [hS0 v hv]))

end Canon

end
