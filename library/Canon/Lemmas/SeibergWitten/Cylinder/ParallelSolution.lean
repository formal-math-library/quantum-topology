/-
The constant solution on a manifold on which a unit field is parallel.
-/
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Vanishing
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelEstimate
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation

/-!
# The constant solution of a parallel field

Where the direction `n` of a field is parallel and sweeps no area, the spinor `2 √r` with zero
gauge field solves the equations for the perturbation `r ⋆ n`, the only gauge field with which a
constant real spinor solves the Dirac equation is zero, and `n` has no divergence.  If this holds
on all of a manifold with bounded structure functions and an exhaustion of bounded derivatives, a
solution which a map to the unit quaternions conjugates to the constant spinor is non-degenerate.

## Main results

* `SeibergWitten.Cylinder.IsParallelAt.seibergWittenAt_constant`: the solution.
* `SeibergWitten.Cylinder.IsParallelAt.eq_zero_of_dirac_constant`: its gauge field is determined.
* `SeibergWitten.Cylinder.IsParallelRegion.integral_eq_zero`: the perturbation is closed.
* `SeibergWitten.Cylinder.IsParallelRegion.eq_zero_of_conjugate`: it is non-degenerate.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {x : M}

/-- The constant spinor with zero gauge field is parallel. -/
theorem IsParallelAt.dirac_constant (h : IsParallelAt he u x) (s : ℝ) :
    dirac he u x 0 (s : ℍ[ℝ]) (fun _ => 0) = 0 := by
  have h1 := congrArg Prod.fst
    (linearizationSymbol_parallel he h 0 (((s : ℍ[ℝ]), 0, 0), fun _ => 0))
  simpa [linearizationSymbol, linearizationSpinor, parallelSymbol, covariantTriple, clifford,
    spinorSMul, Quaternion.coe_commutes] using h1

/-- **The constant solution** of a parallel direction which sweeps no area. -/
theorem IsParallelAt.seibergWittenAt_constant (h : IsParallelAt he u x)
    (harea : ∀ i l, areaComponent e (direction he u) i l x = 0) {r : ℝ} (hr : 0 ≤ r)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k) :
    seibergWittenAt he u η x ((((2 * √r : ℝ) : ℍ[ℝ]), 0), fun _ => 0) = 0 := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · exact h.dirac_constant _
  · have hc : curvature he u x 0 (fun _ => 0) (k + 1) (k + 2) = 0 := by
      simp only [curvature, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self, zero_sub,
        neg_eq_zero]
      exact harea _ _
    have hq : (quadratic (direction he u x) ((2 * √r : ℝ) : ℍ[ℝ]) (Pi.single k 1)).im =
        2 * r * direction he u x k := by
      have hs : (2 * √r) * (2 * √r) = 4 * r := by linear_combination 4 * Real.mul_self_sqrt hr
      generalize 2 * √r = t at hs ⊢
      fin_cases k <;>
        simp [quadratic, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
          Complex.mul_im] <;>
        linear_combination direction he u x _ / 2 * hs
    show 1 / 2 * (quadratic _ _ _).im - (curvature he u x 0 (fun _ => 0) (k + 1) (k + 2) + _) = 0
    rw [hc, hq, hη]
    ring

/-- **The gauge field of a constant real spinor is zero.** -/
theorem IsParallelAt.eq_zero_of_dirac_constant (h : IsParallelAt he u x) {s : ℝ} (hs : s ≠ 0)
    {a : Fin 3 → ℝ} (ha : dirac he u x a (s : ℍ[ℝ]) (fun _ => 0) = 0) : a = 0 := by
  have h0 := h.dirac_constant s
  have key : (-(s / 2)) • (imQ a * imQ (direction he u x)) =
      dirac he u x a (s : ℍ[ℝ]) (fun _ => 0) - dirac he u x 0 (s : ℍ[ℝ]) (fun _ => 0) := by
    have hsum : imQ a = ∑ i, a i • imQ (Pi.single i 1) := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three]
    simp only [dirac, spinorDeriv, clifford, Pi.zero_apply, zero_div, zero_smul, sub_zero]
    rw [hsum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, mul_smul_comm, Quaternion.coe_mul_eq_smul, smul_smul, smul_mul_assoc]
    match_scalars <;> ring
  rw [ha, h0, sub_zero, smul_eq_zero] at key
  rcases key with hk | hk
  · exact absurd hk (by simpa using hs)
  rcases mul_eq_zero.1 hk with hk | hk
  · exact funext fun i => by
      fin_cases i
      exacts [congrArg QuaternionAlgebra.imI hk, congrArg QuaternionAlgebra.imJ hk,
        congrArg QuaternionAlgebra.imK hk]
  · have h1 := h.dotProduct_self
    have h2 : direction he u x = 0 := funext fun i => by
      fin_cases i
      exacts [congrArg QuaternionAlgebra.imI hk, congrArg QuaternionAlgebra.imJ hk,
        congrArg QuaternionAlgebra.imK hk]
    simp [h2] at h1

/-- A parallel direction has no divergence. -/
theorem IsParallelAt.sum_frameDeriv_direction_add (h : IsParallelAt he u x) :
    ∑ i, (frameDeriv e i (fun y => direction he u y i) x +
      frameDivergence he i x * direction he u x i) = 0 := by
  have hd : ∀ i, frameDeriv e i (fun y => direction he u y i) x =
      (direction he u x ⨯₃ spinVector he i x) i := fun i => by
    rw [← h.frameDeriv_eq i]
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) i)
      h.mdifferentiableAt
  simp only [hd, frameDivergence_eq_spinVector, Fin.sum_univ_three, cross_apply]
  simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  (hU : IsParallelRegion he u univ)
include hU

/-- **The perturbation of a parallel direction is closed**, tested on functions of compact
support. -/
theorem IsParallelRegion.integral_eq_zero {r : ℝ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x k, η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hwc : HasCompactSupport w) :
    ∫ x, ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] ∂frameVolume e = 0 := by
  have hdir : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => direction he u x i := fun i =>
    contMDiff_pi_space.1 (contMDiffOn_univ.1 hU.contMDiffOn_direction) i
  have hc : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun x => (r • direction he u x) i := fun i =>
    ((contMDiff_const.mul (hdir i)).of_le (by simp)).congr fun x => rfl
  simp only [hη]
  refine ((integral_sum_frameDeriv_mul_eq_neg he (c := fun x => r • direction he u x) hc hw
    hwc).2).trans ?_
  rw [neg_eq_zero]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have hd : ∀ i, frameDeriv e i (fun y => (r • direction he u y) i) x =
      r * frameDeriv e i (fun y => direction he u y i) x := fun i => by
    refine (frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ ℝ)
      ((hdir i).mdifferentiableAt (x := x) (by simp))).trans ?_
    simp
  simp only [hd]
  refine mul_eq_zero_of_right _ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ i, (r * frameDeriv e i (fun y => direction he u y i) x +
        frameDivergence he i x * (r * direction he u x i))
      = r * ∑ i, (frameDeriv e i (fun y => direction he u y i) x +
          frameDivergence he i x * direction he u x i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [(hU.isParallelAt x (mem_univ x)).sum_frameDeriv_direction_add, mul_zero]

omit hU [SigmaCompactSpace M] in
/-- The carried triples, cut off, are jets, which the operator at the constant spinor takes to the
symbol of the differential of the cut-off. -/
theorem exists_cut_conjugate {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v))
    (hv1 : ∀ x, direction he v x ⬝ᵥ direction he v x = 1) {g : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hconj : ∀ x, imQ (direction he u x) = star (g x) * imQ (direction he v x) * g x)
    {f : M → ℍ[ℝ] × (Fin 3 → ℝ)} {s : ℝ} (hψ : ∀ x, (f x).1 * g x = (s : ℍ[ℝ]))
    (ha : ∀ x, (f x).2 + conjugationForm he v g x = 0)
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he v x (f x).1 (f x).2 (J.1 x) = 0)
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθc : HasCompactSupport θ) :
    ∃ Jn : ↥(frameSobolevJets V₈ he), Jn ∈ supportedJets he (tsupport θ) ∧
      ∀ᵐ x ∂frameVolume e, (Jn.1 x).1 = θ x • ((J.1 x).1.1 * g x, (J.1 x).1.2) ∧
        tripleEquiv (linearizationSymbol he u x (s : ℍ[ℝ]) 0 (Jn.1 x)) =
          principalCLM ((0 : V₈), fun i =>
            frameDeriv e i θ x • (((J.1 x).1.1 * g x, (J.1 x).1.2) : V₈)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  let h' : M → V₈ := fun x => ((J.1 x).1.1 * g x, (J.1 x).1.2)
  set q : M → ℍ[ℝ] := fun x => θ x • g x with hqdef
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q := hθ.smul hg
  have hqd : ∀ x i, frameDeriv e i q x =
      θ x • frameDeriv e i g x + frameDeriv e i θ x • g x := fun x i =>
    (frameDeriv_fun_bilin e i (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (hθ.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))).trans (add_comm _ _)
  have hqc : HasCompactSupport q :=
    HasCompactSupport.intro hθc fun x hx => by simp [q, image_eq_zero_of_notMem_tsupport hx]
  have hd0 : ∀ i, ∀ x ∉ tsupport θ, frameDeriv e i q x = 0 := fun i x hx => by
    simp [hqd, image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  have hE := fun i => (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
  have hdq : ∀ i, Continuous (frameDeriv e i q) := fun i => continuous_frameDeriv (hE i) hq (by simp)
  have hdθ : ∀ i, Continuous (frameDeriv e i θ) := fun i => continuous_frameDeriv (hE i) hθ (by simp)
  have hJ2 : MemLp (fun x => J.1 x) 2 (frameVolume e) := Lp.memLp J.1
  have hmul : ∀ {p : M → ℍ[ℝ]} {φ : M → ℍ[ℝ]}, Continuous p → HasCompactSupport p →
      MemLp φ 2 (frameVolume e) → MemLp (fun x => φ x * p x) 2 (frameVolume e) := fun hp hpc hφ => by
    obtain ⟨C, hC⟩ := hpc.exists_bound_of_continuous hp
    exact hφ.of_le_mul (hφ.aestronglyMeasurable.mul hp.aestronglyMeasurable) (c := C)
      (ae_of_all _ fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hsmul : ∀ {p : M → ℝ} {φ : M → (Fin 3 → ℝ) × ℝ}, Continuous p → HasCompactSupport p →
      MemLp φ 2 (frameVolume e) → MemLp (fun x => p x • φ x) 2 (frameVolume e) :=
    fun hp hpc hφ => by
    obtain ⟨C, hC⟩ := hpc.exists_bound_of_continuous hp
    exact hφ.of_le_mul (hp.aestronglyMeasurable.smul hφ.aestronglyMeasurable) (c := C)
      (ae_of_all _ fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hdqc : ∀ i, HasCompactSupport (frameDeriv e i q) := fun i =>
    HasCompactSupport.intro hθc (hd0 i)
  let F : M → V₈ × (Fin 3 → V₈) := fun x => (((J.1 x).1.1 * q x, θ x • (J.1 x).1.2),
    fun i => (((J.1 x).2 i).1 * q x + (J.1 x).1.1 * frameDeriv e i q x,
      θ x • ((J.1 x).2 i).2 + frameDeriv e i θ x • (J.1 x).1.2))
  have hJd : ∀ i, MemLp (fun x => (J.1 x).2 i) 2 (frameVolume e) := memLp_pi_iff.1 hJ2.snd
  have hF : MemLp F 2 (frameVolume e) :=
    memLp_prod_iff.2 ⟨memLp_prod_iff.2 ⟨hmul hq.continuous hqc hJ2.fst.fst,
        hsmul hθ.continuous hθc hJ2.fst.snd⟩,
      memLp_pi_iff.2 fun i => memLp_prod_iff.2
        ⟨(hmul hq.continuous hqc (hJd i).fst).add (hmul (hdq i) (hdqc i) hJ2.fst.fst),
        (hsmul hθ.continuous hθc (hJd i).snd).add
          (hsmul (hdθ i) (hasCompactSupport_frameDeriv e i hθc) hJ2.fst.snd)⟩⟩
  have hFJ : (hF.toLp F : M → _) =ᵐ[frameVolume e] F := hF.coeFn_toLp
  refine ⟨⟨hF.toLp F, fun i => ?_⟩, ?_, ?_⟩
  · have hψw := ((J.2 i).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).bilin_left
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hq (hJ2.fst.fst.locallyIntegrable one_le_two)
    have hbw := ((J.2 i).clm_comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).smul_left hθ (hdθ i)
        (hJ2.fst.snd.locallyIntegrable one_le_two)
    refine (hψw.prodMk hbw).congr ?_ ?_
    all_goals filter_upwards [hFJ] with x hx
    all_goals rw [hx]
    all_goals rfl
  · filter_upwards [hFJ] with x hx hxn
    rw [hx]
    simp [F, q, image_eq_zero_of_notMem_tsupport hxn, hd0 _ x hxn,
      frameDeriv_eq_zero_of_notMem_tsupport e _ hxn]
    rfl
  filter_upwards [hFJ, hJ] with x hx hJx
  rw [hx]
  refine ⟨Prod.ext (mul_smul_comm _ _ _) rfl, ?_⟩
  have hFx : F x = θ x • tripleMulJet (g x) (fun j => frameDeriv e j g x) (J.1 x) +
      ((0 : V₈), fun i => frameDeriv e i θ x • h' x) := by
    refine Prod.ext ?_ (funext fun i => Prod.ext ?_ ?_)
    · ext <;> simp [F, q, tripleMulJet]
    · simp only [F, q, hqd, tripleMulJet, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, smul_add, h']
      abel
    · simp [F, tripleMulJet, h']
  have hT := linearizationSymbol_conjugation hv hv1 hg hg1 hconj x (f x).1 (f x).2 (J.1 x)
  rw [hψ, ha, hJx] at hT
  rw [hFx]
  have hzero : linearizationSymbol he u x (s : ℍ[ℝ]) 0
      (tripleMulJet (g x) (fun j => frameDeriv e j g x) (J.1 x)) = 0 := by
    rw [hT]
    exact Prod.ext (zero_mul _) rfl
  rw [linearizationSymbol_add, linearizationSymbol_smul, hzero, smul_zero, zero_add]
  refine (linearizationSymbol_eq_add he u x ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)) _).trans ?_
  have h0 : linearizationSymbol he u x 0 0 ((0 : V₈), (0 : Fin 3 → V₈)) = 0 := by
    have := linearizationSymbol_smul he u x 0 0 0 ((0 : V₈), (0 : Fin 3 → V₈))
    rwa [zero_smul, zero_smul] at this
  rw [h0, map_zero, map_zero, add_zero, zero_add, principalCLM_apply]

set_option maxSynthPendingDepth 3 in
/-- **The constant solution is non-degenerate**, and with it every solution which a map `g` to
the unit quaternions conjugates to it. -/
theorem IsParallelRegion.eq_zero_of_conjugate
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτc : ∀ T, IsCompact {x | τ x ≤ T}) {B : ℝ}
    (hB : ∀ x i, |frameDeriv e i τ x| ≤ B) {s : ℝ} (hs : s ≠ 0)
    {v : (x : M) → TangentSpace I x} (hv : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v))
    (hv1 : ∀ x, direction he v x ⬝ᵥ direction he v x = 1) {g : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hconj : ∀ x, imQ (direction he u x) = star (g x) * imQ (direction he v x) * g x)
    {f : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hψ : ∀ x, (f x).1 * g x = (s : ℍ[ℝ]))
    (ha : ∀ x, (f x).2 + conjugationForm he v g x = 0)
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e,
      linearizationSymbol he v x (f x).1 (f x).2 (J.1 x) = 0) : J = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hmeas : AEStronglyMeasurable (linearizationField he u fun _ => ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)))
      (frameVolume e) :=
    (continuous_linearizationField hu continuous_const).aestronglyMeasurable
  have hc : MemLp (linearizationField he u fun _ => ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ))) ∞
      (frameVolume e) := by
    refine memLp_top_of_bound hmeas (parallelBound s N) (ae_of_all _ fun x => ?_)
    exact norm_linearizationField_le_of_parallel (hU.isParallelAt x (mem_univ x)) s (hN x)
  obtain ⟨θ, hθ, hθ01, -, hθd, hθev⟩ := exists_cutoff_seq hτ hτc hB
  -- the carried triple
  let h' : M → V₈ := fun x => ((J.1 x).1.1 * g x, (J.1 x).1.2)
  have hnorm : ∀ x, ‖h' x‖ = ‖(J.1 x).1‖ := fun x => by
    have h1 : ‖g x‖ = 1 := by
      have := hg1 x
      rw [Quaternion.normSq_eq_norm_mul_self] at this
      exact (mul_self_eq_one_iff.1 this).resolve_right fun h => by linarith [norm_nonneg (g x)]
    simp only [h', Prod.norm_def, norm_mul, h1, mul_one]
  choose Jn hJns hJn using fun n =>
    exists_cut_conjugate hv hv1 hg hg1 hconj hψ ha J hJ (hθ n).1 (hθ n).2
  -- the estimate on each of them
  set T := boundedLinearization he u _ hc
  have hsq : ∀ w : Lp TripleSpace 2 (frameVolume e),
      ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂frameVolume e := fun w => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
  set K := ‖(principalCLM : V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace)‖
  have hh : Integrable (fun x => ‖(J.1 x).1‖ ^ 2) (frameVolume e) :=
    ((Lp.memLp J.1).fst.norm.integrable_sq)
  have hTto : Tendsto (fun n => ‖T (Jn n)‖ ^ 2) atTop (𝓝 0) := by
    simp only [hsq]
    rw [show (0 : ℝ) = ∫ _ : M, (0 : ℝ) ∂frameVolume e by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun x => (K * (2 * |B|)) ^ 2 * ‖(J.1 x).1‖ ^ 2)
      (fun n => (Lp.aestronglyMeasurable (T (Jn n))).norm.pow 2) (hh.const_mul _)
      (fun n => ?_) ?_
    · filter_upwards [hJn n, coeFn_boundedLinearization hc (Jn n)] with x hx hT
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hT, hx.2, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (((principalCLM).le_opNorm _).trans ?_) 2
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
      refine norm_prod_le_iff.2 ⟨by simp; positivity, (pi_norm_le_iff_of_nonneg (by positivity)).2
        fun i => ?_⟩
      rw [norm_smul, hnorm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hθd n i x).trans
        (by linarith [le_abs_self B])) (norm_nonneg _)
    · filter_upwards [ae_all_iff.2 hJn, ae_all_iff.2 fun n => coeFn_boundedLinearization hc (Jn n)]
        with x hx hT
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hθev x] with n hn
      rw [hT, (hx n).2]
      show (0 : ℝ) =
        ‖principalCLM ((0 : V₈), fun i => frameDeriv e i (θ n) x • h' x)‖ ^ 2
      have h0 : ((0 : V₈), fun i => frameDeriv e i (θ n) x • h' x) = (0 : V₈ × (Fin 3 → V₈)) :=
        Prod.ext rfl (funext fun i => by simp [hn.2])
      simp [h0]
  have hIto : Tendsto (fun n => ‖tripleIncl he (Jn n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
      (by simpa using hTto.const_mul (4 / s ^ 2))
    have h1 := abs_mul_norm_tripleIncl_le_of_parallel hU hc (fun _ _ => rfl) (hθ n).2.isCompact (subset_univ _)
      (hJns n)
    have h2 : 0 < s ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, sq_abs] at this
    linarith
  have hIlim : Tendsto (fun n => ‖tripleIncl he (Jn n)‖ ^ 2) atTop
      (𝓝 (∫ x, ‖tripleEquiv (h' x)‖ ^ 2 ∂frameVolume e)) := by
    simp only [hsq]
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ ^ 2 * ‖(J.1 x).1‖ ^ 2)
      (fun n => (Lp.aestronglyMeasurable _).norm.pow 2) (hh.const_mul _) (fun n => ?_) ?_
    · filter_upwards [hJn n, coeFn_tripleIncl he (Jn n)] with x hx hI
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hI, hx.1, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _)
        (((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans ?_) 2
      refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
      rw [norm_smul, hnorm, Real.norm_eq_abs, abs_of_nonneg (hθ01 n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ01 n x).2
    · filter_upwards [ae_all_iff.2 hJn, ae_all_iff.2 fun n => coeFn_tripleIncl he (Jn n)]
        with x hx hI
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hθev x] with n hn
      rw [hI, (hx n).1, hn.1, one_smul]
  have hint0 := tendsto_nhds_unique hIlim hIto
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) (by
    refine (hh.const_mul (‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ ^ 2)).mono'
      (((tripleEquiv.continuous.comp_aestronglyMeasurable (((Lp.memLp J.1).fst.fst
        |>.aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable).prodMk
          (Lp.memLp J.1).fst.snd.aestronglyMeasurable))).norm.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _) 2)).1 hint0
  filter_upwards [hae] with x hx
  have : h' x = 0 := tripleEquiv.injective (by simpa using hx)
  have hn := hnorm x
  rw [this, norm_zero] at hn
  exact norm_eq_zero.1 hn.symm

end SeibergWitten.Cylinder

end
