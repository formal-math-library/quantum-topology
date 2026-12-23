/-
Monopoles of long necks near glued configurations are gauge equivalent only for conjugate limits.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationLimit
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Lemmas.SeibergWitten.Compactness.Cover
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate

/-!
# Separation of glued configurations

A monopole of a smooth perturbation is the image of a smooth solution under `exp (i f)`, so it is
a limit in square mean of smooth configurations conjugate to that solution, and two gauge
equivalent monopoles are as close as wished to two conjugate smooth configurations; the same holds
for their images under conjugations to two other fields.  Carried to the manifold with ends, limits
of conjugate configurations are conjugate.  So configurations glued from monopoles which are not
conjugate have near them, on long necks, no monopoles which are gauge equivalent as monopoles of
one field.

## Main results

* `SeibergWitten.Cylinder.exists_conjugate_tendsto`: monopoles as limits of smooth ones.
* `SeibergWitten.Cylinder.exists_conjugate_near_of_gaugeEquivalent`: near conjugate configurations.
* `SeibergWitten.Cylinder.exists_conjugate_near_of_conjugation`: the same after conjugations.
* `SeibergWitten.Cylinder.isConjugate_of_conjugate_near_tendsto`: the limits are conjugate.
* `SeibergWitten.Cylinder.eq_of_glued_gaugeEquivalent`: the separation.
-/

open scoped Manifold ContDiff Topology ENNReal Quaternion ComplexConjugate
open Set Filter Quaternion Manifold MeasureTheory Module Manifold.FrameHodge

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

section Closed

variable {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **A monopole is a limit in square mean of smooth configurations** conjugate to a smooth
solution gauge equivalent to it. -/
theorem exists_conjugate_tendsto (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {m : Configuration he}
    (hm : IsMonopole he u η m) :
    ∃ (f : M → C₇) (c : Configuration he) (g : ℕ → M → C₇), ContMDiff I 𝓘(ℝ, C₇) ∞ f ∧
      (∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x)) ∧
      GaugeEquivalent he u m c ∧
      (∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (g n) ∧ IsConjugate he (u, f) (u, g n)) ∧
      Tendsto (fun n => eLpNorm (fun x => g n x - (m.1 x).1) 2 (frameVolume e)) atTop (𝓝 0) := by
  obtain ⟨P, hP⟩ := SobolevEmbedding.exists_jetComp he
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨c, F, dF, hmc, hF, hdF, hexp, hdiv⟩ := exists_coclosed_exp hP hE hu m
  obtain ⟨f, hf, hcf⟩ := exists_contMDiff_ae_eq_of_isMonopole he hu hE hη
    ((hmc.isMonopole_iff hE).1 hm) hdiv
  obtain ⟨w, hw, hw2, hdw⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto he hF
    (fun i => (hdF i).2) fun i => (hdF i).1
  have hn1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  have hn2 : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => direction_sq_add_sq_add_sq he u (hu.2 x)
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hwd : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i (w n)) := fun n i =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hw n)
  set g : ℕ → M → C₇ := fun n x =>
    (spinorSMul (direction he u x) (Complex.exp (w n x * Complex.I)) (f x).1,
      fun i => (f x).2 i - 2 * frameDeriv e i (w n) x) with hg
  have hgs : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (g n) := fun n => by
    have h1 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (ℝ × ℍ[ℝ]) =>
        spinorSMul p.1 (Complex.exp (p.2.1 * Complex.I)) p.2.2 := by
      have hz : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (ℝ × ℍ[ℝ]) =>
          Complex.exp (p.2.1 * Complex.I) :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
          contDiff_const).cexp
      have hq : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (ℝ × ℍ[ℝ]) => p.2.2 *
          ((Complex.exp (p.2.1 * Complex.I)).re • (1 : ℍ[ℝ]) -
            (Complex.exp (p.2.1 * Complex.I)).im • imQCLM p.1) :=
        (contDiff_snd.comp contDiff_snd).mul
          (((Complex.reCLM.contDiff.comp hz).smul contDiff_const).sub
            ((Complex.imCLM.contDiff.comp hz).smul (imQCLM.contDiff.comp contDiff_fst)))
      convert hq using 2 with p
      simp only [spinorSMul, imQCLM_apply]
      congr 2
      ext <;> simp
    exact (h1.comp_contMDiff (hdir.prodMk_space ((hw n).prodMk_space
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)))).prodMk_space
      (contMDiff_pi_space.2 fun i => (((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).contMDiff.comp hf).sub
          (contMDiff_const.mul (hwd n i)))
  refine ⟨f, c, g, hf, hcf, hmc, fun n => ⟨hgs n, ?_⟩, ?_⟩
  · refine (isConjugate_self_iff hdir hn1).2
      ⟨fun x => Complex.exp ((-w n x : ℝ) * Complex.I), ?_, fun x => norm_expI _, fun x => ⟨?_,
        fun i => ?_⟩⟩
    · exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp :
        ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I)).comp_contMDiff (hw n).neg
    · show spinorSMul _ _ _ = _
      congr 1
      rw [← Complex.exp_conj]
      simp
    · have hneg : frameDeriv e i (fun y => -w n y) x = -frameDeriv e i (w n) x := by
        simp only [frameDeriv]
        exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
          (mfderiv_neg (I := I) (f := w n) (x := x))
      show (f x).2 i - 2 * frameDeriv e i (w n) x = _
      rw [frameDeriv_expI ((hw n).neg.mdifferentiableAt (by simp)) i, hneg, ← Complex.exp_conj,
        mul_smul_comm, mul_left_comm, ← Complex.exp_add]
      simp [sub_eq_add_neg]
  · obtain ⟨B, hB⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
      hf.continuous.fst.continuousOn
    have hbd : ∀ n, ∀ᵐ x ∂frameVolume e, ‖g n x - (m.1 x).1‖ ≤
        max B 0 * |w n x - F x| + ∑ i, 2 * |frameDeriv e i (w n) x - dF i x| := fun n => by
      filter_upwards [hexp, hcf] with x hx hx'
      rw [hx'] at hx
      have hφ : (m.1 x).1.1 =
          spinorSMul (direction he u x) (Complex.exp (F x * Complex.I)) (f x).1 := by
        rw [hx.1, spinorSMul_spinorSMul (hn2 x), ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero]
        simp [spinorSMul]
      have hsum : 0 ≤ ∑ i, 2 * |frameDeriv e i (w n) x - dF i x| :=
        Finset.sum_nonneg fun i _ => by positivity
      refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      · rw [Prod.fst_sub, hφ, hg, ← spinorSMul_sub_left, norm_spinorSMul_eq (hn2 x)]
        refine le_trans ?_ (le_add_of_nonneg_right hsum)
        rw [mul_comm]
        exact mul_le_mul ((hB x (mem_univ x)).trans (le_max_left _ _)) (norm_expI_sub_le _ _)
          (norm_nonneg _) (le_max_right _ _)
      · have ha : (m.1 x).1.2 i = (f x).2 i - 2 * dF i x := by
          have h2 := congrFun hx.2 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
          linarith
        rw [Prod.snd_sub, Pi.sub_apply, ha, hg, Real.norm_eq_abs]
        refine le_trans (le_of_eq ?_) ((Finset.single_le_sum
          (f := fun k => 2 * |frameDeriv e k (w n) x - dF k x|) (fun k _ => by positivity)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity)))
        rw [show (f x).2 i - 2 * frameDeriv e i (w n) x - ((f x).2 i - 2 * dF i x) =
          (-2) * (frameDeriv e i (w n) x - dF i x) by ring, abs_mul]
        norm_num
    have hlim : Tendsto (fun n => ENNReal.ofReal (max B 0) *
        eLpNorm (w n - F) 2 (frameVolume e) + ∑ i : Fin 3, ENNReal.ofReal 2 *
          eLpNorm (frameDeriv e i (w n) - dF i) 2 (frameVolume e)) atTop (𝓝 0) := by
      have h1 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (max B 0)) hw2
        (Or.inr ENNReal.ofReal_ne_top)).add (tendsto_finsetSum (Finset.univ : Finset (Fin 3))
          fun i _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2) (hdw i)
            (Or.inr ENNReal.ofReal_ne_top))
      rw [mul_zero, mul_zero, Finset.sum_const_zero, add_zero] at h1
      exact h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => ?_
    have hwm : AEStronglyMeasurable (fun x => max B 0 * |w n x - F x|) (frameVolume e) :=
      (continuous_abs.comp_aestronglyMeasurable
        (f := fun x => w n x - F x) ((hw n).continuous.aestronglyMeasurable.sub hF.1)).const_mul _
    have hdm : ∀ i, AEStronglyMeasurable (fun x => 2 * |frameDeriv e i (w n) x - dF i x|)
        (frameVolume e) := fun i =>
      (continuous_abs.comp_aestronglyMeasurable (f := fun x => frameDeriv e i (w n) x - dF i x)
        ((hwd n i).continuous.aestronglyMeasurable.sub (hdF i).2.1)).const_mul _
    refine (eLpNorm_mono_ae_real (hbd n)).trans
      ((eLpNorm_add_le hwm (?_ : AEStronglyMeasurable
        (fun x => ∑ i, 2 * |frameDeriv e i (w n) x - dF i x|) _) one_le_two).trans
        (add_le_add ?_ ?_))
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => hdm i
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => le_of_eq (by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (le_max_right B 0), Pi.sub_apply,
          Real.norm_eq_abs])) 2
    · rw [show (fun x => ∑ i, 2 * |frameDeriv e i (w n) x - dF i x|) =
        ∑ i, fun x => 2 * |frameDeriv e i (w n) x - dF i x| from
          funext fun x => by rw [Finset.sum_apply]]
      exact (eLpNorm_sum_le (fun i _ => hdm i) one_le_two).trans (Finset.sum_le_sum fun i _ =>
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => le_of_eq (by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_two, Pi.sub_apply, Real.norm_eq_abs])) 2)

/-- **Gauge equivalent monopoles are as close as wished to conjugate smooth configurations.** -/
theorem exists_conjugate_near_of_gaugeEquivalent (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {m m' : Configuration he}
    (hm : IsMonopole he u η m) (h : GaugeEquivalent he u m m') {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f f' : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ f ∧ ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧
      IsConjugate he (u, f) (u, f') ∧
      eLpNorm (fun x => f x - (m.1 x).1) 2 (frameVolume e) ≤ ε ∧
      eLpNorm (fun x => f' x - (m'.1 x).1) 2 (frameVolume e) ≤ ε := by
  obtain ⟨f, c, g, hf, hc, hmc, hg, hlim⟩ := exists_conjugate_tendsto hE hu hη hm
  obtain ⟨f', c', g', hf', hc', hmc', hg', hlim'⟩ :=
    exists_conjugate_tendsto hE hu hη ((h.isMonopole_iff hE).1 hm)
  have hff : IsConjugate he (u, f) (u, f') :=
    (isConjugate_iff_gaugeEquivalent hE hu hf hf' hc hc').2
    (hmc.symm.trans hE (h.trans hE hmc'))
  obtain ⟨n, h1, h2⟩ :=
    ((hlim.eventually (ge_mem_nhds hε)).and (hlim'.eventually (ge_mem_nhds hε))).exists
  exact ⟨g n, g' n, (hg n).1, (hg' n).1, (hg n).2.symm.trans (hff.trans (hg' n).2), h1, h2⟩

/-- **After conjugations to two fields** gauge equivalent monopoles are as close as wished to two
conjugate smooth configurations of these fields. -/
theorem exists_conjugate_near_of_conjugation (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    {v v' : (x : M) → TangentSpace I x} {g g' : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hgc : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    (hg' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g') (hg1' : ∀ x, normSq (g' x) = 1)
    (hgc' : ∀ x, imQ (direction he v' x) = star (g' x) * imQ (direction he u x) * g' x)
    {m m' p p' : Configuration he}
    (hp : ∀ᵐ x ∂frameVolume e,
      (p.1 x).1 = ((m.1 x).1.1 * g x, (m.1 x).1.2 + conjugationForm he u g x))
    (hp' : ∀ᵐ x ∂frameVolume e,
      (p'.1 x).1 = ((m'.1 x).1.1 * g' x, (m'.1 x).1.2 + conjugationForm he u g' x))
    (hm : IsMonopole he u η m) (h : GaugeEquivalent he u m m') {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f f' : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ f ∧ ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧
      IsConjugate he (v, f) (v', f') ∧
      eLpNorm (fun x => f x - (p.1 x).1) 2 (frameVolume e) ≤ ε ∧
      eLpNorm (fun x => f' x - (p'.1 x).1) 2 (frameVolume e) ≤ ε := by
  obtain ⟨f, f', hf, hf', hff, hle, hle'⟩ :=
    exists_conjugate_near_of_gaugeEquivalent hE hu hη hm h hε
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hsm : ∀ {k : M → ℍ[ℝ]} {a : M → C₇}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ k →
      ContMDiff I 𝓘(ℝ, C₇) ∞ a →
      ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => ((a x).1 * k x, (a x).2 + conjugationForm he u k x) :=
    fun hk ha => (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp ha) hk).prodMk_space
      (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp ha).add
        (contMDiff_conjugationForm hdir hk))
  -- multiplication by a unit quaternion keeps the distance
  have hdist : ∀ {k : M → ℍ[ℝ]} {a : M → C₇} {q r : Configuration he}, (∀ x, normSq (k x) = 1) →
      (∀ᵐ x ∂frameVolume e,
        (r.1 x).1 = ((q.1 x).1.1 * k x, (q.1 x).1.2 + conjugationForm he u k x)) →
      eLpNorm (fun x => ((a x).1 * k x, (a x).2 + conjugationForm he u k x) - (r.1 x).1) 2
        (frameVolume e) = eLpNorm (fun x => a x - (q.1 x).1) 2 (frameVolume e) := by
    intro k a q r hk hr
    refine eLpNorm_congr_norm_ae (hr.mono fun x hx => ?_)
    have h1 : ‖k x‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
        ← Quaternion.normSq_eq_norm_mul_self, hk x]
    rw [hx, Prod.mk_sub_mk, ← sub_mul, add_sub_add_right_eq_sub, Prod.norm_def, Prod.norm_def,
      norm_mul, h1, mul_one, Prod.fst_sub, Prod.snd_sub]
  refine ⟨_, _, hsm hg hf, hsm hg' hf', ?_, (hdist hg1 hp).trans_le hle,
    (hdist hg1' hp').trans_le hle'⟩
  exact (show IsConjugate he (u, f) (v, _) from ⟨g, hg, hg1, hgc, fun _ => rfl⟩).symm.trans
    (hff.trans ⟨g', hg', hg1', hgc', fun _ => rfl⟩)

end Closed

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u' : (x : N) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- The one-form of a conjugation read along an identification. -/
theorem conjugationForm_comp {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    {j : OpenPartialHomeomorph N M} (hj : IsFrameIdentification e' e j) {x : N}
    (hx : x ∈ j.source) (hdir : direction he' u' x = direction he u (j x)) {g : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    conjugationForm he' u' (g ∘ j) x = conjugationForm he u g (j x) := by
  funext i
  simp only [conjugationForm, mulFrameVec, hdir,
    hj.frameDeriv_comp hx i (hg.mdifferentiableAt (by simp)), Function.comp_apply]

omit [T2Space M] [CompactSpace M] in
/-- **Limits of nearly conjugate configurations are conjugate**: if configurations of two fields
are as close as wished to conjugate smooth ones, their limits on the manifold with ends are
conjugate. -/
theorem isConjugate_of_conjugate_near_tendsto {w : (x : N) → TangentSpace I x}
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I N)) ∧ ∀ x, u' x ≠ 0)
    {e : ℕ → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    {u v : ℕ → (x : M) → TangentSpace I x}
    {j : ℕ → OpenPartialHomeomorph N M} (hj : ∀ n, IsFrameIdentification e' (e n) (j n))
    (hdir : ∀ n, ∀ x ∈ (j n).source, direction he' u' x = direction (he n) (u n) (j n x))
    (hdir' : ∀ n, ∀ x ∈ (j n).source, direction he' w x = direction (he n) (v n) (j n x))
    (hsrc : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ (j n).source)
    {m m' : ∀ n, Configuration (he n)}
    (hnear : ∀ n, ∀ ε : ℝ≥0∞, 0 < ε → ∃ f f' : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ f ∧
      ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧ IsConjugate (he n) (u n, f) (v n, f') ∧
      eLpNorm (fun x => f x - ((m n).1 x).1) 2 (frameVolume (e n)) ≤ ε ∧
      eLpNorm (fun x => f' x - ((m' n).1 x).1) 2 (frameVolume (e n)) ≤ ε)
    {F F' : N → C₇} (hF : ContMDiff I 𝓘(ℝ, C₇) ∞ F) (hF' : ContMDiff I 𝓘(ℝ, C₇) ∞ F')
    (hlim : ∀ K, IsCompact K → Tendsto (fun n => eLpNorm
      (fun x => ((m n).1 (j n x)).1 - F x) 2
        ((frameVolume e').restrict (K ∩ (j n).source))) atTop (𝓝 0))
    (hlim' : ∀ K, IsCompact K → Tendsto (fun n => eLpNorm
      (fun x => ((m' n).1 (j n x)).1 - F' x) 2
        ((frameVolume e').restrict (K ∩ (j n).source))) atTop (𝓝 0)) :
    IsConjugate he' (u', F) (w, F') := by
  have hex := fun n : ℕ => hnear n ((n : ℝ≥0∞) + 1)⁻¹ (by simp)
  choose f f' hf hf' hconj hle hle' using hex
  choose g hgs hg1 hgc hgf using hconj
  have hmeas : ∀ {a : ℕ → M → C₇}, (∀ n, Continuous (a n)) → ∀ n,
      AEStronglyMeasurable ((j n).source.indicator (a n ∘ j n)) (frameVolume e') := fun ha n =>
    (aestronglyMeasurable_indicator_iff (j n).open_source.measurableSet).2
      (((ha n).comp_continuousOn (j n).continuousOn).aestronglyMeasurable
        (j n).open_source.measurableSet)
  -- the configurations carried to the manifold with ends converge
  have hto : ∀ {a : ℕ → M → C₇}, (∀ n, Continuous (a n)) → ∀ {p : ∀ n, Configuration (he n)}
      {G : N → C₇}, Continuous G →
      (∀ n, eLpNorm (fun x => a n x - ((p n).1 x).1) 2 (frameVolume (e n)) ≤
        ((n : ℝ≥0∞) + 1)⁻¹) → ∀ K, IsCompact K →
      Tendsto (fun n => eLpNorm (fun x => ((p n).1 (j n x)).1 - G x) 2
        ((frameVolume e').restrict (K ∩ (j n).source))) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => (j n).source.indicator (a n ∘ j n) x - G x) 2
        ((frameVolume e').restrict K)) atTop (𝓝 0) := by
    intro a ha p G hG hle K hK hp
    have h1 := ((ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
      (f₂ := fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) fun n => by simp).add hp
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ((hsrc K hK).mono fun n hn => ?_)
    rw [inter_eq_left.2 hn]
    set q : M → C₇ := fun y => a n y - ((p n).1 y).1
    have hq : MemLp q 2 (frameVolume (e n)) :=
      ⟨(ha n).aestronglyMeasurable.sub
        (continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (p n).1)),
        (hle n).trans_lt (by simp)⟩
    obtain ⟨hqm, hqle⟩ := (hj n).memLp_indicator_comp hq
    have hpm : AEStronglyMeasurable (fun x => ((p n).1 (j n x)).1 - G x)
        ((frameVolume e').restrict K) := by
      refine AEStronglyMeasurable.sub ?_ hG.aestronglyMeasurable
      refine (((hmeas ha n).sub hqm.1).restrict (s := K)).congr ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp [indicator_of_mem (hn hx), q]
    calc eLpNorm (fun x => (j n).source.indicator (a n ∘ j n) x - G x) 2
          ((frameVolume e').restrict K)
        = eLpNorm ((fun x => (j n).source.indicator (q ∘ j n) x) +
            fun x => ((p n).1 (j n x)).1 - G x) 2 ((frameVolume e').restrict K) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
          simp [indicator_of_mem (hn hx), q]
      _ ≤ _ := (eLpNorm_add_le hqm.1.restrict hpm one_le_two).trans (add_le_add
          (((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hqle).trans (hle n)) le_rfl)
  refine isConjugate_of_tendsto hu' (U := fun n => (j n).source) (fun n => (j n).open_source) hsrc
    (g := fun n => g n ∘ j n) (fun n => (hgs n).comp_contMDiffOn (hj n).contMDiffOn)
    (fun n y hy => ⟨hg1 n _, by rw [hdir n y hy, hdir' n y hy]; exact hgc n _⟩) hF hF'
    (f := fun n => (j n).source.indicator (f n ∘ j n))
    (f' := fun n => (j n).source.indicator (f' n ∘ j n))
    (hmeas fun n => (hf n).continuous) (hmeas fun n => (hf' n).continuous)
    (fun n => ae_of_all _ fun x hx => ?_)
    (fun K hK => hto (fun n => (hf n).continuous) hF.continuous hle K hK (hlim K hK))
    (fun K hK => hto (fun n => (hf' n).continuous) hF'.continuous hle' K hK (hlim' K hK))
  simp only [indicator_of_mem hx, Function.comp_apply]
  rw [conjugationForm_comp (hj n) hx (hdir n x hx) (hgs n)]
  exact hgf n (j n x)

/-- **Separation of glued configurations**: let conjugations carry one field to the fields of the
indices.  If the monopoles on the manifold with ends of two indices are conjugate only when these
are equal, monopoles approaching their glued configurations come from gauge equivalent monopoles of
the one field only then. -/
theorem eq_of_glued_gaugeEquivalent (hE : finrank ℝ E = 3) {α ι : Type*} {l : Filter α}
    {e : α → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    {u : α → (x : M) → TangentSpace I x}
    (hu : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u n x⟩ : TangentBundle I M)) ∧
      ∀ x, u n x ≠ 0)
    {η : α → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η n x ![e n i x, e n j x])
    {v : α → ι → (x : M) → TangentSpace I x} {g : α → ι → M → ℍ[ℝ]}
    (hg : ∀ n i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (g n i)) (hg1 : ∀ n i x, normSq (g n i x) = 1)
    (hgc : ∀ n i x, imQ (direction (he n) (v n i) x) =
      star (g n i x) * imQ (direction (he n) (u n) x) * g n i x)
    {Q : ∀ n, ι → (Configuration (he n) ≃ Configuration (he n))}
    (hQ : ∀ n i m, ∀ᵐ x ∂frameVolume (e n), ((Q n i m).1 x).1 =
      ((m.1 x).1.1 * g n i x, (m.1 x).1.2 + conjugationForm (he n) (u n) (g n i) x))
    (hQm : ∀ n i m, IsMonopole (he n) (u n) (η n) m ↔ IsMonopole (he n) (v n i) (η n) (Q n i m))
    {w : ι → (x : N) → TangentSpace I x}
    {η' : ι → (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {j : α → OpenPartialHomeomorph N M} {δ : α → ℝ} {χ : α → N → ℝ} {χ' : α → M → ℝ}
    {A : α → Set N}
    (hG : ∀ n i, IsGlueing (he n) he' (v n i) (w i) (η n) (η' i) (j n) (δ n) (χ n) (χ' n) (A n))
    (hA : ∀ x, ∀ᶠ n in l, x ∉ A n) (hsrc : ∀ K, IsCompact K → ∀ᶠ n in l, K ⊆ (j n).source)
    (hw : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, w i x⟩ : TangentBundle I N)) ∧
      ∀ x, w i x ≠ 0)
    {R : ∀ n, ι → Configuration (he n)} {d : ι → Configuration he'}
    {c : ∀ n, ι → Configuration (he n)} (hc : ∀ n i, IsGlued (j n) (χ' n) (R n i) (d i) (c n i))
    {F : ι → N → C₇} (hF : ∀ i, ContMDiff I 𝓘(ℝ, C₇) ∞ (F i))
    (hFd : ∀ n i, ∀ᵐ x ∂frameVolume e', x ∈ (j n).source →
      F i x = ((R n i).1 (j n x)).1 + ((d i).1 x).1)
    (hinj : ∀ i i', IsConjugate he' (w i, F i) (w i', F i') → i = i')
    (φ : ℕ → α) (i i' : ι) (h k : ∀ m, Configuration (he (φ m))) (hφ : Tendsto φ atTop l)
    (hh : Tendsto (fun m => ‖h m‖) atTop (𝓝 0)) (hk : Tendsto (fun m => ‖k m‖) atTop (𝓝 0))
    (hhk : ∀ m, IsMonopole (he (φ m)) (v (φ m) i) (η (φ m)) (c (φ m) i + h m) ∧
      IsMonopole (he (φ m)) (v (φ m) i') (η (φ m)) (c (φ m) i' + k m) ∧
      GaugeEquivalent (he (φ m)) (u (φ m)) ((Q (φ m) i).symm (c (φ m) i + h m))
        ((Q (φ m) i').symm (c (φ m) i' + k m))) : i = i' := by
  have hlim : ∀ (i : ι) (h : ∀ m, Configuration (he (φ m))),
      Tendsto (fun m => ‖h m‖) atTop (𝓝 0) → ∀ K : Set N, IsCompact K →
      Tendsto (fun m => eLpNorm (fun x => ((c (φ m) i + h m).1 (j (φ m) x)).1 - F i x) 2
        ((frameVolume e').restrict (K ∩ (j (φ m)).source))) atTop (𝓝 0) := by
    intro i h hh K _
    have hd2 : MemLp (fun x => ((d i).1 x).1) 2 (frameVolume e') :=
      (ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇)).comp_memLp' (Lp.memLp (d i).1)
    have htail : Tendsto (fun m => eLpNorm ((A (φ m)).indicator fun x => ((d i).1 x).1) 2
        (frameVolume e')) atTop (𝓝 0) :=
      tendsto_eLpNorm_indicator one_le_two ENNReal.ofNat_ne_top hd2
        (fun m => (hG _ i).measurableSet) fun x => hφ.eventually (hA x)
    have hsum : Tendsto (fun m => 2 * eLpNorm ((A (φ m)).indicator fun x => ((d i).1 x).1) 2
        (frameVolume e') + ENNReal.ofReal ‖h m‖) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul htail (Or.inr (by simp))).add
        (ENNReal.tendsto_ofReal hh)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun m => ?_
    obtain ⟨hid, hcut, -, -, -, hAm, hone⟩ := hG (φ m) i
    have hh1 : MemLp (fun y => ((h m).1 y).1) 2 (frameVolume (e (φ m))) :=
      (ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇)).comp_memLp' (Lp.memLp (h m).1)
    have hh2 : eLpNorm (fun y => ((h m).1 y).1) 2 (frameVolume (e (φ m))) ≤
        ENNReal.ofReal ‖h m‖ := by
      refine (eLpNorm_mono fun y => norm_fst_le ((h m).1 y)).trans (le_of_eq ?_)
      rw [show ‖h m‖ = ‖(h m).1‖ from rfl, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    obtain ⟨hhm, hhle⟩ := hid.memLp_indicator_comp hh1
    set a : N → ℝ := (A (φ m)).indicator fun x => 2 * ‖((d i).1 x).1‖
    set b : N → ℝ := fun x =>
      ‖(j (φ m)).source.indicator ((fun y => ((h m).1 y).1) ∘ j (φ m)) x‖
    have hpt : ∀ᵐ x ∂frameVolume e', x ∈ (j (φ m)).source →
        ‖((c (φ m) i + h m).1 (j (φ m) x)).1 - F i x‖ ≤ (a + b) x := by
      filter_upwards [hid.ae_eq_comp (Lp.coeFn_add (c (φ m) i).1 (h m).1),
        hid.ae_eq_comp (hc (φ m) i), hFd (φ m) i] with x h1 h2 h3 hx
      rw [Submodule.coe_add, h1 hx, Pi.add_apply, Prod.fst_add, h2 hx, Prod.fst_add, h3 hx,
        (j (φ m)).left_inv hx, hcut.apply_eq x hx]
      have e1 : ∀ r p q : C₇, r + χ (φ m) x • p + q - (r + p) = (χ (φ m) x - 1) • p + q :=
        fun r p q => by
          rw [sub_smul, one_smul]
          abel
      rw [e1, Pi.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (by
        simp only [b, indicator_of_mem hx, Function.comp_apply])))
      by_cases hxA : x ∈ A (φ m)
      · simp only [a, indicator_of_mem hxA, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith [abs_sub (χ (φ m) x) 1, abs_one (α := ℝ), hcut.abs_le_left x]
      · simp only [a, indicator_of_notMem hxA, (hone x hx hxA).1, sub_self, zero_smul, norm_zero]
        exact le_rfl
    have hres : ∀ᵐ x ∂(frameVolume e').restrict (K ∩ (j (φ m)).source),
        ‖((c (φ m) i + h m).1 (j (φ m) x)).1 - F i x‖ ≤ (a + b) x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        ((ae_restrict_iff' (j (φ m)).open_source.measurableSet).2 hpt)
    refine ((eLpNorm_mono_ae_real hres).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
      ((eLpNorm_add_le ((hd2.1.norm.const_mul 2).indicator hAm) hhm.1.norm one_le_two).trans
        (add_le_add ?_ (((eLpNorm_norm _).trans_le hhle).trans hh2)))
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := (A (φ m)).indicator fun x => ((d i).1 x).1)
      (c := 2) (ae_of_all _ fun x => ?_) 2).trans_eq (by rw [ENNReal.ofReal_ofNat])
    by_cases hxA : x ∈ A (φ m)
    · simp [indicator_of_mem hxA]
    · simp [indicator_of_notMem hxA]
  refine hinj i i' (isConjugate_of_conjugate_near_tendsto (hw i) (fun m => (hG _ i).identification)
    (fun m => (hG _ i).direction_eq) (fun m => (hG _ i').direction_eq)
    (fun K hK => hφ.eventually (hsrc K hK)) (fun m ε hε => ?_) (hF i) (hF i') (hlim i h hh)
    (hlim i' k hk))
  have hp : ∀ (i : ι) p, ∀ᵐ x ∂frameVolume (e (φ m)), (p.1 x).1 =
      ((((Q (φ m) i).symm p).1 x).1.1 * g (φ m) i x, (((Q (φ m) i).symm p).1 x).1.2 +
        conjugationForm (he (φ m)) (u (φ m)) (g (φ m) i) x) := fun i p => by
    simpa only [Equiv.apply_symm_apply] using hQ (φ m) i ((Q (φ m) i).symm p)
  exact exists_conjugate_near_of_conjugation hE (hu _) (hη _) (hg _ i) (hg1 _ i) (hgc _ i)
    (hg _ i') (hg1 _ i') (hgc _ i') (hp i _) (hp i' _)
    ((hQm _ i _).2 (by rw [Equiv.apply_symm_apply]; exact (hhk m).1)) (hhk m).2.2 hε

end SeibergWitten.Cylinder
