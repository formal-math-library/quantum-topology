/-
Smoothness along the cone-locus gives smoothness on it.
-/
import Canon.Lemmas.Topology.Conical.Calculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The cone-locus of a basic

A map which is `C^k` along the cone-locus of a basic is `C^k` on it; for empty links, where the
basic is its cone-locus, this is the converse of `ConicallyContDiffAlong.of_contDiffOn`. The
derivative along the cone-locus is additive in the tangent, as the defining limit is joint in the
base point.

## Main results

* `Topology.ConicallyContDiffAlong.contDiffOn`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- A function whose right difference quotients converge, jointly in time, base point and
direction, to a continuous function of the direction is differentiable. -/
theorem hasFDerivAt_of_tendsto_quotient {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {V : Set E}
    (hV : IsOpen V) {p : E} (hp : p ∈ V) {D : E → F} (hDc : Continuous D)
    (h : ∀ v, Tendsto (fun q : ℝ≥0 × (E × E) =>
        ((q.1 : ℝ))⁻¹ • (f (q.2.1 + (q.1 : ℝ) • q.2.2) - f q.2.1))
      (𝓝[{q | 0 < q.1 ∧ q.2.1 ∈ V ∧ q.2.1 + (q.1 : ℝ) • q.2.2 ∈ V}] ((0 : ℝ≥0), (p, v)))
      (𝓝 (D v))) :
    ∃ L : E →L[ℝ] F, HasFDerivAt f L p ∧ ∀ v, L v = D v := by
  have hmove : ∀ v w : E, ∀ u : ℝ≥0 → E, Tendsto u (𝓝[>] 0) (𝓝 p) →
      Tendsto (fun t : ℝ≥0 => ((t : ℝ))⁻¹ • (f (u t + (t : ℝ) • v) - f (u t)))
        (𝓝[>] 0) (𝓝 (D v)) := by
    intro v _ u hu
    refine (h v).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ :
      Tendsto (fun t : ℝ≥0 => (t, (u t, v))) _ _)
    · exact (tendsto_id'.2 nhdsWithin_le_nhds).prodMk_nhds (hu.prodMk_nhds tendsto_const_nhds)
    · have hsum : Tendsto (fun t : ℝ≥0 => u t + (t : ℝ) • v) (𝓝[>] 0) (𝓝 p) := by
        simpa using hu.add ((((NNReal.continuous_coe.tendsto 0).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0)).smul_const v))
      filter_upwards [self_mem_nhdsWithin, hu.eventually_mem (hV.mem_nhds hp),
        hsum.eventually_mem (hV.mem_nhds hp)] with t ht h₁ h₂
      exact ⟨ht, h₁, h₂⟩
  have hadd : ∀ v w, D (v + w) = D v + D w := by
    intro v w
    have hu : Tendsto (fun t : ℝ≥0 => p + (t : ℝ) • v) (𝓝[>] 0) (𝓝 p) := by
      simpa using (((NNReal.continuous_coe.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0)).smul_const v).const_add p
    refine tendsto_nhds_unique (hmove (v + w) 0 (fun _ => p) tendsto_const_nhds) ?_
    refine ((hmove v 0 (fun _ => p) tendsto_const_nhds).add (hmove w 0 _ hu)).congr fun t => ?_
    simp only [smul_add, ← smul_add ((t : ℝ))⁻¹, add_assoc, sub_add_sub_cancel']
  let L : E →L[ℝ] F := (AddMonoidHom.mk' D hadd).toRealLinearMap hDc
  refine ⟨L, ?_, fun v => rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ v ∈ Metric.sphere (0 : E) 1,
      0 < t → p + (t : ℝ) • v ∈ V →
        ‖((t : ℝ))⁻¹ • (f (p + (t : ℝ) • v) - f p) - D v‖ < ε := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v _ => ?_
    have hincl : Tendsto (fun z : ℝ≥0 × E => (z.1, (p, z.2))) (𝓝 (0, v)) (𝓝 ((0 : ℝ≥0), (p, v))) :=
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto _
    have hD : ∀ᶠ z : ℝ≥0 × E in 𝓝 (0, v), dist (D z.2) (D v) < ε / 2 :=
      ((hDc.comp continuous_snd).tendsto (0, v)).eventually
        (Metric.ball_mem_nhds (D v) (half_pos hε))
    have hq := hincl.eventually (eventually_nhdsWithin_iff.1
      ((h v).eventually (Metric.ball_mem_nhds (D v) (half_pos hε))))
    filter_upwards [hD, hq] with z h₁ h₂ ht hmem
    rw [← dist_eq_norm]
    calc dist _ (D z.2) ≤ _ + dist (D z.2) (D v) := dist_triangle_right _ _ (D v)
      _ < ε / 2 + ε / 2 := add_lt_add (h₂ ⟨ht, hp, hmem⟩) h₁
      _ = ε := add_halves ε
  have hnorm : Tendsto (fun v : E => ‖v‖₊) (𝓝 0) (𝓝 0) :=
    continuous_nnnorm.tendsto' _ _ nnnorm_zero
  have hin : ∀ᶠ v in 𝓝 (0 : E), p + v ∈ V :=
    ((continuous_const.add continuous_id).tendsto' (0 : E) p (by simp)).eventually_mem
      (hV.mem_nhds hp)
  filter_upwards [hnorm.eventually hev, hin] with v hv hpv
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have ht : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv0
  have hsmul : ((‖v‖₊ : ℝ≥0) : ℝ) • (‖v‖⁻¹ • v) = v := by
    rw [coe_nnnorm, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have := hv (‖v‖⁻¹ • v) (by simp [norm_smul, ht.ne']) (nnnorm_pos.2 hv0) (by rwa [hsmul])
  rw [hsmul, coe_nnnorm] at this
  have hL : L v = ‖v‖ • D (‖v‖⁻¹ • v) := by
    show L v = ‖v‖ • L (‖v‖⁻¹ • v)
    rw [map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have heq : f (p + v) - f p - L v =
      ‖v‖ • (‖v‖⁻¹ • (f (p + v) - f p) - D (‖v‖⁻¹ • v)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, hL]
  rw [heq, norm_smul, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right this.le (norm_nonneg v)

/-- A map which is `C^k` along the cone-locus is `C^k` on it. -/
theorem ConicallyContDiffAlong.contDiffOn {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {k : ℕ} :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y)}
      {g : E × OpenCone Y → F × OpenCone Z}, IsOpen U → ConicallyContDiffAlong k E F U g →
        ContDiffOn ℝ k (fun p => (g (p, OpenCone.apex)).1) {p | (p, OpenCone.apex) ∈ U} := by
  induction k with
  | zero =>
    intro E F _ _ _ _ _ U g _ h
    have hc : ContinuousOn g U := h
    have hι : ContinuousOn (fun p : E => (p, (OpenCone.apex : OpenCone Y)))
        {p | (p, OpenCone.apex) ∈ U} := (continuous_id.prodMk continuous_const).continuousOn
    exact contDiffOn_zero.2 ((hc.comp hι fun p hp => hp).fst)
  | succ k ih =>
    intro E F _ _ _ _ _ U g hU h
    obtain ⟨-, -, Dg, hk, hD⟩ := h
    have hV : IsOpen {p : E | (p, OpenCone.apex) ∈ U} :=
      hU.preimage (continuous_id.prodMk continuous_const)
    have hU' : IsOpen {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U} :=
      hU.preimage (continuous_fst.fst.prodMk continuous_const)
    have hD' := ih (E := E × E) (F := F × F) (g := Dg) hU' hk
    have hDv : ContDiffOn ℝ k (fun x : E × E => (Dg (x, OpenCone.apex)).1.2)
        {x : E × E | (x.1, OpenCone.apex) ∈ U} := contDiff_snd.comp_contDiffOn hD'
    have hder : ∀ p ∈ {p : E | (p, OpenCone.apex) ∈ U}, ∃ L : E →L[ℝ] F,
        HasFDerivAt (fun p => (g (p, OpenCone.apex)).1) L p ∧
          ∀ v, L v = (Dg ((p, v), OpenCone.apex)).1.2 := by
      intro p hp
      refine hasFDerivAt_of_tendsto_quotient (f := fun p => (g (p, OpenCone.apex)).1) hV hp ?_
        fun v => ?_
      · exact hDv.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun _ => hp
      · have hlim := (continuous_fst.tendsto _).comp (hD ((p, v), OpenCone.apex) hp).2
        have hι : Tendsto (fun q : ℝ≥0 × (E × E) => (q.1, (q.2, (OpenCone.apex : OpenCone Y))))
            (𝓝[{q | 0 < q.1 ∧ q.2.1 ∈ {p : E | (p, OpenCone.apex) ∈ U} ∧
              q.2.1 + (q.1 : ℝ) • q.2.2 ∈ {p : E | (p, OpenCone.apex) ∈ U}}] ((0 : ℝ≥0), (p, v)))
            (𝓝[{q | 0 < q.1 ∧ (q.2.1.1, OpenCone.apex) ∈ U ∧ coneRay q ∈ U}]
              ((0 : ℝ≥0), ((p, v), OpenCone.apex))) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _).mono_left
              inf_le_left
          · refine eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, hq.2.1, ?_⟩
            show (_, _) ∈ U
            rw [OpenCone.scale_apex]
            exact hq.2.2
        refine (hlim.comp hι).congr fun q => ?_
        simp only [Function.comp_apply, coneQuotient, coneRay]
        rw [OpenCone.scale_apex]
    choose! L hL hLv using hder
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun p hp => (hL p hp).differentiableAt.differentiableWithinAt,
      fun hω => absurd hω (by simp), contDiffOn_clm_apply.2 fun v => ?_⟩
    have hι : ContDiffOn ℝ k (fun p : E => (p, v)) {p : E | (p, OpenCone.apex) ∈ U} :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    refine (hDv.comp hι fun p hp => hp).congr fun p hp => ?_
    rw [(hL p hp).fderiv, hLv p hp]
    rfl

end Topology
