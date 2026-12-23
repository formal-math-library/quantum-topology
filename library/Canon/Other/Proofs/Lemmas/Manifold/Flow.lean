import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.IntegralCurve
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The flow of a smooth vector field on a closed manifold

A smooth vector field on a compact manifold without boundary has a flow for all times, smooth in
time and initial point together; so each time map is a diffeomorphism. Near a point the flow is
that of the field read in a chart and cut off there, which `exists_smoothFlow` shows to be smooth.

## Main results

* `contMDiff_flow`: a family of global integral curves is jointly smooth;
* `contMDiff_flow_of_small`: the same as soon as its maps of small times are smooth;
* `exists_flow`: every smooth field has a smooth flow;
* `exists_diffeomorph_flow`: the same flow with its time maps as diffeomorphisms.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}

omit [FiniteDimensional ℝ E] in
/-- The group law of a flow. -/
theorem integralFlow_add (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) (s t : ℝ) (x : M) :
    Φ (s + t) x = Φ s (Φ t x) :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hv.of_le (by simp))
    ((hΦ x).comp_add t) (hΦ (Φ t x)) (by simp [h0])) s

/-- Near time zero the flow is smooth in time and initial point together. -/
theorem eventually_contMDiffAt_flow (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) (x₀ : M) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), x₀),
      ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) q := by
  set φ := extChartAt I x₀
  set p₀ : E := φ x₀
  set u : E → E := fun p => tangentCoordChange I (φ.symm p) x₀ (φ.symm p) (v (φ.symm p))
  have hu : ContDiffOn ℝ ∞ u φ.target := by
    have h1 := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (trivializationAt E (TangentSpace I) x₀)).1 hv.contMDiffOn
    exact ((h1.mono (by simp)).comp (contMDiffOn_extChartAt_symm x₀)
      fun p hp => φ.map_target hp).contDiffOn
  have hmem : interior φ.target ∈ 𝓝 p₀ :=
    isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint)
  obtain ⟨R, hR, hRsub⟩ := nhds_basis_closedBall.mem_iff.1 hmem
  let f : ContDiffBump p₀ := ⟨R / 2, R, by linarith, by linarith⟩
  have hV : ContDiff ℝ ∞ fun p => f p • u p := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ interior φ.target
    · exact f.contDiff.contDiffAt.smul
        ((hu.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hp))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hp (hRsub h)] with q hq
      rw [f.zero_of_le_dist (le_of_lt (not_le.1 fun h => hq (mem_closedBall.2 h))), zero_smul]
  have hcs : HasCompactSupport fun p => f p • u p := f.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hcs (by simp)
  obtain ⟨C, hC⟩ := hV.continuous.bounded_above_of_compact_support hcs
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨd⟩ := exists_smoothFlow (L := Real.toNNReal C) hK
    (fun p => (hC p).trans (Real.le_coe_toNNReal C)) hV
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), p₀), Ψ q.1 q.2 ∈ interior φ.target ∩ ball p₀ (R / 2) :=
    hΨ.continuous.continuousAt.eventually_mem <| by
      rw [hΨ0]
      exact inter_mem hmem (ball_mem_nhds _ (by linarith))
  rw [nhds_prod_eq] at hnear
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hnear
  obtain ⟨ε, hε, hεa⟩ := Metric.eventually_nhds_iff.1 hpa
  have hlocal : ∀ x ∈ φ.source, pb (φ x) → ∀ t ∈ Ioo (-ε) ε, Φ t x = φ.symm (Ψ t (φ x)) := by
    intro x hx hxb
    have h00 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h00 (hv.of_le (by simp))
      ((hΦ x).isMIntegralCurveOn _) (fun t ht => HasMFDerivAt.hasMFDerivWithinAt ?_) ?_
    · have hW := hab (hεa (y := t) (by simpa [Real.dist_eq, abs_lt] using ht)) hxb
      refine hasMFDerivAt_extChartAt_symm_comp (u := fun t => Ψ t (φ x)) hW.1 ?_
      have h := hΨd (φ x) t
      rwa [f.one_of_mem_closedBall (ball_subset_closedBall hW.2), one_smul] at h
    · rw [h0, hΨ0, φ.left_inv hx]
  have hset := prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
    (inter_mem (extChartAt_source_mem_nhds (I := I) x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds hpb))
  filter_upwards [eventually_mem_nhds_iff.2 hset] with q hq
  obtain ⟨hqt, hqx, hqb⟩ := mem_of_mem_nhds hq
  have hW := hab (hεa (y := q.1) (by simpa [Real.dist_eq, abs_lt] using hqt)) hqb
  have hinner : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => Ψ p.1 (φ p.2)) q :=
    ContMDiffAt.comp q (g := fun r : ℝ × E => Ψ r.1 r.2)
      (f := fun p : ℝ × M => (p.1, φ p.2)) hΨ.contMDiff.contMDiffAt
      (contMDiffAt_fst.prodMk_space
        ((contMDiffAt_extChartAt' (I := I) (x := x₀) (x' := q.2)
          (by rwa [← extChartAt_source I])).comp q contMDiffAt_snd))
  refine (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    (mem_interior_iff_mem_nhds.1 hW.1)).comp q hinner).congr_of_eventuallyEq ?_
  filter_upwards [hq] with r hr
  exact hlocal r.2 hr.2.1 hr.2.2 r.1 hr.1

/-- A family of global integral curves is jointly smooth when its maps of small times are
smooth. -/
theorem contMDiff_flow_of_small (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ t : ℝ, |t| < ε → ContMDiff I I ∞ (Φ t)) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2 := by
  have hnear := eventually_contMDiffAt_flow hv h0 hΦ
  have hshift : ∀ a : ℝ, ContMDiff I I ∞ (Φ a) →
      ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ a p.2 := fun a ha => ha.comp contMDiff_snd
  have htime : ∀ a, ContMDiff I I ∞ (Φ a) := by
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (|a| / ε)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hd : ContMDiff I I ∞ (Φ (a / n)) := hsmall _ <| by
      rwa [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hε]
    have hk : ∀ k : ℕ, ContMDiff I I ∞ (Φ (k * (a / n))) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.cast_zero, zero_mul, funext h0]
        exact contMDiff_id
      | succ k ih =>
        have : Φ ((k + 1 : ℕ) * (a / n)) = Φ (k * (a / n)) ∘ Φ (a / n) := funext fun x => by
          rw [Function.comp_apply, ← integralFlow_add hv h0 hΦ]
          congr 1
          push_cast
          ring
        rw [this]
        exact ih.comp hd
    have h := hk n
    rwa [mul_div_cancel₀ _ hn0.ne'] at h
  intro ⟨a, x⟩
  have hsplit : (fun p : ℝ × M => Φ p.1 p.2) = fun p => Φ (p.1 - a) (Φ a p.2) := funext fun p => by
    rw [← integralFlow_add hv h0 hΦ, sub_add_cancel]
  rw [hsplit]
  refine ContMDiffAt.comp (a, x) (g := fun p : ℝ × M => Φ p.1 p.2)
    (f := fun p : ℝ × M => (p.1 - a, Φ a p.2)) ?_
    (((((contDiff_id.sub contDiff_const).contMDiff :
      ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun s : ℝ => s - a).comp contMDiff_fst).prodMk
        (hshift a (htime a))) (a, x))
  rw [sub_self]
  exact (hnear _).self_of_nhds

/-- On a compact manifold a family of global integral curves is jointly smooth. -/
theorem contMDiff_flow [CompactSpace M]
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2 := by
  have hnear := eventually_contMDiffAt_flow hv h0 hΦ
  -- the time maps of small times are smooth
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ∀ t : ℝ, |t| < ε → ContMDiff I I ∞ (Φ t) := by
    have h' := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t x => ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) (t, x))
      (x₀ := (0 : ℝ)) fun x _ => hnear x
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 h'
    refine ⟨ε, hε, fun t ht x => ?_⟩
    exact (hεP (y := t) (by simpa [Real.dist_eq] using ht) x (mem_univ x)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  exact contMDiff_flow_of_small hv h0 hΦ hε hsmall

/-- A smooth vector field on a closed manifold has a flow: defined for all times, smooth in time
and point together, and a one-parameter group. -/
theorem exists_flow [CompactSpace M]
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ∃ Φ : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ x, IsMIntegralCurve (fun t => Φ t x) v := by
  choose γ hγ0 hγ using exists_isMIntegralCurve (hv.of_le (by simp))
  exact ⟨fun t x => γ x t, contMDiff_flow hv hγ0 hγ, hγ0, integralFlow_add hv hγ0 hγ, hγ⟩

/-- The time maps of the flow are diffeomorphisms. -/
theorem exists_diffeomorph_flow [CompactSpace M]
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ∃ Φ : ℝ → (M ≃ₘ⟮I, I⟯ M), ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ x, IsMIntegralCurve (fun t => Φ t x) v := by
  obtain ⟨Φ, hs, h0, hadd, hΦ⟩ := exists_flow hv
  have ht : ∀ t, ContMDiff I I ∞ (Φ t) := fun t =>
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨fun t =>
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := ht t
      contMDiff_invFun := ht (-t) }, hs, h0, hadd, hΦ⟩

end Canon
