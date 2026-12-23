/-
Holomorphic functions of one variable depending smoothly on parameters.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyDensity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Holomorphic functions with smooth parameters

A nondegenerate zero of a smooth family of plane maps moves smoothly, and the maps grow at least
linearly next to it.  The derivatives in the parameters of a smooth family of holomorphic functions
are holomorphic, and their Laurent series with bounded poles form smooth families of series.

## Main results

* `FarTopology.ConformalBlocks.exists_zero_family`: zeros move smoothly.
* `FarTopology.ConformalBlocks.differentiableOn_fderiv_param`: derivatives in the parameters.
* `FarTopology.ConformalBlocks.exists_seriesFamily_div_pow`: families of Laurent series.
-/

noncomputable section

open Filter Set Metric Asymptotics
open scoped Topology ContDiff Manifold

namespace FarTopology.ConformalBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **A nondegenerate zero of a family of plane maps moves smoothly.** -/
theorem exists_zero_family [FiniteDimensional ℝ P] {ρ : P × ℂ → ℂ} {O : Set (P × ℂ)}
    (hO : IsOpen O) (hρ : ContDiffOn ℝ ∞ ρ O) {p₀ : P} {u₀ : ℂ} (hm : (p₀, u₀) ∈ O)
    (h0 : ρ (p₀, u₀) = 0)
    (hb : Function.Bijective fun w : ℂ => fderiv ℝ ρ (p₀, u₀) (0, w)) :
    ∃ (U : Set P) (δ : ℝ) (u : P → ℂ), IsOpen U ∧ p₀ ∈ U ∧ 0 < δ ∧ ContDiffOn ℝ ∞ u U ∧
      u p₀ = u₀ ∧ ∀ p ∈ U, u p ∈ ball u₀ δ ∧ (p, u p) ∈ O ∧ ρ (p, u p) = 0 ∧
        (∀ v ∈ ball u₀ δ, ρ (p, v) = 0 → v = u p) ∧
        ((fun v => v - u p) =O[𝓝 (u p)] fun v => ρ (p, v)) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  let G : P × ℂ → P × ℂ := fun a => (a.1, ρ a)
  have hd := ((hρ.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ ρ (p₀, u₀)
  have hGb : Function.Bijective ((ContinuousLinearMap.fst ℝ P ℂ).prod D) := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      have h1 : a.1 = b.1 := h1
      refine Prod.ext h1 (sub_eq_zero.1 (hb.1 ?_))
      show D (0, a.2 - b.2) = D (0, 0)
      rw [show ((0 : P), a.2 - b.2) = a - b from Prod.ext (sub_eq_zero.2 h1).symm rfl,
        Prod.mk_zero_zero, map_zero, map_sub]
      exact sub_eq_zero.2 h2
    · obtain ⟨v, hv⟩ := hb.2 (b.2 - D (b.1, 0))
      refine ⟨(b.1, v), Prod.ext rfl ?_⟩
      show D (b.1, v) = b.2
      rw [show (b.1, v) = (b.1, (0 : ℂ)) + (0, v) by simp, map_add,
        show D (0, v) = _ from hv, add_sub_cancel]
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, P × ℂ) ∞ G (p₀, u₀) :=
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (eventually_of_mem (hO.mem_nhds hm) fun a ha =>
        contDiffAt_fst.prodMk (hρ.contDiffAt (hO.mem_nhds ha)))
      (hasFDerivAt_fst.prodMk hd) hGb
  let H := hloc.localInverse
  have hG0 : G (p₀, u₀) = (p₀, 0) := Prod.ext rfl h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)
  set T := H.source ∩ (fun b => H b) ⁻¹' (O ∩ ball (p₀, u₀) δ)
  have hT : IsOpen T := hloc.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage
    hloc.localInverse_open_source (hO.inter isOpen_ball)
  have hH0 : H (p₀, 0) = (p₀, u₀) := by
    rw [← hG0]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hTm : ((p₀, 0) : P × ℂ) ∈ T :=
    ⟨hG0 ▸ hloc.localInverse_mem_source, by
      show H (p₀, 0) ∈ O ∩ ball (p₀, u₀) δ
      rw [hH0]; exact ⟨hm, mem_ball_self hδ⟩⟩
  have hHs : ContDiffOn ℝ ∞ (fun b => H b) H.source :=
    contMDiffOn_iff_contDiffOn.1 hloc.contmdiffOn_localInverse
  set U := ball p₀ δ ∩ {p : P | (p, (0 : ℂ)) ∈ T}
  refine ⟨U, δ, fun p => (H (p, 0)).2,
    isOpen_ball.inter (hT.preimage (continuous_id.prodMk continuous_const)),
    ⟨mem_ball_self hδ, hTm⟩, hδ, ?_, congrArg Prod.snd hH0, fun p hp => ?_⟩
  · exact contDiff_snd.comp_contDiffOn
      (hHs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun p hp => hp.2.1)
  obtain ⟨hps, hpO, hpb⟩ := hp.2
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hloc.localInverse_right_inv hps)
  have h1 : (H (p, 0)).1 = p := h1
  have heq : H (p, 0) = (p, (H (p, 0)).2) := Prod.ext h1 rfl
  have h2 : ρ (p, (H (p, 0)).2) = 0 := by rw [← heq]; exact h2
  have hmem : ∀ v, v ∈ ball u₀ δ → (p, v) ∈ H.target := fun v hv => hball (by
    rw [mem_ball, Prod.dist_eq]; exact max_lt (mem_ball.1 hp.1) (mem_ball.1 hv))
  have hu : (H (p, 0)).2 ∈ ball u₀ δ := by
    have h := hpb
    rw [mem_ball, Prod.dist_eq] at h
    exact lt_of_le_of_lt (le_max_right _ _) h
  have hinv : ∀ v ∈ ball u₀ δ, v = (H (p, ρ (p, v))).2 := fun v hv =>
    (congrArg Prod.snd (hloc.localInverse_left_inv (hmem v hv))).symm
  refine ⟨hu, by rw [← heq]; exact hpO, h2, fun v hv h => ?_, ?_⟩
  · rw [hinv v hv, h]
  · have hk : DifferentiableAt ℝ (fun w => (H (p, w)).2) (ρ (p, (H (p, 0)).2)) := by
      rw [h2]
      exact differentiableAt_snd.comp _
        (((hHs.contDiffAt (H.open_source.mem_nhds hps)).differentiableAt (by simp)).comp _
          ((differentiableAt_const p).prodMk differentiableAt_id))
    have hρc : ContinuousAt (fun v => ρ (p, v)) (H (p, 0)).2 :=
      ((hρ.contDiffAt (hO.mem_nhds (heq ▸ hpO))).continuousAt).comp
        (Continuous.prodMk_right p).continuousAt
    have hO' := hk.hasFDerivAt.isBigO_sub.comp_tendsto hρc
    refine hO'.congr' ?_ (.of_forall fun v => ?_)
    · filter_upwards [isOpen_ball.mem_nhds hu] with v hv
      simp only [Function.comp_apply]
      rw [← hinv v hv, h2]
    · simp only [Function.comp_apply, h2, sub_zero]

/-- **The derivatives in the parameters of holomorphic functions are holomorphic.** -/
theorem differentiableOn_fderiv_param {H : P × ℂ → ℂ} {V : Set P} {O : Set ℂ} (hV : IsOpen V)
    (hO : IsOpen O) (hH : ContDiffOn ℝ ∞ H (V ×ˢ O))
    (hd : ∀ p ∈ V, DifferentiableOn ℂ (fun s => H (p, s)) O) (v : P) {p : P} (hp : p ∈ V) :
    DifferentiableOn ℂ (fun s => fderiv ℝ H (p, s) (v, 0)) O := fun s hs => by
  have hD : ∀ q ∈ V ×ˢ O, HasFDerivAt H (fderiv ℝ H q) q := fun q hq =>
    ((hH.contDiffAt ((hV.prod hO).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (p, s)) (p, s) :=
    (((hH.contDiffAt ((hV.prod hO).mem_nhds ⟨hp, hs⟩)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (fderiv ℝ H) (p, s)
  have hev : ∀ a : P × ℂ, HasFDerivAt (fun q => fderiv ℝ H q a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp L) (p, s) := fun a =>
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp (p, s) hL
  have hs1 := (hev (v, 0)).comp s (hasFDerivAt_prodMk_right p s)
  refine (differentiableAt_complex_iff_differentiableAt_real.2
    ⟨hs1.differentiableAt, ?_⟩).differentiableWithinAt
  rw [(hs1 : HasFDerivAt (fun u => fderiv ℝ H (p, u) (v, 0)) _ s).fderiv]
  have hzero : (fun q => fderiv ℝ H q ((0 : P), Complex.I) -
      Complex.I * fderiv ℝ H q ((0 : P), (1 : ℂ))) =ᶠ[𝓝 (p, s)] fun _ => 0 := by
    filter_upwards [(hV.prod hO).mem_nhds ⟨hp, hs⟩] with q hq
    have h := ((hd q.1 hq.1).differentiableAt (hO.mem_nhds hq.2)).hasDerivAt.complexToReal_fderiv
    have h' : HasFDerivAt (fun u => H (q.1, u))
        ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ P ℂ)) q.2 :=
      (hD q hq).comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
    have e : ∀ w : ℂ, fderiv ℝ H q (0, w) = deriv (fun u => H (q.1, u)) q.2 * w := fun w =>
      DFunLike.congr_fun (h'.unique h) w
    rw [e, e]
    ring
  have h0 := DFunLike.congr_fun ((((hev _).sub ((hev _).const_mul Complex.I)).congr_of_eventuallyEq
    hzero.symm).unique (hasFDerivAt_const (0 : ℂ) (p, s))) ((v : P), (0 : ℂ))
  have hsymm : ∀ a b, L a b = L b a := second_derivative_symmetric_of_eventually
    (eventually_of_mem ((hV.prod hO).mem_nhds ⟨hp, hs⟩) hD) hL
  show L (0, Complex.I) (v, 0) = Complex.I • L (0, 1) (v, 0)
  rw [hsymm, hsymm (0, 1), smul_eq_mul]
  exact sub_eq_zero.1 h0

/-- **Smooth families of Laurent series with bounded poles.** -/
theorem exists_seriesFamily_div_pow {Q : P × ℂ → ℂ} {V : Set P} (hV : IsOpen V) {r : ℝ}
    (hr : 0 < r) (hQ : ContDiffOn ℝ ∞ Q (V ×ˢ ball (0 : ℂ) r))
    (hd : ∀ p ∈ V, DifferentiableOn ℂ (fun s => Q (p, s)) (ball (0 : ℂ) r)) (M : ℕ) :
    ∃ c : P → LaurentSeries ℂ, IsSeriesFamily ∞ V c ∧
      ∀ p ∈ V, (c p).IsExpansionAtZero fun s => Q (p, s) / s ^ M := by
  set a : P → ℕ → ℂ := fun p k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun s => Q (p, s)) 0
  have ha : ∀ k, ContDiffOn ℝ ∞ (fun p => a p k) V := fun k =>
    contDiffOn_const.mul ((Beltrami.contDiffOn_iteratedDeriv_param hV isOpen_ball hQ hd k).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun p hp => ⟨hp, mem_ball_self hr⟩)
  have hbdd : ∀ p : P, BddBelow (Function.support fun n : ℤ =>
      if 0 ≤ n + M then a p (n + M).toNat else 0) :=
    fun p => ⟨-(M : ℤ), fun n hn => by
      by_contra h
      exact hn (if_neg (by omega))⟩
  refine ⟨fun p => HahnSeries.ofSuppBddBelow _ (hbdd p), ⟨fun n => ?_, -(M : ℤ),
    fun p n hn => if_neg (by omega)⟩, fun p hp => ?_⟩
  · show ContDiffOn ℝ ∞ (fun p => if 0 ≤ n + (M : ℤ) then a p (n + M).toNat else 0) V
    split_ifs
    exacts [ha _, contDiffOn_const]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    have h := (Complex.hasSum_taylorSeries_on_ball (hd p hp) hs).div_const (s ^ M)
    have hinj : Function.Injective fun k : ℕ => (k : ℤ) - M := fun i j h => by simpa using h
    refine (hinj.hasSum_iff fun n hn => ?_).1 (h.congr_fun fun k => ?_)
    · show (if 0 ≤ n + (M : ℤ) then a p (n + M).toNat else 0) * s ^ n = 0
      rw [if_neg fun h0 => hn ⟨(n + M).toNat, by simp [Int.toNat_of_nonneg h0]⟩, zero_mul]
    · show (if 0 ≤ ((k : ℤ) - M) + M then a p ((k : ℤ) - M + M).toNat else 0) *
        s ^ ((k : ℤ) - M) = _
      rw [sub_add_cancel, if_pos (Int.natCast_nonneg k), Int.toNat_natCast, zpow_sub₀ hs0,
        zpow_natCast, zpow_natCast]
      simp only [a, smul_eq_mul, sub_zero]
      ring

end FarTopology.ConformalBlocks

end
