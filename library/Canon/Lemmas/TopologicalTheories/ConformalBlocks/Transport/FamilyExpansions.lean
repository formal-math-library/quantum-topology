/-
The Laurent expansions of a family of functions, and their derivatives along motions.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Basic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Discs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.OfFunction
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Parameter
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Series

/-!
# Expansions of families of functions

The expansions at the points of a smooth family of functions on a family of pointed curves form
smooth families of series.  Along a motion their derivatives, corrected by the fields of the
motion, are again the expansions of a function regular off the points: of the speed of the family.

## Main results

* `FarTopology.ConformalBlocks.fderiv_iteratedDeriv_param`: derivatives in parameter and variable
  commute.
* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.exists_seriesFamily`: the expansions.
* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.motion_mem_expansions`: their
  derivatives along motions.
-/

noncomputable section

open BordismB Filter Set Metric HahnSeries CFT
open scoped Topology Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- The coefficients of the expansion of an analytic function over a power of the variable. -/
theorem coeff_of_isExpansionAtZero_div_pow {c : LaurentSeries ℂ} {A : ℂ → ℂ} {M : ℕ}
    (hA : AnalyticAt ℂ A 0) (hc : c.IsExpansionAtZero fun s => A s / s ^ M) (k : ℤ) :
    c.coeff k = if 0 ≤ k + M then
      iteratedDeriv (k + M).toNat A 0 / ((k + M).toNat.factorial : ℂ) else 0 := by
  obtain ⟨a, ha, ha0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt hA
  have he : c = single (-(M : ℤ)) 1 * a := hc.eq_series <| by
    refine ((LaurentSeries.isExpansionAtZero_monomial _ 1).mul_series ha).of_eventuallyEq
      (.of_forall fun s => ?_)
    simp [div_eq_inv_mul]
  rw [he, show k = (k + M) + -(M : ℤ) by ring, coeff_single_mul_add, one_mul,
    show k + M + -(M : ℤ) + M = k + M from neg_add_cancel_right _ _]
  split_ifs with h
  · obtain ⟨B, hB, hAB, hco⟩ := ha.exists_eq_zpow_mul (N := 0) ha0
    have hev : A =ᶠ[𝓝 0] B := by
      refine (hA.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hB.continuousAt).1 ?_
      filter_upwards [hAB] with s hs
      simpa using hs
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k + M = j := ⟨_, (Int.toNat_of_nonneg h).symm⟩
    rw [hj, Int.toNat_natCast, show (j : ℤ) = 0 + j by simp, ← hco,
      ← TopologicalRecursion.taylorSeries_congr hev]
    simp [TopologicalRecursion.taylorSeries]
  · exact ha0 _ (not_le.1 h)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Derivatives in parameter and variable commute**: the derivative in the parameter of an
iterated derivative in the variable is the iterated derivative of the derivative in the
parameter. -/
theorem fderiv_iteratedDeriv_param {H : P × ℂ → ℂ} {V : Set P} {O : Set ℂ} (hV : IsOpen V)
    (hO : IsOpen O) (hH : ContDiffOn ℝ ∞ H (V ×ˢ O))
    (hd : ∀ p ∈ V, DifferentiableOn ℂ (fun s => H (p, s)) O) (v : P) (k : ℕ) :
    ∀ p ∈ V, ∀ s ∈ O,
      fderiv ℝ (fun q : P × ℂ => iteratedDeriv k (fun u => H (q.1, u)) q.2) (p, s) (v, 0) =
        iteratedDeriv k (fun u => fderiv ℝ H (p, u) (v, 0)) s := by
  induction k with
  | zero => intro p _ s _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro p hp s hs
    set D : P × ℂ → ℂ := fun q => iteratedDeriv k (fun u => H (q.1, u)) q.2
    have hD : ContDiffOn ℝ ∞ D (V ×ˢ O) :=
      Beltrami.contDiffOn_iteratedDeriv_param hV hO hH hd k
    have hDd : ∀ q ∈ V ×ˢ O, HasFDerivAt D (fderiv ℝ D q) q := fun q hq =>
      ((hD.contDiffAt ((hV.prod hO).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hslice : ∀ q ∈ V ×ˢ O,
        iteratedDeriv (k + 1) (fun u => H (q.1, u)) q.2 = fderiv ℝ D q ((0 : P), (1 : ℂ)) := by
      intro q hq
      have h1 : DifferentiableAt ℂ (iteratedDeriv k fun u => H (q.1, u)) q.2 := by
        rw [iteratedDeriv_eq_iterate]
        exact ((((hd q.1 hq.1).analyticOnNhd hO).iterated_deriv k) q.2 hq.2).differentiableAt
      have h2 : HasFDerivAt (fun u => D (q.1, u))
          ((fderiv ℝ D q).comp (ContinuousLinearMap.inr ℝ P ℂ)) q.2 :=
        HasFDerivAt.comp q.2 (g := D) (hDd q hq) (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
      have h3 := DFunLike.congr_fun (h2.unique h1.hasDerivAt.complexToReal_fderiv) (1 : ℂ)
      rw [iteratedDeriv_succ]
      exact (h3.trans (mul_one _)).symm
    have hL : HasFDerivAt (fderiv ℝ D) (fderiv ℝ (fderiv ℝ D) (p, s)) (p, s) :=
      (((hD.contDiffAt ((hV.prod hO).mem_nhds ⟨hp, hs⟩)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
    set L := fderiv ℝ (fderiv ℝ D) (p, s)
    have hev : ∀ a : P × ℂ, HasFDerivAt (fun q => fderiv ℝ D q a)
        ((ContinuousLinearMap.apply ℝ ℂ a).comp L) (p, s) := fun a =>
      (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp (p, s) hL
    have hsucc : HasFDerivAt (fun q : P × ℂ => iteratedDeriv (k + 1) (fun u => H (q.1, u)) q.2)
        ((ContinuousLinearMap.apply ℝ ℂ ((0 : P), (1 : ℂ))).comp L) (p, s) :=
      (hev _).congr_of_eventuallyEq
        (eventually_of_mem ((hV.prod hO).mem_nhds ⟨hp, hs⟩) hslice)
    -- the derivative in the variable of the derivative in the parameter
    have hg : DifferentiableAt ℂ (iteratedDeriv k fun u => fderiv ℝ H (p, u) (v, 0)) s := by
      rw [iteratedDeriv_eq_iterate]
      exact ((((differentiableOn_fderiv_param hV hO hH hd v hp).analyticOnNhd hO).iterated_deriv
        k) s hs).differentiableAt
    have h4 : HasFDerivAt (fun u => fderiv ℝ D (p, u) (v, 0))
        (((ContinuousLinearMap.apply ℝ ℂ (v, (0 : ℂ))).comp L).comp
          (ContinuousLinearMap.inr ℝ P ℂ)) s :=
      HasFDerivAt.comp s (g := fun q => fderiv ℝ D q (v, 0)) (hev _)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p s)
    have hih : (fun u => fderiv ℝ D (p, u) (v, 0)) =ᶠ[𝓝 s]
        iteratedDeriv k fun u => fderiv ℝ H (p, u) (v, 0) :=
      eventually_of_mem (hO.mem_nhds hs) fun u hu => ih p hp u hu
    have h5 := DFunLike.congr_fun ((h4.congr_of_eventuallyEq hih.symm).unique
      hg.hasDerivAt.complexToReal_fderiv) (1 : ℂ)
    rw [hsucc.fderiv, iteratedDeriv_succ]
    refine Eq.trans ?_ (h5.trans (mul_one _))
    exact second_derivative_symmetric_of_eventually
      (eventually_of_mem ((hV.prod hO).mem_nhds ⟨hp, hs⟩) hDd) hL _ _

/-- **The coefficients of a family of expansions differentiate to those of the expansion of the
derivative in the parameter.** -/
theorem hasLineDerivAt_coeff_div_pow {H : P × ℂ → ℂ} {V : Set P} (hV : IsOpen V) {r : ℝ}
    (hr : 0 < r) (hH : ContDiffOn ℝ ∞ H (V ×ˢ ball (0 : ℂ) r))
    (hd : ∀ p ∈ V, DifferentiableOn ℂ (fun s => H (p, s)) (ball (0 : ℂ) r)) {M : ℕ}
    {φ : P → LaurentSeries ℂ}
    (hφ : ∀ p ∈ V, (φ p).IsExpansionAtZero fun s => H (p, s) / s ^ M) {p : P} (hp : p ∈ V) (v : P)
    {d : LaurentSeries ℂ} (hd' : d.IsExpansionAtZero fun s => fderiv ℝ H (p, s) (v, 0) / s ^ M)
    (k : ℤ) : HasLineDerivAt ℝ (fun q => (φ q).coeff k) (d.coeff k) p v := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hev : (fun q => (φ q).coeff k) =ᶠ[𝓝 p] fun q => if 0 ≤ k + M then
      iteratedDeriv (k + M).toNat (fun s => H (q, s)) 0 / ((k + M).toNat.factorial : ℂ) else 0 :=
    eventually_of_mem (hV.mem_nhds hp) fun q hq =>
      coeff_of_isExpansionAtZero_div_pow ((hd q hq).analyticAt (ball_mem_nhds 0 hr)) (hφ q hq) k
  rw [coeff_of_isExpansionAtZero_div_pow ((differentiableOn_fderiv_param hV isOpen_ball hH hd v
    hp).analyticAt (ball_mem_nhds 0 hr)) hd' k]
  refine HasLineDerivAt.congr_of_eventuallyEq ?_ hev
  split_ifs
  · set j := (k + M).toNat
    have hD := ((Beltrami.contDiffOn_iteratedDeriv_param hV isOpen_ball hH hd j).contDiffAt
      ((hV.prod isOpen_ball).mem_nhds (show (p, (0 : ℂ)) ∈ V ×ˢ ball (0 : ℂ) r from ⟨hp, h0⟩))
      ).differentiableAt (by simp)
    have hl : HasDerivAt (fun t : ℝ => (p + t • v, (0 : ℂ))) (v, (0 : ℂ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    have h := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    rw [fderiv_iteratedDeriv_param hV isOpen_ball hH hd v j p hp 0 h0] at h
    exact h.div_const _
  · exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : P → PointedCurve S m} {U : Set P}
  {N : PointIndex S m → ℕ} {f : P → S.surface.carrier → ℂ}

/-- Tuples which expand a function regular off the points are expansions. -/
theorem mem_expansions_of_isHolomorphicOn (c : PointedCurve S m) {g : S.surface.carrier → ℂ}
    (hg : c.complexStructure.IsHolomorphicOn g (range c.point)ᶜ)
    {ψ : PointIndex S m → LaurentSeries ℂ}
    (hψ : ∀ i, (ψ i).IsExpansionAtZero fun s => g (c.coordInv i s)) :
    ψ ∈ c.insertion.expansions :=
  ⟨g, fun y hy => hg y hy, hψ⟩

/-- **The expansions of a family of functions** form families of series. -/
theorem IsFunctionFamily.exists_seriesFamily (hU : IsOpen U) (hf : IsFunctionFamily c U N f) :
    ∃ φ : P → PointIndex S m → LaurentSeries ℂ, (∀ i, IsSeriesFamily ∞ U fun p => φ p i) ∧
      (∀ p ∈ U, ∀ i, (φ p i).IsExpansionAtZero fun s => f p ((c p).coordInv i s)) ∧
      ∀ p ∈ U, φ p ∈ (c p).insertion.expansions := by
  choose r hr H hH hHd hfH using hf.expansion
  choose φ hφ hφe using fun i => exists_seriesFamily_div_pow hU (hr i) (hH i) (hHd i) (N i)
  have he : ∀ p ∈ U, ∀ i, (φ i p).IsExpansionAtZero fun s => f p ((c p).coordInv i s) := by
    intro p hp i
    refine (hφe i p hp).of_eventuallyEq ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr i)), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    exact (hfH i p hp s hs hs0).symm
  exact ⟨fun p i => φ i p, hφ, he,
    fun p hp => mem_expansions_of_isHolomorphicOn _ (hf.isHolomorphicOn p hp) (he p hp)⟩

/-- **The derivative of the expansions of a family along a motion**: corrected by the fields of
the motion it expands the speed of the family, a function regular off the points. -/
theorem IsFunctionFamily.motion_mem_expansions [FiniteDimensional ℝ P]
    (hc : IsSmoothFamily c) (hU : IsOpen U)
    (hf : IsFunctionFamily c U N f) {φ : P → PointIndex S m → LaurentSeries ℂ}
    (hφ : ∀ q ∈ U, ∀ i, (φ q i).IsExpansionAtZero fun s => f q ((c q).coordInv i s))
    {p e : P} (hp : p ∈ U) {φ' : PointIndex S m → LaurentSeries ℂ}
    (hd : ∀ i k, HasLineDerivAt ℝ (fun q => (φ q i).coeff k) ((φ' i).coeff k) p e)
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ : PointIndex S m → LaurentSeries ℂ}
    (hV : IsMotion (fun τ : ℝ => c (p + τ • e)) 0 V ℓ) :
    (fun i => φ' i + ℓ i * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ (φ p i))) ∈
      (c p).insertion.expansions := by
  have hγ : ContDiff ℝ ∞ fun τ : ℝ => p + τ • e :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : p + (0 : ℝ) • e = p := by simp
  have hγc : Continuous fun τ : ℝ => p + τ • e := hγ.continuous
  set W : Set (ℝ × S.surface.carrier) :=
    (fun q : ℝ × S.surface.carrier => (p + q.1 • e, q.2)) ⁻¹'
      {q : P × S.surface.carrier | q.1 ∈ U ∧ q.2 ∉ range (c q.1).point}
  set g : ℝ → S.surface.carrier → ℂ := fun τ => f (p + τ • e)
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, P).prod (𝓡 2)) ∞
      (fun q : ℝ × S.surface.carrier => (p + q.1 • e, q.2)) :=
    (hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine mem_expansions_of_isHolomorphicOn _ (g := flowSpeed g 0 V) (fun y hy => ?_) fun i => ?_
  · obtain ⟨z, hz, N', hN', hzN⟩ := hV.1 y (by
      simp only [hγ0]
      exact hy)
    have hWy : W ∈ 𝓝 ((0 : ℝ), y) := by
      refine ((hc.isOpen_compl_points hU).preimage hmap.continuous).mem_nhds ?_
      show p + (0 : ℝ) • e ∈ U ∧ y ∉ range (c (p + (0 : ℝ) • e)).point
      rw [hγ0]
      exact ⟨hp, hy⟩
    have hmd := (eventually_mdifferentiableAt_flowSpeed (w := g) hz hN' hzN hWy
      (hf.contMDiffOn.comp hmap.contMDiffOn fun q hq => hq)
      fun τ y' hy' => hf.isHolomorphicOn _ hy'.1 y' hy'.2).self_of_nhds
    have key : ∀ q, q = p →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c q).complexStructure.Curve) (flowSpeed g 0 V) y →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c p).complexStructure.Curve) (flowSpeed g 0 V) y :=
      fun q hq h => by subst hq; exact h
    exact key _ hγ0 hmd
  · obtain ⟨r, hr, H, hH, hHd, hfH⟩ := hf.expansion i
    set G : ℝ × ℂ → ℂ := fun q => H (p + q.1 • e, q.2) / q.2 ^ N i
    have hHat : ∀ s ∈ ball (0 : ℂ) r, DifferentiableAt ℝ H (p, s) := fun s hs =>
      (hH.contDiffAt ((hU.prod isOpen_ball).mem_nhds ⟨hp, hs⟩)).differentiableAt (by simp)
    have hG : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → DifferentiableAt ℝ G (0, s) ∧
        DifferentiableAt ℂ (fun u => G (0, u)) s := by
      intro s hs hs0
      refine ⟨?_, ?_⟩
      · have hmap : DifferentiableAt ℝ (fun q : ℝ × ℂ => (p + q.1 • e, q.2)) (0, s) := by fun_prop
        have hHL : DifferentiableAt ℝ (fun q : ℝ × ℂ => H (p + q.1 • e, q.2)) (0, s) := by
          refine DifferentiableAt.comp ((0 : ℝ), s) (g := H) ?_ hmap
          show DifferentiableAt ℝ H (p + (0 : ℝ) • e, s)
          rw [hγ0]
          exact hHat s hs
        have hpow : DifferentiableAt ℝ (fun q : ℝ × ℂ => q.2 ^ N i) (0, s) := by fun_prop
        exact (hHL.fun_mul (hpow.fun_inv (pow_ne_zero _ hs0))).congr_of_eventuallyEq
          (.of_forall fun q => div_eq_mul_inv _ _)
      · simp only [G, hγ0]
        exact ((hHd p hp).differentiableAt (isOpen_ball.mem_nhds hs)).fun_div
          (differentiableAt_pow _) (pow_ne_zero _ hs0)
    have hspeed := flowSpeed_coordInv (hc.isSmoothPath_comp hγ) (i := i) (g := g) (G := G)
      (hγc.continuousAt.preimage_mem_nhds (hU.mem_nhds (show p + (0 : ℝ) • e ∈ U by rwa [hγ0])))
      hr hG (fun τ hτ s hs hs0 => hfH _ hτ s hs hs0) V
    -- the time part
    obtain ⟨d, hd', hde⟩ := exists_seriesFamily_div_pow (Q := fun q => fderiv ℝ H q (e, 0)) hU hr
      (((hH.fderiv_of_isOpen (hU.prod isOpen_ball) (m := ∞) le_rfl).clm_apply contDiffOn_const))
      (fun q hq => differentiableOn_fderiv_param hU isOpen_ball hH hHd e hq) (N i)
    have hφH : ∀ q ∈ U, (φ q i).IsExpansionAtZero fun s => H (q, s) / s ^ N i := fun q hq => by
      refine (hφ q hq i).of_eventuallyEq ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
        with s hs (hs0 : s ≠ 0)
      exact hfH q hq s hs hs0
    have hφ' : φ' i = d p := HahnSeries.ext (funext fun k =>
      (hd i k).lineDeriv.symm.trans
        (hasLineDerivAt_coeff_div_pow hU hr hH hHd hφH hp e (hde p hp) k).lineDeriv)
    rw [hφ']
    -- the space part
    obtain ⟨b, hb, hbk⟩ := (hφH p hp).deriv_series
    have hbeq : b = single (-1) 1 * LaurentSeries.eulerDerivation ℂ (φ p i) := by
      ext k
      rw [hbk]
      conv_rhs => rw [show k = (k + 1) + (-1 : ℤ) by ring, coeff_single_mul_add, one_mul]
      rfl
    rw [← hbeq]
    refine ((hde p hp).add_series ((hV.2 i).mul_series hb)).of_eventuallyEq ?_
    filter_upwards [hspeed, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with s hs' hsr (hs0 : s ≠ 0)
    have htime : fderiv ℝ G (0, s) (1, 0) = fderiv ℝ H (p, s) (e, 0) / s ^ N i := by
      have h1 := (hG s hsr hs0).1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun τ : ℝ => (τ, s))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))
      have hl : HasDerivAt (fun τ : ℝ => (p + τ • e, s)) (e, (0 : ℂ)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p).prodMk
          (hasDerivAt_const (0 : ℝ) s)
      have h2 : HasDerivAt (fun τ : ℝ => H (p + τ • e, s)) (fderiv ℝ H (p, s) (e, 0)) 0 :=
        (hHat s hsr).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have h3 : HasDerivAt (fun τ : ℝ => G (τ, s)) (fderiv ℝ H (p, s) (e, 0) / s ^ N i) 0 :=
        (h2.div_const (s ^ N i)).congr_of_eventuallyEq (.of_forall fun τ => by simp [G])
      exact h1.unique h3
    have hs := hs'.1
    simp only [hγ0] at hs
    rw [hs, htime]
    simp only [Pi.add_apply, Pi.mul_apply, G, hγ0]
    ring

end PointedCurve

end FarTopology.ConformalBlocks

end
