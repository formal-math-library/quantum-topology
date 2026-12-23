/-
Two motions of a path at one time.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Regular
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection

/-!
# Two motions at one time

Two motions of a path at one time differ by a motion of the constant path.  So their operators
agree on the vacua, and covariant constancy along a path may be read with any one motion at each
time.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsMotion.sub`.
* `FarTopology.ConformalBlocks.apply_connectionOperator_eq`: any two motions act alike on vacua.
* `FarTopology.ConformalBlocks.hasDerivAt_of_isMotion`: covariant constancy from one motion.
-/

noncomputable section

open BordismB CFT Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

namespace PointedCurve

/-- **Two motions at one time differ by one of the constant path.** -/
theorem IsMotion.sub {c : ℝ → PointedCurve S m} {t : ℝ}
    {V W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ k : PointIndex S m → LaurentSeries ℂ} (hV : IsMotion c t V ℓ) (hW : IsMotion c t W k) :
    IsMotion (fun _ => c t) 0 (fun y => V y - W y) (ℓ - k) := by
  have hsplit : ∀ (z : ℝ → S.surface.carrier → ℂ) y,
      flowSpeed (fun _ => z t) 0 (fun y => V y - W y) y =
        flowSpeed z t V y - flowSpeed z t W y := fun z y => by
    simp only [flowSpeed, map_sub, deriv_const]
    erw [zero_add, add_sub_add_left_eq_sub]
    rfl
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨z, hz, N, hN, hhol⟩ := hV.1 x hx
    obtain ⟨z', hz', N', hN', hhol'⟩ := hW.1 x hx
    obtain ⟨U, hU, hzs, hzh, hzb⟩ := id hz
    have hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun q : ℝ × S.surface.carrier => ((t, q.2) : ℝ × S.surface.carrier)) :=
      contMDiff_const.prodMk contMDiff_snd
    have hev := eventually_mdifferentiableAt_flowSpeed hz' hN' hhol' hU hzs hzh
    refine ⟨fun _ => z t, ⟨_, hj.continuous.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), x)) hU,
      hzs.comp hj.contMDiffOn fun q hq => hq, fun _ => hzh t, hzb⟩, _, inter_mem hN hev,
      fun y hy => ((hhol y hy.1).sub hy.2).congr_of_eventuallyEq
        (Eventually.of_forall fun y' => hsplit z y')⟩
  · have h := ((hV.2 i).add_series ((hW.2 i).smul_series (-1 : ℂ)))
    have e : (ℓ - k) i = ℓ i + (-1 : ℂ) • k i := HahnSeries.ext (funext fun j => by
      simp [sub_eq_add_neg])
    rw [e]
    refine h.of_eventuallyEq (Eventually.of_forall fun s => ?_)
    refine Eq.trans ?_ (hsplit (fun τ => (c τ).coord i) _).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end PointedCurve

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {l : S.points → Weight N K}

/-- The operator of a motion is additive in its series. -/
theorem motionOperator_sub (a b : PointIndex S m → LaurentSeries ℂ) :
    motionOperator hN l (a - b) = motionOperator hN l a - motionOperator hN l b := by
  classical
  simp only [motionOperator_eq_neg_tupleOperator, ← map_neg, ← map_sub]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.neg_apply, Pi.sub_apply, mul_sub, map_sub]
  abel

/-- The operator of the connection is additive in the series of the motion. -/
theorem connectionOperator_sub (a b σ : PointIndex S m → LaurentSeries ℂ) :
    connectionOperator hN l (a - b) σ =
      connectionOperator hN l a σ - connectionOperator hN l b σ := by
  simp only [connectionOperator, motionOperator_sub, Pi.sub_apply, mul_sub, HahnSeries.coeff_sub,
    Finset.sum_sub_distrib]
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, sub_smul,
    LinearMap.id_coe, id_eq]
  abel

/-- **Any two motions act alike on the vacua.** -/
theorem apply_connectionOperator_eq {c : ℝ → PointedCurve S m} {t : ℝ}
    {V W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ k σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion c t V ℓ)
    (hW : PointedCurve.IsMotion c t W k) (hσ : IsNormalisedConnectionAt (c t) σ)
    {Φ : Module.Dual ℂ (StateSpace hN l m)} (hΦ : Φ ∈ vacua hN (c t) l)
    (u : StateSpace hN l m) :
    Φ (connectionOperator hN l ℓ σ u) = Φ (connectionOperator hN l k σ u) := by
  have h := connectionOperator_eq_zero_of_isMotion_const (hV.sub hW) hσ hΦ u
  rwa [connectionOperator_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h

/-- **Covariant constancy of vacua from one motion at the time**, and the normalised series. -/
theorem hasDerivAt_of_isMotion {c : ℝ → PointedCurve S m} {t : ℝ}
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)} (hΦ : Φ t ∈ vacua hN (c t) l)
    {W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {k σ₀ : PointIndex S m → LaurentSeries ℂ} (hW : PointedCurve.IsMotion c t W k)
    (hσ₀ : IsNormalisedConnectionAt (c t) σ₀)
    (hd : ∀ u, HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator hN l k σ₀ u)) t)
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion c t V ℓ)
    (hσ : IsNormalisedConnectionAt (c t) σ) (u : StateSpace hN l m) :
    HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator hN l ℓ σ u)) t := by
  rw [hσ.unique hσ₀, apply_connectionOperator_eq hV hW hσ₀ hΦ]
  exact hd u

end FarTopology.ConformalBlocks

end
