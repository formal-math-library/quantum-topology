/-
Coefficientwise limits of series killed by the operator of the Feynman series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Master
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Path
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ContractionProperties
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.NegligibleShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ProductsDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Shift
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.WickSeries

/-!
# The master equation passes to coefficientwise limits

Each coefficient of a finite linear expression is a linear function of finitely many coefficients
of its argument, so it is continuous for coefficientwise convergence.  The operator of the
Feynman series is such an expression, hence limits of series it kills are killed.

## Main results

* `QuantisationTheory.BVBFV.IsFiniteLinear.tendsto`: **finite linear expressions are continuous.**
* `QuantisationTheory.BVBFV.feynmanMaster_eq_zero_of_tendsto`
-/

open Filter
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **A finite linear expression is continuous for coefficientwise convergence.** -/
theorem IsFiniteLinear.tendsto {S : Type*} {L : (List S → StateRing) → StateRing}
    (hL : IsFiniteLinear L) {α : Type*} {f : Filter α} {X : α → List S → StateRing}
    {Y : List S → StateRing}
    (h : ∀ l K e, Tendsto (fun a => seriesCoefficient K e (X a l)) f
      (𝓝 (seriesCoefficient K e (Y l))))
    (K : ℕ) (e : ℤ) :
    Tendsto (fun a => seriesCoefficient K e (L (X a))) f (𝓝 (seriesCoefficient K e (L Y))) := by
  classical
  obtain ⟨s, hs⟩ := hL.2 K e
  let w : List S → ℕ → Finset ℤ := fun l k =>
    (s.filter fun p => p.1 = l ∧ p.2.1 = k).image fun p => p.2.2
  obtain ⟨T, -, hTx⟩ := exists_windowMap w (L := fun _ : Unit => L) fun _ => hL
  have heq : ∀ F : List S → StateRing, seriesCoefficient K e (L F) =
      ∑ p ∈ s, seriesCoefficient p.2.1 p.2.2 (F p.1) • T (Pi.single p 1) ((), K, e) := fun F => by
    let x : List S × ℕ × ℤ → ℂ := fun p =>
      if p ∈ s then seriesCoefficient p.2.1 p.2.2 (F p.1) else 0
    have hx : x = ∑ p ∈ s, seriesCoefficient p.2.1 p.2.2 (F p.1) • Pi.single p (1 : ℂ) := by
      funext q
      simp [x, Finset.sum_apply, Pi.single_apply]
    have hF : seriesCoefficient K e (L F) = T x ((), K, e) := by
      rw [hTx]
      refine sub_eq_zero.1 (Eq.trans ?_ (hs (F - ofWindow w x) fun p hp => ?_))
      · rw [hL.1.map_sub, (isLinearMap_seriesCoefficient K e).map_sub]
      · rw [Pi.sub_apply, (isLinearMap_seriesCoefficient p.2.1 p.2.2).map_sub,
          seriesCoefficient_ofWindow, if_pos (Finset.mem_image.2 ⟨p, by simp [hp], rfl⟩)]
        simp [x, hp]
    rw [hF, hx, map_sum]
    simp
  simp only [heq]
  exact tendsto_finsetSum _ fun p _ => (h p.1 p.2.1 p.2.2).smul_const _

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] (V : Interaction n P.M ι)
  (W : ResidualSpace P)

/-- The operator of the Feynman series is finite linear. -/
theorem isFiniteLinear_feynmanMaster (hn : n ≠ 0) (l : List (W.gaugeData.variables ι).Point) :
    IsFiniteLinear fun F => feynmanMaster V W F l := by
  have hsecond : ∀ c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ,
      IsFiniteLinear fun F : List (W.gaugeData.variables ι).Point → StateRing =>
        secondOrder c F l := fun c =>
    IsFiniteLinear.sum _ fun y _ => IsFiniteLinear.sum _ fun z _ =>
      (IsFiniteLinear.eval _).realSMul _
  have hΩ : IsFiniteLinear fun F : List (W.gaugeData.variables ι).Point → StateRing =>
      boundaryOperator V W.gaugeData P.boundaryOrientation F l :=
    (isFiniteLinear_boundaryDeRhamOperator W.gaugeData l).add
      (IsFiniteLinear.mkSum (fun k => isFiniteLinear_collapseTerm V W.gaugeData
        P.boundaryOrientation hn k l) Finset.range fun K k => K - (k + 1))
  exact (((hsecond _).constMul _).add hΩ).add ((isFiniteLinear_derivation _ l).constMul _)

/-- **A coefficientwise limit of series killed by the operator of the Feynman series is killed.** -/
theorem feynmanMaster_eq_zero_of_tendsto (hn : n ≠ 0) {α : Type*} {f : Filter α} [f.NeBot]
    {X : α → List (W.gaugeData.variables ι).Point → StateRing}
    {Y : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : ∀ᶠ a in f, feynmanMaster V W (X a) = 0)
    (h : ∀ l K e, Tendsto (fun a => seriesCoefficient K e (X a l)) f
      (𝓝 (seriesCoefficient K e (Y l)))) :
    feynmanMaster V W Y = 0 :=
  funext fun l => ext_seriesCoefficient fun K e => tendsto_nhds_unique
    ((isFiniteLinear_feynmanMaster V W hn l).tendsto h K e)
    (tendsto_nhds_of_eventually_eq (hX.mono fun a ha => by rw [ha]))

end QuantisationTheory.BVBFV
