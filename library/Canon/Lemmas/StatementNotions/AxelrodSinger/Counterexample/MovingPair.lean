/-
The values of a polar kernel on pairs of points that come together along a smooth family.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SelfLoop
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.AngularFraming

/-!
# A polar kernel on a moving pair of points

Let `g (t, z)` be a smooth family of points that leaves `g (0, z)` with a nonzero speed.  In polar
coordinates the pairs `(g (0, z), g (t, z))` are smooth through `t = 0`, so that the pullback of a
polar kernel to the parameters `z` extends smoothly to `t = 0`, where it is the diagonal part less
the inner product times the angular form of the speed.

## Main results

* `StatementNotions.AxelrodSinger.exists_moving_value`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Filter Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Polar coordinates of a moving pair.**  A smooth family of points differs from its start by
the time times a smooth vector, which at time zero is the speed. -/
theorem exists_moving_polar {g : ℝ × P → EuclideanSpace ℝ (Fin 3)} {z₀ : P}
    (hg : ∀ᶠ q in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ g q) :
    ∃ D : ℝ × P → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ D ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ), z₀), g (0, q.2) + q.1 • D q = g q) ∧
      ∀ᶠ z in 𝓝 z₀, D (0, z) = fderiv ℝ g (0, z) (1, 0) := by
  have hsnd : ∀ᶠ x in 𝓝 (((0 : ℝ), z₀), ((0 : ℝ), z₀)),
      ContDiffAt ℝ ∞ (fun x : (ℝ × P) × (ℝ × P) => g x.2) x := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (show ∀ᶠ q in 𝓝 (((0 : ℝ), z₀), ((0 : ℝ), z₀)).2, ContDiffAt ℝ ∞ g q from hg)] with x hx
    exact hx.comp x contDiffAt_snd
  obtain ⟨H, W, hH, hW, haW, hquot, hzero⟩ := Hadamard.exists_twoPointQuotient hsnd
  refine ⟨fun q => H ((0, q.2), q.1, (1, 0)), by fun_prop, ?_, ?_⟩
  · have h1 : Tendsto (fun q : ℝ × P => (((0 : ℝ), q.2), ((0 : ℝ), q.2))) (𝓝 ((0 : ℝ), z₀))
        (𝓝 (((0 : ℝ), z₀), ((0 : ℝ), z₀))) :=
      (by fun_prop : Continuous fun q : ℝ × P => (((0 : ℝ), q.2), ((0 : ℝ), q.2))).tendsto _
    have h2 : Tendsto (fun q : ℝ × P => (((0 : ℝ), q.2), (q.1, q.2))) (𝓝 ((0 : ℝ), z₀))
        (𝓝 (((0 : ℝ), z₀), ((0 : ℝ), z₀))) :=
      (by fun_prop : Continuous fun q : ℝ × P => (((0 : ℝ), q.2), (q.1, q.2))).tendsto _
    filter_upwards [h1.eventually (hW.mem_nhds haW), h2.eventually (hW.mem_nhds haW)]
      with q hq1 hq2
    have e : ((0 : ℝ), q.2) + q.1 • ((1 : ℝ), (0 : P)) = (q.1, q.2) := by simp
    have h := hquot (0, q.2) q.1 (1, 0) hq1 (by rw [e]; exact hq2)
    rw [e] at h
    rw [h]
    exact add_sub_cancel _ _
  · have h1 : Tendsto (fun z : P => (((0 : ℝ), z), ((0 : ℝ), z))) (𝓝 z₀)
        (𝓝 (((0 : ℝ), z₀), ((0 : ℝ), z₀))) :=
      (by fun_prop : Continuous fun z : P => (((0 : ℝ), z), ((0 : ℝ), z))).tendsto _
    filter_upwards [h1.eventually (hW.mem_nhds haW)] with z hz
    exact hzero (0, z) (1, 0) hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : PrincipalBundle G M} [ChartedSpace H' X.E]
  [IsManifold I' ∞ X.E]
  {hX : X.IsSmooth (𝓡 3) I I'} {Θ : X.flatConnections I I' hX}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L : X.E → X.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : X.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The tangent vector at the point with coordinates `g (t, z)` of the direction `v` of the
parameters. -/
def movingVector (x₀ : M) (g : ℝ × P → EuclideanSpace ℝ (Fin 3)) (z : P) (v : P) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm (g (t, z)))
    ((extChartAt (𝓡 3) x₀).symm (g (t, z))) (fderiv ℝ g (t, z) (0, v))

/-- **A polar kernel on a moving pair.**  On the pairs `(g (0, z), g (t, z))` a polar kernel
extends smoothly to `t = 0`, where it is the diagonal part less the inner product times the angular
form of the speed. -/
theorem exists_moving_value (hL : IsPolarKernel Θ B τ hτ L ρ) {U : Set M} {s : M → X.E}
    (hs : IsParallelSection Θ U s) (x₀ : M) {g : ℝ × P → EuclideanSpace ℝ (Fin 3)} {z₀ : P}
    (hg : ∀ᶠ q in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ g q)
    (ht : g (0, z₀) ∈ (extChartAt (𝓡 3) x₀).target)
    (hU : (extChartAt (𝓡 3) x₀).symm (g (0, z₀)) ∈ U)
    (hne : fderiv ℝ g (0, z₀) (1, 0) ≠ 0) (ξ ζ : E) (v w : P) :
    ∃ h : ℝ → ℝ, (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ h t) ∧
      (∀ᶠ t in 𝓝[>] 0, L (s ((extChartAt (𝓡 3) x₀).symm (g (0, z₀))))
          (s ((extChartAt (𝓡 3) x₀).symm (g (t, z₀))))
          ![(movingVector x₀ g z₀ v 0, movingVector x₀ g z₀ v t),
            (movingVector x₀ g z₀ w 0, movingVector x₀ g z₀ w t)] ξ ζ = h t) ∧
      h 0 = ρ (s ((extChartAt (𝓡 3) x₀).symm (g (0, z₀))))
          ![movingVector x₀ g z₀ v 0, movingVector x₀ g z₀ w 0] ξ ζ -
        B ξ ζ * angularForm
          (fun z => Manifold.framedDirection x₀ τ (g (0, z), fderiv ℝ g (0, z) (1, 0)))
          (fun z => (chartConnection hτ x₀ (g (0, z))).comp (fderiv ℝ (fun z => g (0, z)) z))
          z₀ ![v, w] := by
  obtain ⟨D, hD, hquot, hzero⟩ := exists_moving_polar hg
  obtain ⟨F, hFc, hFpos, hFzero⟩ := hL.boundary x₀ U s hs ξ ζ
  set q : ℝ × P → PolarSpace := fun p => (g (0, p.2), p.1, D p) with hq
  have hg0 : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ (fun p : ℝ × P => g (0, p.2)) p := by
    have h1 : Tendsto (fun p : ℝ × P => ((0 : ℝ), p.2)) (𝓝 ((0 : ℝ), z₀)) (𝓝 ((0 : ℝ), z₀)) :=
      (by fun_prop : Continuous fun p : ℝ × P => ((0 : ℝ), p.2)).tendsto _
    filter_upwards [h1.eventually hg] with p hp
    exact hp.comp p (contDiffAt_const.prodMk contDiffAt_snd)
  have hqs : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ q p := by
    filter_upwards [hg0] with p hp
    exact hp.prodMk (contDiffAt_fst.prodMk hD.contDiffAt)
  have hD0 : D (0, z₀) = fderiv ℝ g (0, z₀) (1, 0) := hzero.self_of_nhds
  have hdom0 : q (0, z₀) ∈ chartPairDomain x₀ U :=
    mem_chartPairDomain_face ht hU (by rw [hD0]; exact hne)
  have hdom : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), q p ∈ chartPairDomain x₀ U :=
    hqs.self_of_nhds.continuousAt.eventually ((isOpen_chartPairDomain x₀ hs.1).mem_nhds hdom0)
  have hline : Tendsto (fun t : ℝ => (t, z₀)) (𝓝 0) (𝓝 ((0 : ℝ), z₀)) :=
    (by fun_prop : Continuous fun t : ℝ => (t, z₀)).tendsto _
  -- the derivatives in the directions of the parameters
  have hgd : DifferentiableAt ℝ g (0, z₀) := hg.self_of_nhds.differentiableAt (by simp)
  have hDd : ∀ p, HasFDerivAt D (fderiv ℝ D p) p := fun p =>
    (hD.differentiable (by simp) p).hasFDerivAt
  have hg0d : ∀ t : ℝ, HasFDerivAt (fun p : ℝ × P => g (0, p.2))
      ((fderiv ℝ g (0, z₀)).comp ((0 : ℝ × P →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ P)))
      (t, z₀) := fun t =>
    HasFDerivAt.comp (g := g) (f := fun p : ℝ × P => ((0 : ℝ), p.2)) (t, z₀) hgd.hasFDerivAt
      ((hasFDerivAt_const (0 : ℝ) (t, z₀)).prodMk hasFDerivAt_snd)
  have hqd : ∀ (t : ℝ) (u : P), fderiv ℝ q (t, z₀) (0, u) =
      (fderiv ℝ g (0, z₀) (0, u), 0, fderiv ℝ D (t, z₀) (0, u)) := by
    intro t u
    rw [((hg0d t).prodMk (hasFDerivAt_fst.prodMk (hDd (t, z₀)))).fderiv]
    rfl
  have hgt : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u : P, fderiv ℝ g (t, z₀) (0, u) =
      fderiv ℝ g (0, z₀) (0, u) + t • fderiv ℝ D (t, z₀) (0, u) := by
    filter_upwards [hline.eventually hquot.eventually_nhds] with t hq u
    rw [← Filter.EventuallyEq.fderiv_eq hq,
      ((hg0d t).fun_add (hasFDerivAt_fst.fun_smul (hDd (t, z₀)))).fderiv]
    simp
  refine ⟨fun t => ((F (q (t, z₀))).compContinuousLinearMap (fderiv ℝ q (t, z₀)))
    ![((0 : ℝ), v), ((0 : ℝ), w)], ?_, ?_, ?_⟩
  · filter_upwards [hline.eventually hqs, hline.eventually hdom] with t ht hd
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (t, z₀)) t := contDiffAt_id.prodMk contDiffAt_const
    have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => F (q (t, z₀))) t :=
      ContDiffAt.comp (g := F) (f := fun t => q (t, z₀)) t
        (hFc.contDiffAt ((isOpen_chartPairDomain x₀ hs.1).mem_nhds hd))
        (ContDiffAt.comp (g := q) (f := fun t : ℝ => (t, z₀)) t ht h1)
    have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ q (t, z₀)) t :=
      (ht.fderiv_right (m := ∞) (by simp)).comp t h1
    exact (ContinuousAlternatingMap.apply ℝ (ℝ × P) ℝ
      ![((0 : ℝ), v), ((0 : ℝ), w)]).contDiff.contDiffAt.comp t
      (ContDiffAt.comp (g := fun p : (PolarSpace [⋀^Fin 2]→L[ℝ] ℝ) × (ℝ × P →L[ℝ] PolarSpace) =>
        p.1.compContinuousLinearMap p.2) t
        Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt (h2.prodMk h3))
  · filter_upwards [nhdsWithin_le_nhds (hline.eventually hdom), nhdsWithin_le_nhds hgt,
      nhdsWithin_le_nhds (hline.eventually hquot), self_mem_nhdsWithin] with t hd hgt hq0 ht0
    have ht0 : 0 < t := ht0
    have hpair : chartPair x₀ (q (t, z₀)) = ((extChartAt (𝓡 3) x₀).symm (g (0, z₀)),
        (extChartAt (𝓡 3) x₀).symm (g (t, z₀))) :=
      Prod.ext rfl (congrArg (extChartAt (𝓡 3) x₀).symm hq0)
    rw [hFpos _ hd ht0]
    show L _ _ _ ξ ζ = L (s (chartPair x₀ (q (t, z₀))).1) (s (chartPair x₀ (q (t, z₀))).2) _ ξ ζ
    rw [hpair]
    refine congrArg (fun a => L (s ((extChartAt (𝓡 3) x₀).symm (g (0, z₀))))
      (s ((extChartAt (𝓡 3) x₀).symm (g (t, z₀)))) a ξ ζ) (funext fun j => ?_)
    have hvec : ∀ u : P, (mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (q (t, z₀))
        (fderiv ℝ q (t, z₀) (0, u)) : E₃ × E₃) =
        (movingVector x₀ g z₀ u 0, movingVector x₀ g z₀ u t) := by
      intro u
      refine (mfderiv_chartPair x₀ hd.1 hd.2.1 _).trans ?_
      rw [hpair, hqd]
      refine Prod.ext rfl ?_
      show tangentCoordChange (𝓡 3) x₀ _ _ (_ + (t • _ + (0 : ℝ) • D (t, z₀))) = _
      rw [zero_smul, add_zero, ← hgt]
      rfl
    fin_cases j
    · exact (hvec v).symm
    · exact (hvec w).symm
  · set ψ : P → PolarSpace := fun z => q (0, z) with hψ
    have hψs : ContDiffAt ℝ ∞ ψ z₀ :=
      ContDiffAt.comp (g := q) (f := fun z : P => ((0 : ℝ), z)) z₀ hqs.self_of_nhds
        (contDiffAt_const.prodMk contDiffAt_id)
    have hψd : ∀ u : P, fderiv ℝ ψ z₀ u = fderiv ℝ q (0, z₀) (0, u) := fun u => by
      have h1 : HasFDerivAt ψ ((fderiv ℝ q (0, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ P)) z₀ :=
        HasFDerivAt.comp (g := q) (f := fun z : P => ((0 : ℝ), z)) z₀
          (hqs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right 0 z₀)
      rw [h1.fderiv]
      rfl
    have hang := angularForm_comp hψs (contDiffAt_polarDirection hτ x₀ (q := ψ z₀) ht)
      (contDiffAt_polarConnection hτ x₀ (q := ψ z₀) ht)
      (polarDirection_ne_zero x₀ (q := ψ z₀) ht hdom0.2.2.2.2)
    have hcongr : angularForm
          (fun z => Manifold.framedDirection x₀ τ (g (0, z), fderiv ℝ g (0, z) (1, 0)))
          (fun z => (chartConnection hτ x₀ (g (0, z))).comp (fderiv ℝ (fun z => g (0, z)) z)) z₀ =
        angularForm ((fun q : PolarSpace => Manifold.framedDirection x₀ τ (q.1, q.2.2)) ∘ ψ)
          (fun y => (polarConnection hτ x₀ (ψ y)).comp (fderiv ℝ ψ y)) z₀ := by
      refine angularForm_congr ?_ ?_
      · filter_upwards [hzero] with z hz
        show _ = Manifold.framedDirection x₀ τ (g (0, z), D (0, z))
        rw [hz]
      · have h0 : Tendsto (fun z : P => ((0 : ℝ), z)) (𝓝 z₀) (𝓝 ((0 : ℝ), z₀)) :=
          (by fun_prop : Continuous fun z : P => ((0 : ℝ), z)).tendsto _
        filter_upwards [h0.eventually hg] with z hz
        have hz1 : HasFDerivAt (fun z : P => g (0, z)) (fderiv ℝ (fun z : P => g (0, z)) z) z :=
          ((hz.comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
            (by simp)).hasFDerivAt
        have hz2 : HasFDerivAt (fun z : P => D (0, z)) (fderiv ℝ (fun z : P => D (0, z)) z) z :=
          ((hD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt
        rw [show fderiv ℝ ψ z = _ from
          (hz1.prodMk ((hasFDerivAt_const (0 : ℝ) z).prodMk hz2)).fderiv]
        rfl
    have hvec : ∀ f : P →L[ℝ] PolarSpace, (⇑f ∘ ![v, w]) = ![f v, f w] := fun f =>
      funext fun i => by fin_cases i <;> rfl
    have hvec' : (⇑(fderiv ℝ q (0, z₀)) ∘ ![((0 : ℝ), v), ((0 : ℝ), w)]) =
        ![fderiv ℝ q (0, z₀) (0, v), fderiv ℝ q (0, z₀) (0, w)] :=
      funext fun i => by fin_cases i <;> rfl
    beta_reduce
    rw [hcongr, hang, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec, hvec', hψd, hψd]
    refine (hFzero _ hdom0 rfl _ _ (by rw [hqd]) (by rw [hqd])).trans ?_
    rw [hqd, hqd]
    rfl

end StatementNotions.AxelrodSinger

end
