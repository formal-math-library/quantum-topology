/-
Regularity of a band germ over a set depends only on its germs along the fibres.
-/
import Canon.Lemmas.Skein.Fibred.ClosedPictureRegular
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# Regular band germs: dependence on the germ only

A band germ `g` over a fibred manifold is regular over a subset `Q` of the surface
(`Skein.Fibred.IsRegularGermOver`) if the shadows of its cores are regular over `Q` and its
vertical points over `Q` are simple zeros of the twist function.  Both conditions are read off
the first derivatives of `g` along the cores, so they are shared by two band germs which agree
near the core at all parameters near those whose core point lies over `Q`.

## Main results

* `Skein.Fibred.IsRegularGermOver.congr_of_eventually`: regularity over `Q` passes to a band
  germ with the same germs along the cores over `Q`.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **Regularity of a band germ over a set depends only on the germs along the fibres at the
parameters near those whose core point lies over the set.**  If the band germ `g'` is regular
over `Q`, and near every parameter `s` whose core point of `g` lies over `Q` the maps
`t ↦ g i (s', t)` and `t ↦ g' i (s', t)` agree near `t = 0`, then `g` is regular over `Q`. -/
theorem IsRegularGermOver.congr_of_eventually {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {g g' : Fin n → ℝ × ℝ → M} {Q : Set F} (h : IsRegularGermOver o p g' Q)
    (hgg : ∀ i s, p (g i (s, 0)) ∈ Q →
      ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), g i (s', t) = g' i (s', t)) :
    IsRegularGermOver o p g Q := by
  have hcore : ∀ i s, p (g i (s, 0)) ∈ Q →
      (fun s => g i (s, 0)) =ᶠ[𝓝 s] fun s => g' i (s, 0) := by
    intro i s hs
    filter_upwards [hgg i s hs] with s' hs'
    exact hs'.self_of_nhds
  have htw : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) i s,
      p (g i (s, 0)) ∈ Q → twistDet p e g i =ᶠ[𝓝 s] twistDet p e g' i := by
    intro e i s hs
    filter_upwards [eventually_eventually_nhds.2 (hgg i s hs)] with s' hs'
    have d1 : deriv (fun s => e (p (g i (s, 0)))) s' =
        deriv (fun s => e (p (g' i (s, 0)))) s' := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hs'] with s'' hs''
      rw [hs''.self_of_nhds]
    have d2 : deriv (fun t => e (p (g i (s', t)))) 0 =
        deriv (fun t => e (p (g' i (s', t)))) 0 := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hs'.self_of_nhds] with t ht
      rw [ht]
    unfold twistDet
    rw [d1, d2]
  refine ⟨h.1.congr_of_eventuallyEq hcore, fun e ψ hψ i s hQ hsrc h0 => ?_⟩
  have hv : g i (s, 0) = g' i (s, 0) := (hcore i s hQ).self_of_nhds
  have ht := htw e i s hQ
  rw [ht.deriv_eq]
  rw [ht.self_of_nhds] at h0
  exact h.2 e ψ hψ i s (hv ▸ hQ) (hv ▸ hsrc) h0

end Skein.Fibred
