/-
Propagators are closed two-forms on the compactified space of pairs.
-/
import Canon.Lemmas.Manifold.PairSpace.GaussMap
import Canon.Lemmas.Manifold.PairSpace.Hausdorff
import Canon.Lemmas.Manifold.PairSpace.PolarRegular
import Canon.Lemmas.Manifold.PairSpace.Pullback

/-!
# Propagators on the compactified space of pairs

A propagator of a three-manifold with a framing standard at infinity is given by a closed two-form
on the compactified space `C₂` of pairs of distinct finite points whose restriction to the boundary
is the pull-back by the Gauss map of the invariant form of total integral one on the sphere.

## Main results

* `Manifold.isPropagator_iff_exists_isSmoothForm`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Propagators are closed forms on the compactified space.**  For a framing standard at infinity
`Manifold.IsPropagator` asks of an antisymmetric two-form on the pairs of distinct finite points
that its pull-back extend to a smooth closed two-form on the compactified space `C₂`, the
restriction of which to the boundary is the pull-back by the Gauss map of the invariant two-form of
total integral one on the sphere: so is its pull-back to every smooth surface in the boundary. -/
theorem isPropagator_iff_exists_isSmoothForm (h : IsStandardAtInfinity o e r τ) :
    IsPropagator o e r τ η ↔
      (∀ x y : M, x ≠ y → x ≠ e 0 → y ≠ e 0 → ∀ a b a' b' : E₃,
        η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')]) ∧
      ∃ θ : (c : PairSpace h.1) → TangentSpace pairModel c [⋀^Fin 2]→L[ℝ] ℝ,
        IsSmoothForm pairModel θ ∧ (∀ c, extDeriv pairModel θ c = 0) ∧
        (∀ c, PairSpace.blowDown h.1 c ∈ finitePairs e →
          θ c = pullback pairModel I₂ (PairSpace.blowDown h.1) η c) ∧
        ∀ f : EuclideanSpace ℝ (Fin 2) → PairSpace h.1, ContMDiff (𝓡 2) pairModel ∞ f →
          (∀ u, PairSpace.blowDown h.1 (f u) ∉ finitePairs e) →
            pullback (𝓡 2) pairModel f θ =
              directionAngle (𝓡 2) fun u => PairSpace.gaussMap h.1 τ (f u) := by
  have key := fun hη : IsSmoothFormOn I₂ (finitePairs e) η =>
    PairPolar.forall_hasBoundaryValue_iff h (PairSpace.contMDiff_blowDown h.1)
      (PairSpace.dense_blowDown_preimage h.1) (PairSpace.injOn_blowDown h.1) hη
      (fun hp => hp.liftsTo h) fun c hc => by
        obtain ⟨P, i, i', p, hp, U, hU, hcU, σ, hσ, hσp⟩ :=
          PairSpace.exists_hasSection τ h.1 h.2.1 hc
        exact ⟨P, i, i', p, hp, U, σ, hU, hcU, hσ, fun z hz => hσp z hz.1 hz.2⟩
  constructor
  · intro hη
    have hs : IsSmoothFormOn I₂ (finitePairs e) η := fun p hp =>
      contDiffWithinAt_formInChartB_of_contDiffOn (isOpen_finitePairs e) hp (hη.2.1 p)
    obtain ⟨θ, hθ, heq, hr⟩ := (key hs).1 fun hp => hη.hasBoundaryValue hp
    exact ⟨hη.2.2.2.1, θ, hθ, (PairSpace.extDeriv_eq_zero_iff h.1 hθ heq).2 fun z hz =>
      hη.2.2.1 z hz.1 hz.2.1 hz.2.2, heq, hr⟩
  · rintro ⟨ha, θ, hθ, hd, heq, hr⟩
    have hs := PairSpace.isSmoothFormOn_of_pullback h.1 hθ heq
    have hb : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : PairPolar M P},
        p.IsStandard e r τ → HasBoundaryValue η p.pair p.domain p.depth p.direction :=
      (key hs).2 ⟨θ, hθ, heq, hr⟩
    exact ⟨h, contDiffOn_formInChartB_of_forall hs, fun p h1 h2 h3 =>
      (PairSpace.extDeriv_eq_zero_iff h.1 hθ heq).1 hd p ⟨h1, h2, h3⟩, ha,
      fun x₀ => ⟨hb (.diagonal x₀), hb (.first x₀)⟩, hb .both, hb .faster⟩

end Manifold
