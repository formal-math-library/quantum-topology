/-
The extension over the seam of two glued pieces is the limit of those by cut-off propagators.
-/
import Canon.Lemmas.Supplements.BVBFV.SeamExtension
import Canon.Lemmas.Supplements.BVBFV.SingularIntegral
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Cutoff

/-!
# Extension by cut-off propagators

The extension of a field over the seam is given by integrals over the product of a piece and the
seam, whose integrand is singular at the points of the seam.  They converge, and are the limits of
the integrals with the propagator cut off near the diagonal.

## Main results

* `Supplements.tendsto_extensionIntegralA`: the extension to the second piece.
* `Supplements.tendsto_extensionIntegralB`: the extension to the first piece.
-/

open BVBFV BVBFV.BoundaryGluing Filter Manifold
open QuantisationTheory.BVBFV (abs_pairCutoff_le contMDiff_pairCutoff cutoffForm tendsto_pairCutoff)
open scoped ContDiff Manifold Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- **The extension to the second piece** is the limit of those by the cut-off propagators. -/
theorem tendsto_extensionIntegralA {η : P₂.PairForm n} (hη : IsSmoothOnTwoPoints P₂ η)
    {A : Type} [Fintype A] {e : A → P₂.M → ℝ}
    (he : ∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
    (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x')
    {γ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hγ : IsSmoothForm (𝓡∂ (n + 1)) γ)
    {a : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) a)) :
    Tendsto (fun ε => extensionIntegralA G (cutoffForm e ε η) γ a) (𝓝[>] 0)
      (𝓝 (extensionIntegralA G η γ a)) := by
  have hs : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (P₁.incl ∘ G.seam₁) :=
    P₁.smooth_incl.comp G.seam₁_spec.1
  have ha' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡 n)) (pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁ ∘ Prod.snd (α := P₂.M)) a) := by
    convert ha.pullback (contMDiff_snd (I := 𝓡∂ (n + 1)) (M := P₂.M)) using 1
    exact funext fun z => (pullback_pullback_apply mdifferentiableAt_snd
      (hs.mdifferentiable (by simp) _) a).symm
  exact (tendsto_integral_prodMap_id hη le_rfl (P₂.smooth_incl.comp G.seam₂_spec.1)
    (P₂.orientation.prod G.seamOrientation) (hγ.pullback contMDiff_fst) ha'
    (fun ε => (contMDiff_pairCutoff e he ε).continuous) (abs_pairCutoff_le e)
    fun z => tendsto_pairCutoff e hinj).const_mul _

/-- **The extension to the first piece** is the limit of those by the cut-off propagators. -/
theorem tendsto_extensionIntegralB {η : P₁.PairForm n} (hη : IsSmoothOnTwoPoints P₁ η)
    {A : Type} [Fintype A] {e : A → P₁.M → ℝ}
    (he : ∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
    (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x')
    {b : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hb : IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) b))
    {μ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hμ : IsSmoothForm (𝓡∂ (n + 1)) μ) :
    Tendsto (fun ε => extensionIntegralB G (cutoffForm e ε η) b μ) (𝓝[>] 0)
      (𝓝 (extensionIntegralB G η b μ)) := by
  have hs : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (P₂.incl ∘ G.seam₂) :=
    P₂.smooth_incl.comp G.seam₂_spec.1
  have hb' : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) (pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
      (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂ ∘ Prod.fst (β := P₁.M)) b) := by
    convert hb.pullback (contMDiff_fst (J := 𝓡∂ (n + 1)) (N := P₁.M)) using 1
    exact funext fun z => (pullback_pullback_apply mdifferentiableAt_fst
      (hs.mdifferentiable (by simp) _) b).symm
  exact (tendsto_integral_prodMap_id_right hη le_rfl (P₁.smooth_incl.comp G.seam₁_spec.1)
    (G.seamOrientation.prod P₁.orientation) hb' (hμ.pullback contMDiff_snd)
    (fun ε => (contMDiff_pairCutoff e he ε).continuous) (abs_pairCutoff_le e)
    fun z => tendsto_pairCutoff e hinj).const_mul _

end Supplements
