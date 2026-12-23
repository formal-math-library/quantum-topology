/-
Localised changes of a propagator without hidden faces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.KernelTransport
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# Localised changes without hidden faces

An exact change `η + dθ` of a propagator is localised by a function `f` of the first point:
`η + d (f θ)`. The changes used for two propagators of one model have no hidden faces for any `f`.

## Main definitions

* `StatementNotions.BVBFV.LocalFacesVanish`: the localised changes have no hidden faces.

## Main results

* `StatementNotions.BVBFV.localFacesVanish_of_exists`: it suffices that the localised changes are
  propagators of spaces of residual fields without hidden faces.
* `StatementNotions.BVBFV.LocalFacesVanish.segment`: the condition holds along `η + t dθ`.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction (m + 1) P.M ι} {θ : P.PairForm m}

/-- The hidden faces of the propagators `η + d (f θ)` contribute zero, for all functions `f` of the
first point, where `η` is the propagator of `G`; values on the diagonal do not count. -/
def LocalFacesVanish (V : Interaction (m + 1) P.M ι) (G : GaugeData (m + 1) P.M P.N)
    (θ : P.PairForm m) : Prop :=
  ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → ∃ η : P.PairForm (m + 1),
    (∀ x : P.M × P.M, x.1 ≠ x.2 → η x = (G.eta + Manifold.extDeriv
      ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • θ x) x) ∧
    HiddenFacesVanish V (G.boundaryData η)

/-- If all localised changes are propagators without hidden faces, then the localised changes have
no hidden faces. -/
theorem localFacesVanish_of_exists {W : ResidualSpace P}
    (h : ∀ f : P.M → ℝ, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ) ∞ f → ∃ U : ResidualSpace P,
      HiddenFacesVanish V U.gaugeData ∧ U.propagator = W.propagator +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) fun x => f x.1 • θ x) :
    LocalFacesVanish V W.gaugeData θ := fun f hf => by
  obtain ⟨U, hU, he⟩ := h f hf
  have h' := (hiddenFacesVanish_boundaryData_iff _).2 hU
  exact ⟨U.propagator, fun x _ => congrFun he x, h'⟩

omit [Fintype ι] in
/-- **The condition holds along the segment** `η + t dθ`. -/
theorem LocalFacesVanish.segment {G G' : GaugeData (m + 1) P.M P.N} (h : LocalFacesVanish V G θ)
    (hθ : IsSmoothOnTwoPoints P θ) (t : ℝ) (hG : ∀ η, G'.boundaryData η = G.boundaryData η)
    (he : G'.eta = G.eta +
      t • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) θ) :
    LocalFacesVanish V G' θ := fun f hf => by
  obtain ⟨η, hη, hV⟩ := h (fun x => t + f x) (contMDiff_const.add hf)
  refine ⟨η, fun x hx => (hη x hx).trans ?_, (hG η).symm ▸ hV⟩
  have hθ' := isSmoothOnTwoPointsIn_univ_iff.2 hθ
  have hsum := (hθ'.smul t).1.extDeriv_add
    (hθ'.fun_smul (f := fun x => f x.1) (hf.comp contMDiff_fst)).1 (x := x) ⟨Set.mem_univ x, hx⟩
  rw [Manifold.extDeriv_smul] at hsum
  rw [he]
  refine Eq.trans ?_ ((congrArg (G.eta x + ·) hsum).trans (add_assoc _ _ _).symm)
  exact congrArg (fun μ : P.PairForm m => G.eta x + Manifold.extDeriv _ μ x)
    (funext fun y => add_smul t (f y.1) (θ y))

end StatementNotions.BVBFV
