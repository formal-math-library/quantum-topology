/-
The map that a smooth map induces on de Rham cohomology.
-/
import Canon.Manifold.DeRham
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Functoriality of de Rham cohomology

A smooth map `g : N → M` pulls forms on `M` back to forms on `N`, and as the pull-back commutes
with the exterior derivative it induces a linear map from the cohomology of `M` to that of `N`.

## Main definitions

* `Manifold.pullbackClosedForms g q`: the pull-back on closed forms.
* `Manifold.deRhamCohomologyMap g q`: the induced map `H_DR^q(M) → H_DR^q(N)`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The pull-back of closed forms along a smooth map, as a linear map. -/
def pullbackClosedForms (g : C^∞⟮J, N; I, M⟯) (q : ℕ) :
    LinearMap.ker (extDerivLinear I M q) →ₗ[ℝ] LinearMap.ker (extDerivLinear J N q) where
  toFun η := ⟨⟨pullback J I g η.1.1, η.1.2.pullback g.contMDiff⟩, LinearMap.mem_ker.2 <| by
    show extDeriv J (pullback J I g η.1.1) = 0
    rw [extDeriv_pullback η.1.2 g.contMDiff,
      show extDeriv I η.1.1 = 0 from LinearMap.mem_ker.1 η.2, pullback_zero]⟩
  map_add' η η' := Subtype.ext (Subtype.ext (pullback_add g η.1.1 η'.1.1))
  map_smul' c η := Subtype.ext (Subtype.ext (pullback_smul g c η.1.1))

theorem pullback_mem_exactForms (g : C^∞⟮J, N; I, M⟯) {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ exactForms I M q) :
    pullback J I g η ∈ exactForms J N q := by
  cases q with
  | zero =>
    rw [(Submodule.mem_bot ℝ).1 hη, pullback_zero]
    exact zero_mem _
  | succ q =>
    obtain ⟨ζ, rfl⟩ := hη
    exact ⟨⟨pullback J I g ζ.1, ζ.2.pullback g.contMDiff⟩, extDeriv_pullback ζ.2 g.contMDiff⟩

set_option backward.inferInstanceAs.wrap false in
/-- The linear map `g^* : H_DR^q(M) → H_DR^q(N)` induced by a smooth map `g : N → M`: the class
of a closed form goes to the class of its pull-back.

See more: standard textbooks -/
def deRhamCohomologyMap (g : C^∞⟮J, N; I, M⟯) (q : ℕ) :
    deRhamCohomology I M q →ₗ[ℝ] deRhamCohomology J N q :=
  Submodule.mapQ _ _ (pullbackClosedForms g q) fun _ hη => pullback_mem_exactForms g hη

end Manifold
