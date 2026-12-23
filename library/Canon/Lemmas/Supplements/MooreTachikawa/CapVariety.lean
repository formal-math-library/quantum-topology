/-
The cap for `SL₂` as a symplectic variety with scaling.
-/
import Canon.Lemmas.Hamiltonian.Underlying
import Canon.Lemmas.Supplements.MooreTachikawa.Scaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Cap

/-!
# The cap for `SL₂` with its scaling

The group `SL₂` times the slice of the matrices `!![0, 1; t, 0]` is a morphism of the category of
Moore and Tachikawa: a holomorphic symplectic variety with an action of `ℂ^×` that commutes with the
group.

## Main definitions

* `Supplements.MooreTachikawa.scaled`: a Hamiltonian algebra with a compatible scaling.
* `Supplements.MooreTachikawa.capVariety`: the cap.
-/

noncomputable section

open ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa FurtherTheorems.MooreTachikawa

namespace Supplements.MooreTachikawa

/-- The Hamiltonian algebra `X`, a symplectic variety, with a compatible scaling. -/
abbrev scaled {ι : Type} {K : ι → ComplexAlgebraicGroup} (X : HamiltonianAlgebra K)
    (hX : X.poisson.IsHolomorphicSymplecticVariety) {s : Scaling X.poisson} (hs : IsScaling X s) :
    HamiltonianAlgebra K True :=
  { X with
    isSymplectic := fun _ ↦ hX
    scaling := fun _ ↦ s
    scale_act := fun _ ↦ hs.1
    scale_comoment := fun _ ↦ hs.2 }

/-- Forgetting a scaling gives the algebra back. -/
theorem underlying_scaled {ι : Type} {K : ι → ComplexAlgebraicGroup} (X : HamiltonianAlgebra K)
    (hX : X.poisson.IsHolomorphicSymplecticVariety) {s : Scaling X.poisson} (hs : IsScaling X s) :
    (scaled X hX hs).underlying = X := by
  obtain ⟨A, P, a, h₁, h₂, h₃, c, h₄, h₅⟩ := X
  obtain rfl : c = fun h : False ↦ h.elim := funext fun h : False ↦ h.elim
  rfl

/-- The scaling of the cap is compatible with the group. -/
theorem isScaling_cap : IsScaling SlTwoCap.variety SlTwoCap.scaling :=
  ⟨fun _ ↦ SlTwoCap.scaling_act_act, fun _ t ξ ↦ SlTwoCap.scaling_act t (SlTwoCap.comoment_mem ξ)⟩

/-- The group `SL₂` times the slice of the matrices `!![0, 1; t, 0]` as a variety with scaling. -/
def capVariety : HamiltonianAlgebra (fun _ : Unit ↦ specialLinear 2) True :=
  scaled SlTwoCap.variety slTwoCap.isSymplectic isScaling_cap

/-- It is the part of `T*SL₂` over the slice. -/
theorem isSliceBundle_capVariety : HamiltonianAlgebra.IsSliceBundle
    (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) capVariety.underlying :=
  (underlying_scaled _ _ isScaling_cap).symm ▸ SlTwoCap.isSliceBundle

end Supplements.MooreTachikawa
