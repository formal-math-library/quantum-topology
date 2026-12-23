import Canon.Lemmas.InfinityCat.RightComplete.LiftingEdge
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Transform

/-!
# Čech complexes compute the transform of D-modules

For opens `V` of `Z` whose intersections meet the preimages of affine opens of `S` in affine opens,
`q_*` of the Čech complex of `DR(p^* M ⊗ P)` computes `R q_* DR(p^* M ⊗ P)` for every, possibly
unbounded, complex `M` of quasi-coherent `D_X`-modules: on sections over the preimage of an affine
open the Čech complexes of the truncations of `M` form a tower that stabilises in each degree and
computes the sections of K-injective resolutions.
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

section Opens

variable {Z S : Scheme.{u}} (q : Z ⟶ S) {κ : Type} (V : κ → Z.Opens)

/-- The intersections of the opens meet the preimages of affine opens in affine opens. -/
def HasAffineMeets : Prop :=
  ∀ s : Finset κ, s.Nonempty → ∀ W : S.Opens, IsAffineOpen W → IsAffineOpen (s.inf V ⊓ q ⁻¹ᵁ W)

end Opens

end SatakeTheory.RankOne.ClassicalLanglands
