/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Straight
import Canon.Lemmas.FurtherNotions.GraphHQFT.ExtendedUniqueness

/-!
# The surgery theory with gluing anomaly is unique

Upright coloured graphs in closed connected manifolds have surgery presentations with drawings, so
the conditions that define the surgery HQFT with gluing anomaly determine it.

## Main results

* `Supplements.isIsomorphic_of_isSurgeryExtendedHQFT`: two surgery HQFTs with gluing anomaly of a
  crossed category and a rank are isomorphic.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open DefectTQFT.ExtendedXSurface (isEmpty_empty)

universe w w' v' v u

noncomputable section

namespace Supplements

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] [IsAlgClosed k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The surgery HQFT with gluing anomaly is determined up to isomorphism by its definition**, for
a given crossed category and a given square root of the dimension of its neutral component. -/
theorem isIsomorphic_of_isSurgeryExtendedHQFT {D : k} {E E' : ExtendedHQFT X x k}
    (hE : IsSurgeryExtendedHQFT S D φ E) (hE' : IsSurgeryExtendedHQFT S D φ E') :
    E.IsIsomorphic E' := by
  have := hE.1.1
  refine isIsomorphic_of_presentations (fun P hP hc => ?_) hE hE'
  have hempty := isEmpty_empty (X := X) (x := x)
  exact FurtherTheory.GraphHQFT.exists_drawing φ
    ⟨@Function.isEmpty _ _ hempty P.source.toDiffeomorph.symm, hP⟩
    (@Function.isEmpty _ _ hempty P.target.toDiffeomorph.symm) hc

end Supplements

end
