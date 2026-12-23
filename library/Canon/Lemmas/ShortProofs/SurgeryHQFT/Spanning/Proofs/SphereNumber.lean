/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.RT.Surgery.Data
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory

/-!
# The number of the three-sphere

A theory of Reshetikhin–Turaev type gives the three-sphere without ribbons, at any weight, a
number other than zero: it is that of the empty presentation times a power of the anomaly.

## Main results

* `ShortProofs.SurgeryHQFT.closedValue_sphere_ne_zero`: the number is not zero.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB DefectTQFT
open scoped Manifold ContDiff

noncomputable section

universe v

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The three-sphere without ribbons has a number other than zero**, at every weight. -/
theorem closedValue_sphere_ne_zero (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (n : ℤ) :
    closedValue Z.map Z.unit (DecoratedCobordism.plain (S := (DecoratedSurface.empty :
      DecoratedSurface C)) (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) n) ≠ 0 := by
  obtain ⟨d⟩ := RT.nonempty_surgeryData k hθ
  have hD₀ : D ≠ 0 := d.ne_zero hD
  have hgauss : TensorCat.gaussSum k θ (-1) ≠ 0 := fun h => d.hd0 (by rw [← d.hd, h, mul_zero])
  have : SimplyConnectedSpace (BordismB.sphere 2).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hfigure, hvalue⟩ := Z.exists_closedValue_eq
    (DecoratedCobordism.plain rfl rfl (BordismB.sphere 2) n)
    (inferInstanceAs (ConnectedSpace (BordismB.sphere 2).carrier))
  obtain rfl : T = CGP.halfSpaceSphereGraph (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty) :=
    InManifold.ext_figure ((hfigure.trans (CobordismGraph.figure_withoutRibbons rfl rfl _)).trans
      RT.figure_halfSpaceSphereGraph_void.symm)
  exact (hvalue _ (RT.isGraphInvariant_sphere hθ hD)).trans_ne
    (mul_ne_zero (zpow_ne_zero _ (div_ne_zero hD₀ hgauss)) (inv_ne_zero hD₀))

end ShortProofs.SurgeryHQFT

end
