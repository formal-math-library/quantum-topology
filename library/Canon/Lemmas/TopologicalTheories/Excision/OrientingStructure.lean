/-
The complex structure on the sections over the cylinder which orient operators on a bifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ComplexPath
import Canon.Lemmas.Supplements.DeterminantLine.ComplexFraming

/-!
# The complex structure on the orienting sections

The operators of critical points and trajectories on a bifold act on sections over the cylinder.  A
unit vector field makes these sections a complex vector space.  So a complex linear operator has a
complex orientation of its determinant line.

## Main definition

* `FarTopology.Excision.orientingI`: the complex structure.

## Main results

* `FarTopology.Excision.orientingI_orientingI`: it squares to minus one.
* `FarTopology.Excision.isInducedBy_iff_isComplexOrientation`: **complex framings induce the complex
  orientation.**
-/

open InstantonWeb
open GaugeAnalysis.TwistedOrientation (pairI_add pairI_smul)
open Supplements.DeterminantLine (IsComplexOrientation IsInducedBy Line)
open FurtherProofs.Orbifold.Official (orientingSubmodule)
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.Excision

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {g : BifoldMetric A} (ξ : OrbifoldField g) (ho : A.IsOriented) {P : BifoldBundle A}

variable (P) in
/-- **The complex structure** of a unit vector field on the orienting sections of a bundle. -/
def orientingI : orientingSubmodule P →ₗ[ℝ] orientingSubmodule P :=
  ((pairIHom ξ).compLeft ℝ).restrict fun _ => pairI_mem_orientingSections ξ ho

/-- **The complex structure** squares to minus one. -/
theorem orientingI_orientingI (u : orientingSubmodule P) :
    orientingI ξ ho P (orientingI ξ ho P u) = -u :=
  Subtype.ext (funext fun t => pairI_pairI ξ (u.2.1 t))

/-- **Complex framings induce the complex orientation** of the determinant line, and no other. -/
theorem isInducedBy_iff_isComplexOrientation {D : PairPaths A → PairPaths A}
    {L : IsLinearMap ℝ fun u : orientingSubmodule P => D u}
    (hD : ∀ u ∈ orientingSections P, D (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D u t))
    {c : Border (PairPaths A) (PairPaths A)} (hc : c.IsComplexFraming D (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P) (pointEvaluations A))
    (o : Module.Ray ℝ (Line L (orientingSubmodule P))) :
    IsInducedBy c o ↔ IsComplexOrientation (orientingI ξ ho P) (orientingI ξ ho P) o :=
  Supplements.DeterminantLine.isInducedBy_iff_isComplexOrientation (K' := (pairIHom ξ).compLeft ℝ)
    (fun _ => rfl) (fun _ => rfl) (orientingI_orientingI ξ ho) (orientingI_orientingI ξ ho)
    (fun _ => rfl) hD hc o

end FarTopology.Excision
