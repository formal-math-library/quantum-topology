/-
The opposite of a manifold orientation, and how taking it affects maps between oriented manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.LinearAlgebra.Orientation.Prod

/-!
# Reversing the orientation of a manifold

Taking opposites twice gives back the original orientation. Taking the opposite on just one side
of a map exchanges `Manifold.Orientation.Preserves` with `Manifold.Orientation.Reverses`.
-/

open scoped Manifold

namespace Manifold

variable
  {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {X : Type*}
  [TopologicalSpace X] {J : ModelWithCorners ℝ V X} {M : Type*}
  [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold J 1 M]

variable
  {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {Y : Type*}
  [TopologicalSpace Y] {K : ModelWithCorners ℝ W Y} {P : Type*}
  [TopologicalSpace P] [ChartedSpace Y P]
  [IsManifold K 1 P]

/-- Taking the opposite of a manifold orientation is an involution. -/
theorem Orientation.neg_neg (o : Orientation J M) : - -o = o := by
  refine Orientation.ext (fun x => ?_)
  -- On each tangent space this is the linear statement.
  iterate 2 rw [Orientation.neg_toFun]
  apply _root_.Orientation.neg_neg_eq

variable {a : Orientation J M} {b : Orientation K P} {g : M → P}

/-- A map reverses orientation towards the opposite target exactly when it preserves orientation
towards the original one. -/
theorem Orientation.reverses_neg_iff :
    a.Reverses (-b) g ↔ a.Preserves b g := by
  change a.Preserves (- -b) g ↔ _
  rw [Orientation.neg_neg b]

/-- A map preserves orientation from the opposite source exactly when it reverses orientation
from the original one. -/
theorem Orientation.neg_preserves_iff :
    (-a).Preserves b g ↔ a.Reverses b g :=
  calc
    (-a).Preserves b g ↔ (- -a).Preserves (-b) g := Orientation.preserves_neg_neg_iff.symm
    _ ↔ a.Preserves (-b) g := by rw [Orientation.neg_neg a]

/-- A map reverses orientation from the opposite source exactly when it preserves orientation
from the original one. -/
theorem Orientation.neg_reverses_iff :
    (-a).Reverses b g ↔ a.Preserves b g :=
  show (-a).Preserves (-b) g ↔ a.Preserves b g from Orientation.preserves_neg_neg_iff

end Manifold
