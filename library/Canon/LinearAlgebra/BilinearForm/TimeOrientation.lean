/-
Time orientations of Minkowski spacetime and the isometries that preserve them.
-/
import Canon.LinearAlgebra.BilinearForm.Minkowski
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Time orientations of Minkowski spacetime

A vector `v` of Minkowski space `ℝ^{1,n-1}` is timelike when `⟨v, v⟩ > 0`.  The timelike vectors
fall into two cones, and a time orientation is a choice of one of them.  A Minkowski spacetime is
an affine space whose space of translations is `ℝ^{1,n-1}`; its isometries are the affine
automorphisms whose linear part is in the orthogonal group `O_{1,n-1}`, and those whose linear
part maps the chosen cone onto itself form a subgroup of the group of all isometries.

## Main definitions

* `MinkowskiSpace.IsTimelike v`: the vector `v` is timelike.
* `MinkowskiSpace.TimeOrientation n`: a time orientation of `n`-dimensional Minkowski spacetime.
* `MinkowskiSpace.isometryGroup P`: the group `I_{1,n-1}` of isometries of a Minkowski
  spacetime `P`.
* `MinkowskiSpace.orthochronousGroup P o`: the subgroup `I^↑_{1,n-1}` of the isometries that
  preserve the time orientation `o`.
-/

namespace MinkowskiSpace

variable {n : ℕ}

/-- A vector `v` of Minkowski space `ℝ^{1,n-1}` is timelike when `⟨v, v⟩ > 0`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.9
See more: freed-hopkins-reflection-positivity-invertible-phases p.9
Convention: every `n` is allowed, where the source has `n ≥ 2`. -/
def IsTimelike (v : Fin n → ℝ) : Prop :=
  0 < form n v v

variable (n) in
/-- A time orientation of `n`-dimensional Minkowski spacetime, the affine space whose space of
translations is Minkowski space `ℝ^{1,n-1}`: a choice of one of the connected components of the
set of timelike vectors.  The chosen component is `cone`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.9
See more: freed-hopkins-reflection-positivity-invertible-phases p.9
Convention: every `n` is allowed, where the source has `n ≥ 2`; for `n = 0` there is no timelike vector and no time orientation, and for `n = 1` the two components are the two open half-lines. -/
structure TimeOrientation where
  /-- The chosen component of the set of timelike vectors. -/
  cone : Set (Fin n → ℝ)
  /-- The chosen set is the connected component of some timelike vector in the set of all
  timelike vectors. -/
  exists_eq_connectedComponentIn :
    ∃ v, IsTimelike v ∧ cone = connectedComponentIn {w | IsTimelike w} v

variable (P : Type*) [AddTorsor (Fin n → ℝ) P]

/-- The group `I_{1,n-1}` of isometries of a Minkowski spacetime `P`, an affine space whose space
of translations is Minkowski space `ℝ^{1,n-1}`: the affine automorphisms of `P` whose linear part
is in the orthogonal group `O_{1,n-1}`, as a subgroup of the group of all affine automorphisms.
They are the bijections of `P` that preserve the square `⟨x - y, x - y⟩` of the difference of any
two points.

See more: freed-hopkins-reflection-positivity-invertible-phases p.9
See more: freed-hopkins-reflection-positivity-invertible-phases p.9
Convention: the isometries are taken among the affine automorphisms of `P`; every `n` is allowed, where the source has `n ≥ 2`. -/
noncomputable def isometryGroup : Subgroup (P ≃ᵃ[ℝ] P) :=
  (orthogonalGroup n).comap AffineEquiv.linearHom

/-- The group `I^↑_{1,n-1}` of the isometries of a Minkowski spacetime `P` that preserve a time
orientation `o`: the subgroup of the group of isometries of `P` of those isometries whose linear
part carries the chosen component of the timelike vectors onto itself.

See more: freed-hopkins-reflection-positivity-invertible-phases p.9
See more: freed-hopkins-reflection-positivity-invertible-phases p.9
Convention: every `n` is allowed, where the source has `n ≥ 2`. -/
noncomputable def orthochronousGroup (o : TimeOrientation n) : Subgroup (isometryGroup P) where
  carrier := {f | (f : P ≃ᵃ[ℝ] P).linear '' o.cone = o.cone}
  one_mem' := Set.image_id _
  mul_mem' {f g} hf hg := by
    change (fun v => (f : P ≃ᵃ[ℝ] P).linear ((g : P ≃ᵃ[ℝ] P).linear v)) '' o.cone = o.cone
    rw [← Set.image_image, hg, hf]
  inv_mem' {f} hf := by
    change (f : P ≃ᵃ[ℝ] P).linear.symm '' o.cone = o.cone
    conv_lhs => rw [← hf]
    rw [Set.image_image]
    simp

end MinkowskiSpace
