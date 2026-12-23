/-
The cohomology of the iterated suspensions of a point and of two points.
-/
import Canon.Lemmas.RelativeCohomology.Suspension
import Canon.Lemmas.RelativeCohomology.TwoPoints

/-!
# Spheres

A discrete pointed space with exactly two points is the sphere of dimension `0`; its `k`-fold
reduced suspension is the sphere of dimension `k`.  By the suspension isomorphism its cohomology
relative to the base point is the coefficient module in degree `k` and vanishes in the other
degrees.  The iterated suspensions of a one-point space have no cohomology relative to the base
point.  Hence spheres of different dimensions are not homotopy equivalent as pointed spaces,
and no sphere is homotopy equivalent to an iterated suspension of a point.

## Main results

* `AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_two_points`,
  `AlgebraicTopology.relativeCohomology.subsingleton_iteratedSuspension_of_two_points`.
* `AlgebraicTopology.relativeCohomology.subsingleton_iteratedSuspension_of_subsingleton`.
* `PointedTopCat.not_nonempty_basedHomotopyEquiv_iteratedSuspension_of_two_points`,
  `PointedTopCat.not_nonempty_basedHomotopyEquiv_iteratedSuspension_of_subsingleton`.
-/

universe u v w

open CategoryTheory

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- **The cohomology of a sphere in its dimension.**  For a discrete pointed space `X` with two
points, the cohomology of the `k`-fold reduced suspension of `X` relative to its base point, in
degree `k`, is the coefficient module. -/
theorem relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_two_points
    (X : PointedTopCat.{u}) [DiscreteTopology X.right] {b : X.right} (hne : X.pt ≠ b)
    (hab : ∀ x, x = X.pt ∨ x = b) (k : ℕ) :
    Nonempty (relativeCohomology R ((PointedTopCat.iteratedSuspension k).obj X).right A
      {((PointedTopCat.iteratedSuspension k).obj X).pt} k ≃ₗ[R] A) := by
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq R A X
    (PointedTopCat.isWellPointed_of_discreteTopology X) (k := k) (n := 0) (m := k)
    (Nat.zero_add k).symm
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_zero_of_two_points R A hne hab
  exact ⟨e.trans e'⟩

/-- **The cohomology of a sphere outside its dimension.**  For a discrete pointed space `X`
with at most two points, the cohomology of the `k`-fold reduced suspension of `X` relative to
its base point vanishes in every degree other than `k`. -/
theorem relativeCohomology.subsingleton_iteratedSuspension_of_two_points
    (X : PointedTopCat.{u}) [DiscreteTopology X.right] {b : X.right}
    (hab : ∀ x, x = X.pt ∨ x = b) {k m : ℕ} (h : m ≠ k) :
    Subsingleton (relativeCohomology R ((PointedTopCat.iteratedSuspension k).obj X).right A
      {((PointedTopCat.iteratedSuspension k).obj X).pt} m) := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact relativeCohomology.subsingleton_iteratedSuspension_of_lt R A X
      (PointedTopCat.isWellPointed_of_discreteTopology X) hlt
  · obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq R A X
      (PointedTopCat.isWellPointed_of_discreteTopology X) (k := k) (n := m - k) (m := m)
      (by omega)
    have := relativeCohomology.subsingleton_of_two_points R A hab
      (show m - k ≠ 0 by omega)
    exact e.toEquiv.subsingleton

/-- The iterated reduced suspensions of a pointed space with one point have no cohomology
relative to the base point. -/
theorem relativeCohomology.subsingleton_iteratedSuspension_of_subsingleton
    (X : PointedTopCat.{u}) [Subsingleton X.right] (k m : ℕ) :
    Subsingleton (relativeCohomology R ((PointedTopCat.iteratedSuspension k).obj X).right A
      {((PointedTopCat.iteratedSuspension k).obj X).pt} m) := by
  rcases Nat.lt_or_ge m k with hlt | hge
  · exact relativeCohomology.subsingleton_iteratedSuspension_of_lt R A X
      (PointedTopCat.isWellPointed_of_discreteTopology X) hlt
  · obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq R A X
      (PointedTopCat.isWellPointed_of_discreteTopology X) (k := k) (n := m - k) (m := m)
      (by omega)
    have := relativeCohomology.subsingleton_of_forall_mem R A
      (S := ({X.pt} : Set X.right)) (fun x => Subsingleton.elim x X.pt) (m - k)
    exact e.toEquiv.subsingleton

end AlgebraicTopology

namespace PointedTopCat

open AlgebraicTopology

/-- **Spheres of different dimensions are not homotopy equivalent.**  For a discrete pointed
space `X` with two points, the `p`-fold and the `q`-fold reduced suspensions of `X` are not
homotopy equivalent as pointed spaces when `p ≠ q`. -/
theorem not_nonempty_basedHomotopyEquiv_iteratedSuspension_of_two_points
    (X : PointedTopCat.{u}) [DiscreteTopology X.right] {b : X.right} (hne : X.pt ≠ b)
    (hab : ∀ x, x = X.pt ∨ x = b) {p q : ℕ} (hpq : p ≠ q) :
    ¬ Nonempty (ContinuousMap.BasedHomotopyEquiv ((iteratedSuspension p).obj X).pt
      ((iteratedSuspension q).obj X).pt) := by
  intro h
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv ℤ ℤ h p
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_two_points ℤ ℤ X
    hne hab p
  have := relativeCohomology.subsingleton_iteratedSuspension_of_two_points ℤ ℤ X hab hpq
  have hsub : Subsingleton ℤ := (e.trans e').symm.toEquiv.subsingleton
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

/-- **A sphere is not a suspension of a point.**  For a discrete pointed space `X` with two
points and a pointed space `Y` with one point, no iterated reduced suspension of `X` is
homotopy equivalent, as a pointed space, to an iterated reduced suspension of `Y`. -/
theorem not_nonempty_basedHomotopyEquiv_iteratedSuspension_of_subsingleton
    (X : PointedTopCat.{u}) [DiscreteTopology X.right] {b : X.right} (hne : X.pt ≠ b)
    (hab : ∀ x, x = X.pt ∨ x = b) (Y : PointedTopCat.{u}) [Subsingleton Y.right] (p q : ℕ) :
    ¬ Nonempty (ContinuousMap.BasedHomotopyEquiv ((iteratedSuspension p).obj X).pt
      ((iteratedSuspension q).obj Y).pt) := by
  intro h
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv ℤ ℤ h p
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_two_points ℤ ℤ X
    hne hab p
  have := relativeCohomology.subsingleton_iteratedSuspension_of_subsingleton ℤ ℤ Y q p
  have hsub : Subsingleton ℤ := (e.trans e').symm.toEquiv.subsingleton
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

end PointedTopCat
