/-
An oriented surgery along a tube is a Dehn surgery of topological spaces: the new solid tori
form a tube of the link of their cores.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The link of the cores of a surgery

This file has no declarations of its own.  The following ones come from
`Canon.Lemmas.Manifold3.OrientedSurgeryLink`, which it imports.

* `Manifold3.SurgeryData.eq_of_apply_exp_eq`: off the cores, two points of the new solid tori with
  the same image lie in the same solid torus, have the same disc coordinate, and their core
  coordinates differ by a multiple of `2π`.
* `Manifold3.SurgeryData.apply_add_two_pi`: in a Hausdorff manifold, the parametrizations of the new
  solid tori have period `2π` in the first variable: off the cores by the gluing rule, and on the
  cores by continuity.
* `Manifold3.SurgeryData.eq_of_apply_eq`: two points of the new solid tori with the same image lie
  in the same solid torus, have the same disc coordinate, and their core coordinates differ by a
  multiple of `2π`.
* `Manifold3.SurgeryData.coreLink`: the link of the cores of a family of solid tori: if the maps `h
  i` of `ℝ × ℂ` are smooth with injective differentials, periodic in the first variable and
  otherwise injective, then the curves `t ↦ h i (t, 0)` form a link.
* `Manifold3.SurgeryData.coreTube`: a family of solid tori is a tube of the link of its cores.
* `Manifold3.SurgeryData.exists_tube`: in a Hausdorff manifold, the new solid tori of a surgery form
  a tube of a link, the link of their cores.
-/
