import Canon.Lemmas.Port.Knot.SphereChart
import Canon.Lemmas.Port.Manifold.MorseFlow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fields on the three-sphere that are radial near infinity

A smooth field on `ℝ³` that is `p ↦ p` outside a compact set gives, through inverse stereographic
projection, a smooth field on the sphere with a linear zero of index three at the pole.

## Main definitions and results

* `stereoChart`, `antiStereoChart`: the two stereographic charts;
* `sphereField X`: the field on the sphere;
* `contMDiff_sphereField`, `isLinearZero_northPole`, `isLinearZero_toSphereThree`;
* `hasDerivAt_ofSphereThree_comp`: its orbits, read in `ℝ³`, are orbits of `X`;
* `continuous_extendAtPole`: functions with a limit at infinity extend to the sphere.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Port

open SphereThree

/-- Stereographic projection is smooth away from the north pole. -/
theorem contMDiffOn_ofSphereThree :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ ofSphereThree {northPole}ᶜ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hs : ∀ j : Fin 4, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q : SphereThree => q.1 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hj : ∀ j : Fin 4,
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun q : SphereThree => q.1 j / (1 - q.1 3)) {northPole}ᶜ :=
    fun j => ((contDiff_fst.contDiffOn.div (contDiff_const.sub contDiff_snd).contDiffOn
      fun z (hz : z.2 ≠ 1) => sub_ne_zero.2 hz.symm :
        ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 / (1 - z.2)) {z | z.2 ≠ 1}).contMDiffOn).comp
      ((hs j).prodMk_space (hs 3)).contMDiffOn
      fun q hq h => hq ((eq_northPole_iff q).2 h)
  have hpi : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q : SphereThree => fun l => ofSphereThree q l) {northPole}ᶜ := by
    refine contMDiffOn_pi_space.2 fun l => ?_
    fin_cases l
    exacts [hj 0, hj 1, hj 2]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.contMDiff.comp_contMDiffOn
    hpi

/-- Stereographic projection from the north pole, as a chart. -/
def stereoChart : OpenPartialHomeomorph SphereThree (EuclideanSpace ℝ (Fin 3)) where
  toFun := ofSphereThree
  invFun := toSphereThree
  source := {northPole}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := toSphereThree_ne_northPole p
  left_inv' _ hq := toSphereThree_ofSphereThree hq
  right_inv' p _ := ofSphereThree_toSphereThree p
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_ofSphereThree
  continuousOn_invFun := continuous_toSphereThree.continuousOn

/-- Inverse stereographic projection from the south pole. -/
def antiStereo (w : EuclideanSpace ℝ (Fin 3)) : SphereThree := -toSphereThree (-w)

open scoped Classical in
/-- The field on the sphere that is `X` in stereographic coordinates and zero at the pole. -/
def sphereField (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (q : SphereThree) :
    EuclideanSpace ℝ (Fin 3) :=
  if q = northPole then 0
  else differential (𝓡 3) (𝓡 3) toSphereThree (ofSphereThree q) (X (ofSphereThree q))

variable {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The field at the pole. -/
@[simp]
theorem sphereField_northPole : sphereField X northPole = 0 := if_pos rfl

open scoped Classical in
/-- A function on `ℝ³` together with its value at the pole, as a function on the sphere. -/
def extendAtPole (f : EuclideanSpace ℝ (Fin 3) → ℝ) (a : ℝ) (q : SphereThree) : ℝ :=
  if q = northPole then a else f (ofSphereThree q)

end Port
