/-
Pairs of a thickened sphere, or of two thickened spheres, and a link of circles of latitude; the
cut of the sphere along its equator; connectedness arguments for cut surfaces; simple closed
curves separate the sphere.
-/
import Canon.Virtual.SurfaceLink
import Canon.Lemmas.Virtual.DiscComplement
import Canon.Lemmas.Virtual.ExampleLinks
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Links of circles of latitude in thickened spheres, and the cut along the equator

This file builds the pairs on which the moves of stable equivalence are tested, the cut which
relates them, and the soft topological facts which tell such pairs apart.

## Pairs

* `Virtual.Witnesses.spherePair L`: the thickened sphere with its standard orientation and a link
  `L` in its interior.
* `Virtual.Witnesses.circlePair a`, `Virtual.Witnesses.circlesPair a`: one circle of latitude at
  height `3/5`, and two circles of latitude at heights `3/5` and `-3/5`, at the level `a`.
* `Virtual.Witnesses.twoSpheresPair a`: two spheres, the circle at height `3/5` on the first and
  the circle at height `-3/5` on the second, at the level `a`.
* `Virtual.Witnesses.emptyPair`: the empty surface with the empty link.

## The cut

Cutting the unit sphere along its equator and capping the two boundary circles with discs gives
two spheres.  The cut is written as a partial diffeomorphism from the sphere to the disjoint
union of two spheres: the open northern hemisphere goes to the first sphere, the open southern
hemisphere to the second one.

* `Virtual.Witnesses.equatorLink`: the equator, as a knot on the sphere.
* `Virtual.Witnesses.sphereCut j`: the cut, with arbitrary values `j` on the equator.
* `Virtual.Witnesses.sphereCut_spec`: the source of the cut is the complement of the equator, its
  target is the complement of two disjoint smooth closed discs, and the cut preserves orientation.

## Connectedness

* `Virtual.isPreconnected_carrier_of_one`: a knot is connected; the links made of two circles of
  latitude are not.
* `Virtual.not_preconnectedSpace_of_cut`: if a compact surface which is not connected is cut
  along a connected curve and capped, the new surface is not connected either.
* `Virtual.false_of_cut_target_univ`: the complement of a curve in a connected surface is not
  diffeomorphic to a whole compact surface.
* `Virtual.isPreconnected_compl_union_discs`: the complement of two disjoint embedded closed
  discs in a connected Hausdorff space is connected.
* `Virtual.SurfaceLink.isOpenMap_of_continuous_of_injective`: invariance of domain for the
  surface of a pair.
* `Virtual.SurfaceLink.preconnectedSpace_of_isPreconnected_carrier`: the surface of a pair whose
  link is connected is connected.
* `Virtual.numComponents_eq_of_carrier_equiv`: links whose images are homeomorphic have the same
  number of components.
* `Virtual.cutLink`: a link carried along by `g × id` for a partial diffeomorphism `g` whose
  source contains the projection of the link.

## Knots on the sphere

* `Virtual.Witnesses.not_isPreconnected_compl_range_S2`: the Jordan curve theorem on the sphere,
  from the Jordan curve theorem in the plane and a ball chart.
* `Virtual.Witnesses.not_isPreconnected_carrier_of_cut_S2`: cutting the sphere along a simple
  closed curve and capping never leaves a pair whose link is connected.
* `Virtual.Witnesses.false_of_cut_S2_S2`: cutting the sphere along a simple closed curve and
  capping never gives a sphere.

## An isotopy which turns the levels

* `Virtual.Witnesses.levelTwist`: the isotopy of the thickened sphere which rotates the sphere at
  the level `s` by an angle proportional to `3 s - 1`.
* `Virtual.Witnesses.twoLevelLink`, `Virtual.Witnesses.crossingLink`: two circles of latitude at
  the levels one third and two thirds, and their image under the end of the isotopy, two circles
  whose projections cross.
* `Virtual.SurfaceLink.preconnectedSpace_of_isPreconnected_shadow`: the surface of a pair is
  connected if the projection of its link is.

## An isotopy which moves the circles of latitude

* `Virtual.Witnesses.boost`: the map `(x, y, z) ↦ (x, y, z cosh u - sinh u) / (cosh u - z sinh u)`,
  which carries the unit sphere onto itself.
* `Virtual.Witnesses.sphereBoost`: the isotopy of the thickened sphere which applies `boost u` at
  every level.

## A change of levels

* `Virtual.Witnesses.levelShift`: the diffeomorphism `s ↦ (2 s² + s) / 3` of the unit interval,
  which fixes the end points and carries one half to one third.
* `Virtual.Witnesses.levelFlip`: the reversal `s ↦ 1 - s` of the unit interval.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] fact_finrank_three connectedSpace_S2

/-- The link in the thickened sphere formed by the circles of latitude at heights `3/5` and
`-3/5`, both at the level `a` of the interval. -/
def circlesLink (a : unitInterval) : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2 :=
  shadowLink (fun i => latitude (4 / 5) (splitHeight i) (splitHeight_sq i)) (fun _ _ => a)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t))
    (fun i j s t h _ => by
      have hz : splitHeight i = splitHeight j := by
        have := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 2) h
        simpa [latitude_coord_two] using this
      have hij : i = j := splitHeight_injective hz
      subst hij
      exact ⟨rfl, latitude_inj _ _ _ (by norm_num) h⟩)

/-- The knot in the thickened sphere formed by the circle of latitude at height `3/5`, at the
level `a` of the interval. -/
def circleLink (a : unitInterval) : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 1 :=
  shadowLink (fun _ => latitude (4 / 5) (splitHeight 0) (splitHeight_sq 0)) (fun _ _ => a)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t))
    (fun i j s t h _ => ⟨Subsingleton.elim i j, latitude_inj _ _ _ (by norm_num) h⟩)

theorem third_interior : 0 < (third : ℝ) ∧ (third : ℝ) < 1 := by
  constructor <;> norm_num [third]

theorem half_interior : 0 < (half : ℝ) ∧ (half : ℝ) < 1 := by
  constructor <;> norm_num [half]

theorem third_ne_half : third ≠ half := by
  intro h
  have := congrArg Subtype.val h
  norm_num [third, half] at this

/-- The thickened sphere, with its standard orientation, and a link with at least one component
in its interior. -/
def spherePair {n : ℕ} (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) (i₀ : Fin n) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := S2
  orientation := Manifold.sphereOrientation 2
  n := n
  link := L
  mem_interior := hL
  meets x := ⟨i₀, 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _⟩

/-- The sphere with the circle of latitude at height `3/5`, at an interior level `a`. -/
def circlePair (a : unitInterval) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1) : SurfaceLink :=
  spherePair (circleLink a) (fun _ _ => ha) 0

/-- The sphere with the circles of latitude at heights `3/5` and `-3/5`, at an interior level
`a`. -/
def circlesPair (a : unitInterval) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1) : SurfaceLink :=
  spherePair (circlesLink a) (fun _ _ => ha) 0

/-- The two circles of latitude at heights `3/5` and `-3/5`, the first on the first copy and the
second on the second copy of the sphere in the disjoint union of two spheres. -/
def twoSpheresShadow (i : Fin 2) (t : ℝ) : S2 ⊕ S2 :=
  if i = 0 then Sum.inl (latitude (4 / 5) (splitHeight i) (splitHeight_sq i) t)
  else Sum.inr (latitude (4 / 5) (splitHeight i) (splitHeight_sq i) t)

/-- The link in the thickened disjoint union of two spheres with one circle of latitude on each
sphere, both at the level `a` of the interval. -/
def twoSpheresLink (a : unitInterval) :
    Knot.Link ((𝓡 2).prod (𝓡∂ 1)) ((S2 ⊕ S2) × unitInterval) 2 :=
  shadowLink twoSpheresShadow (fun _ _ => a)
    (fun i => by
      fin_cases i
      · exact ContMDiff.inl.comp (contMDiff_latitude _ _ _)
      · exact ContMDiff.inr.comp (contMDiff_latitude _ _ _))
    (fun _ => contMDiff_const)
    (fun i t => by
      fin_cases i
      · exact congrArg Sum.inl (periodic_latitude _ _ _ t)
      · exact congrArg Sum.inr (periodic_latitude _ _ _ t))
    (fun _ _ => rfl)
    (fun i t => Or.inl (by
      fin_cases i
      · exact (Manifold.mfderiv_inl_comp (M' := S2) _ t).trans_ne
          (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t)
      · exact (Manifold.mfderiv_inr_comp (M := S2) _ t).trans_ne
          (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t)))
    (fun i j s t h _ => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, latitude_inj _ _ _ (by norm_num) (Sum.inl_injective h)⟩
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact ⟨rfl, latitude_inj _ _ _ (by norm_num) (Sum.inr_injective h)⟩)

/-- Each of the two thickened spheres is connected, so it lies in the connected component of
each of its points. -/
theorem mem_connectedComponent_inl (p q : S2) (s a : unitInterval) :
    ((Sum.inl q : S2 ⊕ S2), a) ∈ connectedComponent ((Sum.inl p : S2 ⊕ S2), s) := by
  have hc : IsPreconnected
      (Set.range fun y : S2 × unitInterval => ((Sum.inl y.1 : S2 ⊕ S2), y.2)) :=
    isPreconnected_range (continuous_inl.comp continuous_fst |>.prodMk continuous_snd)
  exact hc.subset_connectedComponent ⟨(p, s), rfl⟩ ⟨(q, a), rfl⟩

theorem mem_connectedComponent_inr (p q : S2) (s a : unitInterval) :
    ((Sum.inr q : S2 ⊕ S2), a) ∈ connectedComponent ((Sum.inr p : S2 ⊕ S2), s) := by
  have hc : IsPreconnected
      (Set.range fun y : S2 × unitInterval => ((Sum.inr y.1 : S2 ⊕ S2), y.2)) :=
    isPreconnected_range (continuous_inr.comp continuous_fst |>.prodMk continuous_snd)
  exact hc.subset_connectedComponent ⟨(p, s), rfl⟩ ⟨(q, a), rfl⟩

/-- Two spheres with their standard orientations, the circle of latitude at height `3/5` on the
first and the circle at height `-3/5` on the second, at an interior level `a`. -/
def twoSpheresPair (a : unitInterval) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := S2 ⊕ S2
  orientation := (Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)
  n := 2
  link := twoSpheresLink a
  mem_interior _ _ := ha
  meets x := by
    obtain ⟨p | p, s⟩ := x
    · exact ⟨0, 0, mem_connectedComponent_inl p _ s a⟩
    · exact ⟨1, 0, mem_connectedComponent_inr p _ s a⟩

/-- The empty link in the empty thickened surface. -/
def emptyPair : SurfaceLink :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty := ChartedSpace.empty _ _
  { E := EuclideanSpace ℝ (Fin 2)
    H := EuclideanSpace ℝ (Fin 2)
    model := 𝓡 2
    finrank_eq := finrank_euclideanSpace_fin
    S := Empty
    orientation := Manifold.Orientation.ofIsEmpty
    n := 0
    link :=
      { toFun := fun i => i.elim0
        contMDiff' := fun i => i.elim0
        periodic' := fun i => i.elim0
        mfderiv_ne_zero' := fun i => i.elim0
        injective' := fun i => i.elim0 }
    mem_interior := fun i => i.elim0
    meets := fun x => x.1.elim }


/-- The third coordinate of a point of the sphere. -/
def heightS2 (x : S2) : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2

theorem continuous_heightS2 : Continuous heightS2 :=
  (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val

/-- The equator of the sphere, as a knot on the sphere. -/
def equatorLink : Knot.Link (𝓡 2) S2 1 where
  toFun _ := equator
  contMDiff' _ := contMDiff_latitude _ _ _
  periodic' _ := periodic_latitude _ _ _
  mfderiv_ne_zero' _ t := mfderiv_latitude_ne_zero _ _ _ one_ne_zero t
  injective' i j _ _ h := ⟨Subsingleton.elim i j, latitude_inj _ _ _ one_ne_zero h⟩

/-- The equator is the set of points of the sphere at height zero. -/
theorem carrier_equatorLink : equatorLink.carrier = {x : S2 | heightS2 x = 0} := by
  ext x
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact latitude_coord_two 1 0 (by norm_num) t
  · intro hx
    have hx0 : heightS2 x = 0 := hx
    have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    have hsq : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 1 := by
      have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hn]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      unfold heightS2 at hx0
      rw [hx0] at h1
      linarith
    obtain ⟨t, hc, hs⟩ := Knot.exists_cos_eq_sin_eq hsq
    refine ⟨0, t, ?_⟩
    apply Subtype.ext
    show (latitude 1 0 (by norm_num) t : EuclideanSpace ℝ (Fin 3)) = x
    rw [latitude_coe]
    ext i
    fin_cases i
    · simpa using hc
    · simpa using hs
    · simpa [heightS2] using hx0.symm

theorem not_mem_carrier_equatorLink {x : S2} (h : heightS2 x ≠ 0) : x ∉ equatorLink.carrier := by
  rw [carrier_equatorLink]
  exact h

theorem heightS2_latitude (r z : ℝ) (h : r ^ 2 + z ^ 2 = 1) (t : ℝ) :
    heightS2 (latitude r z h t) = z :=
  latitude_coord_two r z h t

theorem splitHeight_zero : splitHeight 0 = 3 / 5 := rfl

theorem splitHeight_one : splitHeight 1 = -(3 / 5) := rfl

/-- The north pole and the south pole of the sphere. -/
def northPole : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩

def southPole : S2 := ⟨EuclideanSpace.single 2 (-1), by simp⟩

theorem inner_northPole (y : S2) :
    inner ℝ (northPole : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) = heightS2 y := by
  simp [northPole, heightS2, EuclideanSpace.inner_single_left]

theorem inner_southPole (y : S2) :
    inner ℝ (southPole : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) =
      -heightS2 y := by
  simp [southPole, heightS2, EuclideanSpace.inner_single_left]

/-- The inner product of the pole `v` with a point of the ball chart around `-v`. -/
theorem inner_sphereBall (v : S2) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (Manifold.sphereBall v x : EuclideanSpace ℝ (Fin 3)) =
      (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  rw [Manifold.sphereBall_coe, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right]
  have h1 : inner ℝ (v : EuclideanSpace ℝ (Fin 3)) ((Manifold.stereoIso v).symm x :
      EuclideanSpace ℝ (Fin 3)) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 ((Manifold.stereoIso v).symm x).2
  have h2 : inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  rw [h1, h2]
  field_simp
  ring

/-- The closed hemisphere opposite to the pole `v` is a smooth closed disc: the image of the
closed unit disc under the ball chart around `-v`, a smooth injective immersion of the plane. -/
theorem exists_disc_hemisphere (v : S2) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧ Function.Injective d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
      d '' Metric.closedBall 0 1 =
        {y : S2 | inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤ 0} := by
  have hld := Manifold.isLocalDiffeomorph_sphereBall (n := 2) v
  refine ⟨Manifold.sphereBall v, hld.contMDiff, Manifold.injective_sphereBall v, fun z => ?_, ?_⟩
  · have h := (hld z).mfderivToContinuousLinearEquiv_coe (by simp)
    rw [← h]
    exact ((hld z).mfderivToContinuousLinearEquiv (by simp)).injective
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa using hx
      show inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (Manifold.sphereBall v x :
        EuclideanSpace ℝ (Fin 3)) ≤ 0
      rw [inner_sphereBall]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [norm_nonneg x]
      · positivity
    · intro hy
      have hy0 : inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) ≤ 0 := hy
      have hyv : y ∈ ({v}ᶜ : Set S2) := by
        intro hyv
        rw [Set.mem_singleton_iff] at hyv
        rw [hyv, real_inner_self_eq_norm_sq] at hy0
        simp at hy0
        linarith
      rw [← Manifold.range_sphereBall (n := 2) v] at hyv
      obtain ⟨x, rfl⟩ := hyv
      refine ⟨x, ?_, rfl⟩
      rw [inner_sphereBall, div_nonpos_iff] at hy0
      have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
      have hx2 : ‖x‖ ^ 2 ≤ 1 := by
        rcases hy0 with h | h
        · linarith [h.2]
        · linarith [h.1]
      have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
      simpa using hx1

/-- The sphere cut along its equator: the open northern hemisphere is sent to the first sphere of
the disjoint union of two spheres and the open southern hemisphere to the second one; on the
equator, which is not in the source, the map takes the arbitrary values `j`. -/
def sphereCut (j : S2 → S2 ⊕ S2) : PartialDiffeomorph (𝓡 2) (𝓡 2) S2 (S2 ⊕ S2) ∞ where
  toFun x := if 0 < heightS2 x then Sum.inl x else if heightS2 x < 0 then Sum.inr x else j x
  invFun := Sum.elim id id
  source := {x | heightS2 x ≠ 0}
  target := Sum.inl '' {x | 0 < heightS2 x} ∪ Sum.inr '' {x | heightS2 x < 0}
  map_source' x hx := by
    rcases lt_or_gt_of_ne (show heightS2 x ≠ 0 from hx) with h | h
    · right
      refine ⟨x, h, ?_⟩
      show Sum.inr x = if 0 < heightS2 x then Sum.inl x else
        if heightS2 x < 0 then Sum.inr x else j x
      rw [if_neg (not_lt.2 h.le), if_pos h]
    · left
      refine ⟨x, h, ?_⟩
      show Sum.inl x = if 0 < heightS2 x then Sum.inl x else
        if heightS2 x < 0 then Sum.inr x else j x
      rw [if_pos h]
  map_target' y hy := by
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ne_of_gt hx
    · exact ne_of_lt hx
  left_inv' x hx := by
    rcases lt_or_gt_of_ne (show heightS2 x ≠ 0 from hx) with h | h
    · show Sum.elim id id (if 0 < heightS2 x then Sum.inl x else
        if heightS2 x < 0 then Sum.inr x else j x) = x
      rw [if_neg (not_lt.2 h.le), if_pos h]
      rfl
    · show Sum.elim id id (if 0 < heightS2 x then Sum.inl x else
        if heightS2 x < 0 then Sum.inr x else j x) = x
      rw [if_pos h]
      rfl
  right_inv' y hy := by
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · have hx' : 0 < heightS2 x := hx
      show (if 0 < heightS2 x then Sum.inl x else
        if heightS2 x < 0 then Sum.inr x else j x) = Sum.inl x
      rw [if_pos hx']
    · have hx' : heightS2 x < 0 := hx
      show (if 0 < heightS2 x then Sum.inl x else
        if heightS2 x < 0 then Sum.inr x else j x) = Sum.inr x
      rw [if_neg (not_lt.2 hx'.le), if_pos hx']
  open_source := isOpen_ne_fun continuous_heightS2 continuous_const
  open_target :=
    (isOpenMap_inl _ (isOpen_lt continuous_const continuous_heightS2)).union
      (isOpenMap_inr _ (isOpen_lt continuous_heightS2 continuous_const))
  contMDiffOn_toFun := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    rcases lt_or_gt_of_ne (show heightS2 x ≠ 0 from hx) with h | h
    · have hev : (Sum.inr : S2 → S2 ⊕ S2) =ᶠ[nhds x] fun x => if 0 < heightS2 x then Sum.inl x
          else if heightS2 x < 0 then Sum.inr x else j x := by
        filter_upwards [(isOpen_lt continuous_heightS2 continuous_const).mem_nhds h] with y hy
        have hy' : heightS2 y < 0 := hy
        rw [if_neg (not_lt.2 hy'.le), if_pos hy']
      exact (ContMDiff.inr.contMDiffAt).congr_of_eventuallyEq hev.symm
    · have hev : (Sum.inl : S2 → S2 ⊕ S2) =ᶠ[nhds x] fun x => if 0 < heightS2 x then Sum.inl x
          else if heightS2 x < 0 then Sum.inr x else j x := by
        filter_upwards [(isOpen_lt continuous_const continuous_heightS2).mem_nhds h] with y hy
        have hy' : 0 < heightS2 y := hy
        rw [if_pos hy']
      exact (ContMDiff.inl.contMDiffAt).congr_of_eventuallyEq hev.symm
  contMDiffOn_invFun := (contMDiff_id.sumElim contMDiff_id).contMDiffOn

theorem sphereCut_apply_of_pos (j : S2 → S2 ⊕ S2) {x : S2} (h : 0 < heightS2 x) :
    sphereCut j x = Sum.inl x :=
  if_pos h

theorem sphereCut_apply_of_neg (j : S2 → S2 ⊕ S2) {x : S2} (h : heightS2 x < 0) :
    sphereCut j x = Sum.inr x :=
  (if_neg (not_lt.2 h.le)).trans (if_pos h)

theorem sphereCut_source (j : S2 → S2 ⊕ S2) :
    (sphereCut j).source = equatorLink.carrierᶜ := by
  rw [carrier_equatorLink]
  rfl

/-- The image in the first of two spheres of the closed southern hemisphere is a smooth closed
disc. -/
theorem exists_disc_inl_lower :
    ∃ d : EuclideanSpace ℝ (Fin 2) → S2 ⊕ S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧ Function.Injective d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
      d '' Metric.closedBall 0 1 = Sum.inl '' {y : S2 | heightS2 y ≤ 0} := by
  obtain ⟨d, hd, hinj, himm, him⟩ := exists_disc_hemisphere northPole
  refine ⟨Sum.inl ∘ d, ContMDiff.inl.comp hd, Sum.inl_injective.comp hinj, fun z => ?_, ?_⟩
  · rw [Manifold.mfderiv_inl_comp]
    exact himm z
  · rw [Set.image_comp, him]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, inner_northPole]

/-- The image in the second of two spheres of the closed northern hemisphere is a smooth closed
disc. -/
theorem exists_disc_inr_upper :
    ∃ d : EuclideanSpace ℝ (Fin 2) → S2 ⊕ S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧ Function.Injective d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
      d '' Metric.closedBall 0 1 = Sum.inr '' {y : S2 | 0 ≤ heightS2 y} := by
  obtain ⟨d, hd, hinj, himm, him⟩ := exists_disc_hemisphere southPole
  refine ⟨Sum.inr ∘ d, ContMDiff.inr.comp hd, Sum.inr_injective.comp hinj, fun z => ?_, ?_⟩
  · rw [Manifold.mfderiv_inr_comp]
    exact himm z
  · rw [Set.image_comp, him]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, inner_southPole, neg_nonpos]

theorem sphereCut_target (j : S2 → S2 ⊕ S2) :
    (sphereCut j).target =
      (Sum.inl '' {y : S2 | heightS2 y ≤ 0} ∪ Sum.inr '' {y : S2 | 0 ≤ heightS2 y})ᶜ := by
  ext y
  show y ∈ Sum.inl '' {x : S2 | 0 < heightS2 x} ∪ Sum.inr '' {x : S2 | heightS2 x < 0} ↔ _
  rcases y with y | y
  · simp
  · simp

/-- The cut preserves the standard orientations at every point of its source. -/
theorem preservesAt_sphereCut (j : S2 → S2 ⊕ S2) {x : S2} (hx : x ∈ (sphereCut j).source) :
    (Manifold.sphereOrientation 2).PreservesAt
      ((Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)) (sphereCut j) x := by
  rcases lt_or_gt_of_ne (show heightS2 x ≠ 0 from hx) with h | h
  · have hev : (Sum.inr : S2 → S2 ⊕ S2) =ᶠ[nhds x] sphereCut j := by
      filter_upwards [(isOpen_lt continuous_heightS2 continuous_const).mem_nhds h] with y hy
      exact (sphereCut_apply_of_neg j hy).symm
    exact (Manifold.Orientation.preserves_inr (Manifold.sphereOrientation 2)
      (Manifold.sphereOrientation 2) x).congr_of_eventuallyEq hev
  · have hev : (Sum.inl : S2 → S2 ⊕ S2) =ᶠ[nhds x] sphereCut j := by
      filter_upwards [(isOpen_lt continuous_const continuous_heightS2).mem_nhds h] with y hy
      exact (sphereCut_apply_of_pos j hy).symm
    exact (Manifold.Orientation.preserves_inl (Manifold.sphereOrientation 2)
      (Manifold.sphereOrientation 2) x).congr_of_eventuallyEq hev

/-- The cut of the sphere along the equator: its source is the complement of the equator, its
target is the complement of two disjoint smooth closed discs in the union of two spheres, and it
preserves the standard orientations. -/
theorem sphereCut_spec (j : S2 → S2 ⊕ S2) :
    (sphereCut j).source = equatorLink.carrierᶜ ∧
      (∃ D₁ D₂ : Set (S2 ⊕ S2),
        (∃ d : EuclideanSpace ℝ (Fin 2) → S2 ⊕ S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
          Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
          d '' Metric.closedBall 0 1 = D₁) ∧
        (∃ d : EuclideanSpace ℝ (Fin 2) → S2 ⊕ S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
          Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
          d '' Metric.closedBall 0 1 = D₂) ∧
        Disjoint D₁ D₂ ∧ (sphereCut j).target = (D₁ ∪ D₂)ᶜ) ∧
      ∀ x ∈ (sphereCut j).source, (Manifold.sphereOrientation 2).PreservesAt
        ((Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)) (sphereCut j) x := by
  refine ⟨sphereCut_source j, ⟨_, _, exists_disc_inl_lower, exists_disc_inr_upper, ?_,
    sphereCut_target j⟩, fun x hx => preservesAt_sphereCut j hx⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  exact Sum.inr_ne_inl h

end Virtual.Witnesses

namespace Virtual

open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A knot is connected. -/
theorem isPreconnected_carrier_of_one (L : Knot.Link I M 1) : IsPreconnected L.carrier := by
  have h : L.carrier = range (L 0) := by
    ext x
    rw [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨i, t, rfl⟩
      rw [Subsingleton.elim i 0]
      exact mem_range_self t
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  rw [h]
  exact isPreconnected_range (L.contMDiff 0).continuous

/-- The image of a connected subset of a product under a map of the form `g × id`, where `g` is
continuous on the projection of the subset. -/
theorem isPreconnected_image_prod {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {U : Set X} (hg : ContinuousOn g U) {K : Set (X × Z)}
    (hK : IsPreconnected K) (hKU : ∀ p ∈ K, p.1 ∈ U) :
    IsPreconnected ((fun p : X × Z => (g p.1, p.2)) '' K) := by
  refine hK.image _ ?_
  have h1 : ContinuousOn (fun p : X × Z => g p.1) K :=
    hg.comp continuous_fst.continuousOn hKU
  exact h1.prodMk continuous_snd.continuousOn

/-- A subset of a space on which a continuous real function takes a positive and a negative
value, but not the value zero, is not connected. -/
theorem not_isPreconnected_of_sign {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (hf : Continuous f) {x y : X} (hx : x ∈ K) (hy : y ∈ K) (hfx : f x < 0) (hfy : 0 < f y)
    (h0 : ∀ z ∈ K, f z ≠ 0) : ¬ IsPreconnected K := by
  intro hK
  have h1 : IsPreconnected (f '' K) := hK.image f hf.continuousOn
  have h2 : (0 : ℝ) ∈ f '' K :=
    h1.Icc_subset (mem_image_of_mem f hx) (mem_image_of_mem f hy) ⟨hfx.le, hfy.le⟩
  obtain ⟨z, hz, hz0⟩ := h2
  exact h0 z hz hz0

/-- If a compact space which is not connected is cut along a connected subset, the complement
being homeomorphic to an open subset of a Hausdorff space which misses some point, then that
space is not connected either. -/
theorem not_preconnectedSpace_of_cut {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [CompactSpace S] [T2Space S'] (g : OpenPartialHomeomorph S S') {C : Set S}
    (hC : IsPreconnected C) (hsrc : g.source = Cᶜ) {D : Set S'} (hD : D.Nonempty)
    (htgt : Disjoint g.target D) (hS : ¬ PreconnectedSpace S) : ¬ PreconnectedSpace S' := by
  intro hS'
  -- a clopen piece of `S` away from the curve
  have hex : ∃ B : Set S, IsClopen B ∧ B.Nonempty ∧ B ⊆ Cᶜ := by
    by_contra hno
    apply hS
    refine ⟨isPreconnected_iff_subset_of_disjoint_closed.2 ?_⟩
    intro u v hu hv huv huvd
    by_contra hcon
    rw [not_or] at hcon
    have hu' : IsClopen u := by
      refine ⟨hu, ?_⟩
      have : u = vᶜ := by
        ext x
        constructor
        · intro hxu hxv
          have : x ∈ univ ∩ (u ∩ v) := ⟨mem_univ x, hxu, hxv⟩
          rw [huvd] at this
          exact this
        · intro hxv
          rcases huv (mem_univ x) with h | h
          · exact h
          · exact absurd h hxv
      rw [this]
      exact hv.isOpen_compl
    have hv' : IsClopen v := by
      refine ⟨hv, ?_⟩
      have : v = uᶜ := by
        ext x
        constructor
        · intro hxv hxu
          have : x ∈ univ ∩ (u ∩ v) := ⟨mem_univ x, hxu, hxv⟩
          rw [huvd] at this
          exact this
        · intro hxu
          rcases huv (mem_univ x) with h | h
          · exact absurd h hxu
          · exact h
      rw [this]
      exact hu.isOpen_compl
    have hune : u.Nonempty := by
      by_contra hue
      rw [not_nonempty_iff_eq_empty] at hue
      apply hcon.2
      intro x _
      rcases huv (mem_univ x) with h | h
      · rw [hue] at h
        exact absurd h (notMem_empty x)
      · exact h
    have hvne : v.Nonempty := by
      by_contra hve
      rw [not_nonempty_iff_eq_empty] at hve
      apply hcon.1
      intro x _
      rcases huv (mem_univ x) with h | h
      · exact h
      · rw [hve] at h
        exact absurd h (notMem_empty x)
    by_cases hCu : (C ∩ u).Nonempty
    · have hCsub : C ⊆ u := hC.subset_isClopen hu' hCu
      refine hno ⟨v, hv', hvne, ?_⟩
      intro x hxv hxC
      have : x ∈ univ ∩ (u ∩ v) := ⟨mem_univ x, hCsub hxC, hxv⟩
      rw [huvd] at this
      exact this
    · refine hno ⟨u, hu', hune, ?_⟩
      intro x hxu hxC
      exact hCu ⟨x, hxC, hxu⟩
  obtain ⟨B, hB, hBne, hBC⟩ := hex
  have hBsrc : B ⊆ g.source := by rw [hsrc]; exact hBC
  have hcomp : IsCompact (g '' B) :=
    hB.1.isCompact.image_of_continuousOn (g.continuousOn.mono hBsrc)
  have hopen : IsOpen (g '' B) := g.isOpen_image_of_subset_source hB.2 hBsrc
  have hclopen : IsClopen (g '' B) := ⟨hcomp.isClosed, hopen⟩
  have huniv : g '' B = univ := by
    rcases isClopen_iff.1 hclopen with h | h
    · exact absurd h (hBne.image g).ne_empty
    · exact h
  obtain ⟨d, hd⟩ := hD
  have hdB : d ∈ g '' B := by rw [huniv]; exact mem_univ d
  obtain ⟨b, hb, rfl⟩ := hdB
  exact Set.disjoint_left.1 htgt (g.map_source (hBsrc hb)) hd

/-- The complement of a nonempty subset of a connected Hausdorff space is not homeomorphic to a
whole nonempty compact space. -/
theorem false_of_cut_target_univ {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [PreconnectedSpace S] [T2Space S] [CompactSpace S'] [Nonempty S']
    (g : OpenPartialHomeomorph S S') {C : Set S} (hC : C.Nonempty) (hsrc : g.source = Cᶜ)
    (htgt : g.target = univ) : False := by
  have hsymm : g.source = g.symm '' univ := by
    rw [← htgt]
    exact g.symm_image_target_eq_source.symm
  have hcont : ContinuousOn g.symm univ := by
    rw [← htgt]
    exact g.continuousOn_symm
  have hcomp : IsCompact g.source := by
    rw [hsymm]
    exact isCompact_univ.image_of_continuousOn hcont
  have hclopen : IsClopen g.source := ⟨hcomp.isClosed, g.open_source⟩
  rcases isClopen_iff.1 hclopen with h | h
  · have : g.target = ∅ := by
      rw [← g.image_source_eq_target, h, image_empty]
    rw [htgt] at this
    exact (univ_nonempty (α := S')).ne_empty this
  · obtain ⟨c, hc⟩ := hC
    have : c ∈ g.source := by rw [h]; exact mem_univ c
    rw [hsrc] at this
    exact this hc

/-- Two links in Hausdorff manifolds whose images correspond, under maps which are continuous on
the images and inverse to each other there, have the same number of components: the components
are the connected components of the image. -/
theorem numComponents_eq_of_carrier_equiv [T2Space M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] {n n' : ℕ}
    (L : Knot.Link I M n) (L' : Knot.Link I' M' n') (f : M → M') (g : M' → M)
    (hf : ContinuousOn f L.carrier) (hg : ContinuousOn g L'.carrier)
    (hfm : MapsTo f L.carrier L'.carrier) (hgm : MapsTo g L'.carrier L.carrier)
    (hgf : ∀ x ∈ L.carrier, g (f x) = x) (hfg : ∀ y ∈ L'.carrier, f (g y) = y) : n = n' := by
  have h1 : ∀ i, ∃ j, f '' range (L i) ⊆ range (L' j) := fun i =>
    L'.exists_subset_range_of_subset_carrier
      ((isPreconnected_range (L.contMDiff i).continuous).image f
        (hf.mono (by rintro x ⟨t, rfl⟩; exact L.apply_mem_carrier i t)))
      ((range_nonempty _).image f)
      (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact hfm (L.apply_mem_carrier i t))
  have h2 : ∀ j, ∃ i, g '' range (L' j) ⊆ range (L i) := fun j =>
    L.exists_subset_range_of_subset_carrier
      ((isPreconnected_range (L'.contMDiff j).continuous).image g
        (hg.mono (by rintro x ⟨t, rfl⟩; exact L'.apply_mem_carrier j t)))
      ((range_nonempty _).image g)
      (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact hgm (L'.apply_mem_carrier j t))
  choose τ hτ using h1
  choose τ' hτ' using h2
  have hleft : Function.LeftInverse τ' τ := by
    intro i
    have hx : f (L i 0) ∈ range (L' (τ i)) := hτ i ⟨_, ⟨0, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := hτ' (τ i) ⟨_, hx, rfl⟩
    rw [hgf _ (L.apply_mem_carrier i 0)] at ht
    exact (L.injective ht).1
  have hright : Function.RightInverse τ' τ := by
    intro j
    have hx : g (L' j 0) ∈ range (L (τ' j)) := hτ' j ⟨_, ⟨0, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := hτ (τ' j) ⟨_, hx, rfl⟩
    rw [hfg _ (L'.apply_mem_carrier j 0)] at ht
    exact (L'.injective ht).1
  exact Fin.equiv_iff_eq.1 ⟨⟨τ, τ', hleft, hright⟩⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A link in a thickened manifold whose projection lies in the source of a partial
diffeomorphism `g`, carried along by `g × id`. -/
def cutLink [IsManifold I' ∞ M'] [T2Space M'] {n : ℕ}
    (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n)
    (g : PartialDiffeomorph I I' M M' ∞) (hsrc : ∀ i t, (L i t).1 ∈ g.source) :
    Knot.Link (I'.prod (𝓡∂ 1)) (M' × unitInterval) n where
  toFun i t := (g (L i t).1, (L i t).2)
  contMDiff' i :=
    (g.contMDiffOn.comp_contMDiff (contMDiff_fst.comp (L.contMDiff i)) (hsrc i)).prodMk
      (contMDiff_snd.comp (L.contMDiff i))
  periodic' i t := by
    show (g (L i (t + 2 * Real.pi)).1, (L i (t + 2 * Real.pi)).2) = (g (L i t).1, (L i t).2)
    rw [L.periodic i t]
  mfderiv_ne_zero' i t := by
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    intro h0
    apply L.mfderiv_ne_zero i t
    have hδ : ContMDiff 𝓘(ℝ, ℝ) (I'.prod (𝓡∂ 1)) ∞ (fun s => (g (L i s).1, (L i s).2)) :=
      (g.contMDiffOn.comp_contMDiff (contMDiff_fst.comp (L.contMDiff i)) (hsrc i)).prodMk
        (contMDiff_snd.comp (L.contMDiff i))
    have hH : MDifferentiableAt (I'.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1))
        (fun q : M' × unitInterval => (g.symm q.1, q.2)) (g (L i t).1, (L i t).2) := by
      have h1 : ContMDiffAt I' I ∞ g.symm (g (L i t).1) :=
        g.symm.contMDiffOn.contMDiffAt (g.symm.open_source.mem_nhds (g.map_source (hsrc i t)))
      have h2 : ContMDiffAt (I'.prod (𝓡∂ 1)) I ∞ (fun q : M' × unitInterval => g.symm q.1)
          (g (L i t).1, (L i t).2) :=
        h1.comp ((g (L i t).1, (L i t).2) : M' × unitInterval) contMDiffAt_fst
      exact (h2.prodMk contMDiffAt_snd).mdifferentiableAt hn
    have hcomp : L i = (fun q : M' × unitInterval => (g.symm q.1, q.2)) ∘
        (fun s => (g (L i s).1, (L i s).2)) := by
      funext s
      exact Prod.ext (g.left_inv (hsrc i s)).symm rfl
    rw [hcomp, mfderiv_comp t hH (hδ.mdifferentiable hn t), h0]
    exact ContinuousLinearMap.comp_zero _
  injective' i j s t h :=
    L.injective (Prod.ext (g.injOn (hsrc i s) (hsrc j t) (Prod.mk.inj h).1) (Prod.mk.inj h).2)

/-- The image of the link carried along by `g × id` is the image under `g × id` of the image of
the link. -/
theorem carrier_cutLink [IsManifold I' ∞ M'] [T2Space M']
    {n : ℕ} (L : Knot.Link (I.prod (𝓡∂ 1)) (M × unitInterval) n)
    (g : PartialDiffeomorph I I' M M' ∞) (hsrc : ∀ i t, (L i t).1 ∈ g.source) :
    (cutLink L g hsrc).carrier = (fun p : M × unitInterval => (g p.1, p.2)) '' L.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    exact ⟨L i t, L.apply_mem_carrier i t, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    exact Knot.Link.mem_carrier.2 ⟨i, t, rfl⟩

end General

section Discs

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a connected Hausdorff space the complement of two disjoint embedded closed discs is
connected.  Each disc is the image of the closed unit disc under an injective continuous open
map of the plane. -/
theorem isPreconnected_compl_union_discs [PreconnectedSpace X]
    {d₁ d₂ : EuclideanSpace ℝ (Fin 2) → X} (h₁ : Continuous d₁) (h₁i : Function.Injective d₁)
    (h₁o : IsOpenMap d₁) (h₂ : Continuous d₂) (h₂i : Function.Injective d₂) (h₂o : IsOpenMap d₂)
    (hdisj : Disjoint (d₁ '' Metric.closedBall 0 1) (d₂ '' Metric.closedBall 0 1)) :
    IsPreconnected (d₁ '' Metric.closedBall 0 1 ∪ d₂ '' Metric.closedBall 0 1)ᶜ := by
  have hD₁c : IsClosed (d₁ '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image h₁).isClosed
  have hs₁ : IsPreconnected (univ \ d₁ '' Metric.closedBall 0 1) :=
    isPreconnected_diff_disc isPreconnected_univ isOpen_univ h₁ h₁i h₁o one_lt_two
      (subset_univ _)
  have hopen : IsOpen (d₂ ⁻¹' (univ \ d₁ '' Metric.closedBall 0 1)) :=
    (isOpen_univ.sdiff hD₁c).preimage h₂
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      d₂ ⁻¹' (univ \ d₁ '' Metric.closedBall 0 1) := by
    intro x hx
    exact ⟨mem_univ _, fun h => Set.disjoint_left.1 hdisj h ⟨x, hx, rfl⟩⟩
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_thickening_subset_open hopen hsub
  rw [thickening_closedBall hδ zero_le_one] at hthick
  have hs₂ := isPreconnected_diff_disc hs₁ (isOpen_univ.sdiff hD₁c) h₂ h₂i h₂o
    (r := δ + 1) (by linarith) (image_subset_iff.2 hthick)
  have heq : (d₁ '' Metric.closedBall 0 1 ∪ d₂ '' Metric.closedBall 0 1)ᶜ =
      (univ \ d₁ '' Metric.closedBall 0 1) \ d₂ '' Metric.closedBall 0 1 := by
    ext x
    simp only [mem_compl_iff, mem_union, not_or, mem_sdiff, mem_univ, true_and]
  rw [heq]
  exact hs₂

end Discs

namespace SurfaceLink

/-- Invariance of domain for the surface of a pair: a continuous injective map of the plane into
the surface is open. -/
theorem isOpenMap_of_continuous_of_injective (Q : SurfaceLink)
    {d : EuclideanSpace ℝ (Fin 2) → Q.S} (hd : Continuous d) (hinj : Function.Injective d) :
    IsOpenMap d := by
  have : FiniteDimensional ℝ Q.E :=
    Module.finite_of_finrank_pos (by rw [Q.finrank_eq]; norm_num)
  refine Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2)) (F := Q.E)
    (by rw [finrank_euclideanSpace_fin, Q.finrank_eq]) Q.model.continuous Q.model.injective
    (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩)
    (fun q => ⟨chartAt Q.H q, mem_chart_source Q.H q⟩) hd hinj

/-- The surface of a pair whose link is connected is connected: every component of the
thickened surface meets the link. -/
theorem preconnectedSpace_of_isPreconnected_carrier (Q : SurfaceLink)
    (h : IsPreconnected Q.link.carrier) : PreconnectedSpace Q.S := by
  have key : ∀ x y : Q.S × unitInterval, y ∈ connectedComponent x := by
    intro x y
    obtain ⟨i, t, hx⟩ := Q.meets x
    obtain ⟨j, s, hy⟩ := Q.meets y
    have h1 : Q.link j s ∈ connectedComponent (Q.link i t) :=
      h.subset_connectedComponent (Knot.Link.apply_mem_carrier _ _ _)
        (Knot.Link.apply_mem_carrier _ _ _)
    rw [connectedComponent_eq hx, connectedComponent_eq h1, ← connectedComponent_eq hy]
    exact mem_connectedComponent
  refine ⟨?_⟩
  have hrange : (univ : Set Q.S) = Prod.fst '' (univ : Set (Q.S × unitInterval)) :=
    (image_univ_of_surjective Prod.fst_surjective).symm
  rw [hrange]
  refine IsPreconnected.image ?_ _ continuous_fst.continuousOn
  rcases isEmpty_or_nonempty (Q.S × unitInterval) with hE | ⟨⟨x⟩⟩
  · rw [univ_eq_empty_iff.2 hE]
    exact isPreconnected_empty
  · have : (univ : Set (Q.S × unitInterval)) = connectedComponent x :=
      (eq_univ_of_forall (key x)).symm
    rw [this]
    exact isPreconnected_connectedComponent

/-- The surface of a pair is connected if the projection of the link to the surface is
connected: every component of the thickened surface meets the link. -/
theorem preconnectedSpace_of_isPreconnected_shadow (Q : SurfaceLink)
    (h : IsPreconnected (Prod.fst '' Q.link.carrier)) : PreconnectedSpace Q.S := by
  have key : ∀ x y : Q.S, y ∈ connectedComponent x := by
    intro x y
    obtain ⟨i, t, hx⟩ := Q.meets (x, 0)
    obtain ⟨j, s, hy⟩ := Q.meets (y, 0)
    have hx' : (Q.link i t).1 ∈ connectedComponent x :=
      (continuous_fst.image_connectedComponent_subset (x, (0 : unitInterval))) ⟨_, hx, rfl⟩
    have hy' : (Q.link j s).1 ∈ connectedComponent y :=
      (continuous_fst.image_connectedComponent_subset (y, (0 : unitInterval))) ⟨_, hy, rfl⟩
    have h1 : (Q.link j s).1 ∈ connectedComponent (Q.link i t).1 :=
      h.subset_connectedComponent ⟨_, Knot.Link.apply_mem_carrier _ i t, rfl⟩
        ⟨_, Knot.Link.apply_mem_carrier _ j s, rfl⟩
    rw [connectedComponent_eq hx', connectedComponent_eq h1, ← connectedComponent_eq hy']
    exact mem_connectedComponent
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty Q.S with hE | ⟨⟨x⟩⟩
  · rw [univ_eq_empty_iff.2 hE]
    exact isPreconnected_empty
  · have : (univ : Set Q.S) = connectedComponent x := (eq_univ_of_forall (key x)).symm
    rw [this]
    exact isPreconnected_connectedComponent

end SurfaceLink

namespace Witnesses

attribute [local instance] fact_finrank_three connectedSpace_S2

/-- The two circles of latitude in the two hemispheres do not form a connected set. -/
theorem not_isPreconnected_carrier_circlesLink (a : unitInterval) :
    ¬ IsPreconnected (circlesLink a).carrier := by
  refine not_isPreconnected_of_sign (f := fun p : S2 × unitInterval => heightS2 p.1)
    (continuous_heightS2.comp continuous_fst) (x := circlesLink a 1 0) (y := circlesLink a 0 0)
    (Knot.Link.apply_mem_carrier _ _ _) (Knot.Link.apply_mem_carrier _ _ _) ?_ ?_ ?_
  · show heightS2 (latitude (4 / 5) (splitHeight 1) (splitHeight_sq 1) 0) < 0
    rw [heightS2_latitude, splitHeight_one]
    norm_num
  · show 0 < heightS2 (latitude (4 / 5) (splitHeight 0) (splitHeight_sq 0) 0)
    rw [heightS2_latitude, splitHeight_zero]
    norm_num
  · intro z hz
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hz
    show heightS2 (latitude (4 / 5) (splitHeight i) (splitHeight_sq i) t) ≠ 0
    rw [heightS2_latitude]
    fin_cases i <;> norm_num [splitHeight]

/-- The function on the union of two spheres which is `1` on the first and `-1` on the second. -/
def sheetSign (x : S2 ⊕ S2) : ℝ := Sum.elim (fun _ => 1) (fun _ => -1) x

theorem continuous_sheetSign : Continuous sheetSign :=
  continuous_const.sumElim continuous_const

/-- The two circles on two different spheres do not form a connected set. -/
theorem not_isPreconnected_carrier_twoSpheresLink (a : unitInterval) :
    ¬ IsPreconnected (twoSpheresLink a).carrier := by
  refine not_isPreconnected_of_sign (f := fun p : (S2 ⊕ S2) × unitInterval => sheetSign p.1)
    (continuous_sheetSign.comp continuous_fst) (x := twoSpheresLink a 1 0)
    (y := twoSpheresLink a 0 0)
    (Knot.Link.apply_mem_carrier _ _ _) (Knot.Link.apply_mem_carrier _ _ _) ?_ ?_ ?_
  · show sheetSign (Sum.inr _) < 0
    norm_num [sheetSign]
  · show 0 < sheetSign (Sum.inl _)
    norm_num [sheetSign]
  · intro z _
    rcases z with ⟨z | z, s⟩ <;> norm_num [sheetSign]

/-- The disjoint union of two spheres is not connected. -/
theorem not_preconnectedSpace_twoSpheres : ¬ PreconnectedSpace (S2 ⊕ S2) := by
  intro h
  refine not_isPreconnected_of_sign (K := univ) continuous_sheetSign
    (x := Sum.inr (latitude 1 0 (by norm_num) 0)) (y := Sum.inl (latitude 1 0 (by norm_num) 0))
    (mem_univ _) (mem_univ _) ?_ ?_ ?_ isPreconnected_univ
  · norm_num [sheetSign]
  · norm_num [sheetSign]
  · intro z _
    rcases z with z | z <;> norm_num [sheetSign]

/-- The Jordan curve theorem on the sphere: a simple closed curve on the two-sphere which misses
a point separates the sphere.  The curve is given by a continuous periodic map of the line which
is injective on the circle of parameters. -/
theorem not_isPreconnected_compl_range_S2 {γ : ℝ → S2} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) {N : S2}
    (hN : N ∉ range γ) : ¬ IsPreconnected (range γ)ᶜ := by
  -- the plane, as the complement of `N`
  let φ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let k : ℂ → S2 := fun z => Manifold.sphereBall (n := 2) N (φ z)
  have hkc : Continuous k :=
    (Manifold.isLocalDiffeomorph_sphereBall (n := 2) N).contMDiff.continuous.comp φ.continuous
  have hkinj : Function.Injective k :=
    (Manifold.injective_sphereBall (n := 2) N).comp φ.injective
  have hkopen : IsOpenMap k :=
    (Manifold.isLocalDiffeomorph_sphereBall (n := 2) N).isOpenMap.comp φ.isOpenMap
  have hkrange : range k = {N}ᶜ := by
    rw [← Manifold.range_sphereBall (n := 2) N]
    exact φ.surjective.range_comp (Manifold.sphereBall (n := 2) N)
  have hkemb : Topology.IsEmbedding k :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hkc hkinj hkopen).isEmbedding
  -- the curve in the plane
  have hmem : ∀ t, γ t ∈ range k := by
    intro t
    rw [hkrange]
    intro h
    exact hN ⟨t, h⟩
  choose F hF using hmem
  have hFc : Continuous F := by
    rw [hkemb.continuous_iff]
    have : k ∘ F = γ := funext hF
    rw [this]
    exact hγ
  have hFper : ∀ (m : ℤ) (t : ℝ), F (t + m * (2 * Real.pi)) = F t := by
    intro m t
    apply hkinj
    rw [hF, hF]
    exact (hper.int_mul m) t
  let Γ : Circle → ℂ := fun z => F (Complex.arg (z : ℂ))
  have hΓexp : ∀ t : ℝ, Γ (Circle.exp t) = F t := by
    intro t
    have h1 : Circle.exp (Complex.arg (Circle.exp t : ℂ)) = Circle.exp t := Circle.exp_arg _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    show F (Complex.arg (Circle.exp t : ℂ)) = F t
    rw [hm]
    exact hFper m t
  have hΓc : Continuous Γ := by
    rw [Manifold.isQuotientMap_circleExp.continuous_iff]
    have : Γ ∘ Circle.exp = F := funext hΓexp
    rw [this]
    exact hFc
  have hΓinj : Function.Injective Γ := by
    intro z w hzw
    have h1 : γ (Complex.arg (z : ℂ)) = γ (Complex.arg (w : ℂ)) := by
      rw [← hF, ← hF]
      exact congrArg k hzw
    obtain ⟨m, hm⟩ := hinj _ _ h1
    rw [← Circle.exp_arg z, ← Circle.exp_arg w]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have hΓrange : range Γ = range F := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, hΓexp t⟩
  -- the Jordan curve theorem in the plane
  have hcomp : IsCompact (range Γ) := isCompact_range hΓc
  have hopen : IsOpen (Jordan.inside (range Γ)) := Jordan.isOpen_inside hcomp.isClosed
  have hbdd : Bornology.IsBounded (Jordan.inside (range Γ)) := Jordan.isBounded_inside hcomp
  obtain ⟨z₀, hz₀⟩ := (Jordan.isConnected_inside_range hΓc hΓinj).nonempty
  have hfr : frontier (Jordan.inside (range Γ)) = range Γ := Jordan.frontier_inside_range hΓc hΓinj
  have hcl : closure (Jordan.inside (range Γ)) = Jordan.inside (range Γ) ∪ range Γ := by
    rw [closure_eq_interior_union_frontier, hopen.interior_eq, hfr]
  have hclc : IsCompact (closure (Jordan.inside (range Γ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  -- a point of the plane lies on the plane curve exactly when its image lies on the curve
  have hon : ∀ z : ℂ, k z ∈ range γ → z ∈ range Γ := by
    rintro z ⟨t, ht⟩
    rw [hΓrange]
    refine ⟨t, hkinj ?_⟩
    rw [hF, ht]
  intro hpre
  have hu : IsOpen (k '' Jordan.inside (range Γ)) := hkopen _ hopen
  have hv : IsOpen (k '' closure (Jordan.inside (range Γ)))ᶜ :=
    (hclc.image hkc).isClosed.isOpen_compl
  have hcov : (range γ)ᶜ ⊆ k '' Jordan.inside (range Γ) ∪
      (k '' closure (Jordan.inside (range Γ)))ᶜ := by
    intro x hx
    by_cases hxc : x ∈ k '' closure (Jordan.inside (range Γ))
    · obtain ⟨z, hz, rfl⟩ := hxc
      rw [hcl] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z, hz, rfl⟩
      · rw [hΓrange] at hz
        obtain ⟨t, rfl⟩ := hz
        exact absurd ⟨t, (hF t).symm⟩ hx
    · exact Or.inr hxc
  have hune : ((range γ)ᶜ ∩ k '' Jordan.inside (range Γ)).Nonempty :=
    ⟨k z₀, fun h => Jordan.inside_subset_compl hz₀ (hon z₀ h), z₀, hz₀, rfl⟩
  have hvne : ((range γ)ᶜ ∩ (k '' closure (Jordan.inside (range Γ)))ᶜ).Nonempty := by
    refine ⟨N, hN, ?_⟩
    rintro ⟨z, -, hz⟩
    have : k z ∈ range k := mem_range_self z
    rw [hkrange, hz] at this
    exact this rfl
  obtain ⟨x, -, ⟨z, hz, rfl⟩, hxv⟩ := hpre _ _ hu hv hcov hune hvne
  exact hxv ⟨z, subset_closure hz, rfl⟩

/-- If the sphere is cut along a simple closed curve which misses a point, the complement of the
curve is not homeomorphic to the complement of two disjoint smooth closed discs in the connected
surface of a pair: the complement of the two discs is connected, and the complement of the curve
is not. -/
theorem false_of_cut_S2_of_preconnectedSpace (Q : SurfaceLink) [PreconnectedSpace Q.S]
    (c : Knot.Link (𝓡 2) S2 1) {N : S2} (hN : N ∉ c.carrier) (g : OpenPartialHomeomorph S2 Q.S)
    (hsrc : g.source = c.carrierᶜ) {D₁ D₂ : Set Q.S}
    (hD₁ : ∃ d : EuclideanSpace ℝ (Fin 2) → Q.S, ContMDiff (𝓡 2) Q.model ∞ d ∧
      Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) Q.model d z)) ∧
      d '' Metric.closedBall 0 1 = D₁)
    (hD₂ : ∃ d : EuclideanSpace ℝ (Fin 2) → Q.S, ContMDiff (𝓡 2) Q.model ∞ d ∧
      Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) Q.model d z)) ∧
      d '' Metric.closedBall 0 1 = D₂)
    (hdisj : Disjoint D₁ D₂) (htgt : g.target = (D₁ ∪ D₂)ᶜ) : False := by
  obtain ⟨d₁, hd₁, hd₁i, -, rfl⟩ := hD₁
  obtain ⟨d₂, hd₂, hd₂i, -, rfl⟩ := hD₂
  have htp : IsPreconnected g.target := by
    rw [htgt]
    exact isPreconnected_compl_union_discs hd₁.continuous hd₁i
      (Q.isOpenMap_of_continuous_of_injective hd₁.continuous hd₁i) hd₂.continuous hd₂i
      (Q.isOpenMap_of_continuous_of_injective hd₂.continuous hd₂i) hdisj
  have hsp : IsPreconnected g.source := by
    rw [← g.symm_image_target_eq_source]
    exact htp.image _ g.continuousOn_symm
  rw [hsrc] at hsp
  have hcar : c.carrier = range (c 0) := by
    ext x
    rw [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨i, t, rfl⟩
      rw [Subsingleton.elim i 0]
      exact mem_range_self t
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  rw [hcar] at hsp hN
  exact not_isPreconnected_compl_range_S2 (c.contMDiff 0).continuous (c.periodic 0)
    (fun s t h => (c.injective h).2) hN hsp

/-- A knot on the sphere does not survive a cut.  If the sphere is cut along a simple closed
curve which misses a point, the complement of the curve being homeomorphic to the complement of
two disjoint smooth closed discs in the surface of a pair, then the link of that pair is not
connected: otherwise its surface would be connected. -/
theorem not_isPreconnected_carrier_of_cut_S2 (Q : SurfaceLink) (c : Knot.Link (𝓡 2) S2 1)
    {N : S2} (hN : N ∉ c.carrier) (g : OpenPartialHomeomorph S2 Q.S)
    (hsrc : g.source = c.carrierᶜ) {D₁ D₂ : Set Q.S}
    (hD₁ : ∃ d : EuclideanSpace ℝ (Fin 2) → Q.S, ContMDiff (𝓡 2) Q.model ∞ d ∧
      Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) Q.model d z)) ∧
      d '' Metric.closedBall 0 1 = D₁)
    (hD₂ : ∃ d : EuclideanSpace ℝ (Fin 2) → Q.S, ContMDiff (𝓡 2) Q.model ∞ d ∧
      Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) Q.model d z)) ∧
      d '' Metric.closedBall 0 1 = D₂)
    (hdisj : Disjoint D₁ D₂) (htgt : g.target = (D₁ ∪ D₂)ᶜ) :
    ¬ IsPreconnected Q.link.carrier := by
  intro hK
  have := Q.preconnectedSpace_of_isPreconnected_carrier hK
  exact false_of_cut_S2_of_preconnectedSpace Q c hN g hsrc hD₁ hD₂ hdisj htgt

/-- The sphere cut along a simple closed curve is not the complement of two disjoint smooth
closed discs in a sphere: the curve separates the sphere, by the Jordan curve theorem, while the
complement of two disjoint closed discs in the sphere is connected. -/
theorem false_of_cut_S2_S2 (c : Knot.Link (𝓡 2) S2 1) (g : OpenPartialHomeomorph S2 S2)
    (hsrc : g.source = c.carrierᶜ) {D₁ D₂ : Set S2}
    (hD₁ : ∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
      Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
      d '' Metric.closedBall 0 1 = D₁)
    (hD₂ : ∃ d : EuclideanSpace ℝ (Fin 2) → S2, ContMDiff (𝓡 2) (𝓡 2) ∞ d ∧
      Function.Injective d ∧ (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) d z)) ∧
      d '' Metric.closedBall 0 1 = D₂)
    (hdisj : Disjoint D₁ D₂) (htgt : g.target = (D₁ ∪ D₂)ᶜ) : False := by
  obtain ⟨d₁, hd₁, hd₁i, -, rfl⟩ := hD₁
  obtain ⟨d₂, hd₂, hd₂i, -, rfl⟩ := hD₂
  have hopen : ∀ {d : EuclideanSpace ℝ (Fin 2) → S2}, Continuous d → Function.Injective d →
      IsOpenMap d := fun hd hi =>
    (circlePair half half_interior).isOpenMap_of_continuous_of_injective hd hi
  have htp : IsPreconnected g.target := by
    rw [htgt]
    exact isPreconnected_compl_union_discs hd₁.continuous hd₁i (hopen hd₁.continuous hd₁i)
      hd₂.continuous hd₂i (hopen hd₂.continuous hd₂i) hdisj
  have hsp : IsPreconnected g.source := by
    rw [← g.symm_image_target_eq_source]
    exact htp.image _ g.continuousOn_symm
  rw [hsrc] at hsp
  by_cases hN : ∃ N, N ∉ c.carrier
  · obtain ⟨N, hN⟩ := hN
    have hcar : c.carrier = range (c 0) := by
      ext x
      rw [Knot.Link.mem_carrier]
      constructor
      · rintro ⟨i, t, rfl⟩
        rw [Subsingleton.elim i 0]
        exact mem_range_self t
      · rintro ⟨t, rfl⟩
        exact ⟨0, t, rfl⟩
    rw [hcar] at hsp hN
    exact not_isPreconnected_compl_range_S2 (c.contMDiff 0).continuous (c.periodic 0)
      (fun s t h => (c.injective h).2) hN hsp
  · -- the curve fills the sphere, so the two discs cover the sphere
    have hall : ∀ N, N ∈ c.carrier := fun N => not_not.1 fun h => hN ⟨N, h⟩
    have hsrc0 : g.source = ∅ := by
      rw [hsrc]
      exact compl_empty_iff.2 (eq_univ_of_forall hall)
    have htgt0 : g.target = ∅ := by
      rw [← g.image_source_eq_target, hsrc0, image_empty]
    rw [htgt] at htgt0
    have hcov : d₁ '' Metric.closedBall 0 1 ∪ d₂ '' Metric.closedBall 0 1 = univ :=
      compl_empty_iff.1 htgt0
    have hc₁ : IsClosed (d₁ '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image hd₁.continuous).isClosed
    have hc₂ : IsClosed (d₂ '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image hd₂.continuous).isClosed
    obtain ⟨x, -, hx₁, hx₂⟩ := (isPreconnected_closed_iff.1 (isPreconnected_univ (α := S2)))
      _ _ hc₁ hc₂ (by rw [hcov])
      ⟨d₁ 0, mem_univ _, ⟨0, by simp, rfl⟩⟩ ⟨d₂ 0, mem_univ _, ⟨0, by simp, rfl⟩⟩
    exact Set.disjoint_left.1 hdisj hx₁ hx₂

/-- The polynomial `s ↦ (2 s² + s) / 3`.  It is an increasing bijection of the unit interval onto
itself which fixes the end points and carries one half to one third. -/
def levelPoly (s : ℝ) : ℝ := (2 * s ^ 2 + s) / 3

/-- The inverse of `levelPoly` on the unit interval. -/
def levelPolyInv (y : ℝ) : ℝ := (Real.sqrt (1 + 24 * y) - 1) / 4

theorem levelPoly_mem {s : ℝ} (hs : s ∈ unitInterval) : levelPoly s ∈ unitInterval := by
  obtain ⟨h0, h1⟩ := hs
  refine ⟨?_, ?_⟩
  · unfold levelPoly
    positivity
  · unfold levelPoly
    nlinarith

theorem levelPolyInv_levelPoly {s : ℝ} (hs : 0 ≤ s) : levelPolyInv (levelPoly s) = s := by
  unfold levelPolyInv levelPoly
  have h : 1 + 24 * ((2 * s ^ 2 + s) / 3) = (4 * s + 1) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]
  ring

theorem levelPoly_levelPolyInv {y : ℝ} (hy : 0 ≤ y) : levelPoly (levelPolyInv y) = y := by
  unfold levelPolyInv levelPoly
  have h : Real.sqrt (1 + 24 * y) ^ 2 = 1 + 24 * y := Real.sq_sqrt (by linarith)
  nlinarith [h]

theorem levelPolyInv_mem {y : ℝ} (hy : y ∈ unitInterval) : levelPolyInv y ∈ unitInterval := by
  obtain ⟨h0, h1⟩ := hy
  have h1' : (1 : ℝ) ≤ Real.sqrt (1 + 24 * y) := by
    rw [Real.one_le_sqrt]
    linarith
  have h2 : Real.sqrt (1 + 24 * y) ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold levelPolyInv
    linarith
  · unfold levelPolyInv
    linarith

theorem contDiff_levelPoly : ContDiff ℝ ∞ levelPoly := by
  unfold levelPoly
  fun_prop

theorem contDiffOn_levelPolyInv : ContDiffOn ℝ ∞ levelPolyInv (Ioi (-(1 / 24))) := by
  unfold levelPolyInv
  refine ContDiffOn.div_const (ContDiffOn.sub (ContDiffOn.sqrt ?_ ?_) contDiffOn_const) 4
  · fun_prop
  · intro y hy
    have : -(1 / 24) < y := hy
    have : 0 < 1 + 24 * y := by linarith
    exact this.ne'

/-- The diffeomorphism `s ↦ (2 s² + s) / 3` of the unit interval. -/
def levelShift : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval where
  toFun s := ⟨levelPoly s, levelPoly_mem s.2⟩
  invFun y := ⟨levelPolyInv y, levelPolyInv_mem y.2⟩
  left_inv s := Subtype.ext (levelPolyInv_levelPoly s.2.1)
  right_inv y := Subtype.ext (levelPoly_levelPolyInv y.2.1)
  contMDiff_toFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    refine ⟨(contDiff_levelPoly.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
    exact contDiff_levelPoly.contMDiff.comp contMDiff_subtypeVal_Icc
  contMDiff_invFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun y : unitInterval => levelPolyInv y) :=
      contDiffOn_levelPolyInv.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc
        (fun y => by
          have := y.2.1
          show -(1 / 24) < (y : ℝ)
          linarith)
    exact ⟨h.continuous.subtype_mk _, h⟩

theorem levelShift_coe (s : unitInterval) : (levelShift s : ℝ) = (2 * (s : ℝ) ^ 2 + s) / 3 := rfl

theorem levelShift_eq_zero_iff (s : unitInterval) : levelShift s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have h1 : (levelShift s : ℝ) = 0 := by rw [h]; rfl
    rw [levelShift_coe] at h1
    apply Subtype.ext
    have := s.2.1
    show (s : ℝ) = 0
    nlinarith
  · rintro rfl
    apply Subtype.ext
    rw [levelShift_coe]
    simp

theorem levelShift_half : levelShift half = third := by
  apply Subtype.ext
  rw [levelShift_coe]
  norm_num [half, third]

/-- The reversal `s ↦ 1 - s` of the unit interval, as a diffeomorphism. -/
def levelFlip : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval where
  toFun s := ⟨1 - s, by linarith [s.2.2], by linarith [s.2.1]⟩
  invFun s := ⟨1 - s, by linarith [s.2.2], by linarith [s.2.1]⟩
  left_inv s := Subtype.ext (sub_sub_cancel 1 (s : ℝ))
  right_inv s := Subtype.ext (sub_sub_cancel 1 (s : ℝ))
  contMDiff_toFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun s : unitInterval => 1 - (s : ℝ)) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc
    exact ⟨h.continuous.subtype_mk _, h⟩
  contMDiff_invFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun s : unitInterval => 1 - (s : ℝ)) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc
    exact ⟨h.continuous.subtype_mk _, h⟩

theorem levelFlip_coe (s : unitInterval) : (levelFlip s : ℝ) = 1 - s := rfl

/-- The rotation of `ℝ³` about the first axis by the angle `φ`. -/
def rotX (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, Real.cos φ * v 1 - Real.sin φ * v 2, Real.sin φ * v 1 + Real.cos φ * v 2]

theorem norm_rotX (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖rotX φ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1
  simp only [rotX, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq φ]

theorem rotX_neg_rotX (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : rotX (-φ) (rotX φ v) = v := by
  ext i
  fin_cases i
  · simp [rotX]
  · simp [rotX]
    linear_combination (v 1) * Real.sin_sq_add_cos_sq φ
  · simp [rotX]
    linear_combination (v 2) * Real.sin_sq_add_cos_sq φ

theorem rotX_zero (v : EuclideanSpace ℝ (Fin 3)) : rotX 0 v = v := by
  ext i
  fin_cases i <;> simp [rotX]

theorem contDiff_rotX :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => rotX p.1 p.2) := by
  rw [contDiff_euclidean]
  intro i
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 0) :=
    (contDiff_euclidean.1 contDiff_snd) 0
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 1) :=
    (contDiff_euclidean.1 contDiff_snd) 1
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 2) :=
    (contDiff_euclidean.1 contDiff_snd) 2
  have hc : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  fin_cases i
  · simpa [rotX] using h0
  · simpa [rotX] using (hc.mul h1).sub (hs.mul h2)
  · simpa [rotX] using (hs.mul h1).add (hc.mul h2)

/-- The angle of the rotation at the level `s`: it vanishes at the level one third and is a
quarter of a turn at the level two thirds. -/
def twistAngle (s : ℝ) : ℝ := Real.pi / 2 * (3 * s - 1)

theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle := by
  unfold twistAngle
  fun_prop

/-- The map of the thickened sphere which rotates the sphere at the level `s` about the first
axis by the angle `u * twistAngle s`, and keeps the levels. -/
def twistMap (u : ℝ) (p : S2 × unitInterval) : S2 × unitInterval :=
  (⟨rotX (u * twistAngle p.2) p.1, by
    rw [mem_sphere_zero_iff_norm, norm_rotX]
    exact mem_sphere_zero_iff_norm.1 p.1.2⟩, p.2)

theorem contMDiff_twistMap :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (fun q : ℝ × (S2 × unitInterval) => twistMap q.1 q.2) := by
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_snd)
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (S2 × unitInterval) => q.1 * twistAngle (q.2.2 : ℝ)) :=
    contMDiff_fst.mul (contDiff_twistAngle.contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × (S2 × unitInterval) => (q.2.1 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_snd)
  have h : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × (S2 × unitInterval) =>
        rotX (q.1 * twistAngle (q.2.2 : ℝ)) (q.2.1 : EuclideanSpace ℝ (Fin 3))) :=
    contDiff_rotX.contMDiff.comp (h1.prodMk_space h2)
  exact h.codRestrict_sphere _

theorem twistMap_neg_twistMap (u : ℝ) (p : S2 × unitInterval) :
    twistMap (-u) (twistMap u p) = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show rotX (-u * twistAngle p.2) (rotX (u * twistAngle p.2) p.1) = p.1
  rw [neg_mul, rotX_neg_rotX]

/-- The isotopy of the thickened sphere which turns the levels against each other: at the time
`u` the sphere at the level `s` is rotated about the first axis by the angle
`u * twistAngle s`. -/
def levelTwist (u : ℝ) :
    (S2 × unitInterval) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), (𝓡 2).prod (𝓡∂ 1)⟯ (S2 × unitInterval) where
  toFun := twistMap u
  invFun := twistMap (-u)
  left_inv := twistMap_neg_twistMap u
  right_inv p := by
    have h := twistMap_neg_twistMap (-u) p
    rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_twistMap.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := contMDiff_twistMap.comp (contMDiff_const.prodMk contMDiff_id)

theorem levelTwist_zero :
    levelTwist 0 = Diffeomorph.refl ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) ∞ := by
  ext p : 1
  refine Prod.ext (Subtype.ext ?_) rfl
  show rotX (0 * twistAngle p.2) p.1 = p.1
  rw [zero_mul, rotX_zero]

theorem contMDiff_levelTwist :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (fun q : ℝ × (S2 × unitInterval) => levelTwist q.1 q.2) :=
  contMDiff_twistMap

/-- The level of the first circle, one third, and of the second circle, two thirds. -/
def splitLevel (i : Fin 2) : unitInterval := if i = 0 then third else twoThirds

theorem splitLevel_interior (i : Fin 2) :
    0 < (splitLevel i : ℝ) ∧ (splitLevel i : ℝ) < 1 := by
  fin_cases i
  · exact third_interior
  · constructor <;> norm_num [splitLevel, twoThirds]

/-- The link in the thickened sphere formed by the circle of latitude at height `3/5`, at the
level one third, and the circle of latitude at height `-3/5`, at the level two thirds. -/
def twoLevelLink : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2 :=
  shadowLink (fun i => latitude (4 / 5) (splitHeight i) (splitHeight_sq i))
    (fun i _ => splitLevel i)
    (fun _ => contMDiff_latitude _ _ _) (fun _ => contMDiff_const)
    (fun _ => periodic_latitude _ _ _) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t))
    (fun i j s t h _ => by
      have hz : splitHeight i = splitHeight j := by
        have := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 2) h
        simpa [latitude_coord_two] using this
      have hij : i = j := splitHeight_injective hz
      subst hij
      exact ⟨rfl, latitude_inj _ _ _ (by norm_num) h⟩)

theorem crossingPoint_mem (t : ℝ) :
    !₂[4 / 5 * Real.cos t, 3 / 5, 4 / 5 * Real.sin t] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The circle of latitude at height `3/5`, at the level one third, and the circle
`t ↦ (4/5 cos t, 3/5, 4/5 sin t)` about the second axis, at the level two thirds. -/
def crossingCurve (i : Fin 2) (t : ℝ) : S2 × unitInterval :=
  if i = 0 then
    (⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 3 / 5], latitudeAux_mem (by norm_num) t⟩, third)
  else (⟨!₂[4 / 5 * Real.cos t, 3 / 5, 4 / 5 * Real.sin t], crossingPoint_mem t⟩, twoThirds)

/-- The end of the isotopy `levelTwist` carries `twoLevelLink` to the two circles of
`crossingCurve`: the first circle stays, and the second is turned by a quarter of a turn about
the first axis. -/
theorem crossingCurve_eq : crossingCurve = (twoLevelLink.mapDiffeo (levelTwist 1)).toFun := by
  funext i t
  fin_cases i
  · refine Prod.ext (Subtype.ext ?_) rfl
    show !₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 3 / 5] =
      rotX (1 * twistAngle (third : unitInterval))
        !₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, splitHeight 0]
    have h : twistAngle (third : unitInterval) = 0 := by
      norm_num [twistAngle, third]
    rw [h, mul_zero, rotX_zero]
    rfl
  · refine Prod.ext (Subtype.ext ?_) rfl
    show !₂[4 / 5 * Real.cos t, 3 / 5, 4 / 5 * Real.sin t] =
      rotX (1 * twistAngle (twoThirds : unitInterval))
        !₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, splitHeight 1]
    have h : twistAngle (twoThirds : unitInterval) = Real.pi / 2 := by
      norm_num [twistAngle, twoThirds]
    rw [h, one_mul]
    ext i
    fin_cases i <;> simp [rotX, splitHeight]

/-- The link of the two circles of `crossingCurve`: their projections to the sphere cross. -/
def crossingLink : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2 where
  toFun := crossingCurve
  contMDiff' := by
    rw [crossingCurve_eq]
    exact (twoLevelLink.mapDiffeo (levelTwist 1)).contMDiff'
  periodic' := by
    rw [crossingCurve_eq]
    exact (twoLevelLink.mapDiffeo (levelTwist 1)).periodic'
  mfderiv_ne_zero' := by
    rw [crossingCurve_eq]
    exact (twoLevelLink.mapDiffeo (levelTwist 1)).mfderiv_ne_zero'
  injective' := by
    rw [crossingCurve_eq]
    exact (twoLevelLink.mapDiffeo (levelTwist 1)).injective'

/-- The crossing link is the image of `twoLevelLink` under the end of the isotopy. -/
theorem carrier_crossingLink : crossingLink.carrier = levelTwist 1 '' twoLevelLink.carrier := by
  rw [← Knot.Link.carrier_mapDiffeo]
  have h : crossingLink = twoLevelLink.mapDiffeo (levelTwist 1) :=
    Knot.Link.ext fun i t => congrFun (congrFun crossingCurve_eq i) t
  rw [h]

/-- The isotopy `levelTwist` carries `twoLevelLink` to the crossing link through links. -/
theorem isotopic_twoLevelLink_crossingLink : twoLevelLink.IsotopicB crossingLink := by
  have hF : Knot.Link.IsSmoothFamily fun u : ℝ => twoLevelLink.mapDiffeo (levelTwist u) := by
    intro i
    have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞
        (fun p : ℝ × ℝ => twistMap p.1 (twoLevelLink i p.2)) :=
      contMDiff_twistMap.comp
        (contMDiff_fst.prodMk ((twoLevelLink.contMDiff i).comp contMDiff_snd))
    exact h
  have h := Knot.Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : twoLevelLink.mapDiffeo (levelTwist 0) = twoLevelLink := by
    refine Knot.Link.ext fun i t => ?_
    rw [Knot.Link.mapDiffeo_apply, levelTwist_zero]
    rfl
  have h1 : twoLevelLink.mapDiffeo (levelTwist 1) = crossingLink :=
    Knot.Link.ext fun i t => (congrFun (congrFun crossingCurve_eq i) t).symm
  rwa [h0, h1] at h

/-- The projections of the two circles of the crossing link meet. -/
theorem crossingLink_cross :
    (crossingLink 0 (Real.arcsin (3 / 4))).1 = (crossingLink 1 (Real.arcsin (3 / 4))).1 := by
  apply Subtype.ext
  show !₂[4 / 5 * Real.cos (Real.arcsin (3 / 4)), 4 / 5 * Real.sin (Real.arcsin (3 / 4)), 3 / 5] =
    !₂[4 / 5 * Real.cos (Real.arcsin (3 / 4)), 3 / 5, 4 / 5 * Real.sin (Real.arcsin (3 / 4))]
  rw [Real.sin_arcsin (by norm_num) (by norm_num)]
  norm_num

/-- The projection of the crossing link to the sphere is connected. -/
theorem isPreconnected_shadow_crossingLink : IsPreconnected (Prod.fst '' crossingLink.carrier) := by
  have h : Prod.fst '' crossingLink.carrier =
      range (fun t => (crossingLink 0 t).1) ∪ range (fun t => (crossingLink 1 t).1) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      fin_cases i
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨_, Knot.Link.apply_mem_carrier _ 0 t, rfl⟩
      · exact ⟨_, Knot.Link.apply_mem_carrier _ 1 t, rfl⟩
  rw [h]
  exact IsPreconnected.union _ ⟨Real.arcsin (3 / 4), rfl⟩
    ⟨Real.arcsin (3 / 4), crossingLink_cross.symm⟩
    (isPreconnected_range (continuous_fst.comp (crossingLink.contMDiff 0).continuous))
    (isPreconnected_range (continuous_fst.comp (crossingLink.contMDiff 1).continuous))

/-- The link in the thickened disjoint union of two spheres with the circle of latitude at
height `3/5` on the first sphere, at the level one third, and the circle at height `-3/5` on the
second sphere, at the level two thirds. -/
def twoSpheresLevelLink :
    Knot.Link ((𝓡 2).prod (𝓡∂ 1)) ((S2 ⊕ S2) × unitInterval) 2 :=
  shadowLink twoSpheresShadow (fun i _ => splitLevel i)
    (fun i => by
      fin_cases i
      · exact ContMDiff.inl.comp (contMDiff_latitude _ _ _)
      · exact ContMDiff.inr.comp (contMDiff_latitude _ _ _))
    (fun _ => contMDiff_const)
    (fun i t => by
      fin_cases i
      · exact congrArg Sum.inl (periodic_latitude _ _ _ t)
      · exact congrArg Sum.inr (periodic_latitude _ _ _ t))
    (fun _ _ => rfl)
    (fun i t => Or.inl (by
      fin_cases i
      · exact (Manifold.mfderiv_inl_comp (M' := S2) _ t).trans_ne
          (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t)
      · exact (Manifold.mfderiv_inr_comp (M := S2) _ t).trans_ne
          (mfderiv_latitude_ne_zero _ _ _ (by norm_num) t)))
    (fun i j s t h _ => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, latitude_inj _ _ _ (by norm_num) (Sum.inl_injective h)⟩
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact ⟨rfl, latitude_inj _ _ _ (by norm_num) (Sum.inr_injective h)⟩)

/-- Two spheres with their standard orientations, the circle of latitude at height `3/5` on the
first at the level one third and the circle at height `-3/5` on the second at the level two
thirds. -/
def twoSpheresLevelPair : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := S2 ⊕ S2
  orientation := (Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)
  n := 2
  link := twoSpheresLevelLink
  mem_interior i _ := splitLevel_interior i
  meets x := by
    obtain ⟨p | p, s⟩ := x
    · exact ⟨0, 0, mem_connectedComponent_inl p _ s _⟩
    · exact ⟨1, 0, mem_connectedComponent_inr p _ s _⟩

/-! ### An isotopy of the sphere which moves the circles of latitude -/

/-- The map `(x, y, z) ↦ (x, y, z cosh u - sinh u) / (cosh u - z sinh u)` of `ℝ³`.  It carries
the unit sphere onto itself, fixes the two poles and, for `u > 0`, pushes every other point of the
sphere along its meridian towards the south pole; the maps for `u` and `-u` are inverse to each
other. -/
def boost (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.cosh u - Real.sinh u * v 2)⁻¹ • !₂[v 0, v 1, Real.cosh u * v 2 - Real.sinh u]

theorem boost_den_pos (u : ℝ) (x : S2) :
    0 < Real.cosh u - Real.sinh u * (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  have hz : |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
    have h := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 3)) 2
    rwa [mem_sphere_zero_iff_norm.1 x.2, Real.norm_eq_abs] at h
  have h := abs_le.1 hz
  have h1 := Real.exp_pos u
  have h2 := Real.exp_pos (-u)
  have h3 : Real.cosh u - Real.sinh u * (x : EuclideanSpace ℝ (Fin 3)) 2 =
      Real.exp u * (1 - (x : EuclideanSpace ℝ (Fin 3)) 2) / 2 +
        Real.exp (-u) * (1 + (x : EuclideanSpace ℝ (Fin 3)) 2) / 2 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [h3]
  rcases le_total ((x : EuclideanSpace ℝ (Fin 3)) 2) 0 with h0 | h0
  · have h4 : 0 ≤ Real.exp (-u) * (1 + (x : EuclideanSpace ℝ (Fin 3)) 2) :=
      mul_nonneg h2.le (by linarith)
    nlinarith
  · have h4 : 0 ≤ Real.exp u * (1 - (x : EuclideanSpace ℝ (Fin 3)) 2) :=
      mul_nonneg h1.le (by linarith)
    nlinarith

theorem boost_mem (u : ℝ) (x : S2) :
    boost u x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hd := boost_den_pos u x
  have h := EuclideanSpace.norm_eq (x : EuclideanSpace ℝ (Fin 3))
  rw [mem_sphere_zero_iff_norm.1 x.2] at h
  have h2 : ∑ j, ‖(x : EuclideanSpace ℝ (Fin 3)) j‖ ^ 2 = 1 := (Real.sqrt_eq_one).1 h.symm
  rw [Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [mem_sphere_zero_iff_norm, boost, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd),
    inv_mul_eq_div, div_eq_one_iff_eq hd.ne', EuclideanSpace.norm_eq,
    ← Real.sqrt_sq hd.le]
  congr 1
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.cosh_sq u]

theorem boost_neg_boost (u : ℝ) {v : EuclideanSpace ℝ (Fin 3)}
    (hd : Real.cosh u - Real.sinh u * v 2 ≠ 0) : boost (-u) (boost u v) = v := by
  have hc := Real.cosh_sq u
  have key : Real.cosh u + Real.sinh u *
      ((Real.cosh u - Real.sinh u * v 2)⁻¹ * (Real.cosh u * v 2 - Real.sinh u)) =
      (Real.cosh u - Real.sinh u * v 2)⁻¹ := by
    field_simp
    linear_combination hc
  ext i
  fin_cases i
  · simp [boost, key]
    field_simp
  · simp [boost, key]
    field_simp
  · simp [boost, key]
    field_simp
    linear_combination (v 2) * hc

theorem boost_zero (v : EuclideanSpace ℝ (Fin 3)) : boost 0 v = v := by
  ext i
  fin_cases i <;> simp [boost]

theorem contDiffOn_boost :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => boost p.1 p.2)
      {p | Real.cosh p.1 - Real.sinh p.1 * p.2 2 ≠ 0} := by
  rw [contDiffOn_euclidean]
  intro i
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 0) :=
    (contDiff_euclidean.1 contDiff_snd) 0
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 1) :=
    (contDiff_euclidean.1 contDiff_snd) 1
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 2) :=
    (contDiff_euclidean.1 contDiff_snd) 2
  have hc : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.cosh p.1) :=
    Real.contDiff_cosh.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.sinh p.1) :=
    Real.contDiff_sinh.comp contDiff_fst
  have hd : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (Real.cosh p.1 - Real.sinh p.1 * p.2 2)⁻¹)
      {p | Real.cosh p.1 - Real.sinh p.1 * p.2 2 ≠ 0} :=
    (hc.sub (hs.mul h2)).contDiffOn.inv fun p hp => hp
  fin_cases i
  · simpa [boost] using hd.mul h0.contDiffOn
  · simpa [boost] using hd.mul h1.contDiffOn
  · simpa [boost] using hd.mul ((hc.mul h2).sub hs).contDiffOn

/-- The map of the thickened sphere which applies `boost u` to the sphere at every level. -/
def boostMap (u : ℝ) (p : S2 × unitInterval) : S2 × unitInterval :=
  (⟨boost u p.1, boost_mem u p.1⟩, p.2)

theorem contMDiff_boostMap :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (fun q : ℝ × (S2 × unitInterval) => boostMap q.1 q.2) := by
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × (S2 × unitInterval) => (q.2.1 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_snd)
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × (S2 × unitInterval) => (q.1, (q.2.1 : EuclideanSpace ℝ (Fin 3)))) :=
    contMDiff_fst.prodMk_space h2
  have h4 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => boost p.1 p.2)
      {p | Real.cosh p.1 - Real.sinh p.1 * p.2 2 ≠ 0} :=
    contDiffOn_boost.contMDiffOn
  have h : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × (S2 × unitInterval) => boost q.1 (q.2.1 : EuclideanSpace ℝ (Fin 3))) :=
    ContMDiffOn.comp_contMDiff (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => boost p.1 p.2)
      (f := fun q : ℝ × (S2 × unitInterval) => (q.1, (q.2.1 : EuclideanSpace ℝ (Fin 3))))
      h4 h3 fun q => (boost_den_pos q.1 q.2.1).ne'
  exact h.codRestrict_sphere _

theorem boostMap_neg_boostMap (u : ℝ) (p : S2 × unitInterval) :
    boostMap (-u) (boostMap u p) = p :=
  Prod.ext (Subtype.ext (boost_neg_boost u (boost_den_pos u p.1).ne')) rfl

theorem contMDiff_boostMap_apply (u : ℝ) :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ (boostMap u) := by
  have h : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) ∞
      (fun p : S2 × unitInterval => (u, p)) := contMDiff_const.prodMk contMDiff_id
  have h' := contMDiff_boostMap.comp h
  exact h'

/-- The isotopy of the thickened sphere which, at the time `u`, applies the map `boost u` to the
sphere at every level. -/
def sphereBoost (u : ℝ) :
    (S2 × unitInterval) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), (𝓡 2).prod (𝓡∂ 1)⟯ (S2 × unitInterval) where
  toFun := boostMap u
  invFun := boostMap (-u)
  left_inv := boostMap_neg_boostMap u
  right_inv p := by
    have h := boostMap_neg_boostMap (-u) p
    rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_boostMap_apply u
  contMDiff_invFun := contMDiff_boostMap_apply (-u)

theorem sphereBoost_zero :
    sphereBoost 0 = Diffeomorph.refl ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) ∞ := by
  ext p : 1
  exact Prod.ext (Subtype.ext (boost_zero _)) rfl

/-- For `u = arsinh (z / r)` the map `boost u` carries the circle of latitude of radius `r` at
the height `z` to the equator, parameter by parameter. -/
theorem boost_arsinh_latitudeAux {r z : ℝ} (hr : 0 < r) (h : r ^ 2 + z ^ 2 = 1) (t : ℝ) :
    boost (Real.arsinh (z / r)) (latitudeAux r z t) = !₂[Real.cos t, Real.sin t, 0] := by
  have hc : Real.sqrt (1 + (z / r) ^ 2) = r⁻¹ := by
    have h1 : 1 + (z / r) ^ 2 = (r⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [h1, Real.sqrt_sq (inv_pos.2 hr).le]
  have hd : r⁻¹ - z / r * z = r := by
    field_simp
    linarith
  ext i
  fin_cases i
  · simp [boost, latitudeAux, Real.cosh_arsinh, hc, hd]
    field_simp
  · simp [boost, latitudeAux, Real.cosh_arsinh, hc, hd]
    field_simp
  · simp [boost, latitudeAux, Real.cosh_arsinh, hc, hd]
    field_simp
    simp

/-- The maps `sphereBoost (u * a)` depend smoothly on the time `u` and on the point. -/
theorem contMDiff_sphereBoost_mul (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (fun q : ℝ × (S2 × unitInterval) => sphereBoost (q.1 * a) q.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡∂ 1))) ∞
      (fun q : ℝ × (S2 × unitInterval) => (q.1 * a, q.2)) :=
    (contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd
  have h' := contMDiff_boostMap.comp h
  exact h'

end Witnesses

end Virtual
