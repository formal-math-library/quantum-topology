/-
Disc twists of an open subset of three-space supported in an arm with a round chart.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.AxisTwist
import Canon.Lemmas.Manifold.ConjOn
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.StandardRestrict
import Mathlib.Analysis.Convex.PathConnected

/-!
# Twist arms

A *twist arm* of an open subset `U` of `ℝ³` (`Surface.IsTwistArm`) is an open part `D` of `U`
with a chart `χ` onto a slab `Surface.twistBall δ r` of a round ball, such that `U` meets a
closed set `C` only inside `D`, while the points of `D` outside `C` have first chart coordinate
at least `a` in absolute value.  The model twist `Surface.axisTwist (Surface.twistAngle a)`, read
in the chart and extended by the identity (`Surface.armTwist`), is then a diffeomorphism of `U`
supported in `C`, which preserves every orientation of `U`.  If the chart carries the part of
the standard surface in `D` to the sphere of radius `2`, the twist restricts to an
orientation-preserving diffeomorphism of the standard surface: the Dehn twist along the curve
in which the surface meets the plane `χ 0 = 0`.

## Main definitions and statements

* `Surface.IsTwistArm`, `Surface.armTwist`, `Surface.armTwistInv`.
* `Surface.IsTwistArm.diffeomorph`: the twist as a diffeomorphism of the open set.
* `Surface.IsTwistArm.preserves_diffeomorph`: it preserves orientation.
* `Surface.IsTwistArm.surface`, `Surface.IsTwistArm.surface_mem_diffeoGroup`: the restriction to
  the standard surface.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The open part `D` of the set `U` of `ℝ³`, with the chart `χ` (inverse `χ'`) onto the slab
`twistBall δ r` of a ball, is a *twist arm* of `U` with core `C` and half width `a`: `C` is
closed and meets `U` inside `D`, and on `D` outside `C` the first chart coordinate is at least
`a` in absolute value. -/
structure IsTwistArm (U D C : Set (EuclideanSpace ℝ (Fin 3)))
    (χ χ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ a r : ℝ) : Prop where
  /-- The arm is open. -/
  isOpen : IsOpen D
  /-- The core is closed. -/
  isClosed : IsClosed C
  /-- The arm lies in the ambient set. -/
  subset : D ⊆ U
  /-- The ambient set meets the core inside the arm. -/
  inter_subset : U ∩ C ⊆ D
  /-- The chart maps the arm into the slab of the ball. -/
  mapsTo : MapsTo χ D (twistBall δ r)
  /-- The inverse chart maps the slab of the ball into the arm. -/
  mapsTo_symm : MapsTo χ' (twistBall δ r) D
  /-- The inverse chart undoes the chart. -/
  leftInvOn : LeftInvOn χ' χ D
  /-- The chart undoes the inverse chart. -/
  rightInvOn : RightInvOn χ' χ (twistBall δ r)
  /-- The chart is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ χ D
  /-- The inverse chart is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ χ' (twistBall δ r)
  /-- The half width is positive. -/
  pos : 0 < a
  /-- Outside the core, the first chart coordinate is at least the half width. -/
  le_abs : ∀ q ∈ D, q ∉ C → a ≤ |χ q 0|
  /-- The core does not exhaust the arm. -/
  exists_notMem : ∃ q ∈ D, q ∉ C

/-- The twist of an arm `D` with chart `χ`: the full twist of half width `a` about the first
axis, read in the chart, and the identity outside `D`. -/
def armTwist (D : Set (EuclideanSpace ℝ (Fin 3)))
    (χ χ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  conjOn D χ χ' (axisTwist (twistAngle a))

/-- The inverse of the twist of an arm: the full twist by the opposite angles, read in the
chart. -/
def armTwistInv (D : Set (EuclideanSpace ℝ (Fin 3)))
    (χ χ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  conjOn D χ χ' (axisTwist fun t => -twistAngle a t)

namespace IsTwistArm

variable {U D C : Set (EuclideanSpace ℝ (Fin 3))}
  {χ χ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ a r : ℝ}
  (h : IsTwistArm U D C χ χ' δ a r)

include h

/-- The inverse twist of an arm undoes the twist. -/
theorem armTwistInv_armTwist (q : EuclideanSpace ℝ (Fin 3)) :
    armTwistInv D χ χ' a (armTwist D χ χ' a q) = q :=
  conjOn_conjOn h.mapsTo h.mapsTo_symm (fun _ hp => axisTwist_mem_twistBall _ hp) h.leftInvOn
    h.rightInvOn (fun v _ => axisTwist_neg_axisTwist _ v) q

/-- The twist of an arm undoes the inverse twist. -/
theorem armTwist_armTwistInv (q : EuclideanSpace ℝ (Fin 3)) :
    armTwist D χ χ' a (armTwistInv D χ χ' a q) = q :=
  conjOn_conjOn h.mapsTo h.mapsTo_symm (fun _ hp => axisTwist_mem_twistBall _ hp) h.leftInvOn
    h.rightInvOn (fun v _ => axisTwist_axisTwist_neg _ v) q

/-- The twist preserves the arm and its complement. -/
theorem armTwist_mem_iff {q : EuclideanSpace ℝ (Fin 3)} : armTwist D χ χ' a q ∈ D ↔ q ∈ D :=
  conjOn_mem_iff h.mapsTo h.mapsTo_symm fun _ hp => axisTwist_mem_twistBall _ hp

/-- The inverse twist of an arm maps the arm to itself and its complement to itself. -/
theorem armTwistInv_mem_iff {q : EuclideanSpace ℝ (Fin 3)} :
    armTwistInv D χ χ' a q ∈ D ↔ q ∈ D :=
  conjOn_mem_iff h.mapsTo h.mapsTo_symm fun _ hp => axisTwist_mem_twistBall _ hp

/-- In the chart of the arm, the twist is the model twist. -/
theorem apply_armTwist {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ D) :
    χ (armTwist D χ χ' a q) = axisTwist (twistAngle a) (χ q) :=
  apply_conjOn h.mapsTo (fun _ hp => axisTwist_mem_twistBall _ hp) h.rightInvOn hq

/-- On the arm the inverse twist is, in the chart, the twist about the first axis by the opposite
angles. -/
theorem apply_armTwistInv {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ D) :
    χ (armTwistInv D χ χ' a q) = axisTwist (fun t => -twistAngle a t) (χ q) :=
  apply_conjOn h.mapsTo (fun _ hp => axisTwist_mem_twistBall _ hp) h.rightInvOn hq

/-- The twist fixes the points outside the core. -/
theorem armTwist_of_notMem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∉ C) :
    armTwist D χ χ' a q = q :=
  conjOn_eq_self h.leftInvOn fun hqD => axisTwist_twistAngle_of_le h.pos (h.le_abs q hqD hq)

/-- The twist preserves the ambient set. -/
theorem armTwist_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) : armTwist D χ χ' a q ∈ U := by
  by_cases hqD : q ∈ D
  · exact h.subset (h.armTwist_mem_iff.2 hqD)
  · rwa [armTwist, conjOn_of_notMem hqD]

/-- The inverse twist of an arm maps `U` to itself. -/
theorem armTwistInv_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) :
    armTwistInv D χ χ' a q ∈ U := by
  by_cases hqD : q ∈ D
  · exact h.subset (h.armTwistInv_mem_iff.2 hqD)
  · rwa [armTwistInv, conjOn_of_notMem hqD]

/-- The twist is smooth at the points of the ambient set. -/
theorem contDiffAt_armTwist {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) :
    ContDiffAt ℝ ∞ (armTwist D χ χ' a) q := by
  refine contDiffAt_conjOn h.isOpen h.isClosed h.mapsTo
    (fun _ hp => axisTwist_mem_twistBall _ hp) h.leftInvOn h.contDiffOn h.contDiffOn_symm
    (contDiff_axisTwist (contDiff_twistAngle a))
    (fun p hpD hpC => axisTwist_twistAngle_of_le h.pos (h.le_abs p hpD hpC)) ?_
  by_cases hqC : q ∈ C
  · exact Or.inl (h.inter_subset ⟨hq, hqC⟩)
  · exact Or.inr hqC

/-- The inverse twist of an arm is smooth at the points of `U`. -/
theorem contDiffAt_armTwistInv {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) :
    ContDiffAt ℝ ∞ (armTwistInv D χ χ' a) q := by
  refine contDiffAt_conjOn h.isOpen h.isClosed h.mapsTo
    (fun _ hp => axisTwist_mem_twistBall _ hp) h.leftInvOn h.contDiffOn h.contDiffOn_symm
    (contDiff_axisTwist (contDiff_twistAngle a).neg)
    (fun p hpD hpC => axisTwist_neg_twistAngle_of_le h.pos (h.le_abs p hpD hpC)) ?_
  by_cases hqC : q ∈ C
  · exact Or.inl (h.inter_subset ⟨hq, hqC⟩)
  · exact Or.inr hqC

/-- The arm is the image of a convex set under its inverse chart, hence preconnected. -/
theorem isPreconnected : IsPreconnected D := by
  have himg : D = χ' '' twistBall δ r := by
    refine Subset.antisymm (fun q hq => ⟨χ q, h.mapsTo hq, h.leftInvOn hq⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact h.mapsTo_symm hp
  rw [himg]
  exact (convex_twistBall δ r).isPreconnected.image _ h.contDiffOn_symm.continuousOn

/-- The twist of a twist arm of an open set `U`, as a diffeomorphism of the manifold `U`. -/
def diffeomorph (hU : IsOpen U) :
    (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :=
  Manifold.diffeomorphOpensOfInverse ⟨U, hU⟩ (armTwist D χ χ' a) (armTwistInv D χ χ' a)
    (fun _ hq => h.armTwist_mem hq) (fun _ hq => h.armTwistInv_mem hq)
    (fun q _ => h.armTwistInv_armTwist q) (fun q _ => h.armTwist_armTwistInv q)
    (fun _ hq => h.contDiffAt_armTwist hq) (fun _ hq => h.contDiffAt_armTwistInv hq)

/-- The diffeomorphism of `U` given by a twist arm is the twist of the arm. -/
@[simp]
theorem diffeomorph_coe (hU : IsOpen U)
    (q : (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))) :
    (h.diffeomorph hU q : EuclideanSpace ℝ (Fin 3)) = armTwist D χ χ' a q := rfl

/-- The inverse of the diffeomorphism of `U` given by a twist arm is the inverse twist of the arm.
-/
@[simp]
theorem diffeomorph_symm_coe (hU : IsOpen U)
    (q : (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))) :
    ((h.diffeomorph hU).symm q : EuclideanSpace ℝ (Fin 3)) = armTwistInv D χ χ' a q := rfl

/-- The twist of a twist arm preserves every orientation of the open set. -/
theorem preserves_diffeomorph (hU : IsOpen U)
    (o : Manifold.Orientation (𝓡 3)
      (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))) :
    o.Preserves o (h.diffeomorph hU) := by
  obtain ⟨x₀, hx₀D, hx₀C⟩ := h.exists_notMem
  have hpre : IsPreconnected ((Subtype.val : (⟨U, hU⟩ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹' D) := by
    have himg : (Subtype.val : (⟨U, hU⟩ : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) '' (Subtype.val ⁻¹' D) = D := by
      refine Subset.antisymm ?_ fun q hq => ⟨⟨q, h.subset hq⟩, hq, rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 (himg.symm ▸ h.isPreconnected)
  exact Manifold.Orientation.preserves_diffeomorph_of_eq_off (by simp) o (h.diffeomorph hU) hpre
    (h.isClosed.preimage continuous_subtype_val)
    (fun x hx => h.inter_subset ⟨x.2, hx⟩)
    (fun x hx => Subtype.ext (h.armTwist_of_notMem hx))
    (show (⟨x₀, h.subset hx₀D⟩ : (⟨U, hU⟩ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin 3)))) ∈ _ from hx₀D) hx₀C

section Surface

variable {g : ℕ} (hS : ∀ q ∈ D, q ∈ standard g ↔ ‖χ q‖ ^ 2 = 4)

include hS

/-- If the chart of the arm carries the standard surface to the sphere of radius `2`, the twist
preserves the standard surface. -/
theorem mapsTo_armTwist_standard : MapsTo (armTwist D χ χ' a) (standard g) (standard g) := by
  intro q hq
  by_cases hqD : q ∈ D
  · rw [hS _ (h.armTwist_mem_iff.2 hqD), h.apply_armTwist hqD, norm_axisTwist]
    exact (hS q hqD).1 hq
  · rwa [armTwist, conjOn_of_notMem hqD]

/-- The inverse twist of an arm whose chart carries the standard surface to the sphere of radius `2`
maps the standard surface to itself. -/
theorem mapsTo_armTwistInv_standard :
    MapsTo (armTwistInv D χ χ' a) (standard g) (standard g) := by
  intro q hq
  by_cases hqD : q ∈ D
  · rw [hS _ (h.armTwistInv_mem_iff.2 hqD), h.apply_armTwistInv hqD, norm_axisTwist]
    exact (hS q hqD).1 hq
  · rwa [armTwistInv, conjOn_of_notMem hqD]

variable (hSU : standard g ⊆ U)

/-- The restriction to the standard surface of the twist of an arm whose chart carries the
surface to the sphere of radius `2`: a Dehn twist of the surface. -/
def surface : standard g ≃ₜ standard g :=
  standardRestrict g (armTwist D χ χ' a) (armTwistInv D χ χ' a) (h.mapsTo_armTwist_standard hS)
    (h.mapsTo_armTwistInv_standard hS) (fun q _ => h.armTwistInv_armTwist q)
    (fun q _ => h.armTwist_armTwistInv q) (fun _ hq => h.contDiffAt_armTwist (hSU hq))
    (fun _ hq => h.contDiffAt_armTwistInv (hSU hq))

/-- The Dehn twist of the standard surface given by a twist arm is the restriction of the twist of
the arm. -/
@[simp]
theorem surface_val (x : standard g) :
    (h.surface hS hSU x : EuclideanSpace ℝ (Fin 3)) = armTwist D χ χ' a x := rfl

/-- The inverse of the Dehn twist of the standard surface given by a twist arm is the restriction of
the inverse twist of the arm. -/
@[simp]
theorem surface_symm_val (x : standard g) :
    ((h.surface hS hSU).symm x : EuclideanSpace ℝ (Fin 3)) = armTwistInv D χ χ' a x := rfl

/-- The Dehn twist of the standard surface obtained from a twist arm whose core misses a point
of the surface is an orientation-preserving diffeomorphism. -/
theorem surface_mem_diffeoGroup {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ standard g)
    (hx₀C : x₀ ∉ C) :
    h.surface hS hSU ∈ diffeoGroup (standardOrientation g) (∅ : Set (standard g)) :=
  standardRestrict_mem_diffeoGroup g _ _ _ _ _ _ _ _ h.isClosed
    (fun _ hq => h.armTwist_of_notMem hq) hx₀ hx₀C

end Surface

end IsTwistArm

end Surface
