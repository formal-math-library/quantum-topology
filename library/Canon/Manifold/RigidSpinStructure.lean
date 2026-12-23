/-
Spin structures in rigid form, as transports along the paths of frames.
-/
import Canon.Manifold.SpinStructure
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Spin structures in rigid form

A spin structure is a double covering of the oriented frame bundle which is nontrivial on each
fibre.  If one of the two sheets is marked over every frame, with no continuity asked of the
marking, the covering is the same thing as its transport: the function that says, for every path
of frames, whether the lift starting on the marked sheet ends on the marked sheet.  This form
does not see isomorphism classes only, and it is the one that can be glued: along a surface with
several components the classes of two spin structures do not determine the class of their union,
while their transports do.

## Main definitions

* `Manifold.RigidSpinStructure o`: spin structures in rigid form on a manifold, connected or not.
* `Manifold.RigidSpinStructure.IsPullback q f q' A`: `q` is the pull-back of `q'` by `f`, up to a
  change of marked sheets away from the frames in `A`.
* `Manifold.RigidSpinStructure.spinStructure q p₀`: the spin structure given by `q` on a connected
  manifold.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

namespace OrientedFrameBundle

/-- The frame `p'` of `M'` is the image of the frame `p` of `M` under the differential of `f`: it
is based at the image of the base point, and its vectors are the images of those of `p`. -/
def IsImageFrame {o : Orientation I M} {o' : Orientation I' M'} (f : M → M')
    (p : OrientedFrameBundle o) (p' : OrientedFrameBundle o') : Prop :=
  p'.1.1 = f p.1.1 ∧ ∀ i, p'.1.2 i = tangentMap I I' f (p.1.2 i)

end OrientedFrameBundle

/-- A **spin structure in rigid form** on the manifold `M` with orientation `o`, which need not be
connected: a function on the paths of positively oriented frames with values in `{1, -1}` that
depends only on the homotopy class of a path relative to its ends, is multiplicative for
concatenation, and is `-1` on the loops that turn a coordinate plane of a frame once around.  In
positive dimension the isomorphism classes of these structures correspond one to one to those of
the lifts of the bundle of positively oriented orthonormal frames to a principal `Spin(n)`-bundle,
for every Riemannian metric: `FurtherNotions.SpinReduction.exists_equiv_isTransport`.

Convention: the lifting of the frame bundle as a double cover given by transport, one sheet marked over each frame, so isomorphic covers are related by `IsPullback` along the identity relative to no frames; frames are all positive bases, not orthonormal; in dimension ≤ 1 there are no rotation loops. 

This is a double covering of the frame bundle, nontrivial on every fibre, with one of the two
points over every frame marked: the value on a path is `1` when its lift from a marked point ends
at a marked point.  Every such structure comes from a double covering with marked points
(`Checks.MarkedSpinCovering.exists_isCoveringOf`), and every double covering of the frame bundle
with marked points, in which no rotation loop lifts to a closed curve, gives exactly one
(`Checks.MarkedSpinCovering.existsUnique_of_isDoubleCovering`).  On a connected manifold it gives a
spin structure `Manifold.SpinStructureB`, see `spinStructure`.

See more: rowell-wang-math-tqc p.42 -/
structure RigidSpinStructure (o : Orientation I M) where
  /-- The transport along a path of frames. -/
  toFun : ∀ {p q : OrientedFrameBundle o}, Path p q → ℤˣ
  /-- Homotopic paths have one transport. -/
  map_homotopic : ∀ {p q : OrientedFrameBundle o} {γ γ' : Path p q}, γ.Homotopic γ' →
    toFun γ = toFun γ'
  /-- Transport is multiplicative for concatenation. -/
  map_trans : ∀ {p q r : OrientedFrameBundle o} (γ : Path p q) (γ' : Path q r),
    toFun (γ.trans γ') = toFun γ * toFun γ'
  /-- The transport around a rotation loop exchanges the two sheets. -/
  map_rotationLoop : ∀ (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j),
    toFun (FundamentalGroup.circleLoop (OrientedFrameBundle.rotationLoop p i j h)) = -1

namespace RigidSpinStructure

variable {o : Orientation I M} {o' : Orientation I' M'}

/-- The spin structure in rigid form on a manifold without points: it has no paths of frames. -/
def ofIsEmpty [IsEmpty M] (o : Orientation I M) : RigidSpinStructure o where
  toFun {p _} _ := isEmptyElim p.1.1
  map_homotopic {p _ _ _} _ := isEmptyElim p.1.1
  map_trans {p _ _} _ _ := isEmptyElim p.1.1
  map_rotationLoop p _ _ _ := isEmptyElim p.1.1

/-- The spin structure `q` of `M` is the **pull-back** of the spin structure `q'` of `M'` by the
map `f`, relative to the set of frames `A`: the differential of `f` carries every path `γ` of
frames of `M` to a path `γ'` of frames of `M'`, and the two transports differ by a change of the
marked sheets `h` that leaves the frames in `A` alone.  With `A` everything the transports are
equal; with `A` empty the pull-back holds up to isomorphism.  In terms of the double coverings of
the frame bundles: the covering of `q` is the pull-back of that of `q'` along the differential,
marks going to marks over the frames in `A`
(`FurtherNotions.SpinPullback.isPullback_iff_exists_homeomorph`).  Every spin structure in rigid form
has such a covering with marks: `Checks.MarkedSpinCovering.exists_isCoveringOf`.

See more: bbc-spin-modular-categories p.4
Convention: for maps whose differential carries frames to frames; the pull-back along a projection, stabilised by a normal vector, is outside it (`BordismB.IsProductSpin`). An isomorphism of coverings is a function `h` on frames, `1` on the frames in `A`, whose marking is prescribed. -/
def IsPullback (q : RigidSpinStructure o) (f : M → M') (q' : RigidSpinStructure o')
    (A : Set (OrientedFrameBundle o)) : Prop :=
  ∃ h : OrientedFrameBundle o → ℤˣ, (∀ p ∈ A, h p = 1) ∧
    ∀ (p₁ p₂ : OrientedFrameBundle o) (γ : Path p₁ p₂),
      ∃ (p₁' p₂' : OrientedFrameBundle o') (γ' : Path p₁' p₂'),
        (∀ t, OrientedFrameBundle.IsImageFrame f (γ t) (γ' t)) ∧
          q.toFun γ = h p₁ * q'.toFun γ' * h p₂

/-- The constant path has transport `1`. -/
theorem map_refl (q : RigidSpinStructure o) (p : OrientedFrameBundle o) :
    q.toFun (Path.refl p) = 1 := by
  have h := q.map_trans (Path.refl p) (Path.refl p)
  rwa [Path.refl_trans_refl, left_eq_mul] at h

/-- The transport as a function of the homotopy class of a path. -/
def onClasses (q : RigidSpinStructure o) {p₁ p₂ : OrientedFrameBundle o} :
    Path.Homotopic.Quotient p₁ p₂ → ℤˣ :=
  Quotient.lift q.toFun fun _ _ h => q.map_homotopic h

theorem onClasses_trans (q : RigidSpinStructure o) {p₁ p₂ p₃ : OrientedFrameBundle o}
    (u : Path.Homotopic.Quotient p₁ p₂) (v : Path.Homotopic.Quotient p₂ p₃) :
    q.onClasses (u.trans v) = q.onClasses u * q.onClasses v :=
  Quotient.inductionOn₂ u v fun γ γ' => q.map_trans γ γ'

open CategoryTheory in
/-- The homomorphism from the fundamental group at a frame given by the transport around based
loops, with the value `-1` on rotation loops: on a connected manifold, the spin structure of a
spin structure in rigid form. Every spin structure comes from one in rigid form
(`Manifold.RigidSpinStructure.exists_eq_spinStructure`). Two spin structures in rigid form give the
same one if and only if they are isomorphic
(`Manifold.RigidSpinStructure.isPullback_id_empty_iff_spinStructure_eq`).

See more: klug-arf-proper-link p.21
Convention: the class of a covering as a homomorphism on based loops of frames, as for `Manifold.SpinStructureB`. -/
def spinStructure [ConnectedSpace M] (q : RigidSpinStructure o) (p₀ : OrientedFrameBundle o) :
    SpinStructureB o p₀ :=
  ⟨{ toFun := fun g => q.onClasses (FundamentalGroup.toPath g)
     map_one' := q.map_refl p₀
     map_mul' := fun g g' => (q.onClasses_trans _ _).trans (mul_comm _ _) },
   fun p i j h g hg => by
    obtain ⟨u, hu⟩ := FundamentalGroup.representsLoop_iff_exists_hom.1 hg
    have h1 : q.onClasses (Groupoid.inv u ≫ FundamentalGroup.toArrow g ≫ u) = -1 :=
      (congrArg q.onClasses hu).trans (q.map_rotationLoop p i j h)
    have h2 : q.onClasses (Groupoid.inv u) * q.onClasses u = 1 := by
      rw [← q.onClasses_trans]
      exact (congrArg q.onClasses (Groupoid.inv_comp u)).trans (q.map_refl _)
    have h3 : q.onClasses (Groupoid.inv u ≫ FundamentalGroup.toArrow g ≫ u) =
        q.onClasses (Groupoid.inv u) *
          (q.onClasses (FundamentalGroup.toPath g) * q.onClasses u) := by
      rw [← q.onClasses_trans, ← q.onClasses_trans]
      rfl
    rw [h3, mul_left_comm, h2, mul_one] at h1
    exact h1⟩

end RigidSpinStructure

end Manifold
