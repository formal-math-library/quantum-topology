/-
Monopole Floer groups with signs: the signed counts of trajectories and the “to” homology and
“from” cohomology they give.
-/
import Canon.MonopoleFloer.Homology
import Canon.MonopoleFloer.Orientation.DeterminantLine
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Monopole Floer groups with signs

Every critical class gets a representative and an orientation of the determinant line of its
operator on the cylinder.  A trajectory that starts at the representative of one class and ends at a
gauge transform of that of another then has a sign, and the counts are sums of these signs.

The border that orients a trajectory stands before the orientation of its start.  For trajectories
inside the boundary it takes the outward normal in as well, where the normal is no isomorphism:
* from a stable to an unstable class, the boundary obstructed case, the normal is an unknown of the
  border, and the parity of the index of the operator of the start enters;
* from an unstable to a stable class it is one more solution, the last one;
* between unstable classes the signs of rigid trajectories are reversed.

With these rules the matrices of the complexes have the integral form, and `U` is the cap product
with the first Chern class of the line bundle of the basepoint.

## Main definitions

* `MonopoleFloer.OrientationData`: representatives and orientations of the critical classes.
* `MonopoleFloer.integralRigid`, `MonopoleFloer.integralRigidReducible`,
  `MonopoleFloer.integralCut`, `MonopoleFloer.integralCutReducible`: the signed counts.
* `MonopoleFloer.IsCheckHomology o s V`: `V` is the “to” homology, a module over `R[U]` for any
  commutative ring `R`.
* `MonopoleFloer.IsHatCohomology o s V`: `V` is the “from” cohomology, with coefficients in any
  commutative ring.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MeasureTheory Filter
open Supplements (OperatorOrientation)
open SingularInstanton (Border)

universe w

noncomputable section

namespace MonopoleFloer

variable {Y : Type w} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Signs

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- *Orientation data* for the monopole complexes of the perturbation `q` on a closed manifold: for
every class of critical points a representative and an orientation of the determinant line of its
operator on the cylinder.

The operator is `d/dt + K`, with `K` the extended Hessian, after time zero.  Before it `K` is moved
to its complex linear part plus the complex structure `J`.  The operator acts on smooth paths that
decay exponentially forward in time, but backward need only grow less than every exponential.  Such
data exist (`MonopoleFloer.IsFloerDatum.nonempty_orientationData`), and the homology does not depend
on them (`MonopoleFloer.nonempty_linearEquiv_of_isCheckHomology`).  With a four-manifold with
boundary `Y` they give an element of the set `Λ` of each irreducible critical point, with which the
differential has the same signs:
`FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isSignOf_iff`.

See more: standard textbooks
Convention: representatives are data; the operator is `d/dt + K`, `K` the extended Hessian, moved before time 0 to the complex linear part of `K` plus the complex structure `J`, on paths decaying forward, subexponential backward; any `q`, meant for tame, non-degenerate `q`; another orientation flips a sign. -/
structure OrientationData [T2Space Y] [CompactSpace Y] where
  /-- The field of the spin-c structure is smooth. -/
  contMDiff_field : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
  /-- The field of the spin-c structure has no zeros. -/
  field_ne_zero : ∀ x, u x ≠ 0
  /-- A critical point for each class. -/
  representative : CriticalClass he u q → BlownUp Y
  /-- The point represents the class. -/
  isRepresentedBy : ∀ a : CriticalClass he u q, a.IsRepresentedBy he u q (representative a)
  /-- An orientation of the determinant line of the operator of the point. -/
  orientation : ∀ a : CriticalClass he u q,
    OperatorOrientation (endOperator he u q (representative a)) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y)

variable [T2Space Y] [CompactSpace Y] {he u q} (d : OrientationData he u q)

/-- A framing that gives the orientation of the class `a`. -/
def OrientationData.framing (a : CriticalClass he u q) : Border (ExtendedPath Y) (ExtendedPath Y) :=
  (d.orientation a).framing

/-- The point represents the class, and the border is a framing of the operator of the point. -/
theorem OrientationData.isOrientation (a : CriticalClass he u q) :
    a.IsRepresentedBy he u q (d.representative a) ∧
      (d.framing a).IsFraming (endOperator he u q (d.representative a)) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) :=
  ⟨d.isRepresentedBy a, (d.orientation a).isFraming_framing⟩

/-- The integer `σ` is the sign of the class `P` of trajectories from `a` to `b` for the borders
that `B` allows: that of a member which starts at the representative of `a`, the orientation of
`b` being carried to its end by a gauge transformation. -/
def OrientationData.IsSignOf
    (B : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop)
    (a b : CriticalClass he u q) (P : Set (ℝ → BlownUp Y)) (σ : ℤ) : Prop :=
  ∃ γ ∈ P, ∃ g ∈ gaugeGroup Y, TendsToPoint e atBot γ (d.representative a) ∧
    TendsToPoint e atTop γ ((d.representative b).gauge (e := e) he u g) ∧
    ∃ β, B γ β ∧ IsTrajectorySign he u q γ β (d.framing a)
      ((d.framing b).transport (gaugePath (e := e) he u g)
        (gaugePath (e := e) he u fun y => (g y)⁻¹)) σ

open Classical in
/-- The sum over the members of `S` of the one integer that `R` relates to each; a member with
none or several counts zero, and so does an infinite `S`. -/
def signedCount {α : Type*} (S : Set α) (R : α → ℤ → Prop) : ℤ :=
  if S.Finite then ∑ᶠ P ∈ S, if h : ∃! σ, R P σ then h.choose else 0 else 0

open Classical in
/-- **The number** `n̄(a, b)`: the signed count of the rigid trajectories inside the boundary from
`a` to `b`, a matrix entry of the differential of the reducible complex. Modulo two it is the number
of these trajectories (`MonopoleFloer.intCast_integralRigidReducible`), and with these signs the
differential of the “to” complex, made of these numbers and of those of `integralRigid`, has square
zero (`MonopoleFloer.isComplex_checkMatrix`). For regular data every trajectory that it counts has
exactly one sign (`MonopoleFloer.existsUnique_isSignOf_of_mem_rigidReducibleTrajectories`), and
other orientations of the same critical points multiply the number by the signs at both ends, as in
the usual complex `⨁ ℤΛ(a)` (`MonopoleFloer.OrientationData.counts_eq_mul`).

See more: kmos-monopoles-lens-space-surgeries p.23 ; kronheimer-mrowka-knots-sutures-excision p.6 ;
Lidman–Manolescu, The equivalence of two Seiberg-Witten Floer homologies, arXiv:1603.00582, Sections
4.6 and 4.7 ; standard
Convention: signed form of the count modulo two, over all `z`; from stable to unstable the outward normal completes the border, times the parity of the start; from unstable to stable it comes last; between unstable classes the sign is reversed; defaults as in `integralRigid`. -/
def integralRigidReducible (a b : CriticalClass he u q) : ℤ :=
  let count := fun B =>
    signedCount (rigidReducibleTrajectories he u q a b) (d.IsSignOf B a b)
  if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then
    borderParity (d.framing a) * count fun γ β => IsRigidBorder he u q γ β ∧ IsCompleted γ β
  else if a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q then
    count (IsNormalBorder he u q)
  else if a ∈ unstableClasses he u q then
    -count fun γ β => IsRigidBorder he u q γ β ∧ β.m = 0
  else count fun γ β => IsRigidBorder he u q γ β ∧ β.m = 0

open Classical in
/-- **The number** `n(a, b)`: the signed count of the rigid trajectories from `a` to `b`, reducible
or not, a matrix entry of the operators that make up the differentials. Modulo two it is the number
of these trajectories (`MonopoleFloer.intCast_integralRigid`), and with these signs the differential has
square zero (`MonopoleFloer.isComplex_checkMatrix`). For an admissible perturbation the rigid
trajectories are finite in number (`Supplements.Monopole.finite_rigidTrajectories`), and every one
that is not boundary obstructed has exactly one sign
(`MonopoleFloer.existsUnique_isSignOf_of_mem_rigidTrajectories`). Other orientations of the same
critical points multiply the number by the signs at both ends, as in the usual complex `⨁ ℤΛ(a)`
(`MonopoleFloer.OrientationData.counts_eq_mul`).

See more: kmos-monopoles-lens-space-surgeries p.22 ; kmos-monopoles-lens-space-surgeries p.23 ;
kronheimer-mrowka-knots-sutures-excision p.6 ; Lidman–Manolescu, The equivalence of two
Seiberg-Witten Floer homologies, arXiv:1603.00582, Sections 4.6 and 4.7 ; standard
Convention: signed form, by orientations of the moduli spaces, of the count modulo two, over all `z`; translation in time orients a trajectory, before its start; boundary obstructed ones are all reducible and count as in `integralRigidReducible`; infinitely many, or one without a unique sign, count zero, which regular data exclude. -/
def integralRigid (a b : CriticalClass he u q) : ℤ :=
  if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then integralRigidReducible d a b
  else signedCount (rigidTrajectories he u q a b)
    (d.IsSignOf (fun γ β => IsRigidBorder he u q γ β ∧ β.m = 0) a b)

variable {p : Y} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ})

open Classical in
/-- **The number** `m̄(a, b)` of the map `U`: the signed count of the reducible trajectories from
`a` to `b` that a generic section of the line bundle of the basepoint cuts out of the reducible
moduli spaces of dimension two. Modulo two it is the number of these trajectories
(`MonopoleFloer.intCast_integralCutReducible`).

See more: kmos-monopoles-lens-space-surgeries p.25 ; kmos-monopoles-lens-space-surgeries p.24 ; kmos-monopoles-lens-space-surgeries p.29 ; standard
Convention: signed form of the count modulo two, over all `z`; from stable to unstable the outward normal completes the border, times minus the parity of the start; from unstable to stable it comes last; defaults as in `integralCut`. -/
def integralCutReducible (a b : CriticalClass he u q) : ℤ :=
  let count := fun B =>
    signedCount (cutReducibleTrajectories he u q σ a b) (d.IsSignOf B a b)
  if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then
    -borderParity (d.framing a) *
      count fun γ β => IsPlaneBorder he u q σ γ β ∧ IsCompleted γ β
  else if a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q then
    count (IsNormalPlaneBorder he u q σ)
  else count fun γ β => IsPlaneBorder he u q σ γ β ∧ β.m = 0

open Classical in
/-- **The number** `m(a, b)` of the map `U`: the signed count of the trajectories from `a` to `b`,
reducible or not, that a generic section of the line bundle of the basepoint cuts out of the moduli
spaces of dimension two.  The map `U` is made of these numbers and of the reducible ones `m̄(a, b)`.
Modulo two it is the number of the source: `MonopoleFloer.intCast_integralCut`.

See more: kmos-monopoles-lens-space-surgeries p.24 ; kmos-monopoles-lens-space-surgeries p.29 ; standard
Convention: signed form of the count modulo two, over all `z`; a zero is positive for the orientation of the section's values; boundary obstructed trajectories are all reducible and count as in `integralCutReducible`; infinitely many, or one without a unique sign, count zero. -/
def integralCut (a b : CriticalClass he u q) : ℤ :=
  if a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q then integralCutReducible d σ a b
  else signedCount (cutTrajectories he u q σ a b)
    (d.IsSignOf (fun γ β => IsPlaneBorder he u q σ γ β ∧ β.m = 0) a b)

end Signs

variable [T2Space Y] [CompactSpace Y]

/-- The module `V` over `R[U]` is the *“to” monopole Floer homology* of the closed connected
oriented three-manifold `(Y, o)` in the spin-c structure `s` with coefficients in the commutative
ring `R`: for some data, orientations, basepoint and generic section, it is isomorphic to the
homology of the complex spanned by the irreducible and the boundary stable classes, with the
differential of the signed counts of rigid trajectories, taken in `R`, and with `U` acting by the
map of the signed counts at the zeros of the section.  The field with two elements, where the signs
play no part, gives the group of the source (`Supplements.Monopole.isCheckHomology_zmodTwo_iff`),
and `R = ℤ` the integral homology.  All data, basepoints and sections of one spin-c structure give
isomorphic modules, over every ring: `MonopoleFloer.nonempty_linearEquiv_of_isCheckHomology`.
Spin-c structures are classes of vector fields without zeros; these are the isomorphism classes of
Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`.

Convention: ungraded; any commutative ring, with signs of coherent orientations, where the source has two elements; a relation, since independence of the data is a theorem; finite sums of generators, as the grading is bounded below where there are infinitely many. 

If the first Chern class of the spin-c structure is torsion, the homology has a grading by the
integers that is bounded below and lowered by `U`, so it needs no completion:
`MonopoleFloer.IsCheckHomology.exists_isInternal`.

See more: kmos-monopoles-lens-space-surgeries p.24 ; kmos-monopoles-lens-space-surgeries p.29 ; kronheimer-mrowka-knots-sutures-excision p.2 -/
def IsCheckHomology {R : Type*} [CommRing R] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (V : ModuleCat.{w} R[X]) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ConnectedSpace Y ∧ ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y),
    IsFloerDatum o s he u q ∧ ∃ (d : OrientationData he u q) (p : Y)
      (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}),
      let n := fun a b => (integralRigid d a b : R)
      let nb := fun a b => (integralRigidReducible d a b : R)
      let m := fun a b => (integralCut d σ a b : R)
      let mb := fun a b => (integralCutReducible d σ a b : R)
      Nonempty (matrixModuleHomology
          (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) n nb)
          (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) n nb m mb) ≃ₗ[R[X]] V)

/-- The `R`-module `V` is the *“from” monopole Floer cohomology* of the closed connected oriented
three-manifold `(Y, o)` in the spin-c structure `s` with coefficients in the commutative ring `R`:
for some data and orientations it is isomorphic to the homology of the transpose of the “from”
differential of the signed counts, taken in `R`, on the space spanned by the irreducible and the
boundary unstable classes.  This is the cohomology of the “from” complex, the homology of the sum of
the duals of its degrees: `MonopoleFloer.isHatCohomology_iff_dualCohomology`.  The field with two
elements, where the signs play no part, gives the group of the source
(`Supplements.Monopole.isHatCohomology_zmodTwo_iff`), and `R = ℤ` the integral cohomology.  All
data give isomorphic modules (`MonopoleFloer.nonempty_linearEquiv_of_isHatCohomology`).

See more: kmos-monopoles-lens-space-surgeries p.33 ; kmos-monopoles-lens-space-surgeries p.24 ; kronheimer-mrowka-knots-sutures-excision p.2
Convention: ungraded, without `U`; any commutative ring, with signs of coherent orientations, where the source has two elements; a relation, since independence of the data is a theorem; finitely supported cochains, the sum of the duals of the degrees, which have finitely many generators. -/
def IsHatCohomology {R : Type*} [CommRing R] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (V : ModuleCat.{w} R) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ConnectedSpace Y ∧ ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y),
    IsFloerDatum o s he u q ∧ ∃ d : OrientationData he u q,
      let k := hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q) (fun a b => (integralRigid d a b : R))
        (fun a b => (integralRigidReducible d a b : R))
      Nonempty (matrixHomology (fun x y => k y x) ≃ₗ[R] V)

end MonopoleFloer
