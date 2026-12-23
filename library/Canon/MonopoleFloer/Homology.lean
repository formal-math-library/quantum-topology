/-
Monopole Floer groups of a spin-c structure over the field with two elements: the “to” homology
as a module over the polynomial ring and the “from” cohomology.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Manifold.Orientation
import Canon.MonopoleFloer.Count
import Canon.MonopoleFloer.FloerComplex
import Canon.MonopoleFloer.Perturbation

/-!
# Monopole Floer groups over the field with two elements

The monopole Floer groups of a closed connected oriented three-manifold in a spin-c structure are
computed from data: a metric, here given by a positive orthonormal frame, a smooth field of the class
of the structure, and a tame regular perturbation.  The groups are given as relations between the
manifold and a module.  That all data give isomorphic modules is a theorem, which the definitions
do not use.

## Main definitions

* `MonopoleFloer.IsFloerDatum o s he u q`: the frame, the field and the perturbation are data for
  the groups of the structure `s` of the oriented manifold.
* `MonopoleFloer.IsCheckHomologyModTwo o s V`: `V` is the “to” homology, a module over `F₂[U]`.
* `MonopoleFloer.IsHatCohomologyModTwo o s V`: `V` is the “from” cohomology.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MeasureTheory

universe w

noncomputable section

namespace MonopoleFloer

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The frame `e`, the field `u` and the perturbation `q` are *data for the monopole Floer groups*
of the oriented manifold `(Y, o)` in the spin-c structure `s`: the frame is positive, standing for
the metric in which it is orthonormal, `u` is smooth of class `s`, and `q` is tame and regular. -/
def IsFloerDatum [MeasurableSpace Y] [BorelSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) : Prop :=
  (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    (∃ hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u,
      Manifold.VectorFieldClass.mk u hu = s) ∧
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    IsTame he u q ∧ IsAdmissiblePerturbation he u q

/-- The module `V` over `F₂[U]` is the *“to” monopole Floer homology* of the closed connected
oriented three-manifold `(Y, o)` in the spin-c structure `s` over the field with two elements: for
some data, basepoint and generic section, it is isomorphic to the homology of the complex spanned by
the irreducible and the boundary stable classes, with the differential of the counts modulo two
of rigid trajectories and with `U` acting by the map of the counts at the zeros of the section. All
data, basepoints and sections of one spin-c structure give isomorphic modules:
`Supplements.Monopole.nonempty_linearEquiv_of_isCheckHomologyModTwo`. As a group it is the
homology of the “to” complex, into which no section enters:
`MonopoleFloer.IsCheckHomologyModTwo.nonempty_addEquiv_matrixHomology`. Spin-c structures are
classes of vector fields without zeros; these are the isomorphism classes of Hermitian rank two
bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`. For a ball to which
all trajectories restrict, a generic section over it, as in the source, gives the same module:
`MonopoleFloer.IsFloerDatum.isCheckHomologyModTwo_iff_of_isGenericOver`.

Convention: a relation, since independence of the data is a theorem; finite sums of generators, as the grading is bounded below where there are infinitely many; `U` comes from a section over the time-zero slice at the basepoint instead of a ball about a point of the cylinder. 

See more: kmos-monopoles-lens-space-surgeries p.24 ; kmos-monopoles-lens-space-surgeries p.29 -/
def IsCheckHomologyModTwo (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (V : ModuleCat.{w} (ZMod 2)[X]) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ConnectedSpace Y ∧ ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y),
    IsFloerDatum o s he u q ∧ ∃ (p : Y) (σ : BlownUp Y → ℂ), IsGenericSection he u q p σ ∧
      let n := fun a b => parity (rigidTrajectories he u q a b)
      let nb := fun a b => parity (rigidReducibleTrajectories he u q a b)
      let m := fun a b => parity (cutTrajectories he u q σ a b)
      let mb := fun a b => parity (cutReducibleTrajectories he u q σ a b)
      Nonempty (matrixModuleHomology
          (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) n nb)
          (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) n nb m mb) ≃ₗ[(ZMod 2)[X]] V)

/-- The vector space `V` is the *“from” monopole Floer cohomology* of the closed connected oriented
three-manifold `(Y, o)` in the spin-c structure `s` over the field with two elements: for some
data it is isomorphic to the homology of the transpose of the “from” differential of the counts
modulo two of rigid trajectories, on the space spanned by the irreducible and the boundary
unstable classes. For every datum it is the homology of the “from” complex itself:
`MonopoleFloer.IsFloerDatum.isHatCohomologyModTwo_iff`. All data of one spin-c structure give the
same space: `Supplements.Monopole.nonempty_linearEquiv_of_isHatCohomologyModTwo`. For the
three-sphere the space has countably infinite dimension:
`MonopoleFloer.isHatCohomologyModTwo_sphere`.

See more: kmos-monopoles-lens-space-surgeries p.24
Convention: a relation, since independence of the data is a theorem; the cohomology of the source's complex `(Ĉ, ∂̂)`, that is of its dual; cochains are finitely supported functions on the generators, the sum over the degrees of the duals, as each degree has finitely many. -/
def IsHatCohomologyModTwo (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (V : ModuleCat.{w} (ZMod 2)) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ConnectedSpace Y ∧ ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y),
    IsFloerDatum o s he u q ∧
      let k := hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
        (fun a b => parity (rigidReducibleTrajectories he u q a b))
      Nonempty (matrixHomology (fun x y => k y x) ≃ₗ[ZMod 2] V)

end MonopoleFloer
