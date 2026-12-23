/-
Monopole Floer cohomology is the cohomology of the dual of the “from” complex.
-/
import Canon.Lemmas.MonopoleFloer.DualComplex

/-!
# Monopole Floer cohomology and the dual complex

The source takes the cochain complex of the “from” complex and calls its cohomology the monopole
Floer cohomology.  The cochains are the sum of the duals of the parts of one degree.  The library
takes the homology of the transposed differential on the finite sums of generators.  Both agree.

## Main definitions

* `MonopoleFloer.fromMatrix`: the matrix of the “from” differential.

## Main results

* `MonopoleFloer.isHatCohomology_iff_dualCohomology`: this theorem.
-/

open Manifold
open scoped ContDiff Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The matrix of the “from” differential with coefficients in the ring `R`, on the irreducible and
the boundary unstable classes: its entries are made of the signed counts of trajectories. -/
abbrev fromMatrix (R : Type*) [CommRing R] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (d : OrientationData he u q)
    (x y : ↥(irreducibleClasses he u q ∪ unstableClasses he u q)) : R :=
  hatMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
    (fun a b => (integralRigid d a b : R)) (fun a b => (integralRigidReducible d a b : R)) x y

/-- **Monopole Floer cohomology is the cohomology of the dual complex.**  A module is the “from”
monopole Floer cohomology exactly if, for some data and orientations, it is the cohomology of the
cochain complex of the “from” complex.  The generators of the complex have degrees, integers modulo
an even number, finitely many generators have the same degree, and the differential lowers the
degree by one; the cochains are the sum of the duals of the parts of one degree. -/
theorem isHatCohomology_iff_dualCohomology [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {R : Type*} [CommRing R] {V : ModuleCat.{0} R} :
    IsHatCohomology o s V ↔
      ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
        (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (d : OrientationData he u q)
        (N : ℕ) (deg : ↥(irreducibleClasses he u q ∪ unstableClasses he u q) → ZMod N),
        IsFloerDatum o s he u q ∧ Even N ∧ (∀ n, {x | deg x = n}.Finite) ∧
        (∀ x y, fromMatrix R d x y ≠ 0 → deg y = deg x - 1) ∧
        Nonempty (dualCohomology R deg (matrixEndomorphism (fromMatrix R d)) ≃ₗ[R] V) := by
  borelize Y
  constructor
  · rintro ⟨-, e, he, u, q, h, d, ⟨f⟩⟩
    obtain ⟨N, deg, hN, hk, hf, ⟨g⟩⟩ := exists_degree_equiv_dualCohomology h d R
    exact ⟨e, he, u, q, d, N, deg, h, hN, hf, hk, ⟨g.symm.trans f⟩⟩
  · rintro ⟨e, he, u, q, d, N, deg, h, -, hf, hk, ⟨f⟩⟩
    obtain ⟨g⟩ := nonempty_matrixHomology_equiv_dualCohomology hf
      (fun x => (hf _).subset fun y => hk x y) fun y => (hf (deg y + 1)).subset fun x hx =>
        (eq_sub_iff_add_eq.1 (hk x y hx)).symm
    exact ⟨inferInstance, e, he, u, q, h, d, ⟨g.trans f⟩⟩

end MonopoleFloer

end
