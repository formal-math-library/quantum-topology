/-
A continuation map commutes with the differentials when the broken solutions cancel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MatrixCount

/-!
# Continuation maps are chain maps

The solutions of index one of a regular homotopy from a class `a` to a class `c` break at their
ends into a trajectory followed by a solution of index zero, or a solution followed by a
trajectory.  When these broken solutions are finitely many, each with one sign, and their signs
balance, the continuation map commutes with the differentials.

## Main results

* `FarTopology.InstantonClosed.continuationMap_comp_differential`.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (d : OrientationData P π) (d' : OrientationData P' π')

/-- A trajectory of index one from the class `a` followed by a solution of index zero to the
class `c`. -/
def brokenBefore (a : IrreducibleCriticalClass P π) (c : IrreducibleCriticalClass P' π') :
    Set (IrreducibleCriticalClass P π × Set (ℝ → Form M) × (ℝ → Form M)) :=
  pairsOver (fun b => trajectoryOrbits d a b)
    fun b => Prod.fst '' H.indexZeroSolutions d d' b c

/-- A solution of index zero from the class `a` followed by a trajectory of index one to the
class `c`. -/
def brokenAfter (a : IrreducibleCriticalClass P π) (c : IrreducibleCriticalClass P' π') :
    Set (IrreducibleCriticalClass P' π' × (ℝ → Form M) × Set (ℝ → Form M)) :=
  pairsOver (fun b => Prod.fst '' H.indexZeroSolutions d d' a b)
    fun b => trajectoryOrbits d' b c

/-- The finitely many trajectories and solutions of index zero give finitely many broken solutions
at the source. -/
theorem finite_brokenBefore [Finite (IrreducibleCriticalClass P π)]
    {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
    (hO : ∀ b, (trajectoryOrbits d a b).Finite)
    (hA : ∀ b, (Prod.fst '' H.indexZeroSolutions d d' b c).Finite) :
    (brokenBefore H d d' a c).Finite :=
  finite_pairsOver hO hA

/-- The finitely many solutions of index zero and trajectories give finitely many broken solutions
at the target. -/
theorem finite_brokenAfter [Finite (IrreducibleCriticalClass P' π')]
    {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
    (hA : ∀ b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hO : ∀ b, (trajectoryOrbits d' b c).Finite) : (brokenAfter H d d' a c).Finite :=
  finite_pairsOver hA hO

/-- **A continuation map is a chain map** if the classes are finitely many, the trajectories of
index one and the solutions of index zero are finitely many between any two classes, each with
one sign, and the signed broken solutions from `a` to `c` balance. -/
theorem continuationMap_comp_differential [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')]
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (hO' : ∀ a b, (trajectoryOrbits d' a b).Finite)
    (hA : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (s' : IrreducibleCriticalClass P' π' → IrreducibleCriticalClass P' π' → Set (ℝ → Form M) → ℤ)
    (t : IrreducibleCriticalClass P π → IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (hs' : ∀ a b, ∀ O ∈ trajectoryOrbits d' a b,
      IsOrbitSign d' a b O (s' a b O) ∧ ∀ σ, IsOrbitSign d' a b O σ → σ = s' a b O)
    (ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A)
    (hbal : ∀ a c,
      ∑ p ∈ (finite_brokenBefore H d d' (hO a) fun b => hA b c).toFinset,
          s a p.1 p.2.1 * t p.1 c p.2.2 =
        ∑ p ∈ (finite_brokenAfter H d d' (hA a) fun b => hO' b c).toFinset,
          t a p.1 p.2.1 * s' p.1 c p.2.2) :
    H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d' := by
  rw [differential, differential, Homotopy.continuationMap, matrixMap_comp, matrixMap_comp]
  congr 1
  funext a c
  simp only [count]
  rw [finsum_signedSum_mul_eq (hO a) (fun b => hA b c) (hs a) fun b => ht b c,
    finsum_signedSum_mul_eq (hA a) (fun b => hO' b c) (ht a) fun b => hs' b c]
  exact hbal a c

end FarTopology.InstantonClosed

end
