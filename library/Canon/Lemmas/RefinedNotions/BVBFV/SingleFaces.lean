/-
The face of one graph at a collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Vanishing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces

/-!
# Single faces in the interior

The face of a graph at a collapse in the interior is a combination of the fibre integrals of the
cluster with the joins of the graph inside it.  So it vanishes if these do.

* `RefinedNotions.interiorClusterFace_eq_zero`: the face at one configuration.
* `RefinedNotions.graphFaceValue_eq_zero_of_innerJoins`: **the face of a graph.**
* `RefinedNotions.graphFaceValue_eq_zero_of_fibres`: the faces of three and more vertices.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace RefinedNotions

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K : ℕ} {l : List (G.variables ι).Point} {τ : Fin K → V.Monomial}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- The face of a graph at one configuration vanishes if the fibre integrals of its joins inside
the cluster do. -/
theorem interiorClusterFace_eq_zero (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) {j o : ℕ} (e : Fin (j + 2) ⊕ Fin o ≃ Fin K)
    {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N}
    (hzero : ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      hiddenFaceIntegral V G (fun i => τ (e (Sum.inl i))) (innerJoins e Γ) (x' 0) v = 0)
    (hx : Injective x') (hy : Injective y) (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (v : Fin ((o + 1) * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n (o + 1) (boundaryCount G l)) :
    interiorClusterFace e P.orientation (valueList G (graphPointFactors Γ)) x' y v = 0 := by
  classical
  let s := Fintype.equivFin {g // innerJoins e Γ g = none}
  obtain ⟨q, coef, hc⟩ := exists_isFaceCoefficient j
    (outerForms (fun i => (s.symm i).1.field) (outerJoins e s Γ) x' y) v
  have h := graphSign_mul_interiorClusterFace_glue e hG s (isJoining_innerJoins e hΓ)
    (fun g => by simp) (isOuterGraph_outerJoins e s hΓ rfl) hx hy hint v (fun L => rfl) hc
  rw [glueGraph_outerJoins e s hΓ rfl] at h
  simpa [hzero, signValue] using h

/-- **The face of a graph at a collapse in the interior vanishes** if the fibre integrals of its
joins inside the cluster do, at every interior point. -/
theorem graphFaceValue_eq_zero_of_innerJoins (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) (T : InteriorStratum K)
    (hzero : ∀ x : P.M, (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceIntegral V G
        (fun i => τ (T.points (Sum.inl i))) (innerJoins T.points Γ) x v = 0) :
    graphFaceValue Γ (Sum.inr T) = 0 := by
  rw [graphFaceValue, stratumFace, (configurationIntegral_congr (F' := fun _ _ _ => (0 : ℂ))
    fun x y hx hy hint w => by
      rw [interiorClusterFace_eq_zero hG hΓ T.points (hzero _ (hint 0)) hx hy
        hint w, Complex.ofReal_zero, mul_zero]).2]
  simp [configurationIntegral, configurationIntegrand]

/-- If the integrals over the fibres of three and more vertices vanish, so do the faces of every
graph where three and more vertices collapse. -/
theorem graphFaceValue_eq_zero_of_fibres (hG : IsStokesGaugeData P G)
    (h : QuantisationTheory.BVBFV.FibresVanishBeyondTwo V G) (hΓ : IsGraph V G τ l Γ)
    (T : InteriorStratum K) (hT : 2 < T.1.card) : graphFaceValue Γ (Sum.inr T) = 0 := by
  have h' : ∀ i, 1 ≤ i → ∀ x : P.M, (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (τ : Fin (i + 2) → V.Monomial) Q, IsJoining V G τ ([] : List (G.variables ι).Point) Q →
        ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          hiddenFaceIntegral V G τ Q x v = 0 := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact h j
  exact graphFaceValue_eq_zero_of_innerJoins hG hΓ T fun x hx =>
    h' _ (by omega) x hx _ _ (isJoining_innerJoins T.points hΓ)

end RefinedNotions
