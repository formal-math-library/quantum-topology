/-
The count of the rigid solutions of a path of frames and gradients, and its change along a segment.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyBalance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign

/-!
# Counts of rigid solutions

A path of frames and a path of gradients, both at rest at early and late times at the data of a
perturbation, have rigid solutions between the representatives of two classes.  Each is signed by
the sign of its path of operators for a framing without unknowns and equations, and the signed
counts are the matrix of a map of the complex.  A one-manifold whose ends are the rigid solutions
of two such data and exceptional solutions broken against trajectories makes the two maps
homotopic.

* `FarTopology.InstantonClosed.rigidSolutions`, `FarTopology.InstantonClosed.IsRigidSign`: the
  counted set and the sign.
* `FarTopology.InstantonClosed.rigidMap`: the map of the complex.
* `FarTopology.InstantonClosed.exists_homotopy_rigidMap`: the homotopy along a segment.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- The solutions of a path of frames and a path of gradients from the representative of `a` to a
connection of the class `b` whose linearisation has no kernel. -/
def rigidSolutions (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (d : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) : Set (ℝ → Form M) :=
  {A | ∃ g ∈ gaugeGroup M,
    IsPathSolution e F G (d.rep a) (gaugeTransform e g (d.rep b)) A ∧
      ∀ u ∈ sections e, pathLinearization e F G A u = 0 → u = 0}

/-- The sign of a rigid solution: that of its path of operators for a framing without unknowns and
equations. -/
def IsRigidSign (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (d : OrientationData P π)
    (a b : IrreducibleCriticalClass P π) (A : ℝ → Form M) (σ : ℤ) : Prop :=
  A ∈ rigidSolutions F G d a b ∧ ∃ g ∈ gaugeGroup M,
    IsPathSolution e F G (d.rep a) (gaugeTransform e g (d.rep b)) A ∧
      ∃ bA : Border (PairPath M) (PairPath M), bA.m = 0 ∧ bA.n = 0 ∧
        IsPathFraming e (fun t => pathOperatorAt e F G t (A t)) bA ∧
        IsPathSign e (fun t => pathOperatorAt e F G t (A t)) bA (d.framing a)
          ((d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) σ

/-- The map of the complex by the signed counts of the rigid solutions. -/
def rigidMap (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (d : OrientationData P π) :
    (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ) :=
  matrixMap fun a b => signedSum (rigidSolutions F G d a b) (IsRigidSign F G d a b)

/-- **The homotopy along a segment.**  If for all classes `a`, `c` an oriented one-manifold has as
ends the rigid solutions of two data and exceptional solutions broken against trajectories, with
the signs, the two maps are homotopic. -/
theorem exists_homotopy_rigidMap [CompactSpace M] [Finite (IrreducibleCriticalClass P π)]
    (F₀ F₁ : ℝ → OrientedFrame o) (G₀ G₁ : ℝ → Form M → Form M) (d : OrientationData P π)
    (h₀ : ∀ a b, (rigidSolutions F₀ G₀ d a b).Finite)
    (h₁ : ∀ a b, (rigidSolutions F₁ G₁ d a b).Finite)
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (t₀ t₁ : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → (ℝ → Form M) → ℤ)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (ht₀ : ∀ a b, ∀ A ∈ rigidSolutions F₀ G₀ d a b,
      IsRigidSign F₀ G₀ d a b A (t₀ a b A) ∧
        ∀ σ, IsRigidSign F₀ G₀ d a b A σ → σ = t₀ a b A)
    (ht₁ : ∀ a b, ∀ A ∈ rigidSolutions F₁ G₁ d a b,
      IsRigidSign F₁ G₁ d a b A (t₁ a b A) ∧
        ∀ σ, IsRigidSign F₁ G₁ d a b A σ → σ = t₁ a b A)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (W : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Type)
    [∀ a b, Fintype (W a b)] (w : ∀ a b, W a b → ℤ)
    (hmod : ∀ a c, ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (ι : Type)
      (φ : ι → OpenPartialHomeomorph X ℝ)
      (f : rigidSolutions F₀ G₀ d a c ⊕ rigidSolutions F₁ G₁ d a c ⊕
          (Σ b, W a b × trajectoryOrbits d b c) ⊕ (Σ b, trajectoryOrbits d a b × W b c) →
        ℝ → X)
      (σ : _ → ℤ) (ε : ℤ), IsOrientedAtlas φ ∧ IsEndSystem φ f σ ∧ IsUnit ε ∧
        (∀ A, σ (.inl A) = ε * t₀ a c A.1) ∧
        (∀ A, σ (.inr (.inl A)) = -(ε * t₁ a c A.1)) ∧
        (∀ b p q, σ (.inr (.inr (.inl ⟨b, p, q⟩))) = -(ε * (w a b p * s b c q.1))) ∧
        ∀ b p q, σ (.inr (.inr (.inr ⟨b, p, q⟩))) = -(ε * (s a b p.1 * w b c q))) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      rigidMap F₀ G₀ d - rigidMap F₁ G₁ d = differential d ∘ₗ k + k ∘ₗ differential d := by
  classical
  have := Fintype.ofFinite (IrreducibleCriticalClass P π)
  refine ⟨matrixMap fun a b => ∑ x, w a b x, ?_⟩
  rw [rigidMap, rigidMap, differential, matrixMap_comp, matrixMap_comp, matrixMap_sub,
    matrixMap_add]
  refine congrArg matrixMap (funext fun a => funext fun c => ?_)
  obtain ⟨X, _, _, ι, φ, f, σ, ε, hφ, hf, hε, e₁, e₂, e₃, e₄⟩ := hmod a c
  let i₀ := (h₀ a c).fintype
  let i₁ := (h₁ a c).fintype
  let iO : ∀ a b, Fintype (trajectoryOrbits d a b) := fun a b => (hO a b).fintype
  have h := sub_eq_of_endSign hφ hf hε e₁ e₂ e₃ e₄
  have hcount : ∀ a b, count d a b = ∑ O : trajectoryOrbits d a b, s a b O.1 := fun a b => by
    rw [count, signedSum_eq_finsum (hs a b), finsum_mem_eq_finite_toFinset_sum _ (hO a b)]
    exact Finset.sum_subtype _ (fun O => (hO a b).mem_toFinset) fun O => s a b O
  simp only [← hcount] at h
  rw [signedSum_eq_finsum (ht₀ a c), signedSum_eq_finsum (ht₁ a c),
    finsum_mem_eq_finite_toFinset_sum _ (h₀ a c), finsum_mem_eq_finite_toFinset_sum _ (h₁ a c),
    Finset.sum_subtype _ (fun A => (h₀ a c).mem_toFinset) (t₀ a c),
    Finset.sum_subtype _ (fun A => (h₁ a c).mem_toFinset) (t₁ a c),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact h

end FarTopology.InstantonClosed

end
