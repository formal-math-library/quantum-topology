/-
The exceptional solutions along a regular contraction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyBalance

/-!
# The exceptional solutions of a contraction

Along a contraction the parameter is one more unknown.  The contraction is regular when, at the
parameters where it moves, the equation linearised in the parameter and the path is onto at every
solution between critical points that is irreducible at some time.  The solutions between classes
for which this linearisation is injective are the exceptional ones; their counts are the chain
homotopy.

## Main results

* `FarTopology.InstantonClosed.exists_onto_contraction_one`: at the end of the contraction
  regularity is admissibility.
* `FarTopology.InstantonClosed.exists_homotopy_of_exceptional`: the chain homotopy by the counts
  of the exceptional solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M]

variable (e) in
/-- The linearisation at the parameter `r` and the path `A` in both of them, applied to `τ` and
`u`: the linearised operator less `τ` times the derivative of the field in the parameter. -/
def parametrisedLinearization (F : ℝ → ℝ → OrientedFrame o) (G : ℝ → ℝ → Form M → Form M) (r : ℝ)
    (A : ℝ → Form M) (τ : ℝ) (u : PairPath M) : PairPath M :=
  fun t => pathLinearization e (F r) (G r) A u t -
    τ • ((0, fun a x => deriv (fun s => pathField e (F s) (G s) t (A t) a x) r) : Pair M)

omit [MeasurableSpace M] [BorelSpace M] in
/-- With no step in the parameter the linearisation is that of the path. -/
theorem parametrisedLinearization_zero (F : ℝ → ℝ → OrientedFrame o)
    (G : ℝ → ℝ → Form M → Form M) (r : ℝ) (A : ℝ → Form M) (u : PairPath M) :
    parametrisedLinearization e F G r A 0 u = pathLinearization e (F r) (G r) A u := by
  funext t
  simp [parametrisedLinearization]

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element} (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (T : ℝ)
  (c : ℝ → ℝ → ℕ → ℝ) (F : ℝ → ℝ → OrientedFrame o)

/-- The solution with its parameter is transversely cut out along the contraction: every decaying
family of 1-forms is the 1-form part of the linearisation in the parameter and the path. -/
def IsRegularPair (p : ℝ × (ℝ → Form M)) : Prop :=
  ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
    (parametrisedLinearization e F (contractionGradient H K T c) p.1 p.2 τ u t).2 = (w t).2

/-- The contraction is regular: at the parameters where it moves, between `1/4` and `3/4`, every
solution between critical points that is irreducible at some time is transversely cut out with its
parameter.
Nothing is asked of the reducible solutions, as the trivial one, whose field does not move with
the parameter, can lose regularity along a contraction. -/
def IsRegularContraction : Prop :=
  ∀ r ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P π,
    ∀ A, IsPathSolution e (F r) (contractionGradient H K T c r) α β A →
      (∃ t, IsIrreducible (F r t) (A t)) → IsRegularPair H K T c F (r, A)

/-- The exceptional solutions from the representative of `a` to a connection of the class `b`:
those inside the interval of the parameter whose linearisation in the parameter and the path is
injective, each with its parameter. -/
def exceptionalSolutions (d : OrientationData P π) (a b : IrreducibleCriticalClass P π) :
    Set (ℝ × (ℝ → Form M)) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ g ∈ gaugeGroup M,
    IsPathSolution e (F p.1) (contractionGradient H K T c p.1) (d.rep a)
        (gaugeTransform e g (d.rep b)) p.2 ∧
      ∀ τ, ∀ u ∈ sections e,
        parametrisedLinearization e F (contractionGradient H K T c) p.1 p.2 τ u = 0 →
          τ = 0 ∧ u = 0}

variable {H K T c F}

/-- An exceptional solution has no kernel in the path alone. -/
theorem eq_zero_of_mem_exceptionalSolutions {d : OrientationData P π}
    {a b : IrreducibleCriticalClass P π} {p : ℝ × (ℝ → Form M)}
    (hp : p ∈ exceptionalSolutions H K T c F d a b) {u : PairPath M} (hu : u ∈ sections e)
    (h : pathLinearization e (F p.1) (contractionGradient H K T c p.1) p.2 u = 0) : u = 0 := by
  obtain ⟨-, g, -, -, hinj⟩ := hp
  exact (hinj 0 u hu ((parametrisedLinearization_zero _ _ _ _ _).trans h)).2

/-- **At the end of the contraction regularity is admissibility.** -/
theorem exists_onto_contraction_one (hπ : IsAdmissible P π) (hF : ∀ t, F 1 t = e) (hc : c 1 = 0)
    {α β : Form M} (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π) {A : ℝ → Form M}
    (hA : IsPathSolution e (F 1) (contractionGradient H K T c 1) α β A) {w : PairPath M}
    (hw : w ∈ sections e) :
    ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e F (contractionGradient H K T c) 1 A 0 u t).2 = (w t).2 := by
  obtain ⟨u, hu, h⟩ :=
    hπ.2.2 α hα β hβ A ((isPathSolution_contraction_one H K hF hc α β A).1 hA) w hw
  exact ⟨u, hu, fun t => by
    rw [parametrisedLinearization_zero, pathLinearization_contraction_one H K hF hc]
    exact h t⟩

/-- **The counts of exceptional solutions are a chain homotopy**: if they are finitely many and
for each two classes an oriented one-manifold has as ends the composite pairs, the constant
solution and the exceptional solutions broken against trajectories, with the signs, the composite
of the continuation maps is homotopic to the identity. -/
theorem exists_homotopy_of_exceptional [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')] (d : OrientationData P π)
    (d' : OrientationData P' π')
    (hA : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hA' : ∀ b z, (Prod.fst '' K.indexZeroSolutions d' d b z).Finite)
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (hW : ∀ a b, (exceptionalSolutions H K T c F d a b).Finite)
    (t : IrreducibleCriticalClass P π → IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ)
    (t' : IrreducibleCriticalClass P' π' → IrreducibleCriticalClass P π → (ℝ → Form M) → ℤ)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ)
    (ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A)
    (ht' : ∀ b z, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b z,
      K.IsSolutionSign d' d b z A (t' b z A) ∧
        ∀ σ, K.IsSolutionSign d' d b z A σ → σ = t' b z A)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (hmod : ∀ a z, ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (ι : Type)
      (φ : ι → OpenPartialHomeomorph X ℝ)
      (f : pairsOver (fun b => Prod.fst '' H.indexZeroSolutions d d' a b)
          (fun b => Prod.fst '' K.indexZeroSolutions d' d b z) ⊕ {_u : Unit // a = z} ⊕
          (Σ b, exceptionalSolutions H K T c F d a b × trajectoryOrbits d b z) ⊕
          (Σ b, trajectoryOrbits d a b × exceptionalSolutions H K T c F d b z) → ℝ → X)
      (σ : _ → ℤ) (ε : ℤ), IsOrientedAtlas φ ∧ IsEndSystem φ f σ ∧ IsUnit ε ∧
        (∀ p, σ (.inl p) = ε * (t a p.1.1 p.1.2.1 * t' p.1.1 z p.1.2.2)) ∧
        (∀ u, σ (.inr (.inl u)) = -(ε * 1)) ∧
        (∀ b p q, σ (.inr (.inr (.inl ⟨b, p, q⟩))) = -(ε * (w a b p.1 * s b z q.1))) ∧
        ∀ b p q, σ (.inr (.inr (.inr ⟨b, p, q⟩))) = -(ε * (s a b p.1 * w b z q.1))) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d := by
  classical
  let i : ∀ a b, Fintype (exceptionalSolutions H K T c F d a b) := fun a b => (hW a b).fintype
  exact @exists_homotopy_of_moduli M _ _ _ o e e' _ _ P π P' π' _ _ H K d d' hA hA' hO t t' s ht
    ht' hs (fun a b => exceptionalSolutions H K T c F d a b) i (fun a b p => w a b p.1) hmod

end FarTopology.InstantonClosed
