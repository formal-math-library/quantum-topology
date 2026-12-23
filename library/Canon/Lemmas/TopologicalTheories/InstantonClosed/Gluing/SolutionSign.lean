/-
Solutions of index zero and trajectories modulo translation have exactly one sign.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectorySign

/-!
# One sign for each rigid solution

A solution of index zero of the equation of interpolating data, and an unparametrised trajectory
of index one, have exactly one sign when their switch squares are framed, auxiliary borders exist
and glue, and all auxiliary borders give one orientation at the two ends.  These signs are what
the differential and the continuation maps count.

* `FarTopology.InstantonClosed.existsUnique_isSolutionSign`.
* `FarTopology.InstantonClosed.existsUnique_isOrbitSign_of_switch`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The auxiliary borders of a solution of index zero: a framing of its linearised operator
without unknowns and equations, and a complex framing. -/
def IsSolutionPair (H : Homotopy P π P' π') (bA c : Border (PairPath M) (PairPath M))
    (A : ℝ → Form M) : Prop :=
  bA.m = 0 ∧ bA.n = 0 ∧
    bA.IsFraming (H.linearizedOperator A) (orientationSections e) (orientationSections e)
      (evalForms M) ∧
    c.IsComplexFraming (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1)
      (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
      (orientationSections e) (evalForms M)

/-- **A solution of index zero has exactly one sign**, when its switch square is framed,
auxiliary borders exist and glue, and all of them give one orientation at the two ends. -/
theorem existsUnique_isSolutionSign (H : Homotopy P π P' π') (d : OrientationData P π)
    (d' : OrientationData P' π') {a : IrreducibleCriticalClass P π}
    {b : IrreducibleCriticalClass P' π'} {A : ℝ → Form M} {g : M → ℍ[ℝ]}
    (hA : (A, g) ∈ H.indexZeroSolutions d d' a b)
    (hL : IsLocallyFramed e fun t => H.operatorAt t (A t))
    (haux : ∃ bA c, IsSolutionPair H bA c A)
    (hglue : ∀ bA c, IsSolutionPair H bA c A → ∃ R,
      IsGluedFraming e (fun t => H.operatorAt t (A t)) bA (d.framing a) (switchEarly R) ∧
        IsGluedFraming e (fun t => H.operatorAt t (A t)) c
          ((d'.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) (switchLate R))
    (hrel : ∀ bA c bA' c', IsSolutionPair H bA c A → IsSolutionPair H bA' c' A →
      ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => H.operatorAt t (A t)) (T, -T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder bA' (d.framing a) (T, -T)) (gluedBorder bA (d.framing a) (T, -T)) = 1 ∧
          relSign (switchOperator (fun t => H.operatorAt t (A t)) (-T, T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder c ((d'.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) (-T, T))
            (gluedBorder c' ((d'.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) (-T, T)) = 1) :
    ∃! σ, H.IsSolutionSign d d' a b A σ := by
  obtain ⟨bA, c, hpair⟩ := haux
  obtain ⟨R, hE, hT⟩ := hglue bA c hpair
  obtain ⟨s, -, hs⟩ := exists_transportSign_switchTime hL hE hT
  obtain ⟨hm, hn, hb, hc⟩ := hpair
  have hex : H.IsSolutionSign d d' a b A s := by
    refine ⟨g, hA, bA, c, hm, hn, hb, hc, R / 2, fun T hT' => ?_⟩
    have k := hs 0 T (by rw [abs_zero]; linarith)
    simp only [add_zero, sub_zero] at k
    exact k
  refine ⟨s, hex, fun τ hτ => isSolutionSign_subsingleton H d d' hA
    (fun b₁ c₁ b₂ c₂ hm₁ hn₁ hm₂ hn₂ hb₁ hb₂ hc₁ hc₂ => ?_) hτ hex⟩
  filter_upwards [hrel b₁ c₁ b₂ c₂ ⟨hm₁, hn₁, hb₁, hc₁⟩ ⟨hm₂, hn₂, hb₂, hc₂⟩] with T hT'
  obtain ⟨h1, h2⟩ := hT'
  simp only [gluedBorder, switchOperator, neg_neg, coe_orientationSubmodule] at h1 h2
  have hop : ∀ (r : ℝ) (u v : ℝ), (1 - r) * T + r * -T = u → (1 - r) * -T + r * T = v →
      pathOperator (fun t => H.operatorAt (switchTime T r t) (A (switchTime T r t)))
        (fun t => Real.smoothTransition (-switchTime (-T) r t)) =
      pathOperator (fun t => H.operatorAt (t - u) (A (t - u)))
        fun t => Real.smoothTransition (-(t - v)) := fun r u v hu hv => by
    subst hu hv
    simp only [switchTime]
    congr 1
    · funext t
      rw [show t - ((1 - r) * T + r * -T) = t - T + 2 * r * T by ring]
    · funext t; congr 1; ring
  rw [hop 0 T (-T) (by ring) (by ring), hop 1 (-T) T (by ring) (by ring)]
  exact ⟨h1, h2⟩

/-- **An unparametrised trajectory of index one has exactly one sign**, when the switch square of
each parametrisation is framed, auxiliary pairs exist and glue, and all of them give one
orientation at the two ends. -/
theorem existsUnique_isOrbitSign_of_switch (d : OrientationData P π)
    {a b : IrreducibleCriticalClass P π} {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b)
    (hL : ∀ p ∈ indexOneTrajectories d a b, IsLocallyFramed e fun t => hessian P π (p.1 t))
    (haux : ∀ p ∈ indexOneTrajectories d a b, ∃ bA c, IsAuxiliaryPair P π bA c p.1)
    (hglue : ∀ p ∈ indexOneTrajectories d a b, ∀ bA c, IsAuxiliaryPair P π bA c p.1 → ∃ R,
      IsGluedFraming e (fun t => hessian P π (p.1 t)) bA (d.framing a) (switchEarly R) ∧
        IsGluedFraming e (fun t => hessian P π (p.1 t)) c
          ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) (switchLate R))
    (hrel : ∀ p ∈ indexOneTrajectories d a b, ∀ bA c bA' c', IsAuxiliaryPair P π bA c p.1 →
      IsAuxiliaryPair P π bA' c' p.1 → ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => hessian P π (p.1 t)) (T, -T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder bA' (d.framing a) (T, -T)) (gluedBorder bA (d.framing a) (T, -T)) = 1 ∧
          relSign (switchOperator (fun t => hessian P π (p.1 t)) (-T, T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder c ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) (-T, T))
            (gluedBorder c' ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) (-T, T)) = 1) :
    ∃! σ, IsOrbitSign d a b O σ := by
  have key := fun p hp =>
    exists_isTrajectorySign_translate (hL p hp) (haux p hp) (hglue p hp) (hrel p hp)
  refine existsUnique_isOrbitSign d hO (fun p hp => ?_) fun p hp c σ hσ => ?_
  · obtain ⟨σ, hσ⟩ := key p hp
    exact ⟨σ, by simpa using hσ 0⟩
  · obtain ⟨ρ, hρ⟩ := key p hp
    obtain ⟨hu, ⟨bA, c', hpair, hglued⟩, -⟩ := hσ
    have h0 : IsTrajectorySign P π (d.framing a)
        ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) p.1 ρ := by simpa using hρ 0
    obtain rfl : σ = ρ := h0.2.2 bA c' hpair σ hu hglued
    exact hρ c

end FarTopology.InstantonClosed

end
