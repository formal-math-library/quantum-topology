/-
The sign of a solution of index one of interpolating data along a vector of its kernel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionSign

/-!
# Signs of solutions of index one

A solution of index one of the equation of interpolating data is signed, along a vector of the
kernel of its linearised operator, as a solution of index zero is, with an auxiliary border of one
equation which is positive on that vector.  So the vectors of sign one orient the solutions.

* `FarTopology.InstantonClosed.existsUnique_isIndexOneSign`: one sign, which is a unit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The auxiliary borders of a solution `A` of index one with the vector `v` of its kernel: a
framing of the linearised operator by one equation, positive on `v`, and a complex framing. -/
def IsIndexOnePair (H : Homotopy P π P' π') (bA c : Border (PairPath M) (PairPath M))
    (A : ℝ → Form M) (v : PairPath M) : Prop :=
  bA.m = 0 ∧ bA.n = 1 ∧
    bA.IsFraming (H.linearizedOperator A) (orientationSections e) (orientationSections e)
      (evalForms M) ∧
    IsPositiveOn bA v ∧
    c.IsComplexFraming (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1)
      (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
      (orientationSections e) (evalForms M)

/-- The sign of the solution `A` of index one along `v`, for the framings `fα` and `fβ` of its
ends. -/
def IsIndexOneSign (H : Homotopy P π P' π') (fα fβ : Border (PairPath M) (PairPath M))
    (A : ℝ → Form M) (v : PairPath M) (σ : ℤ) : Prop :=
  ∃ bA c, IsIndexOnePair H bA c A v ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
    TransportSign
      (fun r => pathOperator
        (fun t => H.operatorAt (switchTime T r t) (A (switchTime T r t)))
        fun t => Real.smoothTransition (-switchTime (-T) r t))
      (orientationSections e) (orientationSections e) (evalForms M)
      ((bA.transport (shift T) (shift (-T))).append (fα.transport (shift (-T)) (shift T)))
      ((c.transport (shift (-T)) (shift T)).append (fβ.transport (shift T) (shift (-T))))
      σ

variable [CompactSpace M] {H : Homotopy P π P' π'}
  {fα fβ : Border (PairPath M) (PairPath M)} {A : ℝ → Form M} {v : PairPath M}

/-- **One sign along each vector.**  When the switch square is framed, auxiliary borders exist and
glue, and all of them give one orientation at the two ends, a solution of index one has exactly
one sign along the vector, and it is a unit. -/
theorem existsUnique_isIndexOneSign (hL : IsLocallyFramed e fun t => H.operatorAt t (A t))
    (haux : ∃ bA c, IsIndexOnePair H bA c A v)
    (hglue : ∀ bA c, IsIndexOnePair H bA c A v → ∃ R,
      IsGluedFraming e (fun t => H.operatorAt t (A t)) bA fα (switchEarly R) ∧
        IsGluedFraming e (fun t => H.operatorAt t (A t)) c fβ (switchLate R))
    (hrel : ∀ bA c bA' c', IsIndexOnePair H bA c A v → IsIndexOnePair H bA' c' A v →
      ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => H.operatorAt t (A t)) (T, -T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder bA' fα (T, -T)) (gluedBorder bA fα (T, -T)) = 1 ∧
          relSign (switchOperator (fun t => H.operatorAt t (A t)) (-T, T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1) :
    ∃! σ, IsIndexOneSign H fα fβ A v σ ∧ IsUnit σ := by
  obtain ⟨bA, c, hpair⟩ := haux
  obtain ⟨R, hE, hT⟩ := hglue bA c hpair
  obtain ⟨s, hsu, hs⟩ := exists_transportSign_switchTime hL hE hT
  have hex : ∀ T, R / 2 ≤ T → TransportSign
      (fun r => pathOperator
        (fun t => H.operatorAt (switchTime T r t) (A (switchTime T r t)))
        fun t => Real.smoothTransition (-switchTime (-T) r t))
      (orientationSections e) (orientationSections e) (evalForms M)
      ((bA.transport (shift T) (shift (-T))).append (fα.transport (shift (-T)) (shift T)))
      ((c.transport (shift (-T)) (shift T)).append (fβ.transport (shift T) (shift (-T)))) s :=
    fun T hT' => by
      have k := hs 0 T (by rw [abs_zero]; linarith)
      simp only [add_zero, sub_zero] at k
      exact k
  refine ⟨s, ⟨⟨bA, c, hpair, R / 2, hex⟩, hsu⟩, ?_⟩
  rintro τ ⟨⟨b', c', hpair', T₀, hτ⟩, -⟩
  obtain ⟨T, ⟨h1, h2⟩, hTR, hT₀⟩ := ((hrel bA c b' c' hpair hpair').and
    ((eventually_ge_atTop (R / 2)).and (eventually_ge_atTop T₀))).exists
  simp only [gluedBorder, switchOperator, neg_neg, coe_orientationSubmodule] at h1 h2
  have hop : ∀ (r : ℝ) (u w : ℝ), (1 - r) * T + r * -T = u → (1 - r) * -T + r * T = w →
      pathOperator (fun t => H.operatorAt (switchTime T r t) (A (switchTime T r t)))
        (fun t => Real.smoothTransition (-switchTime (-T) r t)) =
      pathOperator (fun t => H.operatorAt (t - u) (A (t - u)))
        fun t => Real.smoothTransition (-(t - w)) := fun r u w hu hw => by
    subst hu hw
    simp only [switchTime]
    congr 1
    · funext t
      rw [show t - ((1 - r) * T + r * -T) = t - T + 2 * r * T by ring]
    · funext t; congr 1; ring
  have f0 := SingularInstanton.isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)
  have f1 := SingularInstanton.isFraming_of_relSign_ne_zero (h2.trans_ne one_ne_zero)
  rw [← hop 0 T (-T) (by ring) (by ring)] at h1 f0
  rw [← hop 1 (-T) T (by ring) (by ring)] at h2 f1
  have hch := transportSign_change_ends (hex T hTR) f0.2.1 f0.1 f1.1 f1.2.1
  simp only [h1, h2, one_mul, mul_one] at hch
  exact (hτ T hT₀).eq_sign hch

end FarTopology.InstantonClosed

end
