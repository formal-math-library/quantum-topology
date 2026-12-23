/-
The distinguished generator of a contact diagram has one class.
-/
import Canon.Lemmas.FloerAnalysis.Contact.StripCoordinates
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity
import Canon.Models.FurtherTheory.FloerCount.Energy
import Canon.StatementNotions.SignedContactElement

/-!
# The class of the distinguished generator

No disc of index one that misses the basepoint leaves the distinguished generator of a contact
diagram.  So this generator is a cycle, modulo two and over the integers for all orientations.

## Main results

* `StatementNotions.ContactDiagram.existsUnique_isGeneratorClass`: the class modulo two.
* `StatementNotions.ContactDiagram.existsUnique_isGeneratorClass_integral`: the class over `ℤ`.
-/

open Set HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

namespace StatementNotions

/-- A generator without coefficients at zero is a cycle of the hat complex, with one class. -/
theorem existsUnique_isGeneratorClass_of_eq_zero {R : Type*} [CommRing R] {G : Type*}
    {c : G → G → ℤ → R} {x : G} (h : ∀ y, c x y 0 = 0) :
    ∃! e : levelHomology c Flavour.hat.levels, IsGeneratorClass x e := by
  refine ⟨_, ⟨(PolynomialHomology.mem_stableCycles
    (ContactCurves.CobordismReduction.commute_lowerLevel_hat c)).2 ?_, rfl⟩,
    fun _ ⟨_, h⟩ => h.symm⟩
  rw [levelDifferential, Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  have hq : ((q.2 : Flavour.hat.levels) : ℤ) = 0 := q.2.2
  simp only [hq, sub_zero, h, Finsupp.single_zero]

namespace ContactDiagram

variable {X : BasedThreeManifold} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {s : X.SpinClass} (D : ContactDiagram X α s)

/-- No disc of index one that misses the basepoint leaves the distinguished generator. -/
theorem unparametrizedModuli_eq_empty {y : D.vertex.diagram.Generator}
    {φ : WhitneyClass (torus (range ∘ D.vertex.diagram.lower))
      (torus (range ∘ D.vertex.diagram.upper)) D.generator.1.1 y.1}
    (h1 : IsMaslovIndex (range ∘ D.vertex.diagram.lower) (range ∘ D.vertex.diagram.upper) φ 1)
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.vertex.diagram.lower)
      (range ∘ D.vertex.diagram.upper) D.vertex.diagram.basepoint φ 0) :
    unparametrizedModuli 𝓘(ℝ, Fin (D.vertex.diagram.genus + 1 - 1) → ℂ) D.vertex.path
      (torus (range ∘ D.vertex.diagram.lower)) (torus (range ∘ D.vertex.diagram.upper))
      D.generator.1.1 y.1 φ = ∅ := by
  refine eq_empty_of_forall_notMem fun O ⟨u, hu, _⟩ => ?_
  have hne : y ≠ D.generator.1 := by
    rintro rfl
    have h2 := StepParity.negOnePow_eq (X := reversedBased X.orientation X.basepoint) h1
    rw [Int.units_mul_self] at h2
    exact absurd h2 (by decide)
  rcases Nat.eq_zero_or_pos (D.vertex.diagram.genus + 1 - 1) with hd | hd
  · refine hne (Subtype.ext (SymmetricProductSpace.ext ?_))
    rw [Multiset.card_eq_zero.1 ((SymmetricProductSpace.card_points _).trans hd),
      Multiset.card_eq_zero.1 ((SymmetricProductSpace.card_points _).trans hd)]
  obtain ⟨_, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed D.vertex.diagram hd)
  obtain ⟨f, hf, hf0, -⟩ := (hG (AnalyticBridge.data D.vertex.diagram hd) D.vertex.path
    D.vertex.mem_generic.1 D.generator.1 y φ).1 u hu
  have hz : D.vertex.diagram.basepoint ∈
      offCurves (range ∘ D.vertex.diagram.lower) (range ∘ D.vertex.diagram.upper) :=
    (AnalyticBridge.pointed D.vertex.diagram hd).w_notMem (0 : Fin 1)
  exact hne (D.isContactDiagram.eq_of_isDomain hf ((hf _ hz _).1 h0).symm hf0)

/-- **The distinguished generator is a cycle** over the field with two elements. -/
theorem existsUnique_isGeneratorClass :
    ∃! h : D.vertex.floerGroup, IsGeneratorClass D.generator h := by
  refine existsUnique_isGeneratorClass_of_eq_zero fun y => ?_
  rw [levelCount, if_neg (lt_irrefl 0), diskCount]
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · exact (congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2))
      (D.unparametrizedModuli_eq_empty h.1 ((h.2.2 0).2 rfl))).trans (by simp)
  · rfl

/-- **The distinguished generator is a cycle** over the integers. -/
theorem existsUnique_isGeneratorClass_integral (o : D.vertex.diagram.Orientations) :
    ∃! h : integralGroup D.vertex o, IsGeneratorClass D.generator h := by
  refine existsUnique_isGeneratorClass_of_eq_zero fun y => ?_
  unfold AnalyticDiagram.integralHomology.count
  rw [if_neg (lt_irrefl 0)]
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · refine (congrArg (fun S => ∑ᶠ O ∈ S, CoherentOrientation.diskSign o D.vertex.path φ O)
      (D.unparametrizedModuli_eq_empty ((h.1 1).2 rfl) ((h.2 0).2 rfl))).trans finsum_mem_empty
  · rfl

end ContactDiagram

end StatementNotions
