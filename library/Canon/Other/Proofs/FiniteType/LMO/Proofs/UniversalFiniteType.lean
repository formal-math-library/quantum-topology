import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.FiniteType.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Universality

/-!
# The LMO invariant is a universal finite type invariant of homology spheres: proof
-/

noncomputable section

namespace Canon

open FiniteType

/-- The LMO invariant is universal among the finite type invariants of integral homology spheres
for the Y-graph filtration.

Route: Le's proof, carried from algebraically split links to Y-graphs. The invariant is a function
of homeomorphism classes by `LMO.exists_forall_isLMOInvariant`, from surgery presentations
(`OrientedHomologySphere.exists_isSurgeryPresentation`), Kirby's theorem
(`SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`) and the
slide (`LMO.IsIotaValue.of_isBandSlide`), by Theorem 3.7 of Le, Murakami and Ohtsuki
(`LMO.omega_topological_invariant`). Its part `n` kills the step `2n + 1` of the filtration
by the vertex count (`LMO.iotaSeries_eq_zero_of_mem_bracketSpan`, in
`linearCombination_lmo_classMap_insertionProduct_eq_zero` and `yGraphFiltration_le_ker_lmo`).
For the surjection of diagrams onto the graded pieces of Garoufalidis and Ohtsuki, of Habiro and
of Goussarov: step zero is everything (`yGraphFiltration_zero_eq_top`), odd steps collapse
(`BraidGroup.yGraphFiltration_odd_le`), even ones are spanned by configurations of matchings
(`BraidGroup.yGraphFiltration_le_span_matchingBracket`), which are antisymmetric
(`BraidGroup.matchingBracket_flip`, `BraidGroup.matchingBracket_relabel`) and satisfy IHX
(`BraidGroup.slotValue_matching_ihx`). Their leading value is the graph times a nonzero number
(`linearCombination_lmo_matchingBracket`, `LMO.leadingValue_ne_zero`), which inverts that
surjection, and `exists_eq_comp_lmo_of_generators` is the induction on the degree. Departures:
clasper calculus is replaced by pure braids with Borromean insertions, whose brackets span the
same filtration (`yGraphBrackets_subset_span_insertionBrackets`,
`YGraphModel.insertionBrackets_subset_yGraphFiltration`), and the moves of claspers by slides over
a split strand (`BraidGroup.closureClass_pairSlide`) and iterated commutators of pure braids
(`BraidGroup.respectsWeight`). -/
theorem lmo_universal_finite_type_proved :
    (∃ Z : HomologySphereClass → ℕ → TrivalentSpace ℚ,
        ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M))) ∧
      ∀ Z : HomologySphereClass → ℕ → TrivalentSpace ℚ,
        (∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M))) → ∀ d : ℕ,
          (∀ f : TrivalentSpace ℚ →ₗ[ℚ] ℚ,
              IsFiniteTypeHomologySphereInvariant (yGraphFiltration ℚ) d
                (f ∘ₗ Finsupp.linearCombination ℚ
                  fun c => ∑ j ∈ Finset.range (d / 2 + 1), Z c j)) ∧
            ∀ v : (HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ,
              IsFiniteTypeHomologySphereInvariant (yGraphFiltration ℚ) d v →
                ∃ f : TrivalentSpace ℚ →ₗ[ℚ] ℚ,
                  v = f ∘ₗ Finsupp.linearCombination ℚ
                    fun c => ∑ j ∈ Finset.range (d / 2 + 1), Z c j :=
  lmo_universality

end Canon

end
