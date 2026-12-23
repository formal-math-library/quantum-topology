/-
The combinatorial integrals of two diagrams of one framed link, for any two associators.
-/
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.StatementNotions.Kontsevich.AssociatorTwist
import Canon.Lemmas.StrandChord.AssociatorDegreeOne
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# Two diagrams and two associators

The combinatorial integral of one diagram is the same for all associators
(`StatementNotions.CombinatorialKontsevich.combinatorialIntegral_eq`).  For a Drinfeld associator the
normalised integral depends on the framed link alone, so it does for every associator, also for one
that is not group-like.  The integral itself comes back from the normalised one and the numbers of
maxima of the components.

## Main results

* `StatementNotions.CombinatorialKontsevich.normalizedCombinatorialIntegral_eq_of_presents`: the
  normalised integrals of two diagrams of a framed link agree.
* `StatementNotions.CombinatorialKontsevich.combinatorialIntegral_eq_of_numMaxima`: so do the
  integrals, when every component has the same number of maxima in both diagrams.
-/

open scoped Manifold

namespace StatementNotions.CombinatorialKontsevich

open ChordDiagram Kontsevich Kontsevich.ParenthesizedDiagram StrandChord
  StrandChord.CompletedChordAlgebra GradedCompletion

section Ring

variable {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] {Φ Φ' : CompletedChordAlgebra R (Fin 3)}

/-- The value at the hump is the same for all associators. -/
theorem humpValue_eq (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') :
    humpValue Φ = humpValue Φ' :=
  combinatorialIntegral_eq hΦ hΦ' hump

/-- The normalised integral of a diagram is the same for all associators. -/
theorem normalizedCombinatorialIntegral_eq (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ')
    (D : ParenthesizedDiagram k) :
    D.normalizedCombinatorialIntegral Φ = D.normalizedCombinatorialIntegral Φ' := by
  unfold normalizedCombinatorialIntegral
  rw [combinatorialIntegral_eq hΦ hΦ' D, humpValue_eq hΦ hΦ']

/-- The integral comes back from the normalised one by joining, to every component, the value at
the hump once for each of its maxima. -/
theorem foldr_connectedSum_normalizedCombinatorialIntegral (D : ParenthesizedDiagram k)
    (hΦ : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    (List.finRange k).foldr
        (fun c x => Space.Completed.connectedSum c (humpValue Φ ^ D.numMaxima c) x)
        (D.normalizedCombinatorialIntegral Φ) =
      D.combinatorialIntegral Φ := by
  have hν : IsUnit (humpValue Φ) :=
    Space.Completed.isUnit_of_apply_zero _ (humpValue_apply_zero hΦ)
  rw [normalizedCombinatorialIntegral, ← Space.Completed.foldr_connectedSum_mul]
  simp only [← mul_pow, Ring.mul_inverse_cancel _ hν, one_pow, Space.Completed.connectedSum_one]
  induction List.finRange k with
  | nil => rfl
  | cons c l ih => exact ih

end Ring

section Field

variable {K : Type*} [Field K] [CharZero K] {k : ℕ} {D D' : ParenthesizedDiagram k}
  {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {Φ Φ' : CompletedChordAlgebra K (Fin 3)}

/-- **Invariance for all associators.**  Two diagrams of isotopic framed links have the same
normalised integral, each computed with an associator of its own. -/
theorem normalizedCombinatorialIntegral_eq_of_presents (hΦ : IsAssociator K Φ)
    (hΦ' : IsAssociator K Φ') (hD : D.Presents L) (hD' : D'.Presents L')
    (hiso : L.toLink.IsotopicB L'.toLink) (hfr : L.framing = L'.framing) :
    D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra K
  have hΨ := isAssociator_evalChords hφ
  rw [normalizedCombinatorialIntegral_eq hΦ hΨ, normalizedCombinatorialIntegral_eq hΦ' hΨ]
  exact hD.normalized_eq_of_isotopicB hD' hiso hfr hΨ hΨ.component_one_eq_zero
    (isComulSquare_evalChords K 1 hφ.groupLike)

/-- Two diagrams of isotopic framed links have the same integral, each computed with an associator
of its own, when every component has as many maxima in one as in the other. -/
theorem combinatorialIntegral_eq_of_numMaxima (hΦ : IsAssociator K Φ) (hΦ' : IsAssociator K Φ')
    (hD : D.Presents L) (hD' : D'.Presents L') (hiso : L.toLink.IsotopicB L'.toLink)
    (hfr : L.framing = L'.framing) (hmax : ∀ c, D.numMaxima c = D'.numMaxima c) :
    D.combinatorialIntegral Φ = D'.combinatorialIntegral Φ' := by
  rw [← foldr_connectedSum_normalizedCombinatorialIntegral D hΦ.component_zero,
    ← foldr_connectedSum_normalizedCombinatorialIntegral D' hΦ'.component_zero,
    normalizedCombinatorialIntegral_eq_of_presents hΦ hΦ' hD hD' hiso hfr, humpValue_eq hΦ hΦ']
  simp only [hmax]

end Field

end StatementNotions.CombinatorialKontsevich
