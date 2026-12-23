/-
The maps of two-handles turned around over the integers, read by exchanges of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.OfficialElements
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.OfficialHoms
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureTriangles
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.TurnedLabels

/-!
# Maps of two-handles turned around, read by exchanges

The map of a two-handle turned around, over the integers and for all generators, is read by the
simple exchanges of its handlebodies: of the parts of the image of an element in the structures with
one pair of handlebodies only one is not zero, and the exchange carries the element to it.  The
system of orientations of the second diagram must have the absolute signs for the structures in
which triangles end, which it has when the exchange is null-homologous.

## Main results

* `RefinedNotions.SignedNaturality.HasTriangle.isAbsoluteFor`: the signs of the second diagram.
* `RefinedNotions.SignedNaturality.isReadByExchanges`: the map.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface StatementNotions RefinedNotions.OpenBookClass
open FurtherProofs.ContactClass hiding integralGroup
open FarFloer.ContactIndependence
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Polynomial ENNReal

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X X₀ : BasedThreeManifold}
  {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀} {T : Knot.Tube K}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  {σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path}
  {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
  {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
    n.diagram.integralHomology o n.path .hat univ}

/-- **The absolute signs of the second diagram** for the structures in which triangles end, when
null-homologous circles are exchanged. -/
theorem HasTriangle.isAbsoluteFor {t : (reversed X).SpinClass} (ht : HasTriangle σ k t)
    (hm : IsIntegralTwoHandleMap σ o₀ o m) (h₀ : IsAbsoluteFor k o₀) {F : BasedSurface}
    {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {P Q : BodyPair F} (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair k n₀.diagram d₀ P) (hQ : IsDiagramPair t n.diagram d Q)
    (hPQ : IsNullExchange P Q) : IsAbsoluteFor t o := by
  obtain ⟨x, hx, q, hq, v, y, hy, hv, ⟨ψ⟩⟩ := ht
  have h1 := hPQ.inf_sup_circleSpan_le (E := pointed n₀.diagram (pos_of_turnedTwoHandle σ)) rfl
    hP.isReadOn (isAdmissibleFamily_turned σ hσ hP hQ _)
  exact isAbsoluteFor_turned h1 hm hx hq ψ hy hv h₀

variable (B : SurfaceNecks (signedSurfaces))

/-- **The map of a two-handle turned around** is read by the simple exchanges of its handlebodies,
when the system of the second diagram has the absolute signs for the structures in which triangles
end. -/
theorem isReadByExchanges (hm : IsIntegralTwoHandleMap σ o₀ o m) (h₀ : IsAbsoluteFor k o₀)
    (ho : ∀ t, HasTriangle σ k t → IsAbsoluteFor t o) :
    IsReadByExchanges σ m (fun s => (signedGroups s).plainReading B)
      (simpleHoms hasPureExchanges_signedSurfaces B) h₀ := by
  intro x₀ a ha F d₀ d P Q hσ hP hPQ u hu
  have hadm := isAdmissibleFor_hat (isAdmissible_turned σ).2
  have hz : ∀ t, summandPart n.diagram o n.path t (m a) ≠ 0 → HasTriangle σ k t := fun t =>
    hasTriangle_of_summandPart_ne_zero hm (hadm t) ha
  have hpure := hPQ.chern.isPureExchange
  by_cases ht : ∃ t, IsDiagramPair t n.diagram d Q.chern ∧ HasTriangle σ k t
  · obtain ⟨t, hQ, ht⟩ := ht
    obtain ⟨e, he, he'⟩ := exists_summandPart_eq hm (hadm t)
    refine .inr ⟨t, hadm t, ho t ht, ⟨hQ, hu.2⟩, ?_, fun t' hne hQ' => by_contra fun h => hne
      (ht.eq_of_isDiagramPair hσ hP.toIsDiagramPair hpure hQ hQ'.toIsDiagramPair (hz t' h))⟩
    have h1 := homAll_comp_simpleHoms (n := withClass n (hadm t)) σ hσ hP ⟨hQ, hu.2⟩ B h₀ (ho t ht)
      hPQ (fun x hx y hy v hv ⟨ψ⟩ w hw => ht.mem_spinGenerators_of_isPureExchange hσ
        hP.toIsDiagramPair hpure hQ hx hy hv ψ hw) he
    exact he' ha ▸ (Category.assoc _ _ _).trans ((whisker_eq _ h1).trans
      ((Category.assoc _ _ _).symm.trans (eq_whisker
        (SignedGroup.point_comp_map e.toAddMonoidHom x₀) _)))
  · refine .inl ⟨?_, fun t hQ => by_contra fun h => ht ⟨t, hQ.toIsDiagramPair, hz t h⟩⟩
    have h1 := homAll_comp_simpleHoms_eq_zero σ hσ hP B h₀ hPQ hm hu fun x hx y hy v hv =>
      ⟨fun ψ => ht (exists_hasTriangle_of_mem_pairTuples hσ hP.toIsDiagramPair hu.toIsDiagramPair hx
        hy hv ψ)⟩
    exact (Category.assoc _ _ _).trans ((whisker_eq _ h1).trans Limits.comp_zero)

end RefinedNotions.SignedNaturality

end
