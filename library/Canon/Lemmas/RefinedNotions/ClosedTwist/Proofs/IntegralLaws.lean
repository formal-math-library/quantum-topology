/-
The laws of contact classes and fundamental classes over the integers.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteGenus
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ContactTriples
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.GenericVertices
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.IntegralGenerators
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SideValues
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.CanonicalSystems
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ContactClasses
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastClass
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.BindingImages
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SignedTotals
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PositiveGenus

/-!
# Contact classes over the integers under surgeries

A contact structure has one class over the integers, up to sign.  A two-handle that carries the
class of one contact structure to that of another modulo two does so over the integers.  So the
theory of classes over the integers has all laws that the descent along the twists of an open book
asks for.

## Main results

* `RefinedNotions.eq_of_isContact`: one class for each contact structure.
* `RefinedNotions.exists_isContact`: existence.
* `RefinedNotions.exists_goesTo_of_isContact`: contact classes under two-handles.
* `RefinedNotions.isCompatible_integralContacts`: the laws.
-/

open Set FloerAnalysis HeegaardFloer Manifold3 StatementNotions
open StatementNotions.SignedFloerLimit (hasAbsoluteClass IsInCanonicalClass
  surjective_of_isAbsoluteFor)
open FurtherProofs.ContactClass hiding integralGroup
open FarFloer.ContactIndependence
open FloerTheory.ContactClass (existsUnique_isGeneratorClass_integral)
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions

open ClosedTwist OpenBookClass SignedNaturality

/-- A system whose group has an element other than zero in the canonical class has the absolute
signs.  When some diagram of the manifold has genus zero, all systems of the others have them. -/
theorem isAbsoluteFor_of_ne_zero {X : BasedThreeManifold} {s : X.SpinClass}
    {n : FloerVertex X .hat s} (hn : 0 < n.diagram.genus) {o : n.diagram.Orientations}
    (h : IsInCanonicalClass n o) {a : integralGroup n o} (ha : a ≠ 0) : IsAbsoluteFor s o := by
  by_cases hpos : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus
  · exact (hasAbsoluteClass hpos).isAbsoluteFor h ⟨a, 0, ha⟩
  push Not at hpos
  obtain ⟨n₀, hn₀⟩ := hpos
  have := subsingleton_integralH1_of_genus_eq_zero n₀.diagram (Nat.le_zero.1 hn₀)
  have hX : IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact isAbsoluteFor_of_isCanonicalOrientation hn (isCanonicalOrientation hX hn o s)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The contact class over the integers**: all contact diagrams of a contact structure have one
class up to sign. -/
theorem eq_of_isContact {s : (reversed X).SpinClass} {c c' : integralContacts.Class s}
    (hc : integralContacts.IsContact α c) (hc' : integralContacts.IsContact α c') : c = c' := by
  obtain ⟨D, o, hD, ho, a, ha, rfl⟩ := hc
  obtain ⟨D', o', hD', ho', a', ha', rfl⟩ := hc'
  obtain ⟨_, h⟩ := keepsClasses_of_isContactDiagram (isContactSpinClass_of_contactDiagram D).1
    D.isContactDiagram D'.isContactDiagram D.generator.2
  obtain ⟨o₂, a₂, ha₂, e₂⟩ := h.le ⟨o, a, ha, rfl⟩
  obtain ⟨o₃, a₃, ha₃, e₃⟩ := h.ge ⟨o', a', ha', rfl⟩
  by_cases h₂ : IsAbsoluteFor (X := reversed X) s o₂
  · obtain ⟨ε, hε⟩ := exists_differBySigns_of_isAbsoluteFor h₂ ho'
    exact e₂.trans (of_eq_of_differBySigns hε ha₂ ha')
  by_cases h₃ : IsAbsoluteFor (X := reversed X) s o₃
  · obtain ⟨ε, hε⟩ := exists_differBySigns_of_isAbsoluteFor h₃ ho
    exact (e₃.trans (of_eq_of_differBySigns hε ha₃ ha)).symm
  exact e₂.trans ((Quot.sound (.inr ⟨fun h => by_contra fun h0 =>
    h₂ (isAbsoluteFor_of_ne_zero hD' h h0), fun h => by_contra fun h0 =>
      h₃ (isAbsoluteFor_of_ne_zero hD h h0)⟩)).trans e₃.symm)

/-- **Every contact structure has a class** over the integers. -/
theorem exists_isContact (hα : IsContactForm X.orientation α) :
    ∃ (s : (reversed X).SpinClass) (c : integralContacts.Class s),
      integralContacts.IsContact α c := by
  obtain ⟨D, x, hD, hw, hx⟩ := exists_isContactDiagram_genus_pos hα X.basepoint
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
  obtain ⟨n, rfl⟩ := exists_vertex_eq hx hw s
  obtain ⟨a, ha, -⟩ := existsUnique_isGeneratorClass_integral n x hx
    (isAdmissible_of_isContactDiagram hx) hs (absoluteSystem (X := reversed X) n.diagram)
  exact ⟨s, _, ⟨n, ⟨x, hs⟩, hx⟩, _, hD, isAbsoluteFor_absoluteSystem (X := reversed X) s, a, ha,
    rfl⟩

/-- **Contact classes that triples of a two-handle carry to each other** go to each other at the
side of the two-handle. -/
theorem exists_goesTo_of_isContact {X' : BasedThreeManifold} {C : Knot.Link (𝓡 3) X'.carrier 1}
    {T : Knot.Tube C} {E : DualTube X' X T}
    {α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : CarriesContactClass E α α') (hw : X'.basepoint ∉ T.closedTube)
    {s : (reversed X).SpinClass} {s' : (reversed X').SpinClass} {c : integralContacts.Class s}
    {c' : integralContacts.Class s'} (hc : integralContacts.IsContact α c)
    (hc' : integralContacts.IsContact α' c') :
    ∃ W, IsTubeSide T W ∧ integralContacts.GoesTo E W c c' := by
  obtain ⟨D₁, -⟩ := id hc
  obtain ⟨D₁', -⟩ := id hc'
  obtain ⟨Z, k, hZ, D, D', σ, hE, -, o₀, o, m, h₀, ho, hm, hval⟩ := h.exists_contactDiagram hw
    (isContactSpinClass_of_contactDiagram D₁) (isContactSpinClass_of_contactDiagram D₁')
  obtain ⟨W, hW, hWT⟩ := exists_isTubeSide_turned σ
  refine ⟨W, hWT, ?_⟩
  -- the class of the first generator among all generators
  obtain ⟨a, ha, -⟩ := existsUnique_isGeneratorClass_integral D.vertex D.generator.1
    D.isContactDiagram (isAdmissible_of_isContactDiagram D.isContactDiagram) D.generator.2 o₀
  obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion o₀ D.vertex.path s
  have h1 : IsOpenBookClass.IsInSummand D.vertex o₀ a (ι a) := ⟨ι, hι, rfl⟩
  have h2 := hasClass_mapDomain_of_isInSummand h1 ha
  rw [Finsupp.mapDomain_single] at h2
  obtain ⟨b, hb, hmb⟩ := hval _ h2
  -- its image is the class of the second one up to sign
  obtain ⟨y, hy, ι', hι', rfl⟩ := exists_isInSummand_of_isGeneratorClass D'.generator.2 hb
  obtain rfl := eq_of_isContact hc ⟨D, o₀, pos_of_turnedTwoHandle σ, h₀ s, a, ha, rfl⟩
  obtain rfl := eq_of_isContact hc' ⟨D', o, pos_of_turnedTwoHandle' σ, ho s', y, hy, rfl⟩
  rcases hmb with e | e
  · exact goesTo_integralClasses hE hW hm (h₀ s) (fun t _ => ho t) h1 ⟨ι', hι', e.symm⟩
  · exact (congrArg (integralClasses.GoesTo E W _) (signedFloerLimit_of_neg o y)).mp
      (goesTo_integralClasses hE hW hm (h₀ s) (fun t _ => ho t) h1
        ⟨ι', hι', (map_neg ι' y).trans e.symm⟩)

/-- **The laws of contact classes over the integers.** -/
theorem isCompatible_integralContacts : integralContacts.IsCompatible where
  exists_isFundamental hB S hS := by
    obtain ⟨n, a, ha⟩ := exists_isHomogeneousGenerator (hasCyclicPlusGroup hB S hS)
      fun D => absoluteSystem (X := reversed S.result) D
    exact ⟨_, n, _, a, isAbsoluteFor_absoluteSystem (X := reversed S.result) _, ha, rfl⟩
  exists_isContact := exists_isContact
  goesTo_binding _ _ _ hE _ _ _ _ _ _ hW hW' h := goesTo_binding hE hW hW' h
  goesTo_core E hC hw _ _ _ _ _ _ hW hW' h := SignedNaturality.goesTo_core E hC hw hW hW' h
  goesTo_contact h _ hw _ _ _ _ hc hc' := exists_goesTo_of_isContact h hw hc hc'
  goesTo_fibred hB hB' S S' _ _ E hP hC hi hw _ hv hSv g hg hS hS' _ _ ha hb _ hW :=
    goesTo_of_isFundamental hB hB' (hasCyclicPlusGroup hB S ⟨g, by omega, hS⟩)
      (hasCyclicPlusGroup hB' S' ⟨g, by omega, hS'⟩) (by omega) hS hS' hi hw hP hC E hv hSv ha hb hW
  hasTotals Q _ hB hT _ hB₂ hT₂ hC D _ hD hfT hfS hwT hwS :=
    Q.hasTotals_signedClasses (hG := isNatural_integralReading)
      (hof := surjective_of_isAbsoluteFor hasAbsoluteClass)
      (hR := fun h => h.chern.isPureExchange.lower_eq) (fun _ _ => countsTriangles_circleTheory _) D
      hD hfT hfS hwT hwS (hasTubeAngle_of_isPageFramed _ hB hT)
      (hasTubeAngle_of_isPageFramed _ hB₂ hT₂) hC

end RefinedNotions

end
