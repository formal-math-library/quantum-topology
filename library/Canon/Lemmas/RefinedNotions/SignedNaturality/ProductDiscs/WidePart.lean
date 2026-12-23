/-
The circles of a placed connected sum with a torus, over the old surface up to the neck.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.PlacedPair

/-!
# The old surface up to the neck

The circles of a placed connected sum with a torus are the old ones and two new ones.  The new ones
lie in the torus off the unit disc of its chart, and this part misses the image of the old surface
without the small disc of the neck.  So the old part may be taken up to the neck.

## Main results

* `RefinedNotions.SignedNaturality.isAppendedPair_placedMap`: the circles.
-/

open scoped Manifold ContDiff
open Set Function Metric FloerAnalysis HeegaardFloer
open FloerTheory.ConjugationDegree FloerTheory.NaturalityStabilisation Supplements.ContactIndependence

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **The circles of a placed connected sum**, over the old surface up to the neck. -/
theorem isAppendedPair_placedMap (hh : K.IsPlacedBy ε D' J' h) :
    IsAppendedPair (placedMap h)
      (h '' (K.newPart ε '' (K.torusChart.symm '' closedBall 0 1)ᶜ))
      (h ∘ K.newPart ε '' range K.lowerCircle) (h ∘ K.newPart ε '' range K.upperCircle)
      (h (K.newPart ε K.crossing)) D.lower D.upper D'.lower D'.upper := by
  have he := mdifferentiableOn_placedMap hh
  have h0 := isAppendedPair_placedPart hh
  have hsrc : (K.torusChart.symm '' closedBall 0 1)ᶜ ⊆ (K.newPart ε).source := by
    rw [(K.isPlumbing ε).2.1]
    exact compl_subset_compl.2
      (image_mono (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))))
  have hopen : IsOpen (K.torusChart.symm '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (K.torusChart.continuousOn_symm.mono K.closedBall_subset_torusChart)).isClosed.isOpen_compl
  have hnew : ∀ {c : Circle → K.Torus}, range c ⊆ range K.lowerCircle ∪ range K.upperCircle →
      h ∘ K.newPart ε '' range c ⊆
        h '' (K.newPart ε '' (K.torusChart.symm '' closedBall 0 1)ᶜ) := by
    rintro c hc _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem h (mem_image_of_mem _ fun h' => disjoint_left.1 K.disjoint_torusDisc h'
      (hc ht))
  have hold : (placedPart h).source ⊆ (placedMap h).source := inter_subset_left
  exact
    { contMDiffOn := contMDiffOn_omega (placedMap h).open_source he
      contMDiffOn_symm := contMDiffOn_omega (placedMap h).open_target
        (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn (placedMap h).open_source
          (placedMap h).open_target he (placedMap h).bijOn (placedMap h).invOn
          (placedMap h).continuousOn_symm)
      isOpen := h.isOpenMap _ ((K.newPart ε).isOpen_image_of_subset_source hopen hsrc)
      disjoint := by
        refine disjoint_left.2 ?_
        rintro q hq ⟨_, ⟨t, ht, rfl⟩, htq⟩
        exact ht (mem_disc_of_eq ((placedMap h).map_target hq) (hsrc ht)
          (((placedMap h).right_inv hq).trans htq.symm)).2
      lower_new := hnew subset_union_left
      upper_new := hnew subset_union_right
      inter_eq := h0.inter_eq
      lower_source := fun i => (h0.lower_source i).trans hold
      upper_source := fun i => (h0.upper_source i).trans hold
      lower_eq := h0.lower_eq
      upper_eq := h0.upper_eq }

end RefinedNotions.SignedNaturality

end
