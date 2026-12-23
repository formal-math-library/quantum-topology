import Canon.Bridge.Proofs.QuantumRep.PuncturedOperator
import Canon.Lemmas.Links3.Proofs.Skein.MappingClassAction
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherNotions.ColouredCylinder.LinkLift
import Canon.Lemmas.FurtherNotions.MarkedPoints.Relations

/-!
# Small loops around a marked point

On a closed surface with finitely many marked points, every small loop around a marked point has the
same class in the skein algebra of the punctured surface, and the isomorphism of the official skein
algebra and of that of the proofs keeps this class.

## Main results

* `Published3.Links.PeripheralLoop.mk_eq_pointClass_of_isPeripheralLoopAround`: the official class.
* `Published3.Links.PeripheralLoop.inducedMap_pointClass`: the class in the proofs.
-/

open Function Metric Set
open scoped Manifold ContDiff
open FurtherNotions.MarkedPoints QuantumRep Skein Skein.OtherBridge

noncomputable section

namespace Published3.Links.PeripheralLoop

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ)

/-- The vertical band over any small loop around a marked point of a closed surface has the class
`FurtherNotions.MarkedPoints.pointClass`. -/
theorem mk_eq_pointClass_of_isPeripheralLoopAround {P : Set S} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) {x : S} {C : Set (punctured P)}
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (hK : (K : Set (punctured P × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hC : Surface.IsPeripheralLoopAround (closure P) x (Subtype.val '' C)) :
    SkeinModule.mk (thickenedOrientation (o.restrictOpens (punctured P))) ℂ A K =
      pointClass o A P x := by
  obtain ⟨e, he, -, K', hK'⟩ := exists_isPointDisc_disjoint o hP (hP.isClosed.closure_eq ▸ hC.1) ∅
  have hK's : shadow K' = (e '' sphere 0 1) ×ˢ Icc (-1) 1 := by
    rw [hK', shadow]
    simp
  have hCc : IsConnected C := by
    obtain ⟨-, f, hf, hfC, -⟩ := hC
    let c : ℝ → closedBall (0 : ℂ) 1 := fun t =>
      ⟨Circle.exp t, mem_closedBall_zero_iff.2 (Circle.exp t).norm_coe.le⟩
    have hc : Continuous c := (continuous_subtype_val.comp Circle.exp.continuous).subtype_mk _
    have h1 : range (f ∘ c) = Subtype.val '' C := by
      rw [← hfC, range_comp]
      refine congrArg _ (Subset.antisymm ?_ fun z hz => ?_)
      · rintro _ ⟨t, rfl⟩
        exact (Circle.exp t).norm_coe
      · exact ⟨_, Subtype.ext (congrArg (fun w : Circle => (w : ℂ))
          (Circle.exp_arg ⟨z, mem_sphere_zero_iff_norm.2 hz⟩))⟩
    have h2 := isConnected_range (hf.continuous.comp hc)
    rw [h1] at h2
    exact ⟨h2.nonempty.of_image,
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 h2.isPreconnected⟩
  have hr : (range (Subtype.val : punctured P → S))ᶜ = closure P := by
    rw [Subtype.range_coe]
    exact compl_compl _
  obtain ⟨γ, hinj, hsm, himm, hint, rfl⟩ := exists_circle_of_coe_eq K hCc hK
  obtain ⟨γ', hinj', hsm', himm', hint', hγ'⟩ :=
    exists_circle_of_coe_eq K' he.isConnected_preimage (he.coe_eq hK's)
  rw [← mk_eq_pointClass o A hS hP he hK's, mk_eq_curveClass A _ hK,
    mk_eq_curveClass A _ (he.coe_eq hK's), ← hγ']
  refine KCF.curveClass_eq_of_isPeripheralLoopAround _ A _ (isPuncturedSurface_val hS hP) ?_ γ γ'
    hinj hsm himm hint (hr ▸ hC) hinj' hsm' himm' hint' ?_
  · rw [← mem_compl_iff, hr]
    exact hC.1
  · rw [hr, hγ', he.image_preimage]
    exact he.isPeripheralLoopAround

/-- **Small loops in the two parts of the library.**  The inclusion of the punctured surfaces carries the class
of a small loop around a marked point to the class of every peripheral curve around it. -/
theorem inducedMap_pointClass [SecondCountableTopology S] {P : Finset S} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {x : S} (hx : x ∈ P)
    {γ : Canon.SimpleClosedCurve (𝓡 2) (Canon.QuantumRep.puncturedOpens P)}
    (hγ : γ.IsPeripheralAt x) :
    Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
        (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)
        ((skeinAlgebraEquiv ℂ A (o.restrictOpens (punctured (P : Set S)))
          finrank_euclideanSpace_fin).symm (pointClass o A P x)) =
      Canon.SkeinAlgebra.mk (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A
        γ.flatLift := by
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t ≠ 0 := fun t h0 =>
    γ.immersion t (by rw [h0]; rfl)
  obtain ⟨-, hL⟩ := isBandFamily_verticalBand_standard γ.contMDiff_toFun γ.periodic himm
    γ.injective_mod fun t => BoundarylessManifold.isInteriorPoint
  rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => γ.toFun) 0 one_pos, iUnion_const, zero_sub,
    zero_add] at hL
  set L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Canon.QuantumRep.puncturedOpens P × ℝ) :=
    FramedLink.ofSet ((𝓡 2).prod 𝓘(ℝ, ℝ)) (range γ.toFun ×ˢ Icc (-1 : ℝ) 1)
  have hι := contMDiff_puncturedInclusion (S := S) P
  have hιi := puncturedInclusion_injective (S := S) P
  have hcl : closure (P : Set S) = P := P.finite_toSet.isClosed.closure_eq
  have hιs : Surjective (puncturedInclusion (S := S) P) := fun y =>
    ⟨⟨y, fun h => y.2 (hcl ▸ h)⟩, rfl⟩
  -- the orientations of the two parts of the library on the punctured surface
  have key : ∀ (o' : Canon.ManifoldOrientation (𝓡 2) (Canon.QuantumRep.puncturedOpens P))
      (_ : (o.restrictOpens (Canon.QuantumRep.puncturedOpens P)).toOther = o')
      (ho : Canon.IsOrientationPreserving (o.restrictOpens (punctured (P : Set S))).toOther o'
        (puncturedInclusion P)),
      Canon.SkeinAlgebra.inducedMap ℂ A hι hιi ho
        ((skeinAlgebraEquiv ℂ A (o.restrictOpens (punctured (P : Set S)))
          finrank_euclideanSpace_fin).symm (pointClass o A P x)) =
      Canon.SkeinAlgebra.mk o' ℂ A γ.flatLift := by
    rintro _ rfl ho
    have hιo := (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ho
    obtain ⟨K, -, hK⟩ := FurtherNotions.ColouredCylinder.exists_image_eq
      (f := Prod.map (puncturedInclusion P) (id : ℝ → ℝ)) isOpen_univ (fun y _ =>
        (preserves_prodMap_id_of_contMDiff hι hιo).isLocalDiffeomorph (contMDiff_prodMap_id hι) y)
      (hιi.prodMap injective_id).injOn L (by
        rw [image_univ, (hιs.prodMap surjective_id).range_eq]
        exact subset_univ _)
    have hKp : SkeinModule.mk (thickenedOrientation (o.restrictOpens (punctured (P : Set S)))) ℂ A
        K = pointClass o A P x := by
      refine mk_eq_pointClass_of_isPeripheralLoopAround o A hS P.finite_toSet
        (C := puncturedInclusion P ⁻¹' range γ.toFun) ?_ ?_
      · ext ⟨u, t⟩
        rw [← (hιi.prodMap injective_id).mem_set_image, hK, hL]
        rfl
      · obtain ⟨f, hf, hfγ, hfP⟩ := hγ
        refine Surface.isPeripheralLoopAround_iff.2 ⟨?_, f, hf, hfγ.trans ?_, ?_⟩
        · rintro ⟨u, -, rfl⟩
          exact u.2 (subset_closure hx)
        · exact (congrArg (Subtype.val '' ·) (image_preimage_eq (range γ.toFun) hιs)).symm.trans
            (image_image _ _ _)
        · rw [hcl, ← hfP]
          exact Set.sdiff_compl.symm
    apply (skeinAlgebraEquiv ℂ A _ finrank_euclideanSpace_fin).injective
    rw [SkeinAction.skeinAlgebraEquiv_inducedMap _ finrank_euclideanSpace_fin ℂ A _
      finrank_euclideanSpace_fin hι hιi ho, AlgEquiv.apply_symm_apply, ← hKp,
      SkeinModule.map_prodMap_id_mk hι hιi hιo,
      skeinAlgebraEquiv_mk ℂ A _ finrank_euclideanSpace_fin _ _ (thickeningClass_flatLift γ)]
    refine congrArg _ (FramedLink.ext ((FramedLink.coe_map_prodMap_id hι hιi hιo K).trans hK))
  exact key _ (Manifold.Orientation.toOther_restrictOpens o _)
    (isOrientationPreserving_puncturedInclusion o P)

end Published3.Links.PeripheralLoop
