/-
Small changes of the analytic choices, without a change and on a torus.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ImageGenerators
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.PulledPaths
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems
import Canon.Lemmas.StatementNotions.SignedPerturbation.MovingTorus
import Canon.Lemmas.StatementNotions.StepMap.Genus
import Canon.StatementNotions.SignedPerturbation

/-!
# Examples of small changes

The constant choices at a vertex whose discs of low index are constant are a deformation by small
changes, and the identity of its group belongs to them.  On the torus of the three-sphere the
complex structure moves by small changes, and every system of orientations is carried along.

## Main results

* `StatementNotions.isSmallDeformation_const`, `StatementNotions.isSignedPerturbation_refl`: no change.
* `StatementNotions.isSmallDeformation_record`, `StatementNotions.exists_isCarriedAlong_record`,
  `StatementNotions.exists_isSignedPerturbation_record`: the torus.
-/

open scoped Manifold ContDiff Polynomial
open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set
open FloerAnalysis.Orientation (hasTransports_of_analyticDiagram)
open FurtherProofs.ContactClass (isFormTamed_of_isTamedPath)

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **Without a change**: the constant choices at a vertex without discs of low index are a
deformation by small changes. -/
theorem isSmallDeformation_const (n : FloerVertex X f s)
    (h : HasNoLowDiscs f (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint
      (Subtype.val '' n.diagram.spinGenerators s) n.path) :
    IsSmallDeformation f s (E := fun _ => n.diagram) (fun _ => n.path)
      fun _ => Homeomorph.refl _ := by
  obtain ⟨U, ⟨⟨W, -, rfl⟩, -⟩, hU⟩ := n.mem_generic.2.1
  have hV : IsNearlySymmetricData SymmetricProductSpace.mk n.diagram.marked
      (torus.model SymmetricProductSpace.mk (range ∘ n.diagram.lower) ∪
        torus.model SymmetricProductSpace.mk (range ∘ n.diagram.upper)) n.diagram.nearDiagonal
        n.diagram.metric := n.diagram.exists_isNearlySymmetric.choose_spec.1.2.2
  refine ⟨fun _ => id, n.diagram.nearDiagonal, hV.1, hV.2.1, fun t _ => ⟨isImageDiagram_refl _,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph, fun x => (carries_id_iff x x).2 rfl,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph.isLocalDiffeomorphOn _, mapsTo_id _,
      fun r hr => (hU r hr).1, h⟩,
    ⟨fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ, fun p _ z _ v => ?_, ?_⟩,
    ⟨fun p => n.path p.2, fun p _ z _ v => ?_, ?_⟩⟩
  · erw [mfderiv_id]
    rfl
  · exact (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn
  · erw [mfderiv_id]
    rfl
  · exact n.mem_generic.1.1.2.comp (((contDiff_snd (E := ℝ) (F := ℝ)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ h => ⟨h.1.2, trivial⟩

/-- The identity of the symmetric product is an identification over the identity. -/
theorem isIdentificationOver_id (D : AnalyticDiagram X.orientation) :
    IsIdentificationOver (Homeomorph.refl D.Surface) (id : D.SymProduct → D.SymProduct) :=
  ⟨fun _ => id, continuous_snd.continuousOn, fun _ _ => ⟨Function.bijective_id, fun _ _ => rfl⟩,
    fun _ => rfl, fun x => (carries_id_iff x x).2 rfl⟩

/-- **The identity** of the group of a vertex without discs of low index is the map of the change to
itself. -/
theorem isSignedPerturbation_refl (n : FloerVertex X f s)
    (h : HasNoLowDiscs f (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint
      (Subtype.val '' n.diagram.spinGenerators s) n.path) (o : n.diagram.Orientations) :
    IsSignedPerturbation o o (.refl ℤ[X] (integralGroup n o)) := by
  have hid := isInducedBySignedRelation_refl (J := n.path) (G := n.diagram.spinGenerators s)
    (f := f) o 1
  rw [Units.val_one, one_smul] at hid
  obtain ⟨O, hO⟩ := exists_isImageOrientation_transport (carriesSigns_of_continuousOn o
    (hasTransports_of_analyticDiagram n.diagram) (L := fun _ => n.path) (fun _ _ => n.mem_generic.1)
    continuousOn_const) n.mem_generic.1.1
  exact .unchanged (isSmallDeformation_const n h) ⟨fun _ => Diffeomorph.refl _ _ _,
    fun _ => n.path, O,
    fun _ _ => ⟨isIdentificationOver_id _, fun r _ => intertwines_refl n.path r⟩, rfl,
    ⟨continuousOn_const,
      fun _ _ => isFormTamed_of_isTamedPath (n.diagram.isTamedPath n.mem_generic.1), hO.1⟩, hO.2⟩
    _ hid

section Torus

open FurtherTheory.MovingTorus FurtherTheory.OrientationSystems FloerTheory.TorusTwist
open FloerAnalysis.Orientation HeegaardFloer.ModuliTransport FurtherProofs.ContactClass
open StabilisationExample (baseSphere)

/-- On the torus all discs between the two circles at the complex structure are constant. -/
theorem hasNoLowDiscs_torus (z : AngleTorus) {G : Set (SymmetricProductSpace AngleTorus 1)}
    (hG : G ⊆ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle)) :
    HasNoLowDiscs f (range ∘ TorusSphereMaps.lowerCircle) (range ∘ TorusSphereMaps.upperCircle) z G
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) := by
  rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle] at hG ⊢
  rw [TorusModel.torus_inter_torus] at hG
  intro x hx y _ φ μ _ _ _ u hu p
  rw [StabilisedVertex.eq_const hu]
  exact (hG hx).symm

/-- The map of a twist is an identification over the identity of the embedded torus. -/
theorem isIdentificationOver_twistMap (a : ℝ) :
    IsIdentificationOver (X := baseSphere) (D := record 0) (D' := record a)
      (twistDiffeo a).symm.toHomeomorph (recordTwist a) :=
  ⟨fun _ => id, continuous_snd.continuousOn, fun _ _ => ⟨Function.bijective_id, fun _ _ => rfl⟩,
    fun _ => rfl, (agreeUpToStructure_record a).2.1⟩

/-- The map of a twist depends smoothly on its parameter. -/
theorem contMDiff_symTwist {g : (ℝ × ℝ) × SymmetricProductSpace AngleTorus 1 → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ) ∞
      fun q => pointDiffeo.symm (twist (g q) (pointDiffeo q.2)) :=
  pointDiffeo.symm.contMDiff.comp (contMDiff_twist.comp
    (hg.prodMk (pointDiffeo.contMDiff.comp contMDiff_snd)))

/-- The complex structures of the symmetric products depend smoothly on the twist. -/
theorem dependsSmoothly_recordPath (T : Set (ℝ × ℝ))
    (A : Set (SymmetricProductSpace AngleTorus 1)) :
    DependsSmoothly (E := Fin 1 → ℂ) (E' := fun _ => Fin 1 → ℂ)
      (Y := fun _ : ℝ × ℝ => SymmetricProductSpace AngleTorus 1) (fun p => symTwist p.1)
      (fun p => complexStructurePath (SymmetricProductSpace AngleTorus 1) p.2) T A := by
  have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × SymmetricProductSpace AngleTorus 1 => q.1.1 :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  exact dependsSmoothly_of_family (ψ := fun t : ℝ × ℝ => symTwist t.1) (contMDiff_symTwist hm.neg)
    (contMDiff_symTwist hm) (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd) _ _

/-- **The complex structure moves** by small changes. -/
theorem isSmallDeformation_record (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    IsSmallDeformation (X := baseSphere) (E := record) f s recordPath
      fun t => (twistDiffeo t).symm.toHomeomorph := by
  have hV : IsNearlySymmetricData SymmetricProductSpace.mk (record 0).marked
      (torus.model SymmetricProductSpace.mk (range ∘ (record 0).lower) ∪
        torus.model SymmetricProductSpace.mk (range ∘ (record 0).upper)) (record 0).nearDiagonal
        (record 0).metric := (record 0).exists_isNearlySymmetric.choose_spec.1.2.2
  refine ⟨fun t => symTwist t, (record 0).nearDiagonal, hV.1, hV.2.1, fun t _ =>
    ⟨(agreeUpToStructure_record t).1, (twistDiffeo t).symm.isLocalDiffeomorph,
      (agreeUpToStructure_record t).2.1, (symTwist t).isLocalDiffeomorph.isLocalDiffeomorphOn _,
      fun x hx => (agreeUpToStructure_record t).2.2.2.1.ge hx,
      fun _ _ => ⟨(record t).exists_isNearlySymmetric.choose_spec.1,
        isNearlySymmetricPathFor_record t⟩, hasNoLowDiscs_torus _ ?_⟩, ?_,
    dependsSmoothly_recordPath _ _⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact dependsSmoothly_of_family (ψ := fun t : ℝ => (twistDiffeo t).symm)
      (contMDiff_twist.comp (contMDiff_fst.neg.prodMk contMDiff_snd)) contMDiff_twist
      (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd) _ _

/-- **The carried system.**  Every system of orientations of the first record is carried along the
twists to a system of the last one. -/
theorem exists_isCarriedAlong_record (o : (record 0).Orientations) :
    ∃ o' : (record 1).Orientations, IsCarriedAlong (X := baseSphere) (E := record) recordPath
      (fun t => (twistDiffeo t).symm.toHomeomorph) o o' := by
  let J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
    complexStructurePath (SymmetricProductSpace AngleTorus 1)
  let L : ℝ → EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
    fun t => carriedPath (symTwist t).symm J
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ diagramPaths (record 0) := fun t _ =>
    carriedPath_mem_diagramPaths t
  have hLc : ContinuousOn L (Icc 0 1) :=
    (FurtherProofs.FloerNaturality.continuousOn_pullbackPath (d := 1) (Φ := fun t => symTwist t)
      (J := fun _ => J) (dependsSmoothly_recordPath _ _)).mono (subset_univ _)
  have hi : ∀ t, ModuliTransport.Intertwines (symTwist t) (L t) J := fun t =>
    (intertwines_carriedPath (symTwist t).symm J).symm
  have h0 : L 0 = J := carriedPath_eq fun r x v => by
    have h : ⇑(symTwist 0).symm = id := by rw [symTwist_symm, neg_zero, symTwist_zero]
    rw [h, mfderiv_id]
    rfl
  have hα : symTwist 1 '' torus (range ∘ TorusSphereMaps.lowerCircle) =
      torus (range ∘ TorusSphereMaps.lowerCircle) :=
    (image_congr fun x hx => symTwist_eq_self 1 (Or.inl hx)).trans (image_id' _)
  have hβ : symTwist 1 '' torus (range ∘ TorusSphereMaps.upperCircle) =
      torus (range ∘ TorusSphereMaps.upperCircle) :=
    (image_congr fun x hx => symTwist_eq_self 1 (Or.inr hx)).trans (image_id' _)
  have hac : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) J :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  obtain ⟨q, hq⟩ := exists_agreeAlong_of_mapsTo (𝒦 := {J}) hα hβ
    (fun K hK => mem_singleton_iff.1 hK ▸ hac)
    (fun K hK => mem_singleton_iff.1 hK ▸ carriedPath_mem_diagramPaths 1) o
  obtain ⟨o', ho'⟩ := exists_system_of_complexStructure (D := record 1) one_pos q
  obtain ⟨O, hO⟩ := exists_isImageOrientation_transport (Φ := symTwist 1) (o := o) (o' := o')
    (carriesSigns_of_end hα hβ (hasTransports_of_analyticDiagram (record 0)) hL hLc
      (isNearlySymmetricPathFor_record 1) (hi 1) fun x y x' y' φ φ' r b hr hr' hb =>
        (ho' φ' _ b hr' (FarFloer.Sutured.operator_pushRep (hi 1) r ▸ hb)).trans
          (hq _ (mem_singleton _) φ φ' r b hr hr' hb))
    (hL 1 ⟨zero_le_one, le_rfl⟩).1
  exact ⟨o', fun t => recordTwist t, L, O, fun t _ => ⟨isIdentificationOver_twistMap t,
    fun r _ => hi t r⟩, h0, ⟨hLc, fun τ hτ => isFormTamed_of_isTamedPath ((record 0).isTamedPath
      (hL τ hτ)), hO.1⟩, hO.2⟩

/-- **The complex structure moves**: on the torus of the three-sphere every system of orientations
is carried along to another complex structure, with an isomorphism of the groups. -/
theorem exists_isSignedPerturbation_record (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (o : (movingVertex f s 0).diagram.Orientations) :
    ∃ (o' : (movingVertex f s 1).diagram.Orientations)
      (e : integralGroup (movingVertex f s 0) o ≃ₗ[ℤ[X]]
        integralGroup (movingVertex f s 1) o'), IsSignedPerturbation o o' e := by
  obtain ⟨o', ho'⟩ := exists_isCarriedAlong_record o
  obtain ⟨k, hk⟩ := FurtherProofs.FloerNaturality.exists_equiv_spinGenerators (X := baseSphere) s
    (agreeUpToStructure_record 1).1
  obtain ⟨e, he⟩ := exists_equiv_isInducedBySignedRelation (X := baseSphere) (J := recordPath 0)
    (J' := recordPath 1) f k hk o o' (discCount_record 0 o _) (discCount_record 1 o' _)
  exact ⟨o', e, .unchanged (X := ConjugateTorus.cliffordSphere) (isSmallDeformation_record s)
    (hw := (movingVertex f s 0).inclusion_basepoint) (hE := (movingVertex f s 0).isAdmissible)
    (hK := (movingVertex f s 0).mem_generic) (hw' := (movingVertex f s 1).inclusion_basepoint)
    (hE' := (movingVertex f s 1).isAdmissible) (hK' := (movingVertex f s 1).mem_generic) ho' e he⟩

end Torus

end StatementNotions

end
