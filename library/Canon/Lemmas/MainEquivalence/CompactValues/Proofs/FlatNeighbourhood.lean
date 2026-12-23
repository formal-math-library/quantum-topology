import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.EtaleMaps
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.EtaleNeighbourhood
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.TorsorPairs
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.TwoSidedQuotients
import Canon.Lemmas.MainEquivalence.CompactValues.FramePullback
import Canon.Lemmas.MainEquivalence.CompactValues.NoetherianFamilies
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatEdges
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.EtaleLocalSystems
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.FiniteTypeSections

/-!
# The flat neighbourhood of a family of local systems

Let `G` be a connected reductive subgroup of `GL_n` and `σ` a family of local systems of `G` over a
noetherian affine scheme `Spec B`.  Let `Spec A` be the scheme of *frames*: of local systems of `G`
with an isomorphism of their vector bundles with those of `σ`.  By an étale slice along `G` in
`GL_n` frames near the identity come from isomorphisms of local systems of `G`.  So there is an
algebra `C` that is flat over `A`, with a retraction of `Spec C` to `Spec B`, over which the
universal framed local system and `σ` are isomorphic.

## Main results

* `SatakeTheory.MainEquivalence.exists_flat_neighbour`: for a family of pairs of torsors.
* `SatakeTheory.MainEquivalence.exists_flat_neighbour_fibreProduct`: for the scheme of frames.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat FDComod
  HopfAlgebra InfinityCat LanglandsStatement SatakeTheory.DerivedFoundations Simplicial TensorProduct

open MainEquivalence (generalLinearCoaction IsAffineQuotient)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- An affine map that is étale over noetherian algebras is flat at noetherian points. -/
theorem exists_isStronglyInitial_isFlat {U Z : Prestack k} {θ : Z ⟶ U}
    (h : IsAffineMorphismWith U.proj
      {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
        animatedAlgebras.IsEtale e} (Hom.points θ)) (u : U.points _⦋0⦌)
    (hu : HasNoetherianPiZero (U.proj.app _ u)) :
    ∃ c : (pointFibreProduct (Hom.points θ) u : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c ∧
      animatedAlgebras.IsFlat (U.proj.app _ (pointFibreProduct.edge c)) :=
  (h.exists_initial u).imp fun c hc => ⟨hc.1, (hc.2 ((isNoetherianRing_piZeroChain_source
    ((slicePointEdge c.1.2).map U.proj)).2 hu)).1⟩

variable {H : Type u} [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GeometricallyConnected X.hom]
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]
  (hH : IsReductive k H) {n : ℕ} {v : Fin n → Fin n → H} (hv : FDComod.IsComatrix (k := k) v)
  (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
    (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤) {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {A B : {R : CommDGAlgCat.{u} k // IsSemifree R}}

include hH hgen hη

/-- **The flat neighbourhood** of a family of local systems, for pairs of torsors with an
isomorphism of their vector bundles. -/
theorem exists_flat_neighbour {U : Prestack k} {ζ} {f : U ⟶ Prestack.prod BG BG}
    (h : IsAffineQuotient (productClassifyingMap η η)
      (generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
        (hv.map (i := includeRightBialgHom k H H))) ζ f) {R S : Prestack k}
    {σ : S ⟶ localSystems X BG} {a : R ⟶ localSystems X U} {b : R ⟶ S}
    (sq : IsPullback (Hom.points a) (Hom.points b)
      (Hom.points (localSystemsMap X (f ≫ Prestack.prod.snd BG BG))) (Hom.points σ))
    {x : (dgPoints S : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints R : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) (hxB : (dgPoints.algebra S).app _ x = algebraVertex B)
    (hB : IsNoetherianRing B.1.zeroHomology) (hy : IsStronglyInitial y)
    (hyA : (dgPoints.algebra R).app _ y = algebraVertex A) :
    ∃ (C : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : A.1 ⟶ C.1) (χ : B.1 ⟶ C.1)
      (ψ : C.1 ⟶ B.1) (c : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
      (i : SSet.Edge ((dgPointsMap
        (a ≫ localSystemsMap X (f ≫ Prestack.prod.fst BG BG))).app _ y) c)
      (j : SSet.Edge ((dgPointsMap σ).app _ x) c),
      (dgPoints.algebra _).app _ i.edge = (algebraEdge φ).edge ∧
        (dgPoints.algebra _).app _ j.edge = (algebraEdge χ).edge ∧ IsFlatMap φ ∧
          Nonempty (extendScalars χ ⋙ extendScalars ψ ≅ 𝟭 _) := by
  -- the étale slice
  obtain ⟨R', _, _, c, φ, α, p, hφ, hα, hp, hc⟩ :=
    _root_.MainEquivalence.exists_etale_neighbourhood hH hv hgen
  have : Algebra.FiniteType k (H ⊗[k] H) :=
    .trans (S := H) inferInstance (inferInstanceAs (Algebra.FiniteType H (H ⊗[k] H)))
  obtain ⟨Z, θ, ζ', hZ, hθ, hθe⟩ :=
    h.exists_etale_map (isClassifyingStack_productClassifyingMap hη hη) c hφ hc
  obtain ⟨δ, hδ⟩ := hZ.exists_diagonal_map hη hp
  have e := hZ.areNaturallyEquivalentOver_fst_snd hη hα
  have hsnd : SSet.leftFibrations (Hom.points (f ≫ Prestack.prod.snd BG BG)) :=
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _ h.leftFibrations_points
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) BG.proj BG.proj BG.2)
  refine exists_flat_edges (θ := localSystemsMap X θ)
    (p' := localSystemsMap X (f ≫ Prestack.prod.snd BG BG)) (δ := σ ≫ localSystemsMap X δ)
    (mappingFibration.leftFibrations_postcomp hθ) (mappingFibration.leftFibrations_postcomp hsnd)
    ?_ sq ?_ hx hxB hy hyA ?_
  · rw [← localSystemsMap_comp, ← localSystemsMap_comp]
    exact areNaturallyEquivalentOver_localSystemsMap X e
  · have h₀ := areNaturallyEquivalentOver_localSystemsMap (f' := 𝟙 BG) X hδ
    rw [localSystemsMap_comp, Category.assoc, localSystemsMap_comp, localSystemsMap_id] at h₀
    exact CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points σ) h₀
  · refine exists_isStronglyInitial_isFlat
      (_root_.MainEquivalence.isAffineMorphismWith_localSystemsMap_of_isEtale hθ hθe) _ ?_
    have h₁ := holds_of_isPullback (N := HasNoetherianPiZero) (isEquivalence_toAnimated k)
      animatedAlgebras.finiteType_δ_one animatedAlgebras.finiteType_of_isInvertibleEdge
      isNoetherianRing_of_finiteType
      (mappingFibration.leftFibrations_postcomp hsnd)
      (_root_.MainEquivalence.isAffineMorphismWith_localSystemsMap hsnd
        (_root_.MainEquivalence.isAffineMorphismWith_snd hH hv hgen hη h)) sq hx
      (hxB ▸ (isNoetherianRing_zeroHomology_iff B).1 hB) hy
    have h₂ : (dgPoints.point R ≫ Hom.points a) ≫ (localSystems X U).proj =
        dgPoints.algebra R ≫ toAnimated k := by
      rw [Category.assoc, Hom.points_proj]
      exact (isPullback_dgPoints R).w
    exact (SSet.app_app_eq h₂ y) ▸ h₁

/-- **The flat neighbourhood** of a family of local systems in the scheme of its frames. -/
theorem exists_flat_neighbour_fibreProduct {L : Prestack k} {V : BG ⟶ L} {ζ}
    (h : IsAffineQuotient (productClassifyingMap η η)
      (generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
        (hv.map (i := includeRightBialgHom k H H))) ζ
      (prod.lift (fibreProduct.fst V V) (fibreProduct.snd V V))) {S : Prestack k}
    {σ : S ⟶ localSystems X BG} {x : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    {y : (dgPoints (fibreProduct (localSystemsMap X V) (σ ≫ localSystemsMap X V)) :
      SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    (hxB : (dgPoints.algebra S).app _ x = algebraVertex B) (hB : IsNoetherianRing B.1.zeroHomology)
    (hy : IsStronglyInitial y) (hyA : (dgPoints.algebra _).app _ y = algebraVertex A) :
    ∃ (C : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : A.1 ⟶ C.1) (χ : B.1 ⟶ C.1)
      (ψ : C.1 ⟶ B.1) (c : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
      (i : SSet.Edge ((dgPointsMap (fibreProduct.fst (localSystemsMap X V)
        (σ ≫ localSystemsMap X V))).app _ y) c)
      (j : SSet.Edge ((dgPointsMap σ).app _ x) c),
      (dgPoints.algebra _).app _ i.edge = (algebraEdge φ).edge ∧
        (dgPoints.algebra _).app _ j.edge = (algebraEdge χ).edge ∧ IsFlatMap φ ∧
          Nonempty (extendScalars χ ⋙ extendScalars ψ ≅ 𝟭 _) := by
  have hf : prod.lift (fibreProduct.fst V V) (fibreProduct.snd V V) ≫ Prestack.prod.fst BG BG =
      fibreProduct.fst V V :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  have hs : prod.lift (fibreProduct.fst V V) (fibreProduct.snd V V) ≫ Prestack.prod.snd BG BG =
      fibreProduct.snd V V :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  have h₁ := exists_flat_neighbour hH hv hgen hη h (hs ▸ isPullback_frames X V σ) hx hxB hB hy hyA
  rwa [hf, ← localSystemsFibreProductIso_hom_fst, Category.assoc,
    (localSystemsFibreProductIso X V V).inv_hom_id_assoc, fibreProduct.mapRight_fst] at h₁

end SatakeTheory.MainEquivalence

end
