import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.TorsorPairs
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LocalSystemsAffine
import Canon.Lemmas.MainEquivalence.Isogeny.LocalSystemsFibreProduct

/-!
# Families of local systems with the same vector bundle

Let `V` be the map from the classifying stack of a reductive group to that of the general linear
group that is given by a closed embedding, and let `σ : S ⟶ LS` be an affine family of local systems
of the reductive group.  The local systems with an isomorphism of their vector bundle with that of a
member of the family form an affine stack.

## Main results

* `SatakeTheory.MainEquivalence.exists_isStronglyInitial_fibreProduct`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack FDComod HopfAlgebra
  InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory.DerivedFoundations Simplicial
  TensorProduct

open _root_.MainEquivalence (generalLinearCoaction IsAffineQuotient)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

/-- **The fibre product over the local systems of the general linear group** is affine. -/
theorem exists_isStronglyInitial_fibreProduct [GeometricallyConnected X.hom]
    [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]
    (hH : IsReductive k H) {n : ℕ} {v : Fin n → Fin n → H}
    (hv : FDComod.IsComatrix (k := k) v)
    (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
      (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤) {BG L : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {V : BG ⟶ L} {ζ}
    (h : IsAffineQuotient (productClassifyingMap η η)
      (generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
        (hv.map (i := includeRightBialgHom k H H))) ζ
      (prod.lift (fibreProduct.fst V V) (fibreProduct.snd V V))) {S : Prestack k}
    {σ : S ⟶ localSystems X BG} (hσ : SSet.leftFibrations (Hom.points σ))
    {x : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x) :
    ∃ y : (dgPoints (fibreProduct (localSystemsMap X V) (σ ≫ localSystemsMap X V)) :
      SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (localSystems X BG).property
  have hs : prod.lift (fibreProduct.fst V V) (fibreProduct.snd V V) ≫ Prestack.prod.snd BG BG =
      fibreProduct.snd V V :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  have hl : SSet.leftFibrations (Hom.points (fibreProduct.snd V V)) := by
    rw [← hs]
    exact MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _ h.leftFibrations_points
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) BG.proj BG.proj BG.2)
  have ha : IsAffineMorphism (Hom.points (fibreProduct.snd V V)) := by
    rw [← hs]
    exact fun y =>
      ((_root_.MainEquivalence.isAffineMorphismWith_snd hH hv hgen hη h).exists_initial y).imp
        fun _ h => h.1
  have h₁ := _root_.MainEquivalence.isAffineMorphism_localSystemsMap (X := X) hl ha
  obtain ⟨s, hs'⟩ : ∃ s : S.points _⦋0⦌, IsStronglyInitial s :=
    (exists_isStronglyInitial_iff_of_isEquivalence
      (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S)).1 ⟨x, hx⟩
  refine (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) _)).2 ?_
  let I := localSystemsFibreProductIso X V V
  have sq : IsPullback (Hom.points (fibreProduct.mapRight (localSystemsMap X V) σ rfl ≫ I.inv))
      (Hom.points (fibreProduct.snd (localSystemsMap X V) (σ ≫ localSystemsMap X V)))
      (Hom.points (localSystemsMap X (fibreProduct.snd V V))) (Hom.points σ) := by
    rw [← localSystemsFibreProductIso_hom_snd]
    let J := (ObjectProperty.ι _ ⋙ Over.forget _).mapIso I
    refine (fibreProduct.isPullback_mapRight_snd (localSystemsMap X V) (localSystemsMap X V)
      σ).of_iso (Iso.refl _) J.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (J.inv_hom_id_assoc _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact (exists_isStronglyInitial_iff_of_iso sq.flip.isoPullback).2
    (h₁.exists_isStronglyInitial_pullback hσ hs')

end SatakeTheory.MainEquivalence
