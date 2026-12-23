import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectStackTransfer
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineCancellation
import Canon.Lemmas.MainEquivalence.Reducible.OpenSections
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FibreProductEquivalences
import Canon.MainEquivalence.LeviLevel

/-!
# Reduced local systems with values in an open part

Let `BP` be equivalent to the open part of a prestack `Z` where a family of ideals is the whole
ring.  A local system with values in `Z` whose value at `x` lies in that part lies in it
everywhere.  So the local systems with values in `BP` that are reduced at `x` along `i : BM ⟶ BP`
are the local systems with values in `Z` reduced along the composite `BM ⟶ Z`.

## Main results

* `MainEquivalence.exists_isPointwiseEquivalence_reducedSystems`: the comparison.
* `MainEquivalence.isAffineMorphism_reducedSystems`: they are affine over the local systems with
  values in `Z` when `BM` is affine over `Z`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Simplicial
  LanglandsStatement SatakeTheory.CoarseFunctor

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k}

/-- The fibre product by paths with an affine map is affine over the first factor. -/
theorem isAffineMorphism_fst_of_isAffineMorphism (f : X ⟶ V) {g : U ⟶ V}
    (hg : IsAffineMorphism (Hom.points g)) :
    IsAffineMorphism (Hom.points (fibreProduct.fst f g)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base V
  exact (LanglandsSpectral.isAffineMorphism_pathReplacement_proj g (𝟙 V)
    (isAffineMorphism_of_iso (Iso.refl V.points)) (by rwa [Category.comp_id])).of_isPullback_over
      (pathReplacement.leftFibrations_points g) V.property
        (by rw [Hom.points_proj]; exact X.property) (isPullback_points_toPathReplacement f g)

end DerivedGeometry.Prestack

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {Z BP BM : Prestack k}
  {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
  (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
    (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
  {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
  (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : BP ⟶ subprestack Z hS}
  (ht : InfinityCat.IsEquivalence (Hom.points t)) {i : BM ⟶ BP}

include hJ hSJ ht

/-- **Reduced local systems with values in an open part** are reduced local systems with values in
the whole prestack. -/
theorem exists_isPointwiseEquivalence_reducedSystems :
    ∃ θ : reducedSystems x i ⟶ reducedSystems x (i ≫ t ≫ subprestackMap Z hS),
      IsPointwiseEquivalence θ ∧
        θ ≫ fibreProduct.fst _ _ =
          fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS) ∧
        θ ≫ fibreProduct.snd _ _ = fibreProduct.snd _ _ := by
  have := (subprestack Z hS).property.innerFibration
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_isPointwiseEquivalence_fibreProduct (f := evaluationAt x BP)
    (g := i) (f' := evaluationAt x (subprestack Z hS)) (g' := i ≫ t) (b := 𝟙 BM)
    (isPointwiseEquivalence_localSystemsMap (isWeakEquivalence_fibre_of_isEquivalence t ht))
    (isPointwiseEquivalence_id BM) (isWeakEquivalence_fibre_of_isEquivalence t ht)
    (by
      rw [localSystemsMap_comp_evaluationAt]
      exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
    (by
      rw [Category.id_comp]
      exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
  have hM := SatakeTheory.exists_trivialFibration_fibreProduct (p := evaluationAt x Z)
    (r := i ≫ t ≫ subprestackMap Z hS) (d := 𝟙 BM) (p' := evaluationAt x (subprestack Z hS))
    (r' := i ≫ t) (by rw [Category.id_comp, Category.assoc])
    (InfinityCat.leftFibrations_fullSubcomplex_ι S hS)
    (SatakeTheory.MainEquivalence.PointIdeals.isPullback_localSystemsMap hJ hS hSJ x)
  rw [Category.id_comp] at hM
  obtain ⟨M, hM₁, hM₂, -, hM⟩ := hM
  have h₁ : (θ ≫ M) ≫ fibreProduct.fst _ _ =
      fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS) := by
    rw [Category.assoc, hM₁, reassoc_of% hθ₁, localSystemsMap_comp]
  have h₂ : (θ ≫ M) ≫ fibreProduct.snd _ _ = fibreProduct.snd _ _ := by
    rw [Category.assoc, hM₂, hθ₂, Category.comp_id]
  exact ⟨θ ≫ M, hθ.comp (isPointwiseEquivalence_of_rlp hM), h₁, h₂⟩

/-- The reduced local systems with values in an open part are affine over the local systems of the
whole prestack. -/
theorem isAffineMorphism_reducedSystems
    (hb : IsAffineMorphism (Hom.points (i ≫ t ≫ subprestackMap Z hS))) :
    IsAffineMorphism (Hom.points (fibreProduct.fst _ _ ≫ localSystemsMap X
      (t ≫ subprestackMap Z hS) : reducedSystems x i ⟶ localSystems X Z)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (localSystems X Z)
  have := pointSlice.quasicategory_base (reducedSystems x (i ≫ t ≫ subprestackMap Z hS))
  obtain ⟨θ, hθ, hθ₁, -⟩ :=
    exists_isPointwiseEquivalence_reducedSystems x hJ hS hSJ ht (i := i)
  exact (congrArg (fun m => IsAffineMorphism (Hom.points m)) hθ₁).mp
    ((FurtherTheory.isAffineMorphism_equivalence (FurtherTheory.isEquivalence_of_pointwise hθ)).comp
      (isAffineMorphism_fst_of_isAffineMorphism _ hb))

end MainEquivalence

end
