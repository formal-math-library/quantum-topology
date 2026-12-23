import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CovectorFactors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalMultiples
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.PieceInduction
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SchemeImages

/-!
# Covectors of direct images come from local points

Let `T` be a proper scheme and `E` a crystal on `T × Z`.  The direct image on `Z` of a crystal over
a small piece of `T` is one of a crystal on the product of `Z` with projective lines, whose isolated
covectors are known.  By induction on the support every covector of the direct image of `E` comes
from a local point.

## Main results

* `SatakeTheory.MainEquivalence.exists_ambient`: crystals over a piece.
* `SatakeTheory.MainEquivalence.exists_mem_localPoints`: direct images of multiples of `E`.
* `SatakeTheory.MainEquivalence.nonempty_localPoints`: the direct image of `E`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry MonoidalCategory CartesianMonoidalCategory
  LanglandsTheory Pretriangulated
open DerivedGeometry.ClassicalPrestack (FunctorCovector ofFunctor)
open DerivedGeometry.Prestack (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {T Z Q : Over (Spec (CommRingCat.of k))}

instance [IsProper T.hom] : IsProper (snd T Z).left :=
  inferInstanceAs (IsProper (Limits.pullback.snd T.hom Z.hom))

variable [CharZero k]

/-- A crystal without a condition on the support. -/
theorem vanishesOff_univ (M : SchemeCrystals T) : vanishesOff T Set.univ M :=
  fun _ _ hp hR hU _ =>
    ((CoarseFunctor.nonempty_pointRange hR hp).elim fun _ h => hU h trivial).elim

/-- A crystal that lives on a subset lives on larger ones. -/
theorem vanishesOff_mono {U U' : Set T.left} (h : U ⊆ U') {M : SchemeCrystals T}
    (hM : vanishesOff T U M) : vanishesOff T U' M :=
  fun R p hp hR hU => hM R p hp hR (hU.trans (Set.compl_subset_compl.2 h))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A]

/-- **The projection from the product with a covector factor sees isolated covectors.** -/
theorem seesIsolatedCovectors_snd (hQ : IsCovectorFactor Q.hom) [Smooth Z.hom]
    (hZ : IsSeparatedFiniteType Z) :
    SeesIsolatedCovectors ((Scheme.schemePoints (.of k)).map (snd Q Z)) := by
  obtain ⟨_, _, h⟩ := hQ
  have hZQ : IsSeparatedFiniteType (Z ⊗ Q) := .of_isProper (productProjection Z Q.hom) hZ
  have : IsSeparated (Z ⊗ Q).hom := hZQ.1
  have : Smooth (Z ⊗ Q).hom := inferInstanceAs (Smooth (Limits.pullback.fst Z.hom Q.hom ≫ Z.hom))
  have h₁ : snd Q Z = (β_ Q Z).hom ≫ productProjection Z Q.hom := (braiding_hom_fst Q Z).symm
  rw [h₁, Functor.map_comp]
  exact (SeesIsolatedCovectors.of_isIso _).comp (h Z ‹_› hZ)
    (exists_schemeImage _ hZQ)

variable [IsProper T.hom] (hZ : IsSeparatedFiniteType Z)

include hZ

/-- **Direct images of crystals over a piece** are direct images from the product with a covector
factor. -/
theorem exists_ambient {F : SchemeCrystals (T ⊗ Z)} (φ : A →ₐ[k] End F)
    (p : LinePiece IsCovectorFactor T)
    (hF : vanishesOff (T ⊗ Z) ((fst T Z).left ⁻¹' Set.range p.incl) F) :
    ∃ (G : SchemeCrystals (p.ambient ⊗ Z)) (δ : A →ₐ[k] End G)
      (e : (schemeInverse (p.toScheme ▷ Z)).obj F ≅ (schemeInverse (p.toAmbient ▷ Z)).obj G),
      (∀ r, (schemeInverse (p.toScheme ▷ Z)).map (φ r) ≫ e.hom =
        e.hom ≫ (schemeInverse (p.toAmbient ▷ Z)).map (δ r)) ∧
      (∀ S : Set (T ⊗ Z).left, IsClosed S → vanishesOff (T ⊗ Z) S F →
        vanishesOff (p.ambient ⊗ Z) ((p.toAmbient ▷ Z).left '' ((p.toScheme ▷ Z).left ⁻¹' S)) G) ∧
      ∀ ⦃K : CommAlgCat.{u} k⦄ [IsDomain K] (χ : A →ₐ[k] K)
        ⦃z : ((Scheme.schemePoints (.of k)).obj Z).obj K⦄ (θ : FunctorCovector z),
        IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z)) φ χ θ ↔
          IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd p.ambient Z)) δ χ θ := by
  have hQ : IsSeparatedFiniteType (p.ambient ⊗ Z) := .of_isProper (snd p.ambient Z) hZ
  have : IsProper (p.toScheme ▷ Z).left := prop_whiskerRight @IsProper Z inferInstance
  have : IsClosedImmersion (p.toAmbient ▷ Z).left :=
    prop_whiskerRight @IsClosedImmersion Z inferInstance
  obtain ⟨V, j, i, hi, hr, hpb⟩ := exists_isPullback_whiskerRight Z p.toScheme p.isPullback
  have h₁ := isUniversalArrowTo_id_schemeInverse (p.toScheme ▷ Z) (.of_isProper (snd T Z) hZ) j i
    hpb F (hr ▸ hF)
  obtain ⟨G, σ, hσ⟩ : ∃ (G : SchemeCrystals (p.ambient ⊗ Z))
      (σ : (schemeInverse (p.toScheme ▷ Z)).obj F ⟶ (schemeInverse (p.toAmbient ▷ Z)).obj G),
      (schemeInverse (p.toAmbient ▷ Z)).IsUniversalArrowTo σ :=
    exists_schemeImage (p.toAmbient ▷ Z) hQ ((schemeInverse (p.toScheme ▷ Z)).obj F)
  obtain ⟨δ, hδ⟩ := hσ.exists_algHom (((schemeInverse (p.toScheme ▷ Z)).mapEndAlgHom F).comp φ)
  have : IsIso σ := isIso_schemeImage (p.toAmbient ▷ Z) hQ hσ
  refine ⟨G, δ, asIso σ, hδ, fun S hS hF => vanishesOff_schemeImage (p.toAmbient ▷ Z) hQ hσ
    (hS.preimage (p.toScheme ▷ Z).left.continuous).isLocallyClosed
    (vanishesOff_inverseImage (p.toScheme ▷ Z) hF), fun K _ χ z θ => ?_⟩
  have h₂ := isDirectImageCovector_comp_iff
    (f := (Scheme.schemePoints (.of k)).map (p.toScheme ▷ Z))
    (f' := (Scheme.schemePoints (.of k)).map (snd T Z))
    (α := ((schemeInverse (p.toScheme ▷ Z)).mapEndAlgHom F).comp φ) (β := φ) (χ := χ) h₁
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) (ζ := θ)
  have h₃ := isDirectImageCovector_comp_iff
    (f' := (Scheme.schemePoints (.of k)).map (snd p.ambient Z)) (χ := χ) hσ hδ (ζ := θ)
  rw [← h₂, ← h₃, ← Functor.map_comp, ← Functor.map_comp, whiskerRight_snd, whiskerRight_snd]

variable [IsNoetherianRing A] [Smooth Z.hom] {E : SchemeCrystals (T ⊗ Z)} {γ : A →ₐ[k] End E}
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {χ : A →ₐ[k] CommAlgCat.of k K}
  {z : ((Scheme.schemePoints (.of k)).obj Z).obj (.of k K)} {θ : FunctorCovector z}
  {S : Set T.left} (hS : IsClosed S) {N : SchemeCrystals T} {F : SchemeCrystals (T ⊗ Z)}
  {φ : A →ₐ[k] End F} (hφ : IsMultiple ((schemeInverse (fst T Z)).obj N) γ φ)

include hS hφ

/-- **Covectors of direct images of multiples over a piece** come from local points. -/
theorem exists_mem_localPoints_of_piece (p : LinePiece IsCovectorFactor T)
    (hp : Set.range p.incl ⊆ S) (hN : vanishesOff T (Set.range p.incl) N)
    (h : IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z)) φ χ θ) :
    ∃ s : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ T ⊗ Z, s ∈ localPoints γ χ θ ∧
      Set.range (s ≫ fst T Z).left ⊆ S := by
  have hF := hφ.vanishesOff (vanishesOff_inverseImage (fst T Z) hN)
  obtain ⟨G, δ, e, he, hG, h'⟩ := exists_ambient hZ φ p hF
  by_contra! hne
  have hQ : IsSeparatedFiniteType (p.ambient ⊗ Z) := .of_isProper (snd p.ambient Z) hZ
  have : Smooth p.ambient.hom := p.mem.2.1
  have : IsSeparated Z.hom := hZ.1
  have : Smooth (p.ambient ⊗ Z).hom :=
    inferInstanceAs (Smooth (Limits.pullback.fst p.ambient.hom Z.hom ≫ p.ambient.hom))
  have : IsSeparated (p.ambient ⊗ Z).hom := hQ.1
  have : IsClosedImmersion (p.toAmbient ▷ Z).left :=
    prop_whiskerRight @IsClosedImmersion Z inferInstance
  have hS' := hS.preimage (fst T Z).left.continuous
  have hG' := hG _ hS' (vanishesOff_mono (Set.preimage_mono hp) hF)
  have h₀ :
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd p.ambient Z)) δ χ θ = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hr := hx.2.range_subset (Field.toIsField K) ((p.toAmbient ▷ Z).left.isClosedMap _
      (hS'.preimage (p.toScheme ▷ Z).left.continuous)) hG'
    obtain ⟨y, rfl⟩ := ClosedSupport.liftsReducedPoints_of_isClosedImmersion (p.toAmbient ▷ Z)
      (.of k K) inferInstance x (hr.trans (Set.image_subset_range _ _))
    refine hne (y ≫ p.toScheme ▷ Z) (mem_localPoints e he hφ
      (vanishesOff_mono (Set.image_subset_range _ _) hG') (Field.toIsField K) hx) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨v, hv, hv'⟩ := hr ⟨w, rfl⟩
    obtain rfl : v = y.left w := (p.toAmbient ▷ Z).left.isClosedEmbedding.injective hv'
    exact hv
  rw [h', isDirectImageCovector_iff_nonempty (seesIsolatedCovectors_snd p.mem hZ)
    (exists_schemeImage (snd p.ambient Z) hZ G)
    (h₀ ▸ Set.finite_empty), h₀] at h
  exact Set.not_nonempty_empty h

variable (hline : IsCovectorFactor (projectiveLine k).hom)

include hline

/-- **Covectors of direct images of multiples** come from local points over the support. -/
theorem exists_mem_localPoints (hN : vanishesOff T S N)
    (h : IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z)) φ χ θ) :
    ∃ s : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ T ⊗ Z, s ∈ localPoints γ χ θ ∧
      Set.range (s ≫ fst T Z).left ⊆ S := by
  by_contra hne
  obtain ⟨P, _, β, _, hβ, hP⟩ := exists_isMultiple γ
  obtain ⟨_, _⟩ := exists_isTriangulated_inverse ((Scheme.schemePoints (.of k)).map (fst T Z))
  have h₁ : ¬ IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z))
      (β ((schemeInverse (fst T Z)).obj N)) χ θ := by
    refine forall_of_linePieces (T := T) IsCovectorFactor hline (fun _ _ _ _ => .prod)
      (fun N => ¬ IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z))
        (β ((schemeInverse (fst T Z)).obj N)) χ θ)
      (fun N hN h => h.not_isZero (P.map_isZero ((schemeInverse (fst T Z)).map_isZero hN))) ?_ hS
      (fun p hp N hN h => hne (exists_mem_localPoints_of_piece hZ hS (hP _) p hp hN h)) hN
    intro (D : Triangle (SchemeCrystals T)) (hD : D ∈ distTriang (SchemeCrystals T)) h₁ h₃ h₂
    exact (h₂.of_distTriang (exists_schemeImage (snd T Z) hZ)
      ((schemeInverse (fst T Z) ⋙ P).map_distinguished D hD) (hβ _) (hβ _)).elim h₁ h₃
  obtain ⟨i, hi⟩ := hφ.exists_iso (hP _)
  exact h₁ ((isDirectImageCovector_iff_of_iso i hi).1 h)

omit hZ hS hφ

/-- **Covectors of a direct image come from local points.** -/
theorem nonempty_localPoints [IsAffine Z.left] {M : SchemeCrystals Z} {β : A →ₐ[k] End M}
    {η : E ⟶ (schemeInverse (snd T Z)).obj M} (hη : (schemeInverse (snd T Z)).IsUniversalArrowTo η)
    (hγ : ∀ r, γ r ≫ η = η ≫ (schemeInverse (snd T Z)).map (β r))
    (h : IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (.of k)).obj Z))
      (x := (⟨_, z⟩ : ((Scheme.schemePoints (.of k)).obj Z).Elements)) β χ θ) :
    (localPoints γ χ θ).Nonempty := by
  have h₁ : IsMultiple ((schemeInverse (fst T Z)).obj
      (CoarseFunctor.unitObject ((schemeDeRham k).obj T))) γ γ :=
    isMultiple_unitObject.of_iso_left (eqToIso (CoarseFunctor.hoPull_obj_unitObject _).symm)
  obtain ⟨s, hs, -⟩ := exists_mem_localPoints ⟨inferInstance, inferInstance, inferInstance⟩
    isClosed_univ h₁ hline (vanishesOff_univ _) ((isDirectImageCovector_iff hη hγ).2 h)
  exact ⟨s, hs⟩

end SatakeTheory.MainEquivalence

end
