import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariancePush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LiftLocalGraph
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportPush

/-!
# The local form of an invariant module

Let `r, p : Z' ⟶ Z` be smooth of one relative dimension, let `i : X ⟶ V` be a closed subvariety
of an open of `Z`, smooth by `π` over `B`, and let `θ : X ⟶ Z'` be a map with `r θ` the inclusion
and `p θ = s π` for some `s : B ⟶ Z`: the translations move the section `s` to all of `X`. Then a
holonomic module invariant along `r` and `p` and supported on `X` in `V` is there the direct
image of the inverse image along `π` of a module on `B`, which vanishes where it does along `s`.

## Main results

* `LanglandsSatake.exists_restrict_iso_embeddingImage_transferPullback`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]

/-- The extraordinary inverse images along `r` and `p` of an invariant module agree. -/
theorem nonempty_shriekPullback_iso_of_isInvariantAlong {Z Z' : SmoothVariety k} (r p : Z' ⟶ Z)
    (e : ℕ) [SmoothOfRelativeDimension e (toSchemeHom r)]
    [SmoothOfRelativeDimension e (toSchemeHom p)]
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (hM : isQuasicoherentDModule Z.obj M) (h : IsInvariantAlong r.hom p.hom M) :
    Nonempty ((shriekPullback r.hom).obj ((singleFunctor _ 0).obj M) ≅
      (shriekPullback p.hom).obj ((singleFunctor _ 0).obj M)) := by
  have := Z.property.1
  have := Z'.property.1
  have := Z'.property.2.2
  have : SmoothOfRelativeDimension e r.hom.left :=
    ‹SmoothOfRelativeDimension e (toSchemeHom r)›
  have : SmoothOfRelativeDimension e p.hom.left :=
    ‹SmoothOfRelativeDimension e (toSchemeHom p)›
  have : Smooth r.hom.left := SmoothOfRelativeDimension.smooth e _
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth e _
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨er⟩ := nonempty_iso_of_isUniversal (isUniversal_transferUnit r.hom hM) hφ
  obtain ⟨ep⟩ := nonempty_iso_of_isUniversal hψ (isUniversal_transferUnit p.hom hM)
  exact ⟨(shriekPullbackSmoothIso r.hom e).app _ ≪≫ (shiftFunctor _ (e : ℤ)).mapIso
    ((derivedInverseImageSingleIso r.hom 0).app M ≪≫ (singleFunctor _ 0).mapIso (er ≪≫ ep) ≪≫
      ((derivedInverseImageSingleIso p.hom 0).app M).symm) ≪≫
    ((shriekPullbackSmoothIso p.hom e).app _).symm⟩

variable [IsAlgClosed k] {Z Z' X B : SmoothVariety k}
  (r p : Z' ⟶ Z) (V : Z.obj.left.Opens) (i : X ⟶ restrictOpen Z V)
  [IsClosedImmersion (toSchemeHom i)] (π : X ⟶ B) (s : B ⟶ Z) (θ : X ⟶ Z') (d e : ℕ)
  [SmoothOfRelativeDimension d (toSchemeHom π)] [SmoothOfRelativeDimension e (toSchemeHom r)]
  [SmoothOfRelativeDimension e (toSchemeHom p)]
  (hr : θ ≫ r = i ≫ openInclusion Z V) (hp : θ ≫ p = π ≫ s)
  {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
  (hM : haveI := Z.property.1; IsHolonomicDModule M) (hinv : IsInvariantAlong r.hom p.hom M)
  (D : Z.obj.left.Opens) (hD : IsZeroOn M D)
  (hrange : ∀ q : (restrictOpen Z V).obj.left, V.ι q ∈ D ∨ q ∈ Set.range (toSchemeHom i))

include hr hp hM hinv hD hrange d e θ in
/-- **The local form of an invariant module**: over `V` it is the direct image of the inverse
image along `π` of a holonomic module on `B`, vanishing where `s` lands in the vanishing of it. -/
theorem exists_restrict_iso_embeddingImage_transferPullback :
    haveI := B.property.1
    ∃ T : SheafOfModules.{u} (differentialOperatorSheaf B.obj), IsHolonomicDModule T ∧
      (∀ W : Z.obj.left.Opens, IsZeroOn M W → IsZeroOn T (toSchemeHom s ⁻¹ᵁ W)) ∧
      Nonempty ((restrictDModules (openInclusion Z V).hom).obj M ≅
        (transferBimoduleLeft i.hom).embeddingImage.obj
          ((transferBimodule π.hom).sheafTensorOnSheaves.obj T)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have := B.property.1
  have := X.property.1
  have := X.property.2.2
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  let O := I.operations
  let A : Hol.{u + 1} Z := ⟨_, holonomicComplexes_single Z.obj hM⟩
  let K : Hol.{u + 1} B := (hP.holPull s).obj A
  let j := openInclusion Z V
  have hvan : ∀ {W : Z.obj.left.Opens}, IsZeroOn M W → O.vanishesOn Z W A := fun {W} hW =>
    (vanishesOn_single_iff I W A hM.isQuasicoherent (Iso.refl _)).2 hW
  obtain ⟨u₁⟩ := nonempty_push_pull_iso_of_vanishesOn hP I i (toSchemeHom j ⁻¹ᵁ D) hrange
    (M := (hP.holPull j).obj A) (O.vanishesOn_pull j (hvan hD))
  obtain ⟨w⟩ := nonempty_shriekPullback_iso_of_isInvariantAlong r p e hM.isQuasicoherent hinv
  let w' : (hP.holPull r).obj A ≅ (hP.holPull p).obj A :=
    (holonomicComplexes _).fullyFaithfulι.preimageIso w
  let f : (hP.holPull i).obj ((hP.holPull j).obj A) ≅ (hP.holPull π).obj K :=
    (O.pullComp i j).some.app A ≪≫ (eqToIso (congrArg hP.holPull hr.symm)).app A ≪≫
      ((O.pullComp θ r).some.app A).symm ≪≫ (hP.holPull θ).mapIso w' ≪≫
      (O.pullComp θ p).some.app A ≪≫ (eqToIso (congrArg hP.holPull hp)).app A ≪≫
      ((O.pullComp π s).some.app A).symm
  obtain ⟨c⟩ := nonempty_restrict_homology_iso_of_localForm (P := hP) V i A
    ((hP.holPull π).obj K) (u₁.symm ≪≫ (hP.holPush i).mapIso f) 0
  have : SmoothOfRelativeDimension d π.hom.left :=
    ‹SmoothOfRelativeDimension d (toSchemeHom π)›
  have : Smooth (toSchemeHom π) := SmoothOfRelativeDimension.smooth d π.hom.left
  obtain ⟨g⟩ := nonempty_homology_derivedInverseImage_iso π K.property (d : ℤ)
  let T := (homologyFunctor _ (d : ℤ)).obj K.obj
  refine ⟨T, K.property.2 _, fun W hW => ?_,
    (nonempty_pull_single_iso_iff (Z := Z) V i _ _).1
      ⟨(shriekPullback j.hom).mapIso ((singleFunctor _ 0).mapIso
        ((singleFunctorCompHomologyFunctorIso _ 0).app M).symm) ≪≫ c ≪≫
        (directImage i.hom).mapIso ((singleFunctor _ 0).mapIso
          ((homologyFunctor _ 0).mapIso ((shriekPullbackSmoothIso π.hom d).app K.obj) ≪≫
            ((homologyFunctor _ 0).shiftIso (d : ℤ) 0 d (by omega)).app _ ≪≫ g))⟩⟩
  let jW := openInclusion B (toSchemeHom s ⁻¹ᵁ W)
  have hK : IsZero ((hP.holPull jW).obj K) := O.vanishesOn_pull s (hvan hW)
  have : IsOpenImmersion jW.hom.left :=
    inferInstanceAs (IsOpenImmersion (toSchemeHom s ⁻¹ᵁ W).ι)
  have : Smooth (toSchemeHom jW) := inferInstanceAs (Smooth (toSchemeHom s ⁻¹ᵁ W).ι)
  have := (restrictOpen B (toSchemeHom s ⁻¹ᵁ W)).property.1
  have := (restrictOpen B (toSchemeHom s ⁻¹ᵁ W)).property.2.2
  obtain ⟨h⟩ := nonempty_homology_derivedInverseImage_iso jW K.property (d : ℤ)
  have hz := isZeroOn_range_of_isZero_transferPullback jW.hom
    (((homologyFunctor _ (d : ℤ)).map_isZero ((isZero_shriekPullback_iff jW.hom _).1
      ((holonomicComplexes _).ι.map_isZero hK))).of_iso h.symm)
  rwa [show jW.hom.left.opensRange = toSchemeHom s ⁻¹ᵁ W from Scheme.Opens.opensRange_ι _] at hz

end SatakePackage.LanglandsSatake

end
