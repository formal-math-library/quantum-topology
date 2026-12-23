import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SchemeImages
import Canon.Lemmas.MainEquivalence.CasselmanShalika.RestrictedArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# Images of families of loops in the affine Grassmannian

A family of loops over a smooth algebra maps to a smooth scheme of lattices.  So crystals with unit
values on the family have universal arrows to inverse image from the affine Grassmannian: their `!`
images.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_ofLoop`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsSatake
  LanglandsSpectral LanglandsStatement SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}

include hH P in
/-- **Crystals with unit values on smooth affine families of loops have `!` images** on the affine
Grassmannian. -/
theorem exists_isUniversalArrowTo_ofLoop {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    (g : LoopGroup k H A)
    {M : (QCoh (ofFunctor (coyoneda.obj (op A))).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : HasUnitValues M) :
    ∃ (W : sheafColours (framedChains k H 1).deRham)
      (η : (toSheafColours _).obj (hoObj M) ⟶
        (colourPullback (deRhamMap (LoopFamily.ofLoop g).point)).obj W),
      (colourPullback (deRhamMap (LoopFamily.ofLoop g).point)).IsUniversalArrowTo η := by
  have := hH.1
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨N, hN⟩ := exists_hasLevel ρ g
  let G := restrictPointsLift (hP := lineLevel_of_hom) (LoopFamily.ofLoop g).point
    fun z => (hN N le_rfl).push z.2
  let Φ := (framedLinePoint ρ N).functor
  let ι := restrictPointsι (framedChains k H 1) (lineLevel ρ N) lineLevel_of_hom
  have hΦ : IsLocusCover Φ _ := isLocusCover_framedLinePoint hH P
  have hι : IsLocusCover ι _ := isLocusCover_lines
  obtain ⟨K, η, hη⟩ : ∃ (K : Crystals _) (η : hoObj M ⟶
      (crystalPullback Φ ⋙ crystalPullback G).obj K),
        (crystalPullback Φ ⋙ crystalPullback G).IsUniversalArrowTo η := by
    rw [← crystalPullback_comp]
    exact exists_isUniversalArrow_deRhamMap_scheme _ hM
  have (O : Set _) : ObjectProperty.IsClosedUnderIsomorphisms
      (ZeroOver (T := schemePointsPrestack (ρ.latticeAmbient N k)) O) :=
    ⟨fun e h => ZeroOver.of_iso h e⟩
  have h := isUniversalArrowTo_of_comp (Z := ZeroOver _) hΦ.bijective_crystalPullback_map
    hΦ.exists_crystalPullback_iso hη
  obtain ⟨K', hK', ⟨i⟩⟩ := hι.exists_crystalPullback_iso ((crystalPullback Φ).obj K)
  obtain ⟨_, _, h'⟩ : ∃ (K' : Crystals _) (η' : hoObj M ⟶ (crystalPullback (G.comp ι)).obj K'),
      (crystalPullback (G.comp ι)).IsUniversalArrowTo η' := by
    rw [crystalPullback_comp]
    exact ⟨_, _, isUniversalArrowTo_comp_of_prop (I := crystalPullback ι) (G := crystalPullback G)
      hι.bijective_crystalPullback_map hK' ((Functor.IsUniversalArrowTo.postcomp_iff i.inv η).2 h)⟩
  exact ⟨_, _, (isUniversalArrowTo_colourPullback_iff _ _).2 h'⟩

end SatakeTheory.MainEquivalence

end
