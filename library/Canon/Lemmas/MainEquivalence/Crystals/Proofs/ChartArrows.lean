import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalChart
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.ChartImages

/-!
# Universal arrows of crystals on affine schemes

Crystals on a prestack with an initial point, over a smooth algebra, are complexes of modules over
the operators.  So universal arrows between crystals on two such prestacks are universal arrows
between complexes.  A direct image is the direct image with compact support, up to a shift, if the
complex maps universally to its inverse image.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.HasCompactImage`: direct images with compact support.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isUniversalArrowTo_chartComplex`: crystals and complexes.
* `SatakeTheory.CoarseFunctor.Joint.HasCompactImage.of_bijective`: isomorphic algebras.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsSpectral (colourPullback sheafColours toSheafColours)

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- Universal arrows between isomorphic objects. -/
theorem exists_of_iso_of_iso {G : D ⥤ C} {M M' : C} {N N' : D} (i : M' ≅ M) (j : N ≅ N')
    (h : ∃ η : M ⟶ G.obj N, G.IsUniversalArrowTo η) :
    ∃ η : M' ⟶ G.obj N', G.IsUniversalArrowTo η :=
  let ⟨η, hη⟩ := h
  ⟨i.hom ≫ η ≫ G.map j.hom, (precomp_iff _ _).2 ((postcomp_iff _ _).2 hη)⟩

/-- Universal arrows between images under equivalences. -/
theorem exists_of_square {G : D ⥤ C} {G' : D' ⥤ C'} {K : C ⥤ C'} {U : D ⥤ D'} [K.IsEquivalence]
    [U.IsEquivalence] (e : G ⋙ K ≅ U ⋙ G') {M : C} {N : D}
    (h : ∃ ξ : K.obj M ⟶ G'.obj (U.obj N), G'.IsUniversalArrowTo ξ) :
    ∃ η : M ⟶ G.obj N, G.IsUniversalArrowTo η := by
  obtain ⟨ξ, hξ⟩ := h
  obtain ⟨η, hη⟩ := K.map_surjective (ξ ≫ e.inv.app N)
  refine ⟨η, (map_equivalence_iff e η).1 ?_⟩
  rw [hη, Category.assoc, e.inv_hom_id_app]
  exact (Category.comp_id ξ).symm ▸ hξ

end CategoryTheory.Functor.IsUniversalArrowTo

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The direct image of `M` along a map of algebras, shifted by `d`, is its direct image with
compact support: `M` maps universally to the inverse image. -/
def HasCompactImage {R A : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing A]
    [Algebra k A] (φ : R →ₐ[k] A)
    (M : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) (d : ℤ) : Prop :=
  ∃ η : M ⟶ (derivedPullback φ).obj (((directImage φ).obj M)⟦d⟧),
    (derivedPullback φ).IsUniversalArrowTo η

namespace HasCompactImage

variable {R A : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing A] [Algebra k A]
  {φ : R →ₐ[k] A} {M M' : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {d : ℤ}

theorem of_iso (i : M ≅ M') (h : HasCompactImage φ M d) : HasCompactImage φ M' d :=
  Functor.IsUniversalArrowTo.exists_of_iso_of_iso i.symm
    ((shiftFunctor _ d).mapIso ((directImage φ).mapIso i)) h

variable {R' A' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R'] [CommRing A']
  [Algebra k A'] [Algebra.Smooth k A] [Algebra.Smooth k A']

/-- **Direct images with compact support** over isomorphic algebras. -/
theorem of_bijective (hM : HasCompactImage φ M d) {τ : R' →ₐ[k] R} (hτ : Function.Bijective τ)
    {σ : A →ₐ[k] A'} (hσ : Function.Bijective σ) {φ' : R' →ₐ[k] A'} (h : (σ.comp φ).comp τ = φ') :
    HasCompactImage φ' ((derivedPullback σ).obj M) d := by
  subst h
  have : (derivedPullback σ).IsEquivalence :=
    isEquivalence_derivedPullback (k := k) (AlgEquiv.ofBijective σ hσ)
  have : (derivedPullback τ).IsEquivalence :=
    isEquivalence_derivedPullback (k := k) (AlgEquiv.ofBijective τ hτ)
  have : (directImage τ).IsEquivalence :=
    (directImageAdjunction τ).isEquivalence_right_of_isEquivalence_left
  let e : derivedPullback φ ⋙ derivedPullback σ ≅
      directImage τ ⋙ derivedPullback ((σ.comp φ).comp τ) :=
    derivedPullbackComp φ σ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (asIso (directImageAdjunction τ).counit).symm _ ≪≫
        Functor.isoWhiskerLeft (directImage τ) (derivedPullbackComp τ (σ.comp φ))
  obtain ⟨η, hη⟩ := hM
  refine Functor.IsUniversalArrowTo.exists_of_iso_of_iso (Iso.refl _) ?_
    ⟨_, (Functor.IsUniversalArrowTo.map_equivalence_iff e η).2 hη⟩
  let j : (directImage τ).obj ((directImage φ).obj M) ≅
      (directImage ((σ.comp φ).comp τ)).obj ((derivedPullback σ).obj M) :=
    (directImage τ).mapIso ((directImage φ).mapIso ((asIso (directImageAdjunction σ).unit).app M) ≪≫
      ((directImageComp φ σ).app _).symm) ≪≫ ((directImageComp τ (σ.comp φ)).app _).symm
  exact ((directImage τ).commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso j

end HasCompactImage

/-- **Universal arrows of crystals on affine schemes** are those of complexes of modules over the
operators. -/
theorem exists_isUniversalArrowTo_chartComplex [CharZero k] {Y Z : ClassicalPrestack k}
    (q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) {v : Y.obj} {z : Z.obj}
    [Algebra.Smooth k (Y.p.obj v)] [Algebra.Smooth k (Z.p.obj z)] (hv : Limits.IsInitial v)
    (hz : Limits.IsInitial z) (g : z ⟶ q.obj v) {φ : Z.p.obj z ⟶ Y.p.obj v} [Z.p.IsHomLift φ g]
    {N : StableHomotopy (isStableCategory_qcoh Y.deRham)}
    {N' : StableHomotopy (isStableCategory_qcoh Z.deRham)}
    (h : ∃ ξ : (toSheafColours Y.deRham).obj N ⟶
        (colourPullback (deRhamMap q)).obj ((toSheafColours Z.deRham).obj N'),
      (colourPullback (deRhamMap q)).IsUniversalArrowTo ξ) :
    ∃ η : (chartComplex v).obj N ⟶ (derivedPullback φ.hom).obj ((chartComplex z).obj N'),
      (derivedPullback φ.hom).IsUniversalArrowTo η := by
  let τ : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤ sheafColours Y.deRham :=
    toSheafColours _
  let τ' : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤ sheafColours Z.deRham :=
    toSheafColours _
  have : τ.IsEquivalence := isEquivalence_toSheafColours _
  have : τ'.IsEquivalence := isEquivalence_toSheafColours _
  have := isEquivalence_chartComplex fun y => ⟨⟨⟨hv.to y⟩, fun f => hv.hom_ext f _⟩⟩
  have := isEquivalence_chartComplex fun y => ⟨⟨⟨hz.to y⟩, fun f => hz.hom_ext f _⟩⟩
  obtain ⟨ξ, hξ⟩ := Functor.IsUniversalArrowTo.exists_of_square (K := τ) (U := τ')
    (toSheafColoursIso (deRhamMap q)) h
  obtain ⟨i⟩ := nonempty_hoPull_chartComplex_iso q g (φ := φ)
  exact ⟨_, (Functor.IsUniversalArrowTo.map_equivalence_iff i ξ).2 hξ⟩

end SatakeTheory.CoarseFunctor.Joint

end
