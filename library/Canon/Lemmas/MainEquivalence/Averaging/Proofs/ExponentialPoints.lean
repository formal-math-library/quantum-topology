import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SpectrumPoints
import Canon.Lemmas.LanglandsSpectral.RK1.Comonadic.Proofs.GmUnitSplitting
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PointValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# The exponential on affine schemes

Functions on a prestack with a smooth point pull the exponential crystal back to a crystal that is
not zero.  So a crystal on a scheme that restricts to the exponential of a function on an affine
scheme is not zero at the rational points of the latter.

## Main results

* `SatakeTheory.MainEquivalence.not_isZero_exponential`
* `SatakeTheory.MainEquivalence.not_isZero_pullback_point`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory DerivedGeometry Opposite
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsSpectral (fieldCoordinates)
open LanglandsStatement (IsExponentialCrystal)
open SatakeTheory.OneLabel (crystalPullback crystalPullback_comp)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {A : CommAlgCat.{u} k}

/-- Points of a scheme over an algebra as maps from the spectrum. -/
theorem ofFunctorMap_coyonedaEquiv_symm {Y : Over (Spec (CommRingCat.of k))}
    (f : (algSpec (.of k)).obj (op A) ⟶ Y) : ofFunctorMap (coyonedaEquiv.symm f :
      coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj Y) =
        (ofFunctorMap (toSpectrumPoints A)).comp
          (ofFunctorMap ((Scheme.schemePoints (.of k)).map f)) :=
  congrArg ofFunctorMap (coyonedaEquiv_symm_eq f)

/-- Points of a scheme over another algebra. -/
theorem ofFunctorMap_coyonedaEquiv_symm_map {Y : Over (Spec (CommRingCat.of k))}
    (f : (algSpec (.of k)).obj (op A) ⟶ Y) {B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (ofFunctorMap (coyoneda.map φ.op)).comp (ofFunctorMap (coyonedaEquiv.symm f :
      coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj Y)) =
        (ofFunctorMap (toSpectrumPoints B)).comp (ofFunctorMap
          ((Scheme.schemePoints (.of k)).map ((algSpec (.of k)).map φ.op ≫ f))) := by
  rw [← ofFunctorMap_coyonedaEquiv_symm]
  exact congrArg ofFunctorMap
    (coyonedaEquiv_symm_map (F := (Scheme.schemePoints (.of k)).obj Y) φ f).symm

/-- Functions on the spectrum of an algebra. -/
theorem exists_comp_eq_functionMap (χ : A) :
    ∃ χ' : (schemePrestack ((algSpec (.of k)).obj (op A))).toBasedCategory ⥤ᵇ
        (affineLine k).toBasedCategory,
      (ofFunctorMap (toSpectrumPoints A)).comp χ' = functionMap χ := by
  let hf := algSpec.fullyFaithful (R := .of k)
  let β : (Scheme.schemePoints (.of k)).obj ((algSpec (.of k)).obj (op A)) ⟶ coyoneda.obj (op A) :=
    { app := fun R => TypeCat.ofHom fun g => (hf.preimage g).unop
      naturality := fun R S φ => by
        ext g
        exact congrArg Quiver.Hom.unop (hf.map_injective ((hf.map_preimage _).trans
          (((algSpec (.of k)).map_comp φ.op (hf.preimage g)).trans (congrArg
            ((algSpec (.of k)).map φ.op ≫ ·) (hf.map_preimage g))).symm)) }
  have h : toSpectrumPoints A ≫ β = 𝟙 _ := by
    ext R g
    exact congrArg Quiver.Hom.unop (hf.map_injective
      ((hf.map_preimage _).trans (Category.comp_id ((algSpec (.of k)).map g.op))))
  let ψ : coyoneda.obj (op A) ⟶ forget (CommAlgCat.{u} k) := coyonedaEquiv.symm χ
  exact ⟨ofFunctorMap (β ≫ ψ), congrArg (fun α => ofFunctorMap (α ≫ ψ)) h⟩

variable [CharZero k] {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {χ : A}
  {χ' : (schemePrestack ((algSpec (.of k)).obj (op A))).toBasedCategory ⥤ᵇ
    (affineLine k).toBasedCategory}
  (hχ : (ofFunctorMap (toSpectrumPoints A)).comp χ' = functionMap χ)

include hχ in
/-- Crystals along maps from the spectrum of an algebra. -/
theorem nonempty_functionMap_iso {Y : Over (Spec (CommRingCat.of k))}
    (f : (algSpec (.of k)).obj (op A) ⟶ Y) {M : HoCrystals (schemePrestack Y)}
    (i : (crystalPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map f))).obj M ≅
      hoObj ((Prestack.underlyingPullback (deRhamMap χ')).app _ e)) :
    Nonempty ((crystalPullback (ofFunctorMap (coyonedaEquiv.symm f :
      coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj Y))).obj M ≅
        (crystalPullback (functionMap χ)).obj (hoObj e)) := by
  rw [ofFunctorMap_coyonedaEquiv_symm f, ← hχ, crystalPullback_comp, crystalPullback_comp]
  exact ⟨(crystalPullback (ofFunctorMap (toSpectrumPoints A))).mapIso i⟩

omit hχ in
/-- **The exponential crystal along a function** is not zero. -/
theorem not_isZero_exponential (he : IsExponentialCrystal e) {X : ClassicalPrestack k}
    (χ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] [Nontrivial (X.p.obj w)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    ¬ IsZero ((crystalPullback χ).obj (hoObj e)) := fun h => by
  let : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) := fun R _ _ =>
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨i⟩ := he.nonempty_chartComplex_iso χ w c
  let E := moduleCrystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w)
  have h' {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Additive := inferInstance
  have : (chartRestriction w).Additive := h' _
  have hz : IsZero ((chartComplex w).obj _) := IsZero.of_full_of_faithful_of_isZero E _
    (((chartRestriction w).map_isZero h).of_iso (E.asEquivalence.counitIso.app _))
  exact not_subsingleton (X.p.obj w) (ModuleCat.subsingleton_of_isZero
    (((homologyFunctor _ 0).map_isZero (hz.of_iso i.symm)).of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).app _).symm))

omit hχ in
/-- Crystals that are the exponential on an affine scheme are not zero at rational points. -/
theorem not_isZero_pullback_point (he : IsExponentialCrystal e) (φ : A ⟶ CommAlgCat.of k k)
    {Y : Over (Spec (CommRingCat.of k))} {f : (algSpec (.of k)).obj (op A) ⟶ Y}
    {M : HoCrystals (schemePrestack Y)} (j : (crystalPullback (ofFunctorMap (coyonedaEquiv.symm f :
      coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj Y))).obj M ≅
        (crystalPullback (functionMap χ)).obj (hoObj e)) :
    ¬ IsZero ((crystalPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
      ((algSpec (.of k)).map φ.op ≫ f)))).obj M) := fun h => by
  have h₁ : IsZero ((crystalPullback ((ofFunctorMap (coyoneda.map φ.op)).comp (ofFunctorMap
      (coyonedaEquiv.symm f : coyoneda.obj (op A) ⟶ (Scheme.schemePoints (.of k)).obj Y)))).obj
        M) := by
    rw [ofFunctorMap_coyonedaEquiv_symm_map f φ, crystalPullback_comp]
    exact isZero_iff_zeroOver_univ.2 ((zeroOver_pullback_iff
      (G := ofFunctorMap (toSpectrumPoints (.of k k))) (O := Set.univ)).2
        fun y _ => isZero_iff_zeroOver_univ.1 h y trivial)
  rw [crystalPullback_comp] at h₁
  let w : (ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).obj := ⟨.of k k, 𝟙 _⟩
  have : Algebra.Smooth k ((ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).p.obj w) :=
    inferInstanceAs (Algebra.Smooth k k)
  have : Nontrivial ((ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).p.obj w) :=
    inferInstanceAs (Nontrivial k)
  refine not_isZero_exponential he ((ofFunctorMap (coyoneda.map φ.op)).comp (functionMap χ)) w
    (fieldCoordinates k) ?_
  rw [crystalPullback_comp]
  exact h₁.of_iso ((crystalPullback (ofFunctorMap (coyoneda.map φ.op))).mapIso j.symm)

end SatakeTheory.MainEquivalence

end
