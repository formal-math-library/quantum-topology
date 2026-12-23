import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTranslation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyMaps

/-!
# The translation on the product of the ambient with the parameters

The ambient over an algebra `R` is the product of the ambient with the spectrum of `R`, and the
fibre at a rational point is the section at that point.  On the product the translation is an
automorphism over the involution of the parameters; on the section at a point it is the substitution
`t ↦ t + s` followed by the section at the opposite point, and it fixes the section at the origin.

## Main definitions

* `LanglandsSatake.productTranslation`: the translation on the product.

## Main results

* `LanglandsSatake.productTranslation_snd`, `LanglandsSatake.rationalSlice_productTranslation`.
* `LanglandsSatake.rationalSlice_productTranslation_eq_self`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {R : Type u} [CommRing R] [Algebra k R]

/-- The fibre of the family at a point is the section at the point. -/
theorem familySlice_lift (ε : R →ₐ[k] k) :
    ρ.familySlice N ε ≫ prod.lift (ρ.ambientProjection N R) (familyParameter ρ R N) =
      rationalSlice ε (ρ.latticeAmbient N k) := by
  rw [rationalSlice, prod.comp_lift, ρ.familySlice_projection]
  exact congrArg (prod.lift _) (Over.OverMorphism.ext (ρ.ambientMap_hom N _ _ _))

variable {σ : R →ₐ[k] R} {s : R} (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s)

/-- **The translation on the product**, over the involution of the parameters. -/
def productTranslation :
    ρ.latticeAmbient N k ⨯ parameterSpace (k := k) R ≅
      ρ.latticeAmbient N k ⨯ parameterSpace (k := k) R :=
  haveI := isIso_familySource_lift ρ R N
  (asIso (prod.lift (ρ.ambientProjection N R) (familyParameter ρ R N))).symm ≪≫
    familyTranslation ρ N hσ hs ≪≫
      asIso (prod.lift (ρ.ambientProjection N R) (familyParameter ρ R N))

theorem productTranslation_snd :
    (productTranslation ρ N hσ hs).hom ≫ prod.snd = prod.snd ≫ baseMap k σ := by
  have := isIso_familySource_lift ρ R N
  simp only [productTranslation, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    prod.lift_snd, IsIso.inv_comp_eq, prod.lift_snd_assoc]
  exact Over.OverMorphism.ext (familyTranslation_hom_hom ρ N hσ hs)

/-- **At a point** the translation is `t ↦ t + s` followed by the section at the opposite point. -/
theorem rationalSlice_productTranslation (ε : R →ₐ[k] k) :
    rationalSlice ε (ρ.latticeAmbient N k) ≫ (productTranslation ρ N hσ hs).hom =
      ρ.linearTranslation N (fun j => slotTranslation ρ N (ε s) j)
          (slotTranslation_rightInverse ρ N (ε s)) ≫
              rationalSlice (ε.comp σ) (ρ.latticeAmbient N k) := by
  have := isIso_familySource_lift ρ R N
  simp only [productTranslation, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  rw [← familySlice_lift ρ N ε, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    familySlice_familyTranslation, Category.assoc, familySlice_lift]

/-- **At the origin** the translation fixes the section. -/
theorem rationalSlice_productTranslation_eq_self {ε : R →ₐ[k] k} (h0 : ε s = 0)
    (hε : ε.comp σ = ε) :
    rationalSlice ε (ρ.latticeAmbient N k) ≫ (productTranslation ρ N hσ hs).hom = rationalSlice ε
        (ρ.latticeAmbient N k) := by
  have := isIso_familySource_lift ρ R N
  simp only [productTranslation, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  rw [← familySlice_lift ρ N ε, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    familySlice_familyTranslation_eq_self ρ N hσ hs h0 hε]

end SatakePackage.LanglandsSatake

end
