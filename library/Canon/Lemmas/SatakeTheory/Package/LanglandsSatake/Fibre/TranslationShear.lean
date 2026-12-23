import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RationalSliceZeros
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationLocal

/-!
# The translation as a shear and a product

At a point `ε` of the parameters the translation of the product is an automorphism over the
parameters that fixes the slice at `ε`, followed by the product of the translation by `ε s` with
the involution of the parameters.  A map over a map of the parameters carries functions of the
parameters to their images.

## Main results

* `LanglandsSatake.appTop_parameterFunction`: functions of the parameters along such a map.
* `LanglandsSatake.exists_translation_shear`: the factorisation.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R R' : Type u} [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R']

/-- **Functions of the parameters along a map over a map of the parameters.** -/
theorem appTop_parameterFunction {X Y : Over (Spec (CommRingCat.of k))} (φ : R →ₐ[k] R')
    (g : Y ⨯ baseOver k R' ⟶ X ⨯ baseOver k R) (hg : g ≫ prod.snd = prod.snd ≫ baseMap k φ)
    (r : R) : g.left.appTop (parameterFunction X r) = parameterFunction Y (φ r) := by
  have h := congrArg (fun f => f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) hg
  simp only [Over.comp_left, Scheme.Hom.comp_appTop] at h
  refine h.trans (congrArg ((prod.snd : Y ⨯ baseOver k R' ⟶ _).left.appTop) ?_)
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm r

variable (ρ : MatrixRealisation k H) (N : ℕ) {σ : R →ₐ[k] R} {s : R}
  (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s) (ε : R →ₐ[k] k)

/-- **The translation is a shear fixing the slice at `ε` and a product.** -/
theorem exists_translation_shear :
    ∃ (t : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k)
      (h : ρ.latticeAmbient N k ⨯ baseOver k R ≅ ρ.latticeAmbient N k ⨯ baseOver k R),
      t.hom = ρ.linearTranslation N (fun j => slotTranslation ρ N (ε s) j)
          (slotTranslation_rightInverse ρ N (ε s)) ∧
        (productTranslation ρ N hσ hs).hom = h.hom ≫ prod.map t.hom (baseMap k σ) ∧
        rationalSlice ε (ρ.latticeAmbient N k) ≫ h.hom = rationalSlice ε (ρ.latticeAmbient N k) ∧
        h.hom ≫ prod.snd = prod.snd := by
  let τ := productTranslation ρ N hσ hs
  let T : ∀ ε : R →ₐ[k] k, ρ.latticeAmbient N k ⟶ ρ.latticeAmbient N k := fun ε =>
    ρ.linearTranslation N (fun j => slotTranslation ρ N (ε s) j)
      (slotTranslation_rightInverse ρ N (ε s))
  have hττ : τ.hom ≫ τ.hom = 𝟙 _ := τ.hom_inv_id
  have hεσ : (ε.comp σ).comp σ = ε := by rw [AlgHom.comp_assoc, hσ, AlgHom.comp_id]
  have key : ∀ ε : R →ₐ[k] k, (ε.comp σ).comp σ = ε → T ε ≫ T (ε.comp σ) = 𝟙 _ := fun ε hε => by
    have h := rationalSlice_productTranslation ρ N hσ hs (ε.comp σ)
    rw [hε] at h
    have h' := congrArg (fun f => f ≫ τ.hom) (rationalSlice_productTranslation ρ N hσ hs ε)
    simp only [Category.assoc, hττ, Category.comp_id, τ, h] at h'
    have h'' := (congrArg (· ≫ prod.fst) h').symm
    simp only [rationalSlice, prod.comp_lift] at h''
    erw [prod.lift_fst, prod.lift_fst] at h''
    exact h''
  have hσσ : baseMap k σ ≫ baseMap k σ = 𝟙 (baseOver k R) := by
    rw [baseMap_comp_baseMap, hσ]
    exact Over.OverMorphism.ext (Spec.map_id _)
  have hT₁ := key ε hεσ
  have hT₂ : T (ε.comp σ) ≫ T ε = 𝟙 _ :=
    (congrArg (fun e => T (ε.comp σ) ≫ T e) hεσ.symm).trans (key _ (by rw [hεσ]))
  let t : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k := ⟨T ε, T (ε.comp σ), hT₁, hT₂⟩
  let m : ρ.latticeAmbient N k ⨯ baseOver k R ≅ ρ.latticeAmbient N k ⨯ baseOver k R :=
    prod.mapIso t ⟨baseMap k σ, baseMap k σ, hσσ, hσσ⟩
  refine ⟨t, τ ≪≫ m.symm, rfl, ?_, ?_, ?_⟩
  · change τ.hom = (τ.hom ≫ m.inv) ≫ m.hom
    rw [Category.assoc, m.inv_hom_id, Category.comp_id]
  · change rationalSlice ε _ ≫ τ.hom ≫ m.inv = _
    rw [← Category.assoc, rationalSlice_productTranslation, Category.assoc]
    refine Limits.prod.hom_ext ?_ ?_
    · simp only [rationalSlice, m, t, T, prod.comp_lift, Category.assoc, prod.mapIso_inv,
        prod.lift_map]
      erw [prod.lift_fst, prod.lift_fst]
      exact hT₁
    · simp only [rationalSlice, m, t, prod.mapIso_inv, Category.assoc, prod.map_snd,
        prod.lift_snd, prod.lift_snd_assoc, baseMap_comp_baseMap, hεσ]
      rw [← Category.assoc, comp_toBaseOver]
  · change (τ.hom ≫ m.inv) ≫ prod.snd = _
    simp only [m, prod.mapIso_inv, Category.assoc, prod.map_snd]
    rw [← Category.assoc, productTranslation_snd, Category.assoc, hσσ, Category.comp_id]

end SatakePackage.LanglandsSatake

end
