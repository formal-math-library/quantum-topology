import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.DenseTriviality
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LineValues
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TwistedCrystals
import Canon.Lemmas.MainEquivalence.Punctured.Homotopies
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularDomain
import Canon.Lemmas.MainEquivalence.Punctured.UnimodularSolutions

/-!
# Crystals of finite order on affine spaces and punctured affine spaces

A crystal of rank one and finite order has the same inverse images along homotopic maps. So on a
vector bundle over a smooth domain it comes from the base, and on the complement of the zero section
too, if the rank is at least two.

## Main results

* `MainEquivalence.inverseClass_eq_of_homotopy`: homotopic maps.
* `MainEquivalence.exists_inverseClass_eq_of_isFreeExtension`: affine spaces.
* `MainEquivalence.exists_inverseClass_eq`: punctured affine spaces.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry BunUnipotent
open DerivedGeometry.Prestack (SheafClasses pullbackClass exists_sheafClass_eq
  pullbackClass_sheafClass underlyingPullback_id)
open SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (pullbackClass_aeval_eq eq_one_of_pullbackClass_away)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images of classes along the identity. -/
theorem pullbackClass_id {Y : Prestack k} (c : SheafClasses Y) : pullbackClass (𝟙 Y) c = c := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, underlyingPullback_id]
  rfl

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R A : CommAlgCat.{u} k} [IsDomain R] [Algebra.Smooth k R]

/-- **Crystals of finite order have the same inverse images along homotopic maps.** -/
theorem inverseClass_eq_of_homotopy
    {c : SheafClasses (LanglandsStatement.schemeDeRham ((algSpec (.of k)).obj (op A)))} {m : ℕ}
    (hm : m ≠ 0) (hc : c ^ m = 1) {φ ψ : A ⟶ R} {χ : A ⟶ .of k (Polynomial R)}
    (h₀ : χ ≫ evalPolynomial 0 = φ) (h₁ : χ ≫ evalPolynomial 1 = ψ) :
    inverseClass ((algSpec (.of k)).map φ.op) c = inverseClass ((algSpec (.of k)).map ψ.op) c := by
  subst h₀ h₁
  have h (t : R) : inverseClass ((algSpec (.of k)).map (χ ≫ evalPolynomial t).op) c =
      inverseClass ((algSpec (.of k)).map (evalPolynomial t).op)
        (inverseClass ((algSpec (.of k)).map χ.op) c) :=
    (congrArg (fun f => inverseClass f c)
      ((algSpec (.of k)).map_comp (evalPolynomial t).op χ.op)).trans (inverseClass_comp _ _ _)
  have h' : inverseClass ((algSpec (.of k)).map χ.op) c ^ m = 1 := by
    rw [← map_pow, hc, map_one]
  rw [h, h]
  exact pullbackClass_aeval_eq hm h' 0 1

variable {p : R ⟶ A} {n : ℕ} {x : Fin n → A} (hx : IsFreeExtension p x)

include hx

/-- **Crystals of rank one and finite order on an affine space** come from the base. -/
theorem exists_inverseClass_eq_of_isFreeExtension
    {c : SheafClasses (LanglandsStatement.schemeDeRham ((algSpec (.of k)).obj (op A)))} {m : ℕ}
    (hm : m ≠ 0) (hc : c ^ m = 1) :
    ∃ c₀ : SheafClasses (LanglandsStatement.schemeDeRham ((algSpec (.of k)).obj (op R))),
      c₀ ^ m = 1 ∧ c = inverseClass ((algSpec (.of k)).map p.op) c₀ := by
  have : Algebra.Smooth k A := hx.smooth_of_smooth
  have : IsDomain A := hx.isDomain
  obtain ⟨z, ⟨hz, -⟩, -⟩ := hx R (𝟙 R) 0
  obtain ⟨χ, h₀, h₁⟩ := hx.exists_homotopy (φ := 𝟙 A) (ψ := z ≫ p)
    ((Category.comp_id p).trans (by rw [reassoc_of% hz]))
  refine ⟨inverseClass ((algSpec (.of k)).map z.op) c, by rw [← map_pow, hc, map_one], ?_⟩
  have h : inverseClass ((algSpec (.of k)).map (𝟙 A).op) c = c :=
    (congrArg (fun f => pullbackClass f c) ((congrArg _ ((algSpec (.of k)).map_id (op A))).trans
      ((Prestack.schemeDeRham k).map_id _))).trans (pullbackClass_id c)
  exact h.symm.trans ((inverseClass_eq_of_homotopy hm hc h₀ h₁).trans
    ((congrArg (fun f => inverseClass f c) ((algSpec (.of k)).map_comp p.op z.op)).trans
      (inverseClass_comp _ _ c)))

/-- **Crystals of rank one and finite order on a punctured vector bundle** of rank at least two come
from the base. -/
theorem exists_inverseClass_eq (hn : 2 ≤ n)
    {c : SheafClasses (LanglandsStatement.schemeDeRham
      ((algSpec (.of k)).obj (op (.of k (UnimodularCover x)))))} {m : ℕ} (hm : m ≠ 0)
    (hc : c ^ m = 1) :
    ∃ c₀ : SheafClasses (LanglandsStatement.schemeDeRham ((algSpec (.of k)).obj (op R))),
      c₀ ^ m = 1 ∧ c = inverseClass (unimodularMap x ≫ (algSpec (.of k)).map p.op) c₀ := by
  have : Algebra.Smooth k A := hx.smooth_of_smooth
  have : Algebra.Smooth k (UnimodularCover x) := Algebra.Smooth.comp k A (UnimodularCover x)
  have : IsDomain A := hx.isDomain
  let i₀ : Fin n := ⟨0, by omega⟩
  have : IsDomain (UnimodularCover x) := UnimodularCover.isDomain (hx.ne_zero i₀)
  let g := toUnimodular x (x i₀)
  have hg : g ≠ 0 := fun h₀ => by
    obtain ⟨s, ⟨-, hs, -⟩, -⟩ := hx.existsUnique_unimodular (𝟙 R) (a := 1) (b := Pi.single i₀ 1) (by
      simp [Pi.single_apply])
    exact zero_ne_one ((map_zero s.hom).symm.trans ((congrArg s.hom h₀).symm.trans (hs i₀)))
  let D := CommAlgCat.of k (Localization.Away g)
  have : Algebra.Smooth (UnimodularCover x) (Localization.Away g) := .of_isLocalization_Away g
  have : Algebra.Smooth k D := Algebra.Smooth.comp k (UnimodularCover x) (Localization.Away g)
  have : IsDomain D := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  let ι : CommAlgCat.of k (UnimodularCover x) ⟶ D :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g))
  obtain ⟨s, ψ, χ, χ', h₁, h₂, h₃, h₄⟩ :=
    hx.exists_homotopies hn (φ := ι) (IsLocalization.Away.algebraMap_isUnit g)
  have h₅ := (inverseClass_eq_of_homotopy hm hc h₁ h₂).trans
    (inverseClass_eq_of_homotopy hm hc h₃ h₄)
  let c₀ := inverseClass ((algSpec (.of k)).map s.op) c
  have hc₀ : c₀ ^ m = 1 := by rw [← map_pow, hc, map_one]
  let P := inverseClass (unimodularMap x ≫ (algSpec (.of k)).map p.op)
  let J := inverseClass ((algSpec (.of k)).map ι.op)
  have h₆ : J c = J (P c₀) := by
    have h : (algSpec (.of k)).map (s ≫ p ≫ toUnimodular x ≫ ι).op = (algSpec (.of k)).map ι.op ≫
        (unimodularMap x ≫ (algSpec (.of k)).map p.op) ≫ (algSpec (.of k)).map s.op := by
      simp only [op_comp, Functor.map_comp, Category.assoc]
    exact h₅.trans ((congrArg (fun f => inverseClass f c) h).trans ((inverseClass_comp _ _ c).trans
      (congrArg J (inverseClass_comp _ _ c))))
  have hP : P c₀ ^ m = 1 := by rw [← map_pow, hc₀, map_one]
  have h₇ : c * P c₀ ^ (m - 1) = 1 := by
    refine eq_one_of_pullbackClass_away hg
      ((IsUnit.of_pow_eq_one hc hm).mul ((IsUnit.of_pow_eq_one hP hm).pow _))
      (B := Localization.Away g) (show J (c * P c₀ ^ (m - 1)) = 1 from ?_)
    rw [map_mul, h₆, map_pow, mul_pow_sub_one hm, ← map_pow, hP, map_one]
  exact ⟨c₀, hc₀, by rw [← mul_one c, ← hP, ← pow_sub_one_mul hm, ← mul_assoc, h₇, one_mul]⟩

end MainEquivalence

end
