import Canon.Lemmas.MainEquivalence.Punctured.Proofs.FiniteOrder
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.OrderedAgreement

/-!
# Lines on affine spaces that come from the base up to finite order

## Main result

* `MainEquivalence.exists_alongMap_eq_of_pow_eq`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral ClassicalLanglands
open SatakeTheory.MainEquivalence
open BunUnipotent (IsFreeExtension)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S R : CommAlgCat.{u} k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [IsDomain S] [Algebra.Smooth k S]

/-- **Classes on affine spaces that come from the base up to finite order** come from the base. -/
theorem exists_alongMap_eq_of_pow_eq {f : S ⟶ R} {n : ℕ} {x : Fin n → R} (hx : IsFreeExtension f x)
    {c : SheafClasses (affineBase R).deRham} {l : SheafClasses (affineBase S).deRham}
    (hl : IsUnit l) {r : ℕ} (hr : r ≠ 0) (h : c ^ r = alongMap f l ^ r) :
    ∃ l' : (SheafClasses (affineBase S).deRham)ˣ, l'.val ^ r = l ^ r ∧ c = alongMap f l'.val := by
  obtain ⟨l, rfl⟩ := hl
  obtain ⟨b, hb⟩ := (bijective_pullbackClass_toSpec R).2 (c * alongMap f l⁻¹.val)
  have h₁ : (c * alongMap f l⁻¹.val) ^ r = 1 := by
    rw [mul_pow, h, ← mul_pow, ← map_mul, l.mul_inv, map_one, one_pow]
  obtain ⟨b₀, hb₀, hb'⟩ := exists_inverseClass_eq_of_isFreeExtension hx (c := b) hr
    ((bijective_pullbackClass_toSpec R).1
      ((map_pow _ _ _).trans ((congrArg (· ^ r) hb).trans (h₁.trans (map_one _).symm))))
  have h₂ : pullbackClass (deRhamMap (toSpec S)) b₀ ^ r = 1 :=
    (map_pow (pullbackClass (deRhamMap (toSpec S))) b₀ r).symm.trans
      ((congrArg _ hb₀).trans (map_one _))
  refine ⟨(IsUnit.of_pow_eq_one h₂ hr).unit * l, ?_, ?_⟩
  · rw [Units.val_mul, IsUnit.unit_spec, mul_pow, h₂, one_mul]
  · have h₃ := (alongMap_toSpec f b₀).trans ((congrArg _ hb'.symm).trans hb)
    rw [Units.val_mul, IsUnit.unit_spec, map_mul, h₃, mul_assoc, ← map_mul, l.inv_mul, map_one,
      mul_one]

end MainEquivalence

end
