/-
The correction term of an abelian representation depends on the boundary word of the basis only.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.Casson.SameChartMarkings
import Canon.Lemmas.SU2Rep.TwistPairing

/-!
# The forms of the cup product and the boundary word

On a free group every 2-cocycle is a coboundary, so its Fox sum over a product of commutators
depends on the value of this product only.  Two bases of the group of a punctured surface with the
same boundary word therefore have the same hermitian forms, the same intersection form and the same
correction terms.

## Main results

* `ComparisonTheorems.Walker.foxSum_eq_of_commutatorProd_eq`: the Fox sums.
* `ComparisonTheorems.Walker.hermitianForm_eq_of_commutatorProd_eq`: the hermitian forms.
* `ComparisonTheorems.Walker.isCorrectionTerm_iff_of_commutatorWord_eq`: the correction terms.
-/

open Matrix SU2Rep
open scoped ComplexConjugate Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F ι : Type*} [Group F]

/-- In a free group the Fox sum of a 2-cocycle over a product of commutators depends on the value of
this product only. -/
theorem foxSum_eq_of_commutatorProd_eq (c : FreeGroupBasis ι F) (f : TwoCocycle F)
    {a b a' b' : Fin g → F} (h : commutatorProd a b g = commutatorProd a' b' g) :
    foxSum a b f.toFun = foxSum a' b' f.toFun := by
  set φ : F →* f.Ext := c.lift fun i => ⟨0, c i⟩ with hφ
  have hp : ∀ z, (φ z).elt = z := DFunLike.congr_fun
    (c.ext_hom ((TwoCocycle.Ext.proj f).comp φ) (MonoidHom.id _) fun i => by
      simp [hφ, TwoCocycle.Ext.proj])
  have hc : ∀ z w, f.toFun z w = (φ (z * w)).val - (φ z).val - (φ w).val := fun z w => by
    rw [map_mul, TwoCocycle.Ext.mul_val, hp, hp]
    ring
  rw [foxSum_congr a b hc, foxSum_congr a' b' hc, foxSum_coboundary a b fun z => (φ z).val,
    foxSum_coboundary a' b' fun z => (φ z).val, ← prod_take_ofFn_self, ← prod_take_ofFn_self]
  exact congrArg (fun z => (φ z).val - (φ 1).val) h

/-- The cocycle identity of the cup product. -/
theorem cup_add_cup {χ : F →* Circle} {z w : F → ℂ} (hz : IsCrossed χ z) (hw : IsCrossed χ w)
    (x y t : F) : cup χ z w y t + cup χ z w x (y * t) = cup χ z w (x * y) t + cup χ z w x y := by
  have hx : (χ x : ℂ) * conj (χ x : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  simp only [cup, hz x y, hw y t, map_mul, map_pow, map_add, Circle.coe_mul]
  linear_combination
    (-(conj (χ y : ℂ)) ^ 2 * conj (w t) * z y * ((χ x : ℂ) * conj (χ x : ℂ) + 1)) * hx

variable {a b a' b' : Fin g → F} {χ : F →* Circle} {z w : F → ℂ}

/-- The form of the cup product depends on the Fox sums of the 2-cocycles only. -/
theorem cupForm_eq_of_foxSum_eq
    (h : ∀ f : TwoCocycle F, foxSum a b f.toFun = foxSum a' b' f.toFun) (hz : IsCrossed χ z)
    (hw : IsCrossed χ w) : cupForm a b χ z w = cupForm a' b' χ z w := by
  have key : ∀ L : ℂ →ₗ[ℝ] ℝ, L (cupForm a b χ z w) = L (cupForm a' b' χ z w) := fun L => by
    have hL : ∀ p q : Fin g → F, L (cupForm p q χ z w) = foxSum p q fun x y => L (cup χ z w x y) :=
      fun p q => by
        simp only [cupForm, map_sum, map_sub, map_add]
        rfl
    rw [hL, hL]
    exact h ⟨fun x y => L (cup χ z w x y), fun x y t => by
      rw [← map_add, ← map_add, cup_add_cup hz hw]⟩
  exact Complex.ext (key Complex.reLm) (key Complex.imLm)

/-- The hermitian form depends on the Fox sums of the 2-cocycles only. -/
theorem hermitianForm_eq_of_foxSum_eq
    (h : ∀ f : TwoCocycle F, foxSum a b f.toFun = foxSum a' b' f.toFun) (hz : IsCrossed χ z)
    (hw : IsCrossed χ w) : hermitianForm a b χ z w = hermitianForm a' b' χ z w := by
  rw [hermitianForm, hermitianForm, cupForm_eq_of_foxSum_eq h hz hw,
    cupForm_eq_of_foxSum_eq h hw hz]

open Casson.IsCassonOrientation in
/-- The symplectic orientation depends on the Fox sums of the 2-cocycles only. -/
theorem isSymplecticOrientation_of_foxSum_eq {n : ℕ} [HasTraceCharts F n]
    (hab' : IsStandardGenerators a' b')
    (h : ∀ f : TwoCocycle F, foxSum a b f.toFun = foxSum a' b' f.toFun)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus F)} (ho : IsSymplecticOrientation a b o) :
    IsSymplecticOrientation a' b' o := by
  obtain ⟨hab, hall⟩ := ho
  have key : ∀ ρ u v, goldmanPairing hab ρ u v = goldmanPairing hab' ρ u v := fun ρ u v =>
    h (TwoCocycle.ofCupForm ρ u.2.2 v.2.2)
  have e : ∀ ρ (γ : Fin n → F),
      IsPositiveSymplecticFrame hab' ρ γ ↔ IsPositiveSymplecticFrame hab ρ γ := fun ρ γ => by
    simp only [IsPositiveSymplecticFrame, key]
  refine ⟨hab', fun ρ hρ => ?_⟩
  obtain ⟨⟨γ, hγ⟩, hp⟩ := hall ρ hρ
  exact ⟨⟨γ, (e ρ γ).2 hγ⟩, fun γ hγ => hp γ ((e ρ γ).1 hγ)⟩

/-- The hermitian form depends on the product of the commutators only. -/
theorem hermitianForm_eq_of_commutatorProd_eq (c : FreeGroupBasis ι F)
    (h : commutatorProd a b g = commutatorProd a' b' g) (hz : IsCrossed χ z) (hw : IsCrossed χ w) :
    hermitianForm a b χ z w = hermitianForm a' b' χ z w :=
  hermitianForm_eq_of_foxSum_eq (fun f => foxSum_eq_of_commutatorProd_eq c f h) hz hw

/-- The intersection form depends on the Fox sums of the 2-cocycles only. -/
theorem intersectionForm_eq_of_foxSum_eq
    (h : ∀ f : TwoCocycle F, foxSum a b f.toFun = foxSum a' b' f.toFun) (v v' : Additive F →+ ℝ) :
    intersectionForm a b v v' = intersectionForm a' b' v v' := by
  have hf : ∀ p q : Fin g → F, intersectionForm p q v v' =
      foxSum p q fun x y => v (Additive.ofMul x) * v' (Additive.ofMul y) := fun p q =>
    Finset.sum_congr rfl fun i _ => by
      simp only [ofMul_mul, ofMul_inv, map_add, map_neg]
      ring
  rw [hf, hf]
  exact h ⟨fun x y => v (Additive.ofMul x) * v' (Additive.ofMul y),
    fun x y t => by simp only [ofMul_mul, map_add]; ring⟩

/-- The intersection form depends on the product of the commutators only. -/
theorem intersectionForm_eq_of_commutatorProd_eq (c : FreeGroupBasis ι F)
    (h : commutatorProd a b g = commutatorProd a' b' g) (v v' : Additive F →+ ℝ) :
    intersectionForm a b v v' = intersectionForm a' b' v v' :=
  intersectionForm_eq_of_foxSum_eq (fun f => foxSum_eq_of_commutatorProd_eq c f h) v v'

/-- The unitary frames depend on the product of the commutators only. -/
theorem isUnitaryFrame_iff_of_commutatorProd_eq (c : FreeGroupBasis ι F)
    (h : commutatorProd a b g = commutatorProd a' b' g) (χ : F →* Circle)
    (e : Fin g ⊕ Fin g → F → ℂ) : IsUnitaryFrame a b χ e ↔ IsUnitaryFrame a' b' χ e :=
  and_congr_right fun he => by
    simp only [hermitianForm_eq_of_commutatorProd_eq c h (he _) (he _)]

open Casson.IsCassonOrientation in
/-- **The correction term and the basis.**  Two bases with the same boundary word have the same
correction terms. -/
theorem isCorrectionTerm_iff_of_commutatorWord_eq {c c' : FreeGroupBasis (Fin (2 * g)) F}
    (h : commutatorWord c = commutatorWord c') (Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ))
    (Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)) (χ : F →* Circle) (r : ℝ) :
    IsCorrectionTerm c Q₁ Q₂ χ r ↔ IsCorrectionTerm c' Q₁ Q₂ χ r := by
  rw [Casson.commutatorWord_eq, Casson.commutatorWord_eq] at h
  simp only [IsCorrectionTerm, IsChernNumber, isUnitaryFrame_iff_of_commutatorProd_eq c h,
    intersectionForm_eq_of_commutatorProd_eq c h]

end ComparisonTheorems.Walker

end
