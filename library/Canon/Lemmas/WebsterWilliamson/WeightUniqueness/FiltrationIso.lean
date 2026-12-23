import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseSteps

/-!
# Two weight filtrations of a perverse complex

Two weight filtrations of a complex, each by complexes that one shift makes perverse, are isomorphic
if perverse complexes of smaller weights have no maps to those of larger weights.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_weightFiltration_iso_of_eq_zero`
-/

open CategoryTheory Limits WebsterWilliamson QuotientStack WebsterWilliamson.SpectralObject

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- **Uniqueness of the weight filtration** of a shifted perverse complex, if there are no maps from
perverse complexes of weights at most `a` to those of weights at least `b > a`. -/
theorem nonempty_weightFiltration_iso_of_eq_zero
    (h : ∀ {X Y : Adic.RationalComplex S F E} {d a b : ℤ}, Adic.IsPerverse (X⟦d⟧) →
      Adic.IsPerverse (Y⟦d⟧) → Adic.HasWeightLE a X → Adic.HasWeightGE b Y → a < b →
        ∀ f : X ⟶ Y, f = 0)
    {K : Adic.RationalComplex S F E} {W W' : Adic.PureFiltration K} (hW : W.IsPerverse)
    (hW' : W'.IsPerverse) : Nonempty (W.toSpectralObject ≅ W'.toSpectralObject) := by
  have key {d : ℤ} {V V' : Adic.PureFiltration K}
      (hV : ∀ ⦃i j : EInt⦄ (h : i ≤ j), Adic.IsPerverse.shift d (V.quotient h))
      (hV' : ∀ ⦃i j : EInt⦄ (h : i ≤ j), Adic.IsPerverse.shift d (V'.quotient h)) :
      IsOrthogonal V.toSpectralObject V'.toSpectralObject :=
    isOrthogonal_of_graded V.finite V'.finite
      (fun i j ↦ h (hV _) (hV' _) (V.isPure i).1 (V'.isPure j).2)
      fun i j _ ↦ map_shift_eq_zero_of_isPerverse (hV _) (hV' _)
  obtain ⟨d, hd⟩ := hW
  obtain ⟨d', hd'⟩ := hW'
  let e := W.iso ≪≫ W'.iso.symm
  have hd ⦃i j : EInt⦄ (h : i ≤ j) : Adic.IsPerverse.shift d' (W.quotient h) := by
    by_cases hK : IsZero K
    · exact (Adic.IsPerverse.shift d').prop_of_iso ((hK.of_iso W'.iso).iso
        ((key hd hd).isZero_quotient (hK.of_iso W.iso) h)) (hd' bot_le)
    · have h₁ {a b : ℤ} (ha : Adic.IsPerverse.shift a K) (hb : Adic.IsPerverse.shift b K) :
          b ≤ a := by
        by_contra! hab
        exact hK ((IsZero.iff_id_eq_zero _).2 (eq_zero_of_isPerverse_shift ha hb hab _))
      have h₂ := (Adic.IsPerverse.shift d).prop_of_iso W.iso (hd bot_le)
      have h₃ := (Adic.IsPerverse.shift d').prop_of_iso W'.iso (hd' bot_le)
      exact (h₁ h₃ h₂).antisymm (h₁ h₂ h₃) ▸ hd h
  exact nonempty_iso (key hd hd) (key hd hd') (key hd' hd) (key hd' hd') e

end FurtherNotions.WebsterWilliamson
