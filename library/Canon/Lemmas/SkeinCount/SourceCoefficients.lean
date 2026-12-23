/-
The skein of a plane region for counts is the skein over the Laurent polynomials with its
coefficients extended.
-/
import Canon.Lemmas.Homfly.FramedSkein.BaseChange
import Canon.Lemmas.SkeinCount.ThickenedRegion

/-!
# The coefficients of the skein

Ekholm and Shende define the skein over the Laurent polynomials in `a` and `z`.  The weights of
curves are rational and their counts are series in `z`, so `SkeinCount.CountSkein` has coefficients
in `ℚ[a^±]((z))`.  It is the skein of the source with its coefficients extended to this ring.

## Main result

* `SkeinCount.exists_sourceCoefficients`: the isomorphism.
-/

open Homfly (ClosedLink ClosedSkein FramedSkein)
open LaurentPolynomial (C T)
open Skein SkeinStructure.PlacedSkein
open scoped LaurentPolynomial LaurentSeries Manifold TensorProduct

noncomputable section

namespace SkeinCount

/-- **The coefficients of the source**: let the inner variable of `ℤ[a^±][z^±]` be `a` and the outer
one `z`.  The framed HOMFLYPT skein of the thickened surface over this ring becomes
`SkeinCount.CountSkein` when its coefficients are extended to `ℚ[a^±]((z))`. -/
theorem exists_sourceCoefficients (F : Set ℂ) :
    ∃ _ : Algebra ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩,
      algebraMap ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ (C (T 1)) = framingVar ∧
      algebraMap ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ (T 1) = HahnSeries.single 1 1 ∧
      ∃ e : ℚ[T;T⁻¹]⸨X⸩ ⊗[ℤ[T;T⁻¹][T;T⁻¹]] FramedSkein (thickeningOrientation F)
          (C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]) (T 1) (C (T 1 - T (-1)) * T (-1))
            ≃ₗ[ℚ[T;T⁻¹]⸨X⸩] CountSkein F,
        ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → thickening F} (hb : IsBandFamily (𝓡 3) b) {L : ClosedLink F},
          IsBandsOf Subtype.val b L.1 →
            e (1 ⊗ₜ FramedSkein.mk _ _ _ _ b hb) = ClosedSkein.mk 1 framingVar⁻¹ _ L := by
  have h1 : (HahnSeries.single 1 1 : ℚ[T;T⁻¹]⸨X⸩) * HahnSeries.single (-1) 1 = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  let y : ℚ[T;T⁻¹]⸨X⸩ˣ := ⟨_, _, h1, (mul_comm _ _).trans h1⟩
  let φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹]⸨X⸩ := LaurentPolynomial.eval₂ (Int.castRingHom _) framingVar
  let _ : Algebra ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ := (LaurentPolynomial.eval₂ φ y).toAlgebra
  have ht (k : ℤ) : φ (T k) = ↑(framingVar ^ k) := LaurentPolynomial.eval₂_T _ _ _
  have hC (p : ℤ[T;T⁻¹]) : algebraMap ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ (C p) = φ p :=
    LaurentPolynomial.eval₂_C _ _ _
  have hT (k : ℤ) : algebraMap ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ (T k) = ↑(y ^ k) :=
    LaurentPolynomial.eval₂_T _ _ _
  have ha : algebraMap ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ (C (T 1)) = framingVar := by
    rw [hC, ht, zpow_one]
  have hz : algebraMap ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ (T 1) = HahnSeries.single 1 1 := by
    rw [hT, zpow_one]
  have hδ : algebraMap ℤ[T;T⁻¹][T;T⁻¹] ℚ[T;T⁻¹]⸨X⸩ (C (T 1 - T (-1)) * T (-1)) *
      HahnSeries.single 1 1 = framingVar.val - framingVar⁻¹.val := by
    rw [← hz, ← map_mul, mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, mul_one, hC, map_sub, ht, ht, zpow_one, zpow_neg_one]
  have h := FramedSkein.exists_baseChange (thickeningOrientation F)
    (C (T 1) : ℤ[T;T⁻¹][T;T⁻¹]) (T 1) (C (T 1 - T (-1)) * T (-1)) ℚ[T;T⁻¹]⸨X⸩
  rw [ha, hz] at h
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := exists_countSkeinEquiv F hδ
  exact ⟨_, ha, hz, e.trans f, fun hb _ hL => (congrArg f (he _ hb)).trans (hf hb hL)⟩

end SkeinCount

end
