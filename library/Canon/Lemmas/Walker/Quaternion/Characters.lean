/-
The abelian representations that the two free groups of the quaternion splitting have in common.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.SU2Rep.LocusDimension
import Canon.Lemmas.Walker.Quaternion.Words

/-!
# The common characters of the quaternion splitting

The abelianisation of the quaternion group has exponent two, so the square of a character of the
surface that comes from both free groups is trivial.

## Main results

* `ComparisonTheorems.Walker.Quaternion.IsSplitting.sq_eq_one`
-/

open Casson.IsCassonOrientation Function Matrix SU2Rep

namespace ComparisonTheorems.Walker.Quaternion

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]
  {c : FreeGroupBasis (Fin (2 * 2)) F} {p : F →* Γ} {a b : Fin 2 → Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {x₁ : FreeGroupBasis (Fin 2) G₁} {x₂ : FreeGroupBasis (Fin 2) G₂}

/-- The group of the surface maps onto both free groups. -/
theorem IsSplitting.surjective (h : IsSplitting a b j₁ j₂ x₁ x₂) :
    Surjective j₁ ∧ Surjective j₂ := by
  constructor <;> refine MonoidHom.range_eq_top.1 (top_le_iff.1 ?_)
  · rw [← closure_range_freeGroupBasis x₁, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, h.fst_a i⟩
  · rw [← closure_range_freeGroupBasis x₂, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨a 0, h.snd_a_zero⟩, ⟨a 0 * a 1, by simp [h.snd_a_zero, h.snd_a_one]⟩]

/-- No real homomorphism comes from both free groups. -/
theorem IsSplitting.eq_zero (h : IsSplitting a b j₁ j₂ x₁ x₂) {f₁ : Additive G₁ →+ ℝ}
    {f₂ : Additive G₂ →+ ℝ}
    (hf : ∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) : f₁ = 0 := by
  have hb₀ := hf (b 0)
  have hb₁ := hf (b 1)
  have ha₀ := hf (a 0)
  have ha₁ := hf (a 1)
  simp only [h.fst_a, h.fst_b, h.snd_a_zero, h.snd_a_one, h.snd_b_zero, h.snd_b_one, ofMul_one,
    ofMul_mul, ofMul_inv, map_add, map_neg, map_zero] at hb₀ hb₁ ha₀ ha₁
  refine AddMonoidHom.toMultiplicativeRight.injective (x₁.ext_hom _ _ fun i => ?_)
  refine congrArg Multiplicative.ofAdd (show f₁ (Additive.ofMul (x₁ i)) = 0 from ?_)
  fin_cases i
  exacts [ha₀.trans (by linarith), ha₁.trans (by linarith)]

/-- A character that comes from both free groups has trivial square. -/
theorem IsSplitting.sq_eq_one
    (h : IsSplitting (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) j₁ j₂ x₁ x₂)
    {χ : F →* Circle} {σ₁ : G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    {σ₂ : G₂ →* specialUnitaryGroup (Fin 2) ℂ} (h₁ : (σ₁.comp j₁).comp p = abelianRep χ)
    (h₂ : (σ₂.comp j₂).comp p = abelianRep χ) : χ ^ 2 = 1 := by
  have hT : Injective Gauge.torusSU2 := fun u v huv => Circle.ext (by
    simpa [Gauge.coe_torusSU2] using congrFun (congrFun (congrArg Subtype.val huv) 0) 0)
  have e₁ : ∀ γ, σ₁ (j₁ (p γ)) = Gauge.torusSU2 (χ γ) := DFunLike.congr_fun h₁
  have e₂ : ∀ γ, σ₂ (j₂ (p γ)) = Gauge.torusSU2 (χ γ) := DFunLike.congr_fun h₂
  have hb : ∀ i, χ (oddTerms c i) = 1 := fun i => hT (by rw [← e₁, h.fst_b, map_one, map_one])
  have h0 : σ₂ (x₂ 0) = Gauge.torusSU2 (χ (evenTerms c 0)) := by rw [← e₂, h.snd_a_zero]
  have h1 : σ₂ (x₂ 1) = Gauge.torusSU2 (χ (evenTerms c 0) * χ (evenTerms c 1)) := by
    rw [map_mul, ← h0, ← e₂, h.snd_a_one, map_mul, map_inv, mul_inv_cancel_left]
  have h2 := e₂ (oddTerms c 1)
  have h3 := e₂ (oddTerms c 0)
  simp only [h.snd_b_one, h.snd_b_zero, hb, map_mul σ₂, map_inv σ₂, h0, h1,
    ← map_mul Gauge.torusSU2, ← map_inv Gauge.torusSU2, hT.eq_iff, mul_inv_cancel_comm,
    inv_mul_cancel_left] at h2 h3
  rw [mul_comm (χ (evenTerms c 0)), ← mul_assoc, mul_inv_cancel_right] at h3
  have hb' : ∀ i, χ (oddTerms c i) * χ (oddTerms c i) = 1 := fun i => by rw [hb, one_mul]
  refine c.ext_hom _ _ fun k => ?_
  rw [MonoidHom.pow_apply, sq, MonoidHom.one_apply]
  fin_cases k
  exacts [h2, hb' 0, h3, hb' 1]

end ComparisonTheorems.Walker.Quaternion
