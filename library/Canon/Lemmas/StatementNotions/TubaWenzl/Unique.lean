/-
The category with given generic parameters is unique.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ParameterUnique
import Canon.Lemmas.StatementNotions.TubaWenzl.Constant

/-!
# Uniqueness for generic parameters

* `StatementNotions.exists_equivalence_of_eigenvalues`: the eigenvalues determine the parameters, with
  the self-duality scalar if two of them are equal, so they determine the category.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace StatementNotions

open TubaWenzl

universe w' w v u

variable {A : Type w} [Ring A] {B : Set A}

/-- For `q - q⁻¹ = 0` the eigenvalue on the unit object is one of the others. -/
theorem eigenvalue_eq_of_eta_eq_zero {P : Param ℂ} (hη : P.eta = 0) (γ : ℂ) :
    γ * P.q = γ * (P.r : ℂ)⁻¹ ∨ -γ * (P.q : ℂ)⁻¹ = γ * (P.r : ℂ)⁻¹ := by
  have hq : (P.q : ℂ) = (P.q : ℂ)⁻¹ := sub_eq_zero.1 hη
  have hr : (P.r : ℂ) = (P.r : ℂ)⁻¹ := sub_eq_zero.1 (by
    rw [P.skein, ← Param.eta, hη, zero_mul])
  have h0 : ((P.q : ℂ) - P.r) * (P.q + P.r) = 0 := by
    linear_combination (P.q : ℂ) * hq - (P.r : ℂ) * hr + mul_inv_cancel₀ P.q.ne_zero -
      mul_inv_cancel₀ P.r.ne_zero
  rw [← hq, ← hr]
  exact (mul_eq_zero.1 h0).imp (fun e => by linear_combination γ * e)
    fun e => by linear_combination -γ * e

/-- The eigenvalues of parameters, with the self-duality scalar if `q - q⁻¹ = 0`, determine them. -/
theorem eq_of_eigenvalues {P P' : Param ℂ} {γ γ' : ℂ} (hγ : γ = 1 ∨ γ = Complex.I)
    (hγ' : γ' = 1 ∨ γ' = Complex.I) (ha : γ * P.q = γ' * P'.q)
    (hb : -γ * (P.q : ℂ)⁻¹ = -γ' * (P'.q : ℂ)⁻¹) (hc : γ * (P.r : ℂ)⁻¹ = γ' * (P'.r : ℂ)⁻¹)
    (hd : P.eta = 0 → γ ^ 2 * P.d = γ' ^ 2 * P'.d) : P = P' ∧ γ = γ' := by
  have hγ0 : γ ≠ 0 := by rcases hγ with rfl | rfl <;> simp
  have h2 : γ ^ 2 = γ' ^ 2 :=
    calc γ ^ 2 = (γ * P.q) * -(-γ * (P.q : ℂ)⁻¹) := by
          linear_combination -γ ^ 2 * mul_inv_cancel₀ P.q.ne_zero
      _ = (γ' * P'.q) * -(-γ' * (P'.q : ℂ)⁻¹) := by rw [ha, hb]
      _ = γ' ^ 2 := by linear_combination γ' ^ 2 * mul_inv_cancel₀ P'.q.ne_zero
  obtain rfl : γ = γ' := by
    rcases hγ with rfl | rfl <;> rcases hγ' with rfl | rfl <;> first | rfl | norm_num at h2
  have hd' : P.d = P'.d := by
    by_cases hη : P.eta = 0
    · exact mul_left_cancel₀ (pow_ne_zero 2 hγ0) (hd hη)
    · exact mul_left_cancel₀ (pow_ne_zero 2 hγ0)
        (Param.loop_eq_of_eigenvalues hγ0 hη ha hb hc).symm
  exact ⟨Param.eq_of_values (Units.ext (mul_left_cancel₀ hγ0 ha))
    (Units.ext (inv_injective (mul_left_cancel₀ hγ0 hc))) hd', rfl⟩

/-- **Uniqueness by eigenvalues.** Two categories labelled by all Young diagrams with the same
eigenvalues and, if two of these are equal, the same self-duality scalar are braided equivalent. -/
theorem exists_equivalence_of_eigenvalues
    (href : ∀ P : Param ℂ, IsGeneric P → HasReference.{w', v, u} Set.univ P)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling Set.univ X)
    (hX' : IsBoxRuleLabelling Set.univ X') {a b c : ℂ}
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c)
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) a b c)
    (hd : a = b ∨ a = c ∨ b = c → ∃ d : ℂ,
      IsSelfDualityScalar ℂ (X oneBox) d ∧ IsSelfDualityScalar ℂ (X' oneBox) d) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox) := by
  obtain ⟨P, γ, hP, hγ, h⟩ := exists_isGeneric 𝒞 hX
  obtain ⟨P', γ', -, hγ', h'⟩ := exists_isGeneric 𝒞' hX'
  obtain ⟨rfl, rfl, rfl⟩ := h.1.unique he
  obtain ⟨ea, eb, ec⟩ := he'.unique h'.1
  have unique : ∀ {𝒟 : BraidedCategorification.{0, w, v, u} ℂ B} {Y : 𝒟.C} {d d' : ℂ},
      IsSelfDualityScalar ℂ Y d → IsSelfDualityScalar ℂ Y d' → d = d' := fun {𝒟 Y d d'} i j => by
    have : Simple (𝟙_ 𝒟.C) := TensorCat.simple_unit ℂ
    obtain ⟨p⟩ := i.1
    exact smul_left_injective ℂ (id_nonzero (𝟙_ 𝒟.C)) ((i.2 p).symm.trans (j.2 p))
  obtain ⟨rfl, rfl⟩ := eq_of_eigenvalues hγ hγ' ea eb ec fun hη => by
    obtain ⟨d, i, j⟩ := hd (Or.inr (eigenvalue_eq_of_eta_eq_zero hη γ))
    rw [unique h.2 i, unique h'.2 j]
  have := 𝒞.isSemisimple
  have := 𝒞'.isSemisimple
  have := 𝒞.isTensor
  have := 𝒞'.isTensor
  exact exists_equivalence_of_hasParameters (.of_le fun _ _ _ _ => Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) hP.sq_ne_neg_one (href P hP) hX hX' (by rcases hγ with rfl | rfl <;> simp) h h'

end StatementNotions
