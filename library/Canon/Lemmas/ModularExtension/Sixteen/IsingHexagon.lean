/-
The hexagon equations of the R-symbols of the Ising type.
-/
import Canon.Lemmas.FSymbol.Hexagon
import Canon.Lemmas.ModularExtension.Sixteen.IsingBraid

/-!
# The hexagon equations of the Ising type

For a complex number `ξ` with `ξ ^ 8 = -1`, the R-symbols `TensorCat.Sixteen.isingR ξ` and the
F-symbols `TensorCat.Sixteen.isingF ξ` satisfy the first hexagon equation (`isingR_hexagon`),
and so do the conjugate R-symbols with the two fused labels exchanged (`isingRInv_hexagon`),
which are the R-symbols of the inverse braiding.

The first hexagon equation only has to be checked on the admissible labels
(`hexagonForward_of_admissible`); for the Ising type these are thirty-six cases, each of which
is a polynomial identity in `ξ` and `1 / √2` modulo `ξ ^ 8 = -1` and `2 (1 / √2)² = 1`.  The
second statement follows by complex conjugation, since the F-symbols are real (`conj_isingF`).
-/

namespace TensorCat.Sixteen

open FSymbol TambaraYamagami

/-- The first hexagon equation holds as soon as it holds on the admissible labels, for
symmetric fusion rules and F-symbols and R-symbols vanishing outside the admissible labels. -/
theorem hexagonForward_of_admissible {S : Type*} [Fintype S] {N : S → S → S → Prop}
    {F : S → S → S → S → S → S → ℂ} {R : S → S → S → ℂ} (hF : Supported N F)
    (hN : ∀ s t u, N s t u → N t s u) (hR : ∀ s t u, ¬N s t u → R s t u = 0)
    (h : ∀ s t u v x z, N s t x → N x u v → N s u z → N t z v →
      ∑ y, F s t u v x y * R s y v * F t u s v y z = R s t x * F t s u v x z * R s u z) :
    HexagonForward F R := by
  intro s t u v x z
  by_cases hadm : N s t x ∧ N x u v ∧ N s u z ∧ N t z v
  · exact h s t u v x z hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2
  · have hl : ∀ y, F s t u v x y * R s y v * F t u s v y z = 0 := by
      intro y
      by_cases h1 : F s t u v x y = 0
      · rw [h1, zero_mul, zero_mul]
      · by_cases h2 : F t u s v y z = 0
        · rw [h2, mul_zero]
        · exact absurd ⟨(hF _ _ _ _ _ _ h1).1, (hF _ _ _ _ _ _ h1).2.1,
            hN _ _ _ (hF _ _ _ _ _ _ h2).2.2.1, (hF _ _ _ _ _ _ h2).2.2.2⟩ hadm
    rw [Finset.sum_eq_zero fun y _ => hl y]
    by_cases h1 : N s t x
    · by_cases h2 : F t s u v x z = 0
      · rw [h2, mul_zero, zero_mul]
      · exact absurd ⟨h1, (hF _ _ _ _ _ _ h2).2.1, (hF _ _ _ _ _ _ h2).2.2.1,
          (hF _ _ _ _ _ _ h2).2.2.2⟩ hadm
    · rw [hR s t x h1, zero_mul, zero_mul]

/-- The three labels of the Ising type. -/
theorem isingLabel_eq (s : IsingLabel) : s = some 1 ∨ s = isingFermion ∨ s = none := by
  revert s
  decide

/-- A sum over the labels of the Ising type has three terms. -/
theorem sum_isingLabel (g : IsingLabel → ℂ) :
    ∑ y, g y = g (some 1) + g isingFermion + g none := by
  have h : (Finset.univ : Finset IsingLabel) = {some 1, isingFermion, none} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The bicharacter of the Ising type is trivial on the unit in the first variable. -/
theorem isingChar_one_left (a : Multiplicative (ZMod 2)) : isingChar 1 a = 1 := by
  rw [map_one]
  rfl

/-- The bicharacter of the Ising type is trivial on the unit in the second variable. -/
theorem isingChar_one_right (a : Multiplicative (ZMod 2)) : isingChar a 1 = 1 :=
  map_one _

/-- The bicharacter of the Ising type has the value `-1` on the generator. -/
theorem isingChar_generator :
    isingChar (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1 := by
  rw [isingChar_apply, toAdd_ofAdd, mul_one, signChar_one]

variable {ξ : ℂ}

/-- The F-symbols of the Ising type vanish outside the admissible labels. -/
theorem isingF_supported (ξ : ℂ) : Supported TambaraYamagami.fusion (isingF ξ) :=
  fSymbol_supported _ _

/-- The first hexagon equation for the F-symbols and the R-symbols of the Ising type. -/
theorem isingR_hexagon (hξ : ξ ^ 8 = -1) : HexagonForward (isingF ξ) (isingR ξ) := by
  refine hexagonForward_of_admissible (isingF_supported ξ) tyFusion_symm
    (fun s t u h => isingR_eq_zero h) fun s t u v x z h1 h2 h3 h4 => ?_
  rw [sum_isingLabel]
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  have hb2 : 2 * b ^ 2 = 1 := by
    rw [hb, inv_pow, hr]
    norm_num
  rcases isingLabel_eq s with rfl | rfl | rfl <;>
    rcases isingLabel_eq t with rfl | rfl | rfl <;>
    rcases isingLabel_eq x with rfl | rfl | rfl <;>
    first
    | exact absurd h1 (by decide)
    | (rcases isingLabel_eq u with rfl | rfl | rfl <;>
        rcases isingLabel_eq v with rfl | rfl | rfl <;>
        first
        | exact absurd h2 (by decide)
        | (rcases isingLabel_eq z with rfl | rfl | rfl <;>
            first
            | exact absurd h3 (by decide)
            | exact absurd h4 (by decide)
            | (simp +decide only [isingF, TambaraYamagami.fSymbol, isingR, isingTau,
                isingChar_one_left, isingChar_one_right, isingChar_generator, div_eq_mul_inv,
                ← hb, ↓reduceIte, inv_neg, inv_one, Units.val_neg, Units.val_one, mul_one,
                one_mul]
               first
               | ring1
               | linear_combination (-1 : ℂ) * hξ
               | linear_combination hξ
               | linear_combination (ξ * b) * hξ
               | linear_combination (-ξ * b) * hξ
               | linear_combination
                  (-1 / 4 * ξ ^ 4 + 3 / 4 * ξ ^ 8 - 3 / 4 * ξ ^ 12 + 1 / 4 * ξ ^ 16) * hb2
               | linear_combination
                  (-1 / 4 * ξ ^ 4 + 1 / 4 * ξ ^ 8 + 1 / 4 * ξ ^ 12 - 1 / 4 * ξ ^ 16) * hb2
               | linear_combination (1 / 2 * ξ ^ 4 - 1 / 2 * ξ ^ 8) * hξ +
                  (1 / 4 * ξ ^ 4 + 1 / 4 * ξ ^ 8 - 1 / 4 * ξ ^ 12 - 1 / 4 * ξ ^ 16) * hb2)))

/-- The F-symbols of the Ising type are real. -/
theorem conj_isingF (hξ : ξ ^ 8 = -1) (s t u v x y : IsingLabel) :
    starRingEnd ℂ (isingF ξ s t u v x y) = isingF ξ s t u v x y := by
  have hτ := conj_isingTau hξ
  have hχ : ∀ a b : Multiplicative (ZMod 2),
      starRingEnd ℂ ((isingChar a b : ℂˣ) : ℂ) = ((isingChar a b : ℂˣ) : ℂ) := by
    intro a b
    rcases isingChar_eq_one_or a b with h | h <;> rw [h] <;> simp
  have hχ' : ∀ a b : Multiplicative (ZMod 2),
      starRingEnd ℂ (((isingChar a b)⁻¹ : ℂˣ) : ℂ) = (((isingChar a b)⁻¹ : ℂˣ) : ℂ) := by
    intro a b
    rcases isingChar_eq_one_or a b with h | h <;> rw [h] <;> simp
  rcases s with _ | s <;> rcases t with _ | t <;> rcases u with _ | u <;> rcases v with _ | v <;>
    rcases x with _ | x <;> rcases y with _ | y <;>
    simp only [isingF, fSymbol, map_zero, map_one, map_mul, hτ, hχ, hχ',
      apply_ite (starRingEnd ℂ)]

/-- The first hexagon equation for the F-symbols of the Ising type and the conjugate R-symbols
with the two fused labels exchanged, the R-symbols of the inverse braiding. -/
theorem isingRInv_hexagon (hξ : ξ ^ 8 = -1) :
    HexagonForward (isingF ξ) fun s t u => starRingEnd ℂ (isingR ξ t s u) := by
  intro s t u v x z
  have h := congrArg (starRingEnd ℂ) (isingR_hexagon hξ s t u v x z)
  simp only [map_sum, map_mul, conj_isingF hξ] at h
  change ∑ y, isingF ξ s t u v x y * starRingEnd ℂ (isingR ξ y s v) * isingF ξ t u s v y z =
    starRingEnd ℂ (isingR ξ t s x) * isingF ξ t s u v x z * starRingEnd ℂ (isingR ξ u s z)
  rw [isingR_symm t s x, isingR_symm u s z, ← h]
  exact Finset.sum_congr rfl fun y _ => by rw [isingR_symm y s v]

end TensorCat.Sixteen
