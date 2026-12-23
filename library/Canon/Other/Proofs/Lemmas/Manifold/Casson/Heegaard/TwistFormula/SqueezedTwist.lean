import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Twist

/-!
# The twist squeezed into a small ball about commutator `-1`

Conjugating the first handle by the squeeze of its commutator is a family of maps of tuples which
keeps the relator, commutes with conjugation and keeps irreducibility. It starts at the twist, and
at time `1` it moves only tuples with commutator near `-1`.

## Main definitions

* `Canon.CassonHeegaard.squeezedTwist`

## Main results

* `Canon.CassonHeegaard.squeezedTwist_zero`, `Canon.CassonHeegaard.squeezedTwist_eq_self`
* `Canon.CassonHeegaard.relatorValue_squeezedTwist`
* `Canon.CassonHeegaard.isIrreducibleTuple_squeezedTwist`
-/

noncomputable section

open Matrix
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {d : ℝ} {hd : 0 < d ∧ d ≤ 1}

/-- The first handle conjugated by the squeeze of its commutator. -/
def squeezedTwist (d : ℝ) (hd : 0 < d ∧ d ≤ 1) (s : ℝ) (x : SUTwoTuple (Fin g × Fin 2))
    (j : Fin g × Fin 2) : SUTwoGroup :=
  if (j.1 : ℕ) = 0 then
    squeeze d hd s ⁅x (j.1, 0), x (j.1, 1)⁆ * x j * (squeeze d hd s ⁅x (j.1, 0), x (j.1, 1)⁆)⁻¹
  else x j

/-- It starts at the twist. -/
theorem squeezedTwist_zero (x : SUTwoTuple (Fin g × Fin 2)) :
    squeezedTwist d hd 0 x = twistTuple 1 x := by
  funext j
  unfold squeezedTwist twistTuple
  split_ifs with h <;> simp [squeeze_zero]

/-- At time `1` it moves nothing whose commutator is away from the ball. -/
theorem squeezedTwist_eq_self {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : ∀ i : Fin g, (i : ℕ) = 0 → d - 1 ≤ halfTrace ⁅x (i, 0), x (i, 1)⁆) :
    squeezedTwist d hd 1 x = x := by
  funext j
  unfold squeezedTwist
  split_ifs with h
  · simp [squeeze_eq_one (hx j.1 h)]
  · rfl

/-- It keeps the commutator of each handle. -/
theorem commutator_squeezedTwist (s : ℝ) (x : SUTwoTuple (Fin g × Fin 2)) (i : Fin g) :
    ⁅squeezedTwist d hd s x (i, 0), squeezedTwist d hd s x (i, 1)⁆ = ⁅x (i, 0), x (i, 1)⁆ := by
  unfold squeezedTwist
  split_ifs with h
  · have hc := commute_squeeze (hd := hd) s ⁅x (i, 0), x (i, 1)⁆
    generalize squeeze d hd s ⁅x (i, 0), x (i, 1)⁆ = z at hc
    calc _ = z * ⁅x (i, 0), x (i, 1)⁆ * z⁻¹ := by simp only [commutatorElement_def]; group
      _ = _ := by rw [hc.eq, mul_inv_cancel_right]
  · rfl

/-- Tuples with the same commutators have the same value of the relator. -/
theorem relatorValue_congr {x y : SUTwoTuple (Fin g × Fin 2)}
    (h : ∀ i, ⁅y (i, 0), y (i, 1)⁆ = ⁅x (i, 0), x (i, 1)⁆) : relatorValue y = relatorValue x := by
  simp [relatorValue, SurfaceWord.orientableWord, map_list_prod, Function.comp_def,
    map_commutatorElement, h]

/-- It keeps the relator. -/
theorem relatorValue_squeezedTwist (s : ℝ) (x : SUTwoTuple (Fin g × Fin 2)) :
    relatorValue (squeezedTwist d hd s x) = relatorValue x :=
  relatorValue_congr (commutator_squeezedTwist s x)

/-- It commutes with conjugation. -/
theorem squeezedTwist_conjugate (s : ℝ) (k : SUTwoGroup) (x : SUTwoTuple (Fin g × Fin 2)) :
    squeezedTwist d hd s (conjugate k x) = conjugate k (squeezedTwist d hd s x) := by
  funext j
  have hc : ⁅k * x (j.1, 0) * k⁻¹, k * x (j.1, 1) * k⁻¹⁆ =
      k * ⁅x (j.1, 0), x (j.1, 1)⁆ * k⁻¹ := by
    simp only [commutatorElement_def]; group
  simp only [squeezedTwist, conjugate]
  split_ifs with h
  · rw [hc, squeeze_conj]
    group
  · rfl

/-- It keeps irreducibility. -/
theorem isIrreducibleTuple_squeezedTwist {s : ℝ} {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : IsIrreducibleTuple x) : IsIrreducibleTuple (squeezedTwist d hd s x) := by
  by_cases h : ∀ i : Fin g, (i : ℕ) = 0 → ⁅x (i, 0), x (i, 1)⁆ = 1
  · have e : squeezedTwist d hd s x = x := by
      funext j
      unfold squeezedTwist
      split_ifs with hj
      · simp [h j.1 hj, squeeze_one]
      · rfl
    rwa [e]
  · push Not at h
    obtain ⟨i, -, hne⟩ := h
    refine (isIrreducibleTuple_iff _).2 ⟨(i, 0), (i, 1), fun hc => hne ?_⟩
    rw [← commutator_squeezedTwist (hd := hd) s x i, commutatorElement_eq_one_iff_commute]
    exact hc

/-- For smoothly varying radius and time, squeezed twists of a smooth family are smooth. -/
theorem IsSmoothFamily.squeezedTwist {κ : Type*} [Fintype κ]
    {φ : ℝ → SUTwoTuple κ → SUTwoTuple (Fin g × Fin 2)} (hφ : IsSmoothFamily φ) {δ σ : ℝ → ℝ}
    (hδ : ContDiff ℝ ∞ δ) (hσ : ContDiff ℝ ∞ σ) (hd : ∀ t, 0 < δ t ∧ δ t ≤ 1) :
    IsSmoothFamily fun t u => squeezedTwist (δ t) (hd t) (σ t) (φ t u) := fun j => by
  by_cases hj : (j.1 : ℕ) = 0
  · have hC : IsSmoothValue fun t u => ⁅φ t u (j.1, 0), φ t u (j.1, 1)⁆ := by
      simpa only [commutatorElement_def] using
        (((hφ _).mul (hφ _)).mul (hφ _).inv).mul (hφ (j.1, 1)).inv
    simpa [CassonHeegaard.squeezedTwist, hj] using
      ((hC.squeeze hδ hσ hd).mul (hφ j)).mul (hC.squeeze hδ hσ hd).inv
  · simpa [CassonHeegaard.squeezedTwist, hj] using hφ j

end Canon.CassonHeegaard

end
