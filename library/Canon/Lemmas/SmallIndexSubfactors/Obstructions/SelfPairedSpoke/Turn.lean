import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.BlockPhases
import Mathlib.Tactic.FieldSimp

/-!
# Two clicks read through their block

Let two linear maps go between the combinations of three orthogonal elements `P i` and of three
`Q j` with vanishing weighted sum, adjoint to one another under a trace in which `P i` and `Q i`
have the weights `3, 4, 4` of the spoke. The composite in the basis `P` is `blockTurn` of the
matrix of pairings, so if two such turns of `P 1 - P 2` pair to zero with `P 0`, so does the
matrix.

## Main results

* `SmallIndexSubfactors.blockTurn_blockTurn_eq_zero`: the vanishing.
-/

namespace SmallIndexSubfactors

variable {A : Type*} [Ring A] [Algebra ℂ A] (tr : A →ₗ[ℂ] ℂ)

/-- A combination of orthogonal elements pairs with one of them by its coefficient. -/
theorem tr_sum_smul_mul {μ : Fin 3 → ℂ} {m : ℂ} {R : Fin 3 → A}
    (hR : ∀ i j, tr (R i * R j) = if i = j then m * μ i else 0) (c : Fin 3 → ℂ) (j : Fin 3) :
    tr ((∑ i, c i • R i) * R j) = c j * (m * μ j) := by
  simp [Finset.sum_mul, hR]

/-- **Two turns.** `F` takes low combinations of the `Q` to combinations of the `P`, `G` those of
the `P` to combinations of the `Q`, all low, `G` is adjoint to `F` and `s * γ` is the matrix of
`F`. If `F G F G` of `P 1 - P 2` pairs to zero with `P 0`, the first entry of two turns of
`(0, 1, -1)` vanishes. -/
theorem blockTurn_blockTurn_eq_zero {P Q : Fin 3 → A} {F G : A →ₗ[ℂ] A} {m s : ℂ}
    {γ : Fin 3 → Fin 3 → ℂ} (hm : m ≠ 0) (hs : s ≠ 0)
    (hP : ∀ i j, tr (P i * P j) = if i = j then m * spokeWeight i else 0)
    (hQ : ∀ i j, tr (Q i * Q j) = if i = j then m * spokeWeight i else 0)
    (hF : ∀ c : Fin 3 → ℂ, ∑ i, spokeWeight i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, spokeWeight i * r i = 0 ∧ F (∑ j, c j • Q j) = ∑ i, r i • P i)
    (hG : ∀ c : Fin 3 → ℂ, ∑ i, spokeWeight i * c i = 0 →
      ∃ r : Fin 3 → ℂ, ∑ i, spokeWeight i * r i = 0 ∧ G (∑ i, c i • P i) = ∑ j, r j • Q j)
    (hadj : ∀ i j, tr (G (P i) * Q j) = tr (F (Q j) * P i))
    (hγ : ∀ j i, tr (F (Q j) * P i) = s * γ j i)
    (hzero : tr (F (G (F (G (P 1 - P 2)))) * P 0) = 0) :
    blockTurn γ (blockTurn γ ![0, 1, -1]) 0 = 0 := by
  have hw : ∀ i, spokeWeight i ≠ 0 := fun i => by fin_cases i <;> simp [spokeWeight]
  have turn : ∀ c : Fin 3 → ℂ, ∑ i, spokeWeight i * c i = 0 →
      F (G (∑ i, c i • P i)) = ∑ i, ((s / m) ^ 2 * blockTurn γ c i) • P i ∧
        ∑ i, spokeWeight i * ((s / m) ^ 2 * blockTurn γ c i) = 0 := by
    intro c hc
    obtain ⟨y, hy, hGy⟩ := hG c hc
    obtain ⟨r, hr, hFr⟩ := hF y hy
    have ey : ∀ j, y j = (s / m) * ((∑ i, γ j i * c i) / spokeWeight j) := by
      intro j
      have h1 := tr_sum_smul_mul tr hQ y j
      rw [← hGy, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hadj, hγ] at h1
      have := hw j
      field_simp
      rw [Finset.mul_sum] at *
      calc y j * m * spokeWeight j = y j * (m * spokeWeight j) := by ring
        _ = _ := h1.symm
        _ = _ := Finset.sum_congr rfl fun i _ => by ring
    have er : ∀ i, r i = (s / m) ^ 2 * blockTurn γ c i := by
      intro i
      have h1 := tr_sum_smul_mul tr hP r i
      rw [← hFr, map_sum, Finset.sum_mul, map_sum] at h1
      simp only [map_smul, smul_mul_assoc, smul_eq_mul, hγ, ey] at h1
      refine mul_right_cancel₀ (mul_ne_zero hm (hw i)) (h1.symm.trans ?_)
      simp only [blockTurn, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hw i
      field_simp
    have hrr : r = fun i => (s / m) ^ 2 * blockTurn γ c i := funext er
    subst hrr
    exact ⟨by rw [hGy, hFr], hr⟩
  have hx : (∑ i, (![0, 1, -1] : Fin 3 → ℂ) i • P i) = P 1 - P 2 := by
    simp [Fin.sum_univ_three, sub_eq_add_neg]
  obtain ⟨h1, h1'⟩ := turn ![0, 1, -1] (by simp [Fin.sum_univ_three, spokeWeight])
  rw [hx] at h1
  obtain ⟨h2, -⟩ := turn _ h1'
  rw [h1, h2, tr_sum_smul_mul tr hP, blockTurn_smul_right] at hzero
  rcases mul_eq_zero.1 hzero with h | h
  · have h' : (s / m) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hs hm)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h')).resolve_left h'
  · exact absurd h (mul_ne_zero hm (hw 0))

end SmallIndexSubfactors
