/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.DualAmp
import Canon.Lemmas.Subfactor.Connection.Sector

/-!
# The trace of the entries of the sector of a connection

The sector of a biunitary connection `γ` from `K` to `L` is a matrix, indexed by the vertical
edges, over the string algebra of `L`.  The trace of an off-diagonal entry vanishes, and the trace
of the diagonal entry at a vertical edge `e` is the trace of the part of the argument that starts
at the upper end of `e`, scaled by the ratio of the weights of the two ends of `e`
(`Subfactor.Connection.tr_sector_apply`).  Summed over the vertical edges this is
`Subfactor.Connection.sum_tr_sector`.

The proof is a weighted form of the isometry of the transfer matrix
(`Subfactor.Connection.sum_μ_mul_amp_mul_conj_amp`): by `Subfactor.Connection.amp_dual` it is the
coisometry of the transfer matrix of the conjugate connection.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (γ : Connection K L)

/-- The weights of the two renormalisations of a row of cells and of its mirror image. -/
private theorem mul_sqrt_weights (a b c d u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    u * Real.sqrt (c * d / (a * b)) * (Real.sqrt (b * v / (u * d)) * Real.sqrt (a * v / (u * c))) =
      v := by
  have h1 : Real.sqrt (c * d / (a * b)) *
      (Real.sqrt (b * v / (u * d)) * Real.sqrt (a * v / (u * c))) = v / u := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have h : c * d / (a * b) * (b * v / (u * d) * (a * v / (u * c))) = (v / u) ^ 2 := by
      field_simp
    rw [h, Real.sqrt_sq (by positivity)]
  rw [mul_assoc, h1]
  field_simp

/-- The isometry of the transfer matrix, weighted by the lower ends of the vertical edges at the
end of the row. -/
theorem sum_μ_mul_amp_mul_conj_amp {n : ℕ} (ξ ξ' : K.Path n) (e e' : γ.E) :
    ∑ η, ∑ ê, (L.μ (γ.t ê) : ℂ) * (γ.amp ξ η e ê * conj (γ.amp ξ' η e' ê)) =
      if ξ = ξ' ∧ e = e' ∧ γ.s e = ξ.1 0 then
        ((L.μ (γ.t e) * K.μ ξ.last / K.μ (γ.s e) : ℝ) : ℂ) else 0 := by
  have hterm : ∀ (η : L.Path n) (ê : γ.E),
      (L.μ (γ.t ê) : ℂ) * (γ.amp ξ η e ê * conj (γ.amp ξ' η e' ê)) =
        ((K.μ ξ.last * Real.sqrt (L.μ (γ.t e) * L.μ (γ.t e') / (K.μ (γ.s e) * K.μ (γ.s e'))) :
          ℝ) : ℂ) * (γ.dual.amp η ξ' e' ê * conj (γ.dual.amp η ξ e ê)) := by
    intro η ê
    by_cases hs : γ.s ê = ξ.last
    · rw [amp_dual, amp_dual, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      have h := mul_sqrt_weights (K.μ (γ.s e)) (K.μ (γ.s e')) (L.μ (γ.t e)) (L.μ (γ.t e'))
        (K.μ (γ.s ê)) (L.μ (γ.t ê)) (K.μ_pos _) (K.μ_pos _) (L.μ_pos _) (L.μ_pos _) (K.μ_pos _)
        (L.μ_pos _)
      rw [← hs]
      conv_lhs => rw [← h]
      push_cast
      ring
    · rw [γ.amp_dual η ξ e ê, γ.amp_eq_zero_of_s_ne hs η e, map_zero, mul_zero, map_zero,
        zero_mul, mul_zero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ê _ => hterm η ê]
  simp only [← Finset.mul_sum]
  rw [γ.dual.sum_amp_mul_conj_amp ξ' ξ e' e]
  by_cases hc : ξ = ξ' ∧ e = e' ∧ γ.s e = ξ.1 0
  · obtain ⟨rfl, rfl, hs⟩ := hc
    rw [if_pos ⟨rfl, rfl, hs⟩, if_pos ⟨rfl, rfl, hs⟩, mul_one]
    congr 1
    have h1 := K.μ_pos (γ.s e)
    have h2 := L.μ_pos (γ.t e)
    rw [← div_mul_div_comm, Real.sqrt_mul_self (by positivity)]
    ring
  · rw [if_neg hc, if_neg, mul_zero]
    rintro ⟨rfl, rfl, h3⟩
    exact hc ⟨rfl, rfl, h3⟩

/-- **The trace of an entry of the sector.**  The off-diagonal entries have trace zero; the trace
of the diagonal entry at `e` is the trace of the argument cut down by the vertex projection of the
upper end of `e`, scaled by the weights of the ends of `e`. -/
theorem tr_sector_apply (x : K.Alg) (e e' : γ.E) :
    L.tr (γ.sector x e e') =
      if e = e' then
        ((L.μ (γ.t e) * K.mass / (K.μ (γ.s e) * L.mass) : ℝ) : ℂ) *
          K.tr (K.vertexProj (γ.s e) * x)
      else 0 := by
  obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
  rw [sector_ofLevel, StringGraph.tr_ofLevel, ← K.ofLevel_startProj n, ← map_mul,
    StringGraph.tr_ofLevel]
  have h1 : ∑ η : L.Path n, (L.μ η.last : ℂ) * γ.transport n a.1 e e' η η =
      ∑ ξ, ∑ ξ', a.1 ξ ξ' *
        ∑ η, ∑ ê, (L.μ (γ.t ê) : ℂ) * (γ.amp ξ η e ê * conj (γ.amp ξ' η e' ê)) := by
    have h2 : ∀ η : L.Path n, (L.μ η.last : ℂ) * γ.transport n a.1 e e' η η =
        ∑ ξ, ∑ ξ', ∑ ê, a.1 ξ ξ' *
          ((L.μ (γ.t ê) : ℂ) * (γ.amp ξ η e ê * conj (γ.amp ξ' η e' ê))) := by
      intro η
      rw [transport_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ê _ => ?_
      by_cases ht : γ.t ê = η.last
      · rw [ht]
        ring
      · rw [γ.amp_eq_zero_of_t_ne ht ξ e]
        ring
    rw [Finset.sum_congr rfl fun η _ => h2 η, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.mul_sum]
  rw [h1, Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => by
    rw [γ.sum_μ_mul_amp_mul_conj_amp ξ ξ' e e']]
  by_cases he : e = e'
  · subst he
    rw [if_pos rfl]
    have h3 : ∀ ξ : K.Path n, (∑ ξ' : K.Path n, a.1 ξ ξ' *
          if ξ = ξ' ∧ e = e ∧ γ.s e = ξ.1 0 then
            ((L.μ (γ.t e) * K.μ ξ.last / K.μ (γ.s e) : ℝ) : ℂ) else 0) =
        ((L.μ (γ.t e) / K.μ (γ.s e) : ℝ) : ℂ) *
          ((K.μ ξ.last : ℂ) * (K.startProj n (γ.s e) * a).1 ξ ξ) := by
      intro ξ
      rw [Finset.sum_eq_single ξ, StringGraph.startProj_mul_apply]
      · by_cases hs : γ.s e = ξ.1 0
        · rw [if_pos ⟨rfl, rfl, hs⟩, if_pos hs.symm]
          push_cast
          ring
        · rw [if_neg fun h => hs h.2.2, if_neg fun h => hs h.symm, mul_zero, mul_zero, mul_zero]
      · intro ξ' _ hξ'
        rw [if_neg fun h => hξ' h.1.symm, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun ξ _ => h3 ξ, ← Finset.mul_sum, γ.β_eq]
    by_cases hK : K.mass = 0
    · have h0 : ∑ ξ : K.Path n, (K.μ ξ.last : ℂ) * (K.startProj n (γ.s e) * a).1 ξ ξ = 0 :=
        Finset.sum_eq_zero fun ξ _ => absurd hK (K.mass_pos_of_start ξ.2.1).ne'
      rw [h0, mul_zero, mul_zero, mul_zero, mul_zero]
    by_cases hL : L.mass = 0
    · rw [hL, mul_zero, mul_zero, div_zero, Complex.ofReal_zero, inv_zero, zero_mul, zero_mul]
    have hβ : (L.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.β_pos.ne'
    have hK' : (K.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
    have hL' : (L.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hμ : (K.μ (γ.s e) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (K.μ_pos _).ne'
    push_cast
    field_simp
  · rw [if_neg he]
    have h4 : ∑ ξ : K.Path n, ∑ ξ' : K.Path n, a.1 ξ ξ' *
        (if ξ = ξ' ∧ e = e' ∧ γ.s e = ξ.1 0 then
          ((L.μ (γ.t e) * K.μ ξ.last / K.μ (γ.s e) : ℝ) : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ξ' _ => by
        rw [if_neg fun h => he h.2.1, mul_zero]
    rw [h4, mul_zero]

end Connection

end Subfactor
