import Canon.Lemmas.Subfactor.Connection.Flat

/-!
# Flat fields from the intertwining identities of three consecutive levels

Three fields `c`, `c₁`, `c₂` on the pairs of parallel vertical edges of two biunitary connections
`γ`, `γ'`, with `c * W = W' * c₁` on the rows over one class `P` of the bipartition of the upper
graph and `c₁ * W = W' * c₂` on the rows over the other class: then `c₂ = c` over `P`
(renormalisation and unitarity of the rows, twice), and the field that is `c` over `P` and `c₁`
over the other class is flat.

## Main results

* `Subfactor.Connection.eq_of_sum_mul_W_eq`: `c₂ = c` over `P`.
* `Subfactor.Connection.ite_mem_flat`: the field `c` over `P`, `c₁` off `P`, is flat.
* `Subfactor.Connection.Flat.ite_mem_of_steps`: both together.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L}

/-- Fields `c`, `c₁`, `c₂` on the parallel pairs with `c * W = W' * c₁` on the rows over `P` and
`c₁ * W = W' * c₂` on the rows off `P`: then `c₂ = c` on the columns over `P`. -/
theorem eq_of_sum_mul_W_eq (P : K.V → Prop) (hP : ∀ a b, K.adj a b → (P a ↔ ¬ P b))
    {c c₁ c₂ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₁ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₁ f e = 0)
    (hc₂ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0)
    (h1 : ∀ f, P (γ'.s f) → ∀ e', ∑ e, c f e * γ.W e e' = ∑ f', γ'.W f f' * c₁ f' e')
    (h2 : ∀ f, ¬ P (γ'.s f) → ∀ e', ∑ e, c₁ f e * γ.W e e' = ∑ f', γ'.W f f' * c₂ f' e')
    (f₀ : γ'.E) (e₀ : γ.E) (he₀ : P (γ.s e₀)) : c₂ f₀ e₀ = c f₀ e₀ := by
  by_cases hp : γ'.s f₀ = γ.s e₀ ∧ γ'.t f₀ = γ.t e₀
  swap
  · rw [hc f₀ e₀ hp, hc₂ f₀ e₀ hp]
  obtain ⟨d, hd⟩ := L.exists_adj (γ.t e₀)
  have hPf : P (γ'.s f₀) := by rw [hp.1]; exact he₀
  -- unitarity of the rows of `γ`, and the first identity
  have hA : c f₀ e₀ =
      ∑ f', γ'.W f₀ f' * ∑ e', (if γ.t e' = d then conj (γ.W e₀ e') * c₁ f' e' else 0) := by
    calc c f₀ e₀ = ∑ e, c f₀ e * (if e = e₀ then 1 else 0) := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = ∑ e, c f₀ e * ∑ e', (if γ.t e' = d then γ.W e e' * conj (γ.W e₀ e') else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hpe : γ'.s f₀ = γ.s e ∧ γ'.t f₀ = γ.t e
          · rw [γ.unitary_left e e₀ d (hpe.1.symm.trans hp.1)
              (by rw [← hpe.2, hp.2]; exact hd) hd]
          · rw [hc f₀ e hpe, zero_mul, zero_mul]
      _ = ∑ e', (if γ.t e' = d then conj (γ.W e₀ e') * ∑ e, c f₀ e * γ.W e e' else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e' _ => ?_
          by_cases ht : γ.t e' = d
          · simp only [if_pos ht]
            exact Finset.sum_congr rfl fun e _ => by ring
          · simp only [if_neg ht, mul_zero, Finset.sum_const_zero]
      _ = ∑ e', (if γ.t e' = d then conj (γ.W e₀ e') * ∑ f', γ'.W f₀ f' * c₁ f' e' else 0) := by
          simp only [h1 f₀ hPf]
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e' _ => ?_
          by_cases ht : γ.t e' = d
          · simp only [if_pos ht]
            exact Finset.sum_congr rfl fun e _ => by ring
          · simp only [if_neg ht, mul_zero, Finset.sum_const_zero]
  -- renormalisation twice, and the second identity
  have hB : ∀ f', γ'.W f₀ f' * ∑ e', (if γ.t e' = d then conj (γ.W e₀ e') * c₁ f' e' else 0) =
      if γ'.t f' = d then γ'.W f₀ f' * ∑ f'', conj (γ'.W f'' f') * c₂ f'' e₀ else 0 := by
    intro f'
    by_cases hW : γ'.W f₀ f' = 0
    · rw [hW, zero_mul, zero_mul, ite_self]
    have hnP : ¬ P (γ'.s f') := (hP _ _ (γ'.adj_s_of_W_ne_zero hW)).1 hPf
    by_cases ht : γ'.t f' = d
    · rw [if_pos ht]
      congr 1
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ,
          ρ = (Real.sqrt (K.μ (γ.s e₀) * L.μ d / (K.μ (γ'.s f') * L.μ (γ.t e₀))) : ℂ) := ⟨_, rfl⟩
      have hρ0 : ρ ≠ 0 := by
        rw [hρ, Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.2 (div_pos (mul_pos (K.μ_pos _) (L.μ_pos _))
          (mul_pos (K.μ_pos _) (L.μ_pos _)))).ne'
      have e1 : ∑ e', (if γ.t e' = d then conj (γ.W e₀ e') * c₁ f' e' else 0) =
          ρ⁻¹ * ∑ e', c₁ f' e' * γ.W e' e₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' _ => ?_
        by_cases hpe : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
        · rw [if_pos (hpe.2.symm.trans ht), γ.flip e₀ e', ← hpe.1, ← hpe.2, ht, ← hρ]
          field_simp
        · rw [hc₁ f' e' hpe, mul_zero, zero_mul, mul_zero, ite_self]
      have e2 : ∑ f'', conj (γ'.W f'' f') * c₂ f'' e₀ =
          ρ⁻¹ * ∑ f'', γ'.W f' f'' * c₂ f'' e₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f'' _ => ?_
        by_cases hpe : γ'.s f'' = γ.s e₀ ∧ γ'.t f'' = γ.t e₀
        · rw [γ'.flip f'' f', hpe.1, hpe.2, ht, ← hρ]
          field_simp
        · rw [hc₂ f'' e₀ hpe, mul_zero, mul_zero, mul_zero]
      rw [e1, e2, h2 f' hnP e₀]
    · rw [if_neg ht]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e' _ => ?_)
      by_cases hte : γ.t e' = d
      · rw [if_pos hte, hc₁ f' e' fun hh => ht (hh.2.trans hte), mul_zero]
      · rw [if_neg hte]
  -- unitarity of the rows of `γ'`
  rw [hA]
  symm
  calc ∑ f', γ'.W f₀ f' * ∑ e', (if γ.t e' = d then conj (γ.W e₀ e') * c₁ f' e' else 0)
      = ∑ f', (if γ'.t f' = d then γ'.W f₀ f' * ∑ f'', conj (γ'.W f'' f') * c₂ f'' e₀ else 0) :=
        Finset.sum_congr rfl fun f' _ => hB f'
    _ = ∑ f'', (∑ f', if γ'.t f' = d then γ'.W f₀ f' * conj (γ'.W f'' f') else 0) * c₂ f'' e₀ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f' _ => ?_
        by_cases ht : γ'.t f' = d
        · simp only [if_pos ht, Finset.mul_sum, mul_assoc]
        · simp only [if_neg ht, zero_mul, Finset.sum_const_zero]
    _ = ∑ f'', (if f₀ = f'' then 1 else 0) * c₂ f'' e₀ := by
        refine Finset.sum_congr rfl fun f'' _ => ?_
        by_cases hpe : γ'.s f'' = γ.s e₀ ∧ γ'.t f'' = γ.t e₀
        · rw [γ'.unitary_left f₀ f'' d (hp.1.trans hpe.1.symm) (by rw [hp.2]; exact hd)
            (by rw [hpe.2]; exact hd)]
        · rw [hc₂ f'' e₀ hpe, mul_zero, mul_zero]
    _ = c₂ f₀ e₀ := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Fields `c`, `c₁`, `c₂` on the parallel pairs with `c * W = W' * c₁` on the rows over `P` and
`c₁ * W = W' * c₂` on the rows off `P`: the field that is `c` over `P` and `c₁` off `P` is
flat. -/
theorem ite_mem_flat (P : K.V → Prop) [DecidablePred P]
    (hP : ∀ a b, K.adj a b → (P a ↔ ¬ P b)) {c c₁ c₂ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₁ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₁ f e = 0)
    (hc₂ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0)
    (h1 : ∀ f, P (γ'.s f) → ∀ e', ∑ e, c f e * γ.W e e' = ∑ f', γ'.W f f' * c₁ f' e')
    (h2 : ∀ f, ¬ P (γ'.s f) → ∀ e', ∑ e, c₁ f e * γ.W e e' = ∑ f', γ'.W f f' * c₂ f' e') :
    (Matrix.of fun f e => if P (γ.s e) then c f e else c₁ f e) ∈ Flat γ γ' := by
  have h21 := eq_of_sum_mul_W_eq P hP hc hc₁ hc₂ h1 h2
  refine ⟨fun f e h => ?_, ?_⟩
  · rw [Matrix.of_apply]
    split_ifs
    · exact hc f e h
    · exact hc₁ f e h
  · ext f e'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    by_cases hf : P (γ'.s f)
    · calc ∑ e, (if P (γ.s e) then c f e else c₁ f e) * γ.W e e'
          = ∑ e, c f e * γ.W e e' := by
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hpe : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
            · rw [if_pos (hpe.1 ▸ hf)]
            · rw [hc f e hpe, hc₁ f e hpe, ite_self]
        _ = ∑ f', γ'.W f f' * c₁ f' e' := h1 f hf e'
        _ = ∑ f', γ'.W f f' * (if P (γ.s e') then c f' e' else c₁ f' e') := by
            refine Finset.sum_congr rfl fun f' _ => ?_
            by_cases hW : γ'.W f f' = 0
            · rw [hW, zero_mul, zero_mul]
            by_cases hpe : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
            · rw [if_neg (hpe.1 ▸ (hP _ _ (γ'.adj_s_of_W_ne_zero hW)).1 hf)]
            · rw [hc f' e' hpe, hc₁ f' e' hpe, ite_self]
    · calc ∑ e, (if P (γ.s e) then c f e else c₁ f e) * γ.W e e'
          = ∑ e, c₁ f e * γ.W e e' := by
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hpe : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
            · rw [if_neg (hpe.1 ▸ hf)]
            · rw [hc f e hpe, hc₁ f e hpe, ite_self]
        _ = ∑ f', γ'.W f f' * c₂ f' e' := h2 f hf e'
        _ = ∑ f', γ'.W f f' * (if P (γ.s e') then c f' e' else c₁ f' e') := by
            refine Finset.sum_congr rfl fun f' _ => ?_
            by_cases hW : γ'.W f f' = 0
            · rw [hW, zero_mul, zero_mul]
            by_cases hpe : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
            · have hPe : P (γ.s e') := by
                rw [← hpe.1]
                by_contra hne
                exact hf ((hP _ _ (γ'.adj_s_of_W_ne_zero hW)).2 hne)
              rw [if_pos hPe, h21 f' e' hPe]
            · rw [hc f' e' hpe, hc₁ f' e' hpe, hc₂ f' e' hpe, ite_self]

/-- The two conclusions together: `c₂ = c` over `P`, and the field `c` over `P`, `c₁` off `P`, is
flat. -/
theorem Flat.ite_mem_of_steps (P : K.V → Prop) [DecidablePred P]
    (hP : ∀ a b, K.adj a b → (P a ↔ ¬ P b)) {c c₁ c₂ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₁ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₁ f e = 0)
    (hc₂ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₂ f e = 0)
    (h₁ : ∀ f, P (γ'.s f) → ∀ e', ∑ e, c f e * γ.W e e' = ∑ f', γ'.W f f' * c₁ f' e')
    (h₂ : ∀ f, ¬ P (γ'.s f) → ∀ e', ∑ e, c₁ f e * γ.W e e' = ∑ f', γ'.W f f' * c₂ f' e') :
    (∀ f e, P (γ.s e) → c₂ f e = c f e) ∧
      (Matrix.of fun f e => if P (γ.s e) then c f e else c₁ f e) ∈ Flat γ γ' :=
  ⟨eq_of_sum_mul_W_eq P hP hc hc₁ hc₂ h₁ h₂, ite_mem_flat P hP hc hc₁ hc₂ h₁ h₂⟩

end Connection

end Subfactor
