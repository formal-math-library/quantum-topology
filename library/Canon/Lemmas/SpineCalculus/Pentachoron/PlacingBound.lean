/-
The contraction on the boundary of the 4-simplex with the indices in the order of the vertices.
-/
import Canon.Lemmas.SpineCalculus.Pentachoron.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Indices placed in the order of the vertices

If the indices `α, β, γ, δ` of the five tensors are put on the faces opposite to `v₀, v₁, v₂, v₃`,
the five supports `γ + δ = β` leave five free states, and with entries of modulus at most `1` for
`γ = α` and `41/100` otherwise the sum over the states modulo `3` has modulus less than `27`,
which is that of the true contraction.

## Main results

* `SpineCalculus.Pentachoron.norm_sum_ascending_lt`: the bound.
-/

noncomputable section

namespace SpineCalculus.Pentachoron

/-- The face opposite to the vertex at place `k` of the tetrahedron `t`. -/
abbrev faceAt (t : Fin 5) (k : Fin 4) : Pair := (side.symm (t, k)).1

/-- The states which satisfy the five supports, from the five free ones. -/
def ascendingState (p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (f : Pair) : ZMod 3 :=
  match p with
  | (a, b, c, d, e) =>
    if f.1 = (0, 1) then a else if f.1 = (0, 3) then b else if f.1 = (0, 4) then c
    else if f.1 = (2, 3) then d else if f.1 = (2, 4) then e else if f.1 = (0, 2) then b + c
    else if f.1 = (1, 3) then d else if f.1 = (1, 4) then e else if f.1 = (1, 2) then d + e
    else 0

/-- The five supports of the ascending placing leave five free states. -/
theorem eq_ascendingState {σ : Pair → ZMod 3}
    (h : ∀ t, σ (faceAt t 2) + σ (faceAt t 3) = σ (faceAt t 1)) :
    σ = ascendingState (σ ⟨(0, 1), by decide⟩, σ ⟨(0, 3), by decide⟩, σ ⟨(0, 4), by decide⟩,
      σ ⟨(2, 3), by decide⟩, σ ⟨(2, 4), by decide⟩) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have e0 : σ ⟨(0, 3), by decide⟩ + σ ⟨(0, 4), by decide⟩ = σ ⟨(0, 2), by decide⟩ := h 0
  have e1 : σ ⟨(1, 3), by decide⟩ + σ ⟨(1, 4), by decide⟩ = σ ⟨(1, 2), by decide⟩ := h 1
  have e2 : σ ⟨(2, 3), by decide⟩ + σ ⟨(2, 4), by decide⟩ = σ ⟨(1, 2), by decide⟩ := h 2
  have e3 : σ ⟨(2, 3), by decide⟩ + σ ⟨(3, 4), by decide⟩ = σ ⟨(1, 3), by decide⟩ := h 3
  have e4 : σ ⟨(2, 4), by decide⟩ + σ ⟨(3, 4), by decide⟩ = σ ⟨(1, 4), by decide⟩ := h 4
  have h34 : σ ⟨(3, 4), by decide⟩ = 0 := by
    linear_combination σ ⟨(3, 4), by decide⟩ * h3 - e1 + e2 - e3 - e4
  rw [h34, add_zero] at e3 e4
  funext f
  obtain ⟨⟨p, q⟩, hpq⟩ := f
  fin_cases p <;> fin_cases q <;> first
    | exact absurd hpq (by decide)
    | simp [ascendingState, ← e0, ← e2, ← e3, ← e4, h34]

/-- The weight of an entry, in hundredths. -/
abbrev hundredths (n : ZMod 3) : ℕ := if n = 0 then 100 else 41

set_option maxRecDepth 20000 in
/-- The weighted number of the admissible states of the ascending placing. -/
theorem sum_hundredths_lt :
    ∑ p : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      ∏ t : Fin 5, hundredths (ascendingState p (faceAt t 2) - ascendingState p (faceAt t 0)) <
      27 * 100 ^ 5 := by
  decide +kernel

/-- With the indices in the order of the vertices the sum over the states is less than `27`. -/
theorem norm_sum_ascending_lt (e : Fin 5 → ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ℂ)
    (he : ∀ t α β γ δ,
      ‖e t α β γ δ‖ ≤ if γ + δ = β then (if γ = α then 1 else 41 / 100) else 0) :
    ‖∑ σ : Pair → ZMod 3, ∏ t, e t (σ (faceAt t 0)) (σ (faceAt t 1)) (σ (faceAt t 2))
      (σ (faceAt t 3))‖ < 27 := by
  set g : (Pair → ZMod 3) → ℂ := fun σ =>
    ∏ t, e t (σ (faceAt t 0)) (σ (faceAt t 1)) (σ (faceAt t 2)) (σ (faceAt t 3))
  have hinj : Function.Injective ascendingState := fun p p' h => by
    have e := fun f : Pair => congrFun h f
    have e1 := e ⟨(0, 1), by decide⟩; have e2 := e ⟨(0, 3), by decide⟩
    have e3 := e ⟨(0, 4), by decide⟩; have e4 := e ⟨(2, 3), by decide⟩
    have e5 := e ⟨(2, 4), by decide⟩
    simp [ascendingState] at e1 e2 e3 e4 e5
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 e5)))
  have hzero : ∀ σ, σ ∉ Set.range ascendingState → g σ = 0 := fun σ hσ => by
    by_contra hne
    refine hσ ⟨_, (eq_ascendingState fun t => ?_).symm⟩
    by_contra hs
    have := he t (σ (faceAt t 0)) (σ (faceAt t 1)) (σ (faceAt t 2)) (σ (faceAt t 3))
    rw [if_neg hs, norm_le_zero_iff] at this
    exact hne (Finset.prod_eq_zero (Finset.mem_univ t) this)
  rw [← Fintype.sum_of_injective ascendingState hinj (fun p => g (ascendingState p)) g hzero
    fun _ => rfl]
  refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum
    (g := fun p => ∏ t : Fin 5,
      (hundredths (ascendingState p (faceAt t 2) - ascendingState p (faceAt t 0)) : ℝ) / 100)
    fun p _ => ?_) ?_)
  · rw [norm_prod]
    refine Finset.prod_le_prod (fun t _ => norm_nonneg _) fun t _ => (he t _ _ _ _).trans ?_
    simp only [hundredths, sub_eq_zero]
    split_ifs <;> norm_num
  · simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_div]
    rw [div_lt_iff₀ (by norm_num)]
    exact_mod_cast sum_hundredths_lt

end SpineCalculus.Pentachoron

end
