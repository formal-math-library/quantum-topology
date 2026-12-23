/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.StringAlgebra.Vertex

/-!
# Sums over the paths of a bipartite graph, by their last steps

Two kinds of sums over the paths of a `Subfactor.StringGraph` `K`.  A sum over the pairs of paths
of length `n + 2` with the same first `n` steps, of a function of the last two steps of the two
paths, is a sum over the paths of length `n` and the pairs of paths of length two from their end
point.  A sum over the paths of length `n` of a non-negative function of the end point is, up to
the factor `β ^ n` and two constants that do not depend on `n`, the sum over the vertices of the
class of the end points of the function weighted by `μ`.

## Main results

* `Subfactor.StringGraph.sum_path_succ_tail`, `Subfactor.StringGraph.sum_path_add_two_tail`: the
  sums over the pairs of paths with a common initial part.
* `Subfactor.StringGraph.sum_path_last_eq`: a sum of a function of the end point, by the numbers
  of the paths.
* `Subfactor.StringGraph.exists_sum_path_bounds`: the bounds that are uniform in the length.
-/

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- The sum over the pairs of paths of length `n + 1` with the same first `n` steps of a function
of the common part and of the two end points. -/
theorem sum_path_succ_tail {A : Type*} [AddCommMonoid A] (n : ℕ)
    (Φ : K.Path n → K.V → K.V → A) :
    ∑ ξ : K.Path (n + 1), ∑ ξ' : K.Path (n + 1),
        (if ξ.init = ξ'.init then Φ ξ.init ξ.last ξ'.last else 0) =
      ∑ ξ₀ : K.Path n, ∑ u, ∑ u',
        if K.adj ξ₀.last u ∧ K.adj ξ₀.last u' then Φ ξ₀ u u' else 0 := by
  rw [Path.sum_sum_init_last fun ξ₀ u ξ₀' u' => if ξ₀ = ξ₀' then Φ ξ₀ u u' else 0]
  refine Finset.sum_congr rfl fun ξ₀ _ => ?_
  rw [Finset.sum_eq_single ξ₀]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    rw [if_pos rfl]
  · intro ξ₀' _ h
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun u' _ => ?_
    rw [if_neg (Ne.symm h), ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sum over the pairs of paths of length `n + 2` with the same first `n` steps
of a function of the last two steps. -/
theorem sum_path_add_two_tail {A : Type*} [AddCommMonoid A] (n : ℕ)
    (Ψ : K.V → K.V → K.V → K.V → K.V → A) :
    ∑ ξ : K.Path (n + 2), ∑ ξ' : K.Path (n + 2),
        (if ξ.init.init = ξ'.init.init then
          Ψ ξ.init.init.last ξ.init.last ξ.last ξ'.init.last ξ'.last else 0) =
      ∑ ξ₀ : K.Path n, ∑ u, ∑ w, ∑ u', ∑ w',
        if K.adj ξ₀.last u ∧ K.adj u w ∧ K.adj ξ₀.last u' ∧ K.adj u' w' then
          Ψ ξ₀.last u w u' w' else 0 := by
  rw [Path.sum_sum_init_last (n := n + 1) fun s w s' w' =>
    if s.init = s'.init then Ψ s.init.last s.last w s'.last w' else 0]
  have h1 : ∀ s s' : K.Path (n + 1),
      (∑ w, ∑ w', if K.adj s.last w ∧ K.adj s'.last w' then
        (if s.init = s'.init then Ψ s.init.last s.last w s'.last w' else 0) else 0) =
      if s.init = s'.init then (fun (ξ₀ : K.Path n) u u' => ∑ w, ∑ w',
        if K.adj u w ∧ K.adj u' w' then Ψ ξ₀.last u w u' w' else 0) s.init s.last s'.last
      else 0 := by
    intro s s'
    by_cases h : s.init = s'.init
    · simp only [if_pos h]
    · simp only [if_neg h, ite_self, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => h1 s s']
  refine (K.sum_path_succ_tail n fun (ξ₀ : K.Path n) u u' => ∑ w, ∑ w',
    if K.adj u w ∧ K.adj u' w' then Ψ ξ₀.last u w u' w' else 0).trans ?_
  refine Finset.sum_congr rfl fun ξ₀ _ => Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  by_cases h : K.adj ξ₀.last u ∧ K.adj ξ₀.last u'
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => if_congr ?_ rfl rfl
    exact ⟨fun hh => ⟨h.1, hh.1, h.2, hh.2⟩, fun hh => ⟨hh.2.1, hh.2.2.2⟩⟩
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ => if_neg fun hh => ?_
    exact h ⟨hh.1, hh.2.2.1⟩

/-- A sum over the paths of a function of the end point is the sum over the vertices of the
function, with the numbers of the paths to the vertices. -/
theorem sum_path_last_eq (n : ℕ) (F : K.V → ℝ) :
    ∑ ξ₀ : K.Path n, F ξ₀.last =
      ∑ v, (Fintype.card {p : K.Path n // p.last = v} : ℝ) * F v := by
  have h1 : ∀ ξ₀ : K.Path n, F ξ₀.last = ∑ v, if ξ₀.last = v then F v else 0 := fun ξ₀ => by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun ξ₀ _ => h1 ξ₀, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [card_path_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ₀ _ => ?_
  rw [ite_mul, one_mul, zero_mul]

/-- No path of length `n` ends at a vertex of the other class. -/
theorem card_path_eq_zero (n : ℕ) {v : K.V} (hv : ¬ (K.start v ↔ Even n)) :
    (Fintype.card {p : K.Path n // p.last = v} : ℝ) = 0 := by
  rw [card_path_eq_sum]
  refine Finset.sum_eq_zero fun p _ => if_neg fun hp => hv ?_
  rw [← hp]
  exact p.start_last_iff

/-- A sum over the paths of a function of the end point, between the Perron–Frobenius bounds. -/
theorem exists_sum_path_bounds [Nonempty {v // K.start v}] :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ (n : ℕ) (F : K.V → ℝ), (∀ v, 0 ≤ F v) →
      m * ∑ v, (if (K.start v ↔ Even n) then K.μ v * F v else 0) ≤
          (K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, F ξ₀.last ∧
        (K.β ^ n)⁻¹ * ∑ ξ₀ : K.Path n, F ξ₀.last ≤
          M * ∑ v, (if (K.start v ↔ Even n) then K.μ v * F v else 0) := by
  have hV : Nonempty K.V := ⟨(Classical.arbitrary {v // K.start v}).1⟩
  obtain ⟨a₀, ha₀⟩ := exists_eq_ciInf_of_finite (f := K.μ)
  have hm : 0 < ⨅ a, K.μ a := ha₀ ▸ K.μ_pos a₀
  have hleM : ∀ a, K.μ a ≤ ⨆ a, K.μ a := fun a => le_ciSup (Finite.bddAbove_range _) a
  have hM : 0 < ⨆ a, K.μ a := (K.μ_pos a₀).trans_le (hleM a₀)
  refine ⟨(⨆ a, K.μ a)⁻¹, (⨅ a, K.μ a)⁻¹, inv_pos.mpr hM, inv_pos.mpr hm, fun n F hF => ?_⟩
  have hβ : 0 < K.β ^ n := pow_pos K.β_pos n
  rw [sum_path_last_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : K.start v ↔ Even n
    · rw [if_pos hv]
      have h1 := K.le_card_path n v hv
      have h2 : (⨆ a, K.μ a)⁻¹ * K.μ v ≤
          (K.β ^ n)⁻¹ * (Fintype.card {p : K.Path n // p.last = v} : ℝ) := by
        rw [inv_mul_le_iff₀ hM]
        calc K.μ v = (K.β ^ n)⁻¹ * (K.β ^ n * K.μ v) := by
              rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
          _ ≤ (K.β ^ n)⁻¹ * ((Fintype.card {p : K.Path n // p.last = v} : ℝ) *
                (⨆ a, K.μ a)) := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hβ).le
          _ = _ := by ring
      calc (⨆ a, K.μ a)⁻¹ * (K.μ v * F v) = (⨆ a, K.μ a)⁻¹ * K.μ v * F v := by ring
        _ ≤ (K.β ^ n)⁻¹ * (Fintype.card {p : K.Path n // p.last = v} : ℝ) * F v :=
          mul_le_mul_of_nonneg_right h2 (hF v)
        _ = _ := by ring
    · rw [if_neg hv, K.card_path_eq_zero n hv, zero_mul, mul_zero, mul_zero]
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : K.start v ↔ Even n
    · rw [if_pos hv]
      have h1 := K.card_path_le n v
      have h2 : (K.β ^ n)⁻¹ * (Fintype.card {p : K.Path n // p.last = v} : ℝ) ≤
          (⨅ a, K.μ a)⁻¹ * K.μ v := by
        rw [inv_mul_le_iff₀ hβ]
        calc (Fintype.card {p : K.Path n // p.last = v} : ℝ)
            = (⨅ a, K.μ a)⁻¹ * ((Fintype.card {p : K.Path n // p.last = v} : ℝ) *
                (⨅ a, K.μ a)) := by
              rw [mul_comm (Fintype.card {p : K.Path n // p.last = v} : ℝ), ← mul_assoc,
                inv_mul_cancel₀ hm.ne', one_mul]
          _ ≤ (⨅ a, K.μ a)⁻¹ * (K.β ^ n * K.μ v) :=
              mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hm).le
          _ = _ := by ring
      calc (K.β ^ n)⁻¹ * ((Fintype.card {p : K.Path n // p.last = v} : ℝ) * F v)
          = (K.β ^ n)⁻¹ * (Fintype.card {p : K.Path n // p.last = v} : ℝ) * F v := by ring
        _ ≤ (⨅ a, K.μ a)⁻¹ * K.μ v * F v := mul_le_mul_of_nonneg_right h2 (hF v)
        _ = _ := by ring
    · rw [if_neg hv, K.card_path_eq_zero n hv, zero_mul, mul_zero, mul_zero]

end StringGraph

end Subfactor
