import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.TriplePointInequality
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedCBelowFive
import Mathlib.Tactic.LinearCombination

/-!
# The weed W10.1 above index five

Let the two principal graphs be a translate of the first weed of annular multiplicities `*10` in
the list of Afzaly, Morrison and Penneys, the one continued by the graphs of `S₄ < S₅`, over
chains up to the branch depth `n ≥ 4`, with modulus `d`, `X = d ^ 2`. One branch of the second
graph is univalent; the other has two children, one of which has a single child, a leaf. These
equations already fix the difference `D` of the branches of the first graph:
`d (X - 1) D = d (X - 3) [n + 1] - 2 (X - 2) [n]`. The right side exceeds `d (X - 1)` as soon as
`X > 5`, against the triple point inequality.

## Main results

* `FarTopology.Subf.weedTenOne_branch_sub`: the difference of the branches.
* `FarTopology.Subf.modulus_mul_lt_weedTenOne`: the growth of the right side.
* `FarTopology.Subf.not_weedTenOne_of_levels`: no translate of the weed with `5 < d ^ 2`.
-/

namespace FarTopology.Subf

open GapArithmetic Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The difference of the branches `a₁`, `a₀` in a translate of the weed W10.1: `t`, `s` are the
weights of the last two depths of the chains, `p`, `q` the branches of the other graph, `q`
univalent, `b₀`, `b₁` above them and `x` the leaf above `b₀`. -/
theorem weedTenOne_branch_sub {d s t a₀ a₁ p q b₀ b₁ x : ℝ} (hpq : p + q = s)
    (hq : d * q = t) (hp : d * p = t + b₀ + b₁) (ha₀ : d * a₀ = t + b₀)
    (ha₁ : d * a₁ = t + b₁) (hb₀ : d * b₀ = p + x) (hx : d * x = b₀) :
    d * (d ^ 2 - 1) * (a₁ - a₀) = d * (d ^ 2 - 3) * s - 2 * (d ^ 2 - 2) * t := by
  have h : (d ^ 2 - 1) * b₀ = d * p := by linear_combination d * hb₀ + hx
  linear_combination (d ^ 2 - 1) * ha₁ - (d ^ 2 - 1) * ha₀ - (d ^ 2 - 1) * hp +
    d * (d ^ 2 - 3) * hpq - (d ^ 2 - 3) * hq - 2 * h

/-- Above index five the right side of `weedTenOne_branch_sub` exceeds `d * (d ^ 2 - 1)` at every
even branch depth `n ≥ 4`. -/
theorem modulus_mul_lt_weedTenOne {d : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2) (i : ℕ) :
    d * (d ^ 2 - 1) <
      d * (d ^ 2 - 3) * cheb d (2 * i + 4) - 2 * (d ^ 2 - 2) * cheb d (2 * i + 3) := by
  set g : ℕ → ℝ := fun k =>
    d * (d ^ 2 - 3) * cheb d (k + 1) - 2 * (d ^ 2 - 2) * cheb d k with hg
  suffices h : d * (d ^ 2 - 1) < g (2 * i + 3) ∧ g (2 * i + 1) ≤ g (2 * i + 3) from h.1
  have hrec : ∀ k, g (k + 4) = (d ^ 2 - 2) * g (k + 2) - g k := fun k => by
    simp only [hg, cheb_add_two]
    ring
  have g3 : g 3 =
      d * ((d ^ 2 - 3) * (d ^ 4 - 3 * d ^ 2 + 1) - 2 * (d ^ 2 - 2) ^ 2) := by
    simp only [hg, cheb_add_two, cheb_one, cheb_zero, zero_add]
    ring
  have g1 : g 1 = d * (d ^ 4 - 6 * d ^ 2 + 7) := by
    simp only [hg, cheb_add_two, cheb_one, cheb_zero, zero_add]
    ring
  induction i with
  | zero =>
    have h1 : d * (d ^ 2 - 1) < g 3 := by
      rw [g3]
      refine mul_lt_mul_of_pos_left ?_ hd
      nlinarith [mul_pos (mul_pos (sub_pos.2 h5) (show (0 : ℝ) < d ^ 2 - 1 by linarith))
        (show (0 : ℝ) < d ^ 2 - 2 by linarith)]
    refine ⟨h1, show g 1 ≤ g 3 from ?_⟩
    have h2 : g 1 ≤ d * (d ^ 2 - 1) * (d ^ 2 - 3) - 2 * d * (d ^ 2 - 2) := by
      rw [g1]
      nlinarith
    nlinarith [h1, h2]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have hge : g (2 * i + 3) ≤ g (2 * i + 5) := by
      rw [show 2 * i + 5 = 2 * i + 1 + 4 by omega, hrec]
      have h3 : 0 < g (2 * i + 3) := lt_trans (mul_pos hd (by linarith)) h1
      nlinarith [mul_pos (show (0 : ℝ) < d ^ 2 - 4 by linarith) h3]
    exact ⟨lt_of_lt_of_le h1 hge, hge⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **No translate of the weed W10.1 with squared modulus above five.** The dual lattice has the
graph with the univalent branch; duality matches the depth `2 j + 1` of the two graphs in the
order given. -/
theorem not_weedTenOne_of_levels (L : LambdaLattice 𝔄) (hst : L.IsStandard)
    (h5 : 5 < L.modulus ^ 2) {j : ℕ} (hj : 2 ≤ j)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (2 * j) c) (hc' : L.dual.wgraph.IsChainOf (2 * j) c')
    {A₀ A₁ B₀ B₁ : L.PrincipalVertex}
    {P Q R₀ R₁ S₀ S₁ S₂ U : L.dual.PrincipalVertex}
    (h₀ : IsLevelList L.wgraph (2 * j) [A₀, A₁]) (h₁ : IsLevelList L.wgraph (2 * j + 1) [B₀, B₁])
    (h₀' : IsLevelList L.dual.wgraph (2 * j) [P, Q])
    (h₁' : IsLevelList L.dual.wgraph (2 * j + 1) [R₀, R₁])
    (h₂' : IsLevelList L.dual.wgraph (2 * j + 2) [S₀, S₁, S₂])
    (h₃' : IsLevelList L.dual.wgraph (2 * j + 3) [U])
    (r₀ : [A₀, A₁].map (levelRow L.wgraph [c (2 * j - 1)]) = [[1], [1]])
    (r₁ : [B₀, B₁].map (levelRow L.wgraph [A₀, A₁]) = [[1, 0], [0, 1]])
    (r₀' : [P, Q].map (levelRow L.dual.wgraph [c' (2 * j - 1)]) = [[1], [1]])
    (r₁' : [R₀, R₁].map (levelRow L.dual.wgraph [P, Q]) = [[1, 0], [1, 0]])
    (r₂' : [S₀, S₁, S₂].map (levelRow L.dual.wgraph [R₀, R₁]) = [[0, 1], [0, 1], [1, 0]])
    (r₃' : [U].map (levelRow L.dual.wgraph [S₀, S₁, S₂]) = [[1, 0, 0]])
    (hB₀ : L.dual.wgraph.wt R₀ = L.wgraph.wt B₀) (hB₁ : L.dual.wgraph.wt R₁ = L.wgraph.wt B₁) :
    False := by
  classical
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have e1 : 2 * (i + 2) - 1 = 2 * i + 3 := by omega
  rw [e1] at r₀ r₀'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₀ r₁ r₀' r₁' r₂' r₃'
  have hA : A₀ ≠ A₁ := by simpa using h₀.1
  have hPQ : P ≠ Q := by simpa using h₀'.1
  have hlev : ∀ w, L.wgraph.depth w = 2 * (i + 2) ↔ w = A₀ ∨ w = A₁ := fun w => by simp [← h₀.2]
  have hlev' : ∀ w, L.dual.wgraph.depth w = 2 * (i + 2) ↔ w = Q ∨ w = P := fun w => by
    rw [or_comm]
    simp [← h₀'.2]
  have hb : IsLevelList L.wgraph (2 * i + 3) [c (2 * i + 3)] :=
    ⟨List.nodup_singleton _, fun v => by
      rw [List.mem_singleton]
      exact ⟨fun hv => hv ▸ (hc.1 (2 * i + 3) (by omega)).1,
        fun hv => (hc.1 (2 * i + 3) (by omega)).2 v hv⟩⟩
  have hb' : IsLevelList L.dual.wgraph (2 * i + 3) [c' (2 * i + 3)] :=
    ⟨List.nodup_singleton _, fun v => by
      rw [List.mem_singleton]
      exact ⟨fun hv => hv ▸ (hc'.1 (2 * i + 3) (by omega)).1,
        fun hv => (hc'.1 (2 * i + 3) (by omega)).2 v hv⟩⟩
  have hA₀ := sum_map_add_sum_map_eq hG hb (above := [B₀, B₁]) h₁ (w := A₀)
    ((hlev A₀).2 (Or.inl rfl))
  have hA₁ := sum_map_add_sum_map_eq hG hb (above := [B₀, B₁]) h₁ (w := A₁)
    ((hlev A₁).2 (Or.inr rfl))
  have hP := sum_map_add_sum_map_eq hG' hb' (above := [R₀, R₁]) h₁' (w := P)
    ((hlev' P).2 (Or.inr rfl))
  have hQ := sum_map_add_sum_map_eq hG' hb' (above := [R₀, R₁]) h₁' (w := Q)
    ((hlev' Q).2 (Or.inl rfl))
  have hR₀ := sum_map_add_sum_map_eq hG' h₀' (above := [S₀, S₁, S₂]) h₂' (w := R₀)
    ((h₁'.2 R₀).1 (by simp))
  have hS₂ := sum_map_add_sum_map_eq hG' h₁' (above := [U]) h₃' (w := S₂)
    ((h₂'.2 S₂).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₀, r₁, r₀', r₁', r₂', r₃',
    hB₀, hB₁, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at hA₀ hA₁ hP hQ hR₀ hS₂
  rw [hG.wt_chain_eq_cheb hc (2 * i + 3) (by omega)] at hA₀ hA₁
  rw [hG'.wt_chain_eq_cheb hc' (2 * i + 3) (by omega)] at hP hQ
  have hsum := wt_add_wt_eq_cheb hG' (by omega) hc' hPQ.symm hlev' (by rw [e1]; exact r₀'.2)
    (by rw [e1]; exact r₀'.1)
  have htpo := sq_wt_sub_wt_le_one_of_univalent L hst (by omega) hc hc' hA hlev
    (by rw [e1]; exact r₀.1) (by rw [e1]; exact r₀.2) hPQ.symm hlev' (by rw [e1]; exact r₀'.2)
    (by rw [e1]; exact r₀'.1) fun y hy => by
      rcases List.mem_pair.1 ((h₁'.2 y).2 hy) with rfl | rfl
      · exact r₁'.1.2
      · exact r₁'.2.2
  have hsub := weedTenOne_branch_sub (show L.dual.wgraph.wt P + L.dual.wgraph.wt Q =
      cheb L.modulus (2 * i + 4) by rw [add_comm]; exact hsum) hQ.symm
    (by linear_combination -hP) hA₀.symm hA₁.symm hR₀.symm hS₂.symm
  have hlt := modulus_mul_lt_weedTenOne L.modulus_pos h5 i
  rw [← hsub] at hlt
  have hD : 1 < L.wgraph.wt A₁ - L.wgraph.wt A₀ :=
    lt_of_mul_lt_mul_left ((mul_one _).trans_lt hlt)
      (mul_pos L.modulus_pos (show (0 : ℝ) < L.modulus ^ 2 - 1 by linarith)).le
  nlinarith

end FarTopology.Subf
