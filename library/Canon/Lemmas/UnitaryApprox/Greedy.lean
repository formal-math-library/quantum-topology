import Mathlib.Data.List.MinMax
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Greedy descent on words

A word is a list of letters. Given a finite list of words, the moves, and a numeric function on
words, one step of the greedy descent replaces a word `W` by the best of `W` and its extensions
`W ++ g` by a move `g` (`UnitaryApprox.greedyStep`). The numeric function stands for a quantity
that a machine can compute, and it only enters through comparisons of its values.

The main result, `UnitaryApprox.lt_of_iterate_greedyStep`, is about a real function `d` on words
(a distance to a target) that the numeric function follows up to an error `δ`: if every word
whose `d` is at least `τ` has an extension by a move that lowers `d` by `σ ≥ 4 δ`, then after
enough steps the greedy descent reaches a word with `d < τ + 2 δ`.
-/

namespace UnitaryApprox

variable {α β : Type*} [LinearOrder β]

/-- One step of the greedy descent: among the word `W` and its extensions `W ++ g` by the moves
`g`, the first one at which the numeric function `nd` is least. -/
def greedyStep (nd : List α → β) (moves : List (List α)) (W : List α) : List α :=
  ((W :: moves.map fun g => W ++ g).argmin nd).getD W

/-- The greedy step keeps the word or extends it by a move. -/
theorem greedyStep_eq_or (nd : List α → β) (moves : List (List α)) (W : List α) :
    greedyStep nd moves W = W ∨ ∃ g ∈ moves, greedyStep nd moves W = W ++ g := by
  unfold greedyStep
  cases h : (W :: moves.map fun g => W ++ g).argmin nd with
  | none => exact Or.inl rfl
  | some m =>
    rcases List.mem_cons.1 (List.argmin_mem h) with rfl | hm
    · exact Or.inl rfl
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
      exact Or.inr ⟨g, hg, rfl⟩

/-- The greedy step does not raise the numeric function. -/
theorem nd_greedyStep_le (nd : List α → β) (moves : List (List α)) (W : List α) :
    nd (greedyStep nd moves W) ≤ nd W := by
  unfold greedyStep
  cases h : (W :: moves.map fun g => W ++ g).argmin nd with
  | none => exact le_rfl
  | some m => exact List.le_of_mem_argmin (List.mem_cons_self) h

/-- The greedy step is at least as good, for the numeric function, as every extension by a
move. -/
theorem nd_greedyStep_le_of_mem (nd : List α → β) {moves : List (List α)} (W : List α)
    {g : List α} (hg : g ∈ moves) : nd (greedyStep nd moves W) ≤ nd (W ++ g) := by
  unfold greedyStep
  have hmem : W ++ g ∈ W :: moves.map fun g => W ++ g :=
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, hg, rfl⟩)
  cases h : (W :: moves.map fun g => W ++ g).argmin nd with
  | none => rw [List.argmin_eq_none] at h; cases h
  | some m => exact List.le_of_mem_argmin hmem h

/-- The greedy step lengthens a word by at most the length of a move. -/
theorem length_greedyStep_le (nd : List α → β) {moves : List (List α)} {ℓ : ℕ}
    (hℓ : ∀ g ∈ moves, g.length ≤ ℓ) (W : List α) :
    (greedyStep nd moves W).length ≤ W.length + ℓ := by
  rcases greedyStep_eq_or nd moves W with h | ⟨g, hg, h⟩
  · rw [h]; exact Nat.le_add_right _ _
  · rw [h, List.length_append]; exact Nat.add_le_add_left (hℓ g hg) _

/-- After `K` greedy steps a word is longer by at most `K` times the length of a move. -/
theorem length_iterate_greedyStep_le (nd : List α → β) {moves : List (List α)} {ℓ : ℕ}
    (hℓ : ∀ g ∈ moves, g.length ≤ ℓ) (W : List α) (K : ℕ) :
    ((greedyStep nd moves)^[K] W).length ≤ W.length + K * ℓ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    refine (length_greedyStep_le nd hℓ _).trans ?_
    rw [Nat.succ_mul]
    omega

/-- A property of words that extension by a move keeps is kept by the greedy steps. -/
theorem iterate_greedyStep_invariant (nd : List α → β) {moves : List (List α)}
    {Q : List α → Prop} (hQ : ∀ W, Q W → ∀ g ∈ moves, Q (W ++ g)) {W : List α} (hW : Q W)
    (K : ℕ) : Q ((greedyStep nd moves)^[K] W) := by
  induction K with
  | zero => exact hW
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    rcases greedyStep_eq_or nd moves ((greedyStep nd moves)^[K] W) with h | ⟨g, hg, h⟩
    · rw [h]; exact ih
    · rw [h]; exact hQ _ ih g hg

/-- **Greedy descent.** Let `d` be a real function on words and let the numeric function `nd` be
compared through a real function `e` that is within `δ` of `d` on the words of length at most
`N`. Let `Q` be a property of words that extension by a move keeps. Suppose that every word `W`
with `Q W` and `τ ≤ d W ≤ r` has an extension `W ++ g` by a move with `d (W ++ g) ≤ d W - σ`,
where `4 δ ≤ σ`. Then `K` greedy steps from a word `W₀` with `Q W₀` and `d W₀ + 2 δ ≤ r` end at
a word with `d < τ + 2 δ`, as soon as `d W₀ + 2 δ < K σ / 2` and the words met have length at
most `N`. -/
theorem lt_of_iterate_greedyStep {d e : List α → ℝ} {nd : List α → β} {moves : List (List α)}
    {Q : List α → Prop} {δ σ τ r : ℝ} {ℓ N : ℕ} (he : ∀ v w, nd v ≤ nd w → e v ≤ e w)
    (hδ : ∀ w : List α, w.length ≤ N → |e w - d w| ≤ δ) (hℓ : ∀ g ∈ moves, g.length ≤ ℓ)
    (hQ : ∀ W, Q W → ∀ g ∈ moves, Q (W ++ g))
    (hstep : ∀ W, Q W → τ ≤ d W → d W ≤ r → ∃ g ∈ moves, d (W ++ g) ≤ d W - σ)
    (hτ : 0 ≤ τ) (hσ : 4 * δ ≤ σ) (W₀ : List α) (hQ₀ : Q W₀) (K : ℕ)
    (hN : W₀.length + K * ℓ ≤ N) (h₀ : d W₀ + 2 * δ ≤ r) (hK : d W₀ + 2 * δ < K * (σ / 2)) :
    d ((greedyStep nd moves)^[K] W₀) < τ + 2 * δ := by
  set W : ℕ → List α := fun k => (greedyStep nd moves)^[k] W₀ with hW
  have hWs : ∀ k, W (k + 1) = greedyStep nd moves (W k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hWQ : ∀ k, Q (W k) := fun k => iterate_greedyStep_invariant nd hQ hQ₀ k
  have hlen : ∀ k, k ≤ K → (W k).length ≤ N := fun k hk =>
    (length_iterate_greedyStep_le nd hℓ W₀ k).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right ℓ hk) _).trans hN)
  have hmono : ∀ k, e (W (k + 1)) ≤ e (W k) := fun k => by
    rw [hWs]; exact he _ _ (nd_greedyStep_le nd moves (W k))
  have hanti : ∀ m k, e (W (k + m)) ≤ e (W k) := by
    intro m
    induction m with
    | zero => intro k; exact le_rfl
    | succ m ih => intro k; exact (hmono (k + m)).trans (ih k)
  by_contra hcon
  rw [not_lt] at hcon
  -- all the words met are far from the target, and within the range of the hypothesis
  have hfar : ∀ k, k ≤ K → τ ≤ d (W k) ∧ d (W k) ≤ r := by
    intro k hk
    have h1 := hanti (K - k) k
    rw [Nat.add_sub_cancel' hk] at h1
    have h2 := abs_le.1 (hδ (W K) (hlen K le_rfl))
    have h3 := abs_le.1 (hδ (W k) (hlen k hk))
    have h4 := hanti k 0
    rw [Nat.zero_add] at h4
    have h5 := abs_le.1 (hδ (W 0) (hlen 0 (Nat.zero_le _)))
    have h6 : W 0 = W₀ := rfl
    rw [h6] at h4 h5
    constructor <;> linarith
  -- hence every step lowers the numeric value by `σ / 2`
  have hdec : ∀ k, k ≤ K → e (W k) ≤ e W₀ - k * (σ / 2) := by
    intro k
    induction k with
    | zero => intro _; simp [hW]
    | succ k ih =>
      intro hk
      have hk' : k ≤ K := Nat.le_of_succ_le hk
      obtain ⟨g, hg, hgd⟩ := hstep (W k) (hWQ k) (hfar k hk').1 (hfar k hk').2
      have h1 : e (W (k + 1)) ≤ e (W k ++ g) := by
        rw [hWs]; exact he _ _ (nd_greedyStep_le_of_mem nd (W k) hg)
      have hlg : (W k ++ g).length ≤ N := by
        rw [List.length_append]
        have h1 : (W k).length ≤ W₀.length + k * ℓ := length_iterate_greedyStep_le nd hℓ W₀ k
        have h2 : W₀.length + k * ℓ + ℓ ≤ W₀.length + K * ℓ := by
          have := Nat.mul_le_mul_right ℓ hk
          rw [Nat.succ_mul] at this
          omega
        have h3 := hℓ g hg
        exact (by omega : (W k).length + g.length ≤ W₀.length + k * ℓ + ℓ).trans (h2.trans hN)
      have h2 := abs_le.1 (hδ (W k ++ g) hlg)
      have h3 := abs_le.1 (hδ (W k) (hlen k hk'))
      have h4 := ih hk'
      push_cast
      linarith
  have h1 := hdec K le_rfl
  have h2 := abs_le.1 (hδ (W K) (hlen K le_rfl))
  have h3 := abs_le.1 (hδ W₀ (hlen 0 (Nat.zero_le _)))
  linarith

/-! ### Levels of commutators -/

variable {I : Type*}

/-- The commutator word `v w v⁻¹ w⁻¹` of two words, for an operation `iw` that inverts words. -/
def commWord (iw : List α → List α) (v w : List α) : List α :=
  v ++ w ++ iw v ++ iw w

/-- The length of a commutator word, when inversion keeps lengths. -/
theorem length_commWord {iw : List α → List α} (hiw : ∀ w, (iw w).length = w.length)
    (v w : List α) : (commWord iw v w).length = 2 * v.length + 2 * w.length := by
  unfold commWord
  rw [List.length_append, List.length_append, List.length_append, hiw, hiw]
  ring

/-- The words that approximate a target. The word `approx … 0` is the first word of the list
`net` at which the numeric function `ndU 0` is least. The word `approx … (J + 1)` is found from
`approx … J` by `K'` greedy steps with the numeric function `ndU (J + 1)`; the moves are the
words `F J c` of the level `J`, for `c` in the list `idx`. -/
def approx (idx : List I) (F : ℕ → I → List α) (net : List (List α)) (ndU : ℕ → List α → β)
    (K' : ℕ) : ℕ → List α
  | 0 => (net.argmin (ndU 0)).getD []
  | J + 1 => (greedyStep (ndU (J + 1)) (idx.map (F J)))^[K'] (approx idx F net ndU K' J)

/-- The length of the approximating words: at most the length of a word of the net plus `K'`
times the sum of the lengths of the levels used. -/
theorem length_approx_le (idx : List I) {F : ℕ → I → List α} {L : ℕ → ℕ}
    (hF : ∀ j c, (F j c).length ≤ L j) {net : List (List α)} {ℓn : ℕ}
    (hn : ∀ w ∈ net, w.length ≤ ℓn) (ndU : ℕ → List α → β) (K' J : ℕ) :
    (approx idx F net ndU K' J).length ≤ ℓn + K' * ∑ i ∈ Finset.range J, L i := by
  induction J with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
    change ((net.argmin (ndU 0)).getD []).length ≤ ℓn
    cases h : net.argmin (ndU 0) with
    | none => exact Nat.zero_le _
    | some m => exact hn m (List.argmin_mem h)
  | succ J ih =>
    have hm : ∀ g ∈ idx.map (F J), g.length ≤ L J := by
      intro g hg
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
      exact hF J c
    have h := length_iterate_greedyStep_le (ndU (J + 1)) hm (approx idx F net ndU K' J) K'
    rw [Finset.sum_range_succ, Nat.mul_add]
    exact h.trans (by omega)

/-! ### Convergence in a group with a left-invariant distance -/

section Group

variable {S : Type*} [Group S] {D : S → S → ℝ} {ρ : List α → S}

/-- The distance from a target `T` to the value of an extended word, in terms of the element
that is left to approximate. -/
theorem dist_append_eq (hD : ∀ a x y, D (a * x) (a * y) = D x y)
    (hρ : ∀ v w, ρ (v ++ w) = ρ v * ρ w) (T : S) (W g : List α) :
    D T (ρ (W ++ g)) = D ((ρ W)⁻¹ * T) (ρ g) := by
  rw [hρ, ← hD (ρ W) ((ρ W)⁻¹ * T) (ρ g), mul_inv_cancel_left]

/-- The distance from a target `T` to the value of a word is the distance to `1` of the element
that is left to approximate. -/
theorem dist_eq_dist_one (hD : ∀ a x y, D (a * x) (a * y) = D x y) (T : S) (W : List α) :
    D T (ρ W) = D ((ρ W)⁻¹ * T) 1 := by
  rw [← hD (ρ W) ((ρ W)⁻¹ * T) 1, mul_inv_cancel_left, mul_one]

omit [Group S] in
/-- The word of the net that the numeric function picks is within `r₁ + 2 δ` of the target,
when some word of the net is within `r₁` and the numeric function follows the distance up to
`δ` on the words of the net. -/
theorem dist_approx_zero_le (idx : List I) (F : ℕ → I → List α) {U : S} {net : List (List α)}
    {ℓn : ℕ} (hnl : ∀ w ∈ net, w.length ≤ ℓn) {r₁ : ℝ} (hnet : ∃ w ∈ net, D U (ρ w) ≤ r₁)
    {ndU : ℕ → List α → β} {eU : ℕ → List α → ℝ} (K' : ℕ)
    (heU : ∀ v w, ndU 0 v ≤ ndU 0 w → eU 0 v ≤ eU 0 w) {δ : ℝ}
    (hδ0 : ∀ w : List α, w.length ≤ ℓn → |eU 0 w - D U (ρ w)| ≤ δ) :
    D U (ρ (approx idx F net ndU K' 0)) ≤ r₁ + 2 * δ := by
  obtain ⟨w, hw, hwd⟩ := hnet
  change D U (ρ ((net.argmin (ndU 0)).getD [])) ≤ r₁ + 2 * δ
  cases h : net.argmin (ndU 0) with
  | none => rw [List.argmin_eq_none] at h; rw [h] at hw; cases hw
  | some m =>
    have e1 := heU _ _ (List.le_of_mem_argmin hw h)
    have e2 := abs_le.1 (hδ0 m (hnl m (List.argmin_mem h)))
    have e3 := abs_le.1 (hδ0 w (hnl w hw))
    simp only [Option.getD_some]
    linarith

/-- **Convergence of the approximating words.** In a group with a left-invariant distance `D`
and a subgroup `H`, let `P u c g` say that `g` is a step of size `u` in the direction `c`, in
such a way that steps lie in `H` and a family of steps of size `u` in all directions brings
every element `Δ` of `H` with `a u ≤ D Δ 1 ≤ r₀` closer to `1` by `s u` (`hmove`). If the words
`F j c` of the level `j` are steps of size `2 t θ ^ j`, the words of the net have values in `H`
and one of them is within `r₁` of the target `U` in `H`, the numeric functions follow the
distance to `U` up to `ε t θ ^ j` at the level `j`, and the constants satisfy the five
inequalities, then the word `approx … (J + 1)` is within `(2 a + 2 ε) t θ ^ J` of `U`. -/
theorem dist_approx_lt (hD : ∀ a x y, D (a * x) (a * y) = D x y)
    (hρ : ∀ v w, ρ (v ++ w) = ρ v * ρ w) (H : Subgroup S) {P : ℝ → I → S → Prop}
    (hPH : ∀ u c g, P u c g → g ∈ H) {a s r₀ : ℝ} (ha : 0 ≤ a)
    (hmove : ∀ u, 0 < u → ∀ g : I → S, (∀ c, P u c (g c)) → ∀ Δ ∈ H, a * u ≤ D Δ 1 →
      D Δ 1 ≤ r₀ → ∃ c, D Δ (g c) ≤ D Δ 1 - s * u)
    {idx : List I} (hidx : ∀ c, c ∈ idx) {F : ℕ → I → List α} {L : ℕ → ℕ}
    (hFl : ∀ j c, (F j c).length ≤ L j) {t θ ε : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hε : 0 ≤ ε) (hF : ∀ j c, P (2 * (t * θ ^ j)) c (ρ (F j c))) {U : S} (hU : U ∈ H)
    {net : List (List α)} {ℓn : ℕ} (hnl : ∀ w ∈ net, w.length ≤ ℓn)
    (hnH : ∀ w ∈ net, ρ w ∈ H) {r₁ : ℝ}
    (hnet : ∃ w ∈ net, D U (ρ w) ≤ r₁) {ndU : ℕ → List α → β} {eU : ℕ → List α → ℝ} {K' : ℕ}
    (heU : ∀ j v w, ndU j v ≤ ndU j w → eU j v ≤ eU j w)
    (hδ0 : ∀ w : List α, w.length ≤ ℓn → |eU 0 w - D U (ρ w)| ≤ ε * t)
    (hδU : ∀ j (w : List α), w.length ≤ ℓn + K' * ∑ i ∈ Finset.range (j + 1), L i →
      |eU (j + 1) w - D U (ρ w)| ≤ ε * (t * θ ^ j))
    (g1 : 2 * ε ≤ s) (g2 : r₁ + 4 * ε * t ≤ r₀) (g3 : (2 * a + 4 * ε) * t ≤ r₀)
    (g4 : r₁ + 4 * ε * t < K' * s * t) (g5 : 2 * a + 2 * ε + 2 * ε * θ < K' * s * θ) (J : ℕ) :
    D U (ρ (approx idx F net ndU K' (J + 1))) < (2 * a + 2 * ε) * (t * θ ^ J) := by
  -- the word of the net
  have h0 : D U (ρ (approx idx F net ndU K' 0)) ≤ r₁ + 2 * (ε * t) :=
    dist_approx_zero_le idx F hnl hnet K' (heU 0) hδ0
  have hQ : ∀ j W, ρ W ∈ H → ∀ g ∈ idx.map (F j), ρ (W ++ g) ∈ H := by
    intro j W hW g hg
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
    rw [hρ]
    exact H.mul_mem hW (hPH _ _ _ (hF j c))
  have hQa : ∀ j, ρ (approx idx F net ndU K' j) ∈ H := by
    intro j
    induction j with
    | zero =>
      obtain ⟨w, hw, -⟩ := hnet
      change ρ ((net.argmin (ndU 0)).getD []) ∈ H
      cases h : net.argmin (ndU 0) with
      | none => rw [List.argmin_eq_none] at h; rw [h] at hw; cases hw
      | some m => exact hnH m (List.argmin_mem h)
    | succ j ih => exact iterate_greedyStep_invariant (ndU (j + 1)) (hQ j) ih K'
  have hstage : ∀ j, D U (ρ (approx idx F net ndU K' j)) + 2 * (ε * (t * θ ^ j)) ≤ r₀ →
      D U (ρ (approx idx F net ndU K' j)) + 2 * (ε * (t * θ ^ j)) <
        K' * (s * (2 * (t * θ ^ j)) / 2) →
      D U (ρ (approx idx F net ndU K' (j + 1))) < (2 * a + 2 * ε) * (t * θ ^ j) := by
    intro j hr hK
    have htj0 : 0 < t * θ ^ j := by positivity
    have key := lt_of_iterate_greedyStep (d := fun W => D U (ρ W)) (e := eU (j + 1))
      (nd := ndU (j + 1)) (moves := idx.map (F j)) (Q := fun W => ρ W ∈ H)
      (δ := ε * (t * θ ^ j)) (σ := s * (2 * (t * θ ^ j))) (τ := a * (2 * (t * θ ^ j))) (r := r₀)
      (ℓ := L j) (N := ℓn + K' * ∑ i ∈ Finset.range (j + 1), L i) (heU (j + 1)) (hδU j) ?_
      (hQ j) ?_ (by positivity) ?_ (approx idx F net ndU K' j) (hQa j) K' ?_ hr hK
    · have e : a * (2 * (t * θ ^ j)) + 2 * (ε * (t * θ ^ j)) = (2 * a + 2 * ε) * (t * θ ^ j) := by
        ring
      rw [← e]
      exact key
    · intro g hg
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hg
      exact hFl j c
    · intro W hW hτ hr'
      obtain ⟨c, hc⟩ := hmove _ (by positivity : 0 < 2 * (t * θ ^ j)) (fun c => ρ (F j c)) (hF j)
        ((ρ W)⁻¹ * U) (H.mul_mem (H.inv_mem hW) hU) (by rw [← dist_eq_dist_one hD]; exact hτ)
        (by rw [← dist_eq_dist_one hD]; exact hr')
      refine ⟨F j c, List.mem_map.2 ⟨c, hidx c, rfl⟩, ?_⟩
      rw [← dist_eq_dist_one hD, ← dist_append_eq hD hρ] at hc
      exact hc
    · have : 4 * (ε * (t * θ ^ j)) = (2 * (t * θ ^ j)) * (2 * ε) := by ring
      rw [this]
      calc (2 * (t * θ ^ j)) * (2 * ε) ≤ (2 * (t * θ ^ j)) * s :=
            mul_le_mul_of_nonneg_left g1 (by positivity)
        _ = s * (2 * (t * θ ^ j)) := by ring
    · have e := length_approx_le idx hFl hnl ndU K' j
      rw [Finset.sum_range_succ, Nat.mul_add]
      omega
  induction J with
  | zero =>
    refine hstage 0 ?_ ?_
    · rw [pow_zero, mul_one]; linarith
    · rw [pow_zero, mul_one]
      have : (K' : ℝ) * (s * (2 * t) / 2) = K' * s * t := by ring
      rw [this]; linarith
  | succ J ih =>
    have htJ : 0 < t * θ ^ J := by positivity
    have hθJ : θ ^ J ≤ 1 := pow_le_one₀ hθ.le hθ1
    have htJt : t * θ ^ J ≤ t := by nlinarith
    have e1 : t * θ ^ (J + 1) = (t * θ ^ J) * θ := by rw [pow_succ]; ring
    have e2 : (t * θ ^ J) * θ ≤ t * θ ^ J := by nlinarith
    refine hstage (J + 1) ?_ ?_
    · rw [e1]
      have e3 : (2 * a + 4 * ε) * (t * θ ^ J) ≤ (2 * a + 4 * ε) * t :=
        mul_le_mul_of_nonneg_left htJt (by positivity)
      nlinarith
    · rw [e1]
      have e3 : (t * θ ^ J) * (2 * a + 2 * ε + 2 * ε * θ) < (t * θ ^ J) * (K' * s * θ) :=
        mul_lt_mul_of_pos_left g5 htJ
      have e4 : (K' : ℝ) * (s * (2 * (t * θ ^ J * θ)) / 2) = (t * θ ^ J) * (K' * s * θ) := by ring
      rw [e4]
      nlinarith

end Group

end UnitaryApprox
