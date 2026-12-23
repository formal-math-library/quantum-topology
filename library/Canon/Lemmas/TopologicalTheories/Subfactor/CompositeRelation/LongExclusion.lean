/-
A first coincidence of length at least eight has no central element of the codegree.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.ChainLabels
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.DihedralDual
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.LongRelation
import Mathlib.Analysis.Complex.Basic

/-!
# Long coincidences of alternating words

For word data whose first coincidence is `a (2 K) = b (2 K)` the words are the labels below `4 K`
and the actions of the generators are those on labels.  So, in a fusion rule that realises the
actions, the two-dimensional real representation of the labels is a representation with scalar
commutant and formal codegree `CompositeWord.codegree K`; and for `K ≥ 4` no natural central
element has dimension `D / f`.

## Main results

* `FarTopology.Subfactor.WordData.exists_twoDim_rep`: the representation of the fusion rule.
* `FarTopology.Subfactor.WordData.not_exists_central_sq`: the exclusion.
-/

open scoped goldenRatio

namespace FarTopology.Subfactor

open Finset CompositeWord

noncomputable section

namespace WordData

variable {I : Type*} (W : WordData I)

/-- The word of a label. -/
def word (x : ℕ) : I :=
  if x % 2 = 1 then W.a ((x + 1) / 2) else W.b (x / 2)

/-- Odd labels are the words ending in `τ`. -/
theorem word_two_mul_add_one (l : ℕ) : W.word (2 * l + 1) = W.a (l + 1) := by
  rw [word, if_pos (by omega), show (2 * l + 1 + 1) / 2 = l + 1 by omega]

/-- Even labels are the words ending in `g`. -/
theorem word_two_mul (l : ℕ) : W.word (2 * l) = W.b l := by
  rw [word, if_neg (by omega), show 2 * l / 2 = l by omega]

/-- The label `0` is the unit. -/
theorem word_zero : W.word 0 = W.e := by
  simp [word, b]

/-- The empty word ending in `τ` is the unit. -/
theorem a_zero : W.a 0 = W.e := by simp [a]

/-- A word ending in `g` is one ending in `τ` times `g`. -/
theorem b_succ (l : ℕ) : W.b (l + 1) = W.Rg (W.a l) := by rw [b]

/-- A list of labels as a vector on the basis. -/
def listVec (l : List ℕ) : I →₀ ℕ :=
  (l.map fun x => Finsupp.single (W.word x) 1).sum

variable {k : ℕ} (hk : W.NoCoincidence (k + 1))
  (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1)))
include hk heq

omit hk in
/-- The common word of length `2 K` has the top label. -/
theorem b_top : W.b (2 * k + 1 + 1) = W.word (4 * (k + 1) - 1) := by
  rw [show 4 * (k + 1) - 1 = 2 * (2 * k + 1) + 1 by omega, W.word_two_mul_add_one,
    show 2 * k + 1 + 1 = 2 * (k + 1) by ring, heq]

omit hk heq in
/-- The action of `g` on the left, on labels. -/
theorem single_G_word (x : ℕ) :
    Finsupp.single (W.G (W.word x)) 1 = W.listVec (gLeft x) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ x = 4 * j + r := ⟨x / 4, x % 4, by omega, by omega⟩
  simp only [listVec, gLeft, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rw [if_pos (by omega), show 4 * j + 0 = 2 * (2 * j) by ring,
      show 2 * (2 * j) + 2 = 2 * (2 * j + 1) by ring, W.word_two_mul, W.word_two_mul, ← W.G_b,
      W.G_G]
  · rw [if_pos (by omega), show 4 * j + 1 = 2 * (2 * j) + 1 by ring,
      show 2 * (2 * j) + 1 + 2 = 2 * (2 * j + 1) + 1 by ring, W.word_two_mul_add_one,
      W.word_two_mul_add_one, ← W.a_even]
  · rw [if_neg (by omega), show 4 * j + 2 - 2 = 2 * (2 * j) by omega,
      show 4 * j + 2 = 2 * (2 * j + 1) by ring, W.word_two_mul, W.word_two_mul, W.G_b]
  · rw [if_neg (by omega), show 4 * j + 3 - 2 = 2 * (2 * j) + 1 by omega,
      show 4 * j + 3 = 2 * (2 * j + 1) + 1 by ring, W.word_two_mul_add_one,
      W.word_two_mul_add_one, W.G_a]

/-- The action of `τ` on the left, on labels. -/
theorem T_word {x : ℕ} (hx : x < 4 * (k + 1)) :
    W.T (W.word x) = W.listVec (tLeft (k + 1) x) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ x = 4 * j + r := ⟨x / 4, x % 4, by omega, by omega⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rcases j with _ | i
    · obtain ⟨hlow, -⟩ := W.step hk 0 (by omega)
      rw [Nat.mul_zero, a_zero] at hlow
      rw [(W.T_of_low (x := W.word (4 * 0 + 0)) (by simpa [word_zero] using hlow)).1]
      simp [tLeft, listVec, word, a, b]
    · have hlow := (W.step hk i (by omega)).1
      have hhigh := (W.T_of_low hlow).2.2
      rw [← W.a_odd] at hhigh
      have hlow' : ¬W.IsHigh (W.b (2 * i + 1)) := by rw [b_succ, W.isHigh_Rg]; exact hlow
      have hp : W.p (W.b (2 * i + 1)) = W.b (2 * i + 1 + 1) := by
        rw [b_succ, W.p_Rg hlow, b_succ, W.a_odd]
      have h := (W.T_of_low hlow').2.2
      rw [hp] at h
      rw [tLeft, if_neg (by omega), if_pos (by omega),
        show 4 * (i + 1) + 0 - 2 = 2 * (2 * i + 1) by omega,
        show 4 * (i + 1) + 0 = 2 * (2 * i + 1 + 1) by ring]
      simp only [listVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        W.word_two_mul, h]
  · have hlow := (W.step hk j (by omega)).1
    have h := (W.T_of_low hlow).2.2
    rw [← W.a_odd] at h
    rw [tLeft, if_neg (by omega), if_pos (by omega), show 4 * j + 1 = 2 * (2 * j) + 1 by ring]
    simp only [listVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      W.word_two_mul_add_one, h]
    rcases j with _ | i
    · simp [word_zero, a_zero]
    · rw [show 2 * (2 * (i + 1)) + 1 - 2 = 2 * (2 * i + 1) + 1 by omega, W.word_two_mul_add_one,
        show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
  · have hlow := (W.step hk j (by omega)).1
    have hlow' : ¬W.IsHigh (W.b (2 * j + 1)) := by rw [b_succ, W.isHigh_Rg]; exact hlow
    have hp : W.p (W.b (2 * j + 1)) = W.b (2 * j + 1 + 1) := by
      rw [b_succ, W.p_Rg hlow, b_succ, W.a_odd]
    have h := (W.T_of_low hlow').1
    rw [hp] at h
    rw [show 4 * j + 2 = 2 * (2 * j + 1) by ring, W.word_two_mul, h, tLeft, if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos (by omega), W.b_top heq]
      simp [listVec]
    · rw [if_neg (by omega), show 2 * (2 * j + 1) + 2 = 2 * (2 * j + 1 + 1) by ring]
      simp [listVec, W.word_two_mul]
  · rw [tLeft, if_neg (by omega), if_neg (by omega)]
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨h1, h2⟩ := W.last_high hk heq
      rw [if_pos (by omega), show 4 * (j + 1) - 2 = 2 * (2 * j + 1) by omega,
        show 4 * j + 3 = 2 * (2 * j + 1) + 1 by ring]
      simp only [listVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        W.word_two_mul_add_one, W.word_two_mul]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, (W.T_of_high h1).1, h2, add_comm]
    · have hlow := (W.step hk (j + 1) (by omega)).1
      rw [if_neg (by omega), if_neg (by omega), show 4 * j + 3 + 2 = 2 * (2 * (j + 1)) + 1 by ring,
        show 4 * j + 3 = 2 * (2 * j + 1) + 1 by ring]
      simp only [listVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        W.word_two_mul_add_one]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, (W.T_of_low hlow).1, W.a_odd]

omit hk in
/-- The action of `g` on the right, on labels. -/
theorem single_Rg_word {x : ℕ} (hx : x < 4 * (k + 1)) :
    Finsupp.single (W.Rg (W.word x)) 1 = W.listVec (gRight (k + 1) x) := by
  simp only [gRight]
  rcases Nat.even_or_odd' x with ⟨l, rfl | rfl⟩
  · rcases l with _ | l
    · simp [listVec, word, b, a]
    · rw [if_neg (by omega), if_pos (by omega), W.word_two_mul, b_succ, W.Rg_Rg]
      rcases l with _ | i
      · simp [listVec, word, a, b]
      · rw [show 2 * (i + 1 + 1) - 3 = 2 * i + 1 by omega]
        simp [listVec, W.word_two_mul_add_one]
  · rw [if_neg (by omega), if_neg (by omega), W.word_two_mul_add_one]
    by_cases h1 : 2 * l + 1 + 1 = 4 * (k + 1)
    · rw [if_pos h1, show l + 1 = 2 * (k + 1) by omega, heq,
        show 2 * (k + 1) = 2 * k + 1 + 1 by ring, b_succ, W.Rg_Rg,
        show 4 * (k + 1) - 3 = 2 * (2 * k) + 1 by omega]
      simp [listVec, W.word_two_mul_add_one]
    · rw [if_neg h1, ← b_succ]
      by_cases h2 : 2 * l + 1 + 3 = 4 * (k + 1)
      · rw [if_pos h2, show l + 1 + 1 = 2 * k + 1 + 1 by omega, W.b_top heq]
        simp [listVec]
      · rw [if_neg h2, show 2 * l + 1 + 3 = 2 * (l + 1 + 1) by ring]
        simp [listVec, W.word_two_mul]

omit heq in
/-- The dimension of a label. -/
theorem d_word {x : ℕ} (hx : x < 4 * (k + 1)) : W.d (W.word x) = weight x := by
  rcases Nat.even_or_odd' x with ⟨l, rfl | rfl⟩
  · rcases l with _ | l
    · simp [word_zero, W.d_e, weight, tCount]
    · rw [W.word_two_mul, b_succ, W.d_Rg, W.d_a hk (by omega), weight, tCount, if_neg (by omega),
        show 2 * (l + 1) / 4 = (l + 1) / 2 by omega]
  · rw [W.word_two_mul_add_one, W.d_a hk (by omega), weight, tCount, if_pos (by omega),
      show (2 * l + 1 + 3) / 4 = (l + 1 + 1) / 2 by omega]

/-- Reversal is the duality. -/
theorem star_word {x : ℕ} (hx : x < 4 * (k + 1)) :
    W.star (W.word x) = W.word (reverse (k + 1) x) := by
  have hstarRg : ∀ y, W.star (W.Rg y) = W.G (W.star y) := fun y => by
    have h := W.star_G (W.star y)
    rw [W.star_star] at h
    rw [← h, W.star_star]
  rcases Nat.even_or_odd' x with ⟨l, rfl | rfl⟩
  · rcases l with _ | l
    · simp [reverse, word_zero, W.star_e]
    · rw [W.word_two_mul, b_succ, hstarRg, W.star_a hk (by omega)]
      rcases Nat.even_or_odd' l with ⟨i, rfl | rfl⟩
      · rw [if_pos (by simp), reverse, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          W.word_two_mul, ← W.G_b, W.G_G]
      · rw [if_neg (by simp), reverse, if_neg (by omega), if_pos (by omega), ← W.a_even,
          show 2 * (2 * i + 1 + 1) - 1 = 2 * (2 * i + 1) + 1 by omega, W.word_two_mul_add_one]
  · rw [W.word_two_mul_add_one, W.star_a hk (by omega)]
    rcases Nat.even_or_odd' l with ⟨i, rfl | rfl⟩
    · rw [if_neg (by simp), reverse, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        W.word_two_mul_add_one]
    · rw [if_pos (by simp [Nat.even_add_one]), reverse]
      by_cases h : i = k
      · subst h
        rw [if_pos (by omega), W.word_two_mul_add_one, show 2 * i + 1 + 1 = 2 * (i + 1) by ring,
          heq]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 2 * (2 * i + 1) + 1 + 1 = 2 * (2 * i + 1 + 1) by ring, W.word_two_mul]

/-- The conjugate action of `τ` on the right, on labels. -/
theorem mapDomain_T_star_word {x : ℕ} (hx : x < 4 * (k + 1)) :
    (W.T (W.star (W.word x))).mapDomain W.star = W.listVec (tRight x) := by
  rw [W.star_word hk heq hx, W.T_word hk heq (reverse_lt hx)]
  have hlist : (tLeft (k + 1) (reverse (k + 1) x)).map (reverse (k + 1)) = tRight x := by
    have hrev : ∀ y, y % 4 = 1 ∨ y % 4 = 2 → reverse (k + 1) y = y := fun y hy => by
      unfold reverse
      split_ifs <;> omega
    obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ x = 4 * j + r := ⟨x / 4, x % 4, by omega, by omega⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · rcases j with _ | i
      · rw [show reverse (k + 1) (4 * 0 + 0) = 0 from if_pos (Or.inl rfl), tLeft, if_pos rfl,
          List.map_singleton, hrev 1 (by omega)]
        rfl
      · rw [show reverse (k + 1) (4 * (i + 1) + 0) = 4 * i + 3 by
            rw [reverse, if_neg (by omega), if_pos (by omega)]; omega, tLeft, if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), List.map_singleton,
          hrev (4 * i + 3 + 2) (by omega), tRight, if_pos (by omega),
          show 4 * i + 3 + 2 = 4 * (i + 1) + 0 + 1 by omega]
    · rw [hrev (4 * j + 1) (by omega), tLeft, if_neg (by omega), if_pos (by omega), List.map_cons,
        List.map_singleton, hrev (4 * j + 1) (by omega), tRight, if_neg (by omega)]
      rcases j with _ | i
      · rfl
      · rw [show reverse (k + 1) (4 * (i + 1) + 1 - 2) = 4 * (i + 1) by
          rw [reverse, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega]
        rfl
    · simp only [hrev (4 * j + 2) (by omega), tLeft, tRight, show ¬4 * j + 2 = 0 by omega,
        show ¬((4 * j + 2) % 4 = 0 ∨ (4 * j + 2) % 4 = 1) by omega,
        show ¬4 * j + 2 + 1 = 4 * (k + 1) by omega, show (4 * j + 2) % 2 = 0 by omega, ↓reduceIte]
      by_cases hjk : 4 * j + 2 + 2 = 4 * (k + 1)
      · rw [if_pos hjk, List.map_singleton, show reverse (k + 1) (4 *
          (k + 1) - 1) = 4 * j + 2 + 1 by
          rw [reverse, if_pos (by omega)]; omega]
      · rw [if_neg hjk, List.map_singleton, show reverse (k + 1) (4 * j + 2 + 2) = 4 * j + 2 + 1 by
          rw [reverse, if_neg (by omega), if_pos (by omega)]; omega]
    · rw [tRight, if_neg (by omega)]
      by_cases hjk : 4 * j + 3 + 1 = 4 * (k + 1)
      · rw [show reverse (k + 1) (4 * j + 3) = 4 * j + 3 from if_pos (Or.inr hjk), tLeft,
          if_neg (by omega), if_neg (by omega), if_pos hjk, List.map_cons, List.map_singleton,
          show reverse (k + 1) (4 * j + 3) = 4 * j + 3 from if_pos (Or.inr hjk), hrev _ (by omega),
          show 4 * (k + 1) - 2 = 4 * j + 3 - 1 by omega]
      · have h1 : reverse (k + 1) (4 * j + 3) = 4 * j + 3 + 1 := by
          rw [reverse, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have h2 : reverse (k + 1) (4 * j + 3 + 1) = 4 * j + 3 := by
          rw [reverse, if_neg (by omega), if_pos (by omega)]; omega
        rw [h1, tLeft, if_neg (by omega), if_pos (by omega), List.map_cons, List.map_singleton, h2,
          show 4 * j + 3 + 1 - 2 = 4 * j + 2 by omega, hrev _ (by omega)]
        rfl
  have hlt : ∀ y ∈ tLeft (k + 1) (reverse (k + 1) x), y < 4 * (k + 1) := fun y hy => by
    have := reverse_lt (k := k + 1) hx
    simp only [tLeft] at hy
    split_ifs at hy <;> simp at hy <;> omega
  rw [← hlist, listVec, listVec, List.map_map, ← Finsupp.mapDomain.addMonoidHom_apply,
    map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  simp [Finsupp.mapDomain_single, W.star_word hk heq (hlt y hy)]

variable [Fintype I]

/-- The labels are the basis. -/
theorem bijective_word : Function.Bijective fun x : Fin (4 * (k + 1)) => W.word x := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun y => ?_, ?_⟩
  · rcases W.exhaust hk heq y with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · rcases l with _ | l
      · exact ⟨⟨0, by omega⟩, by simp [word_zero, a_zero]⟩
      · exact ⟨⟨2 * l + 1, by omega⟩, W.word_two_mul_add_one l⟩
    · exact ⟨⟨2 * (l + 1), by omega⟩, W.word_two_mul (l + 1)⟩
  · rw [Fintype.card_fin, Fintype.card_eq_sum_ones, W.sum_eq hk heq]
    simp
    omega

/-- Distinct labels below `4 K` are distinct basis elements. -/
theorem word_injective {x y : ℕ} (hx : x < 4 * (k + 1)) (hy : y < 4 * (k + 1))
    (h : W.word x = W.word y) : x = y :=
  congrArg Fin.val ((W.bijective_word hk heq).1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)

/-- A sum over the basis is a sum over the labels. -/
theorem sum_word {M : Type*} [AddCommMonoid M] (h : I → M) :
    ∑ y, h y = ∑ x ∈ range (4 * (k + 1)), h (W.word x) := by
  rw [← Fintype.sum_bijective _ (W.bijective_word hk heq) _ h fun _ => rfl,
    Fin.sum_univ_eq_sum_range fun x => h (W.word x)]

/-- The coefficient of a list of labels at a label is its count. -/
theorem listVec_word {l : List ℕ} (hl : ∀ y ∈ l, y < 4 * (k + 1)) {z : ℕ}
    (hz : z < 4 * (k + 1)) : W.listVec l (W.word z) = l.count z := by
  induction l with
  | nil => simp [listVec]
  | cons y l ih =>
    have h := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    rw [listVec] at h ⊢
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, h]
    rcases eq_or_ne y z with rfl | hne
    · simp [add_comm]
    · rw [List.count_cons_of_ne hne, Finsupp.single_eq_of_ne, zero_add]
      exact fun h => hne (W.word_injective hk heq (hl y (List.mem_cons_self ..)) hz h.symm)

variable {N : I → I → I → ℕ} {g t : I}

/-- A fusion rule with associativity, the unit of `W` and its actions. -/
theorem exists_twoDim_rep (hk1 : 1 ≤ k) [DecidableEq I]
    (hassoc : ∀ x y z w, ∑ u, N x y u * N u z w = ∑ u, N y z u * N x u w)
    (hone : ∀ x z, N W.e x z = if x = z then 1 else 0)
    (hg : ∀ x z, N g x z = if W.G x = z then 1 else 0)
    (hgr : ∀ x z, N x g z = if W.Rg x = z then 1 else 0)
    (ht : ∀ x z, N t x z = W.T x z) :
    ∃ ρ : I → Matrix (Fin 2) (Fin 2) ℂ, ρ W.e = 1 ∧
      (∀ x y, ρ x * ρ y = ∑ z, (N x y z : ℂ) • ρ z) ∧
      (∀ A, (∀ x, ρ x * A = A * ρ x) → ∃ c : ℂ, A = c • 1) ∧
      ∑ x, ρ x * ρ (W.star x) = ((Fintype.card (Fin 2) : ℂ) * (codegree (k + 1) : ℂ)) • 1 := by
  have hK : 2 ≤ k + 1 := by omega
  obtain ⟨idx, hidx⟩ := (W.bijective_word hk heq).2.hasRightInverse
  let F : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ := Complex.ofRealHom.mapMatrix
  let ρ : I → Matrix (Fin 2) (Fin 2) ℂ := fun y => F (rep (k + 1) (idx y))
  have hρ : ∀ x, x < 4 * (k + 1) → ρ (W.word x) = F (rep (k + 1) x) := fun x hx => by
    have h := (W.bijective_word hk heq).1 (a₂ := ⟨x, hx⟩) (hidx (W.word x))
    simp only [ρ, h]
  have hsurj : ∀ y, ∃ x, x < 4 * (k + 1) ∧ W.word x = y := fun y => ⟨idx y, (idx y).2, hidx y⟩
  let V : (I →₀ ℕ) → Matrix (Fin 2) (Fin 2) ℂ := fun v => v.sum fun y c => c • ρ y
  have hV : ∀ l : List ℕ, (∀ y ∈ l, y < 4 * (k + 1)) →
      V (W.listVec l) = F ((l.map (rep (k + 1))).sum) := fun l hl => by
    induction l with
    | nil => simp [V, listVec]
    | cons y l ih =>
      simp only [V, listVec, List.map_cons, List.sum_cons] at ih ⊢
      rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.sum_single_index (by simp),
        one_smul, hρ y (hl y (List.mem_cons_self ..)), map_add,
        ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]
  have hV1 : ∀ y, V (Finsupp.single y 1) = ρ y := fun y => by simp [V]
  have hVsum : ∀ v : I →₀ ℕ, V v = ∑ z, (v z : ℂ) • ρ z := fun v => by
    simp only [V]
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun z _ => (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  set A := F repG
  set B := F (repT (k + 1))
  have hG : ∀ y, ρ (W.G y) = A * ρ y := fun y => by
    obtain ⟨x, hx, rfl⟩ := hsurj y
    rw [← hV1, W.single_G_word x, hV _ (fun z hz => ?_), ← repG_mul_rep, map_mul, hρ x hx]
    simp only [gLeft, List.mem_singleton] at hz
    split_ifs at hz <;> omega
  have hT : ∀ y, V (W.T y) = B * ρ y := fun y => by
    obtain ⟨x, hx, rfl⟩ := hsurj y
    rw [W.T_word hk heq hx, hV _ (fun z hz => ?_), ← repT_mul_rep hK hx, map_mul, hρ x hx]
    simp only [tLeft] at hz
    split_ifs at hz <;> simp at hz <;> omega
  have hR : ∀ y, ρ (W.Rg y) = ρ y * A := fun y => by
    obtain ⟨x, hx, rfl⟩ := hsurj y
    rw [← hV1, W.single_Rg_word heq hx, hV _ (fun z hz => ?_), ← rep_mul_repG hK hx, map_mul,
      hρ x hx]
    simp only [gRight] at hz
    split_ifs at hz <;> simp at hz <;> omega
  have he : ρ W.e = 1 := by
    rw [← word_zero, hρ 0 (by omega)]
    simp [rep]
  let S : I → Prop := fun x => ∀ y, ρ x * ρ y = ∑ z, (N x y z : ℂ) • ρ z
  have hcast : ∀ x y z w, ∑ u, (N x y u : ℂ) * N u z w = ∑ u, (N y z u : ℂ) * N x u w :=
    fun x y z w => mod_cast hassoc x y z w
  have hSG : ∀ x, S x → S (W.G x) := fun x hS y => by
    rw [hG, mul_assoc, hS, Finset.mul_sum]
    have hz : ∀ z, A * ((N x y z : ℂ) • ρ z) = ∑ w, ((N x y z : ℂ) * N g z w) • ρ w := fun z => by
      simp [hg, ← hG]
    rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul, ← hcast g x y w]
    simp [hg]
  have hSp : ∀ x, ¬W.IsHigh x → S x → S (W.p x) := fun x hlow hS y => by
    have hp : ρ (W.p x) = B * ρ x := by rw [← hT, (W.T_of_low hlow).1, hV1]
    rw [hp, mul_assoc, hS, Finset.mul_sum]
    have hz : ∀ z, B * ((N x y z : ℂ) • ρ z) = ∑ w, ((N x y z : ℂ) * N t z w) • ρ w := fun z => by
      rw [Matrix.mul_smul, ← hT, hVsum, Finset.smul_sum]
      simp [ht, smul_smul]
    rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul, ← hcast t x y w]
    simp [ht, (W.T_of_low hlow).1, Finsupp.single_apply]
  have hSR : ∀ x, S x → S (W.Rg x) := fun x hS y => by
    rw [hR, mul_assoc, ← hG, hS]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := hcast x g y w
    simp [hgr, hg] at h
    rw [h]
  have hSe : S W.e := fun y => by simp [he, hone]
  have hSa : ∀ l, l ≤ 2 * (k + 1) → S (W.a l) := by
    intro l hl
    induction l with
    | zero => rwa [W.a_zero]
    | succ l ih =>
      have h := ih (by omega)
      rcases Nat.even_or_odd' l with ⟨i, rfl | rfl⟩
      · rw [W.a_odd]
        exact hSp _ (W.step hk i (by omega)).1 h
      · rw [show 2 * i + 1 + 1 = 2 * i + 2 by ring, W.a_even]
        exact hSG _ h
  refine ⟨ρ, he, fun x => ?_, fun M hM => ?_, ?_⟩
  · rcases W.exhaust hk heq x with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · exact hSa l hl
    · rw [W.b_succ]
      exact hSR _ (hSa l (by omega))
  · have hA : A * M = M * A := by
      have h := hM (W.G W.e)
      rwa [hG, he, mul_one] at h
    have hB : B * M = M * B := by
      obtain ⟨y, hy, -⟩ := W.T_e
      have h := hM y
      have hy' : ρ y = B := by rw [← hV1, ← hy, hT, he, mul_one]
      rwa [hy'] at h
    refine ⟨M 0 0, ?_⟩
    have hre : M.map Complex.re = (M 0 0).re • 1 := by
      refine eq_smul_one_of_commute (k := k + 1) _ ?_ ?_ <;> ext i j
      · have h := congrArg Complex.re (congrFun (congrFun hA i) j)
        simpa [A, F, Matrix.mul_apply, Complex.re_sum] using h
      · have h := congrArg Complex.re (congrFun (congrFun hB i) j)
        simpa [B, F, Matrix.mul_apply, Complex.re_sum] using h
    have him : M.map Complex.im = (M 0 0).im • 1 := by
      refine eq_smul_one_of_commute (k := k + 1) _ ?_ ?_ <;> ext i j
      · have h := congrArg Complex.im (congrFun (congrFun hA i) j)
        simpa [A, F, Matrix.mul_apply, Complex.im_sum] using h
      · have h := congrArg Complex.im (congrFun (congrFun hB i) j)
        simpa [B, F, Matrix.mul_apply, Complex.im_sum] using h
    ext i j
    refine Complex.ext ((congrFun (congrFun hre i) j).trans ?_) ((congrFun
        (congrFun him i) j).trans ?_)
    · by_cases hij : i = j <;> simp [hij]
    · by_cases hij : i = j <;> simp [hij]
  · rw [W.sum_word hk heq]
    have hterm : ∀ x ∈ range (4 * (k + 1)), ρ (W.word x) * ρ (W.star (W.word x)) =
        F (rep (k + 1) x * (rep (k + 1) x).transpose) := fun x hx => by
      rw [mem_range] at hx
      rw [W.star_word hk heq hx, hρ x hx, hρ _ (reverse_lt hx), ← rep_reverse hK hx, map_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum, sum_rep_mul_transpose hK, Fintype.card_fin]
    ext i j
    by_cases hij : i = j <;> simp [F, hij]

/-- **No long coincidence.**  For a first coincidence at `K ≥ 4` no natural coefficients, central
for `g` and `τ`, have dimension `D / f` up to sign. -/
theorem not_exists_central_sq (hk3 : 3 ≤ k) [DecidableEq I]
    (hg : ∀ x z, N g x z = if W.G x = z then 1 else 0)
    (hgr : ∀ x z, N x g z = if W.Rg x = z then 1 else 0)
    (ht : ∀ x z, N t x z = W.T x z)
    (htr : ∀ x z, N x t z = W.T (W.star x) (W.star z)) :
    ¬∃ v : I → ℕ, (∀ y w, ∑ x, v x * N x y w = ∑ x, v x * N y x w) ∧
      (codegree (k + 1) : ℂ) ^ 2 * (∑ x, (v x : ℂ) * (W.d x : ℂ)) ^ 2 =
        (∑ x, (W.d x : ℂ) ^ 2) ^ 2 := by
  rintro ⟨v, hcent, hsq⟩
  refine not_exists_central_of_four_le (k := k + 1) (by omega)
    ⟨fun x => v (W.word x), fun z hz => ⟨?_, ?_⟩, ?_⟩
  · have h := hcent g (W.word z)
    rw [W.sum_word hk heq, W.sum_word hk heq] at h
    refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_)
      (h.symm.trans (Finset.sum_congr rfl fun x hx => ?_)) <;> rw [mem_range] at hx <;>
      congr 1
    · rw [hg, ← W.listVec_word hk heq (fun y hy => ?_) hz, ← W.single_G_word x,
        Finsupp.single_apply]
      simp only [gLeft, List.mem_singleton] at hy
      split_ifs at hy <;> omega
    · rw [hgr, ← W.listVec_word hk heq (fun y hy => ?_) hz, ← W.single_Rg_word heq hx,
        Finsupp.single_apply]
      simp only [gRight] at hy
      split_ifs at hy <;> simp at hy <;> omega
  · have h := hcent t (W.word z)
    rw [W.sum_word hk heq, W.sum_word hk heq] at h
    refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_)
      (h.symm.trans (Finset.sum_congr rfl fun x hx => ?_)) <;> rw [mem_range] at hx <;>
      congr 1
    · rw [ht, W.T_word hk heq hx, W.listVec_word hk heq (fun y hy => ?_) hz]
      simp only [tLeft] at hy
      split_ifs at hy <;> simp at hy <;> omega
    · rw [htr, ← W.listVec_word hk heq (fun y hy => ?_) hz, ← W.mapDomain_T_star_word hk heq hx]
      · conv_rhs => rw [← W.star_star (W.word z),
          Finsupp.mapDomain_apply (Function.Involutive.injective W.star_star)]
      · simp only [tRight] at hy
        split_ifs at hy <;> simp at hy <;> omega
  · have hWle : 0 ≤ ∑ x ∈ range (4 * (k + 1)), (v (W.word x) : ℝ) * weight x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg Real.goldenRatio_pos.le _)
    have hf : 0 ≤ codegree (k + 1) := by
      refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) ?_ <;>
        linarith [Real.cos_le_one (2 * Real.pi / ((k + 1 : ℕ) : ℝ))]
    have hsq' : codegree (k + 1) ^ 2 * (∑ x, (v x : ℝ) * W.d x) ^ 2 = (∑ x, W.d x ^ 2) ^ 2 := by
      exact_mod_cast hsq
    have e1 : ∑ x, (v x : ℝ) * W.d x =
        ∑ x ∈ range (4 * (k + 1)), (v (W.word x) : ℝ) * weight x := by
      rw [W.sum_word hk heq]
      exact Finset.sum_congr rfl fun x hx => by rw [W.d_word hk (mem_range.1 hx)]
    have e2 : ∑ x, W.d x ^ 2 = totalWeight (k + 1) := by
      rw [W.sum_word hk heq, totalWeight]
      exact Finset.sum_congr rfl fun x hx => by rw [W.d_word hk (mem_range.1 hx)]
    rw [e1, e2, ← mul_pow, pow_left_inj₀ (mul_nonneg hf hWle)
      (totalWeight_pos (by omega)).le two_ne_zero] at hsq'
    rw [mul_comm]
    exact hsq'

end WordData

end

end FarTopology.Subfactor
