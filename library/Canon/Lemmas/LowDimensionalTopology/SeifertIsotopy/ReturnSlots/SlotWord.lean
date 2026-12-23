/-
The word read on the slots of two parts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ReturnWord

/-!
# The word on the slots

Turned so that the pieces of the part of index two that wind once forwards start in the first half
of the slots, their two blocks pair each half with the other, and the loops of the other part keep
their three classes. If the pieces follow each other in turn they spell a word that is in the
orbit of no commutator.

## Main definitions

* `Manifold3.SeifertIsotopy.slotShift`: a slot counted from another.

## Main results

* `Manifold3.SeifertIsotopy.exists_half_slots`
* `Manifold3.SeifertIsotopy.syllableProd_alternating`
* `Manifold3.SeifertIsotopy.false_of_slotWord`

This file contains lemmas and auxiliary definitions only.
-/

open List FreeGroup

namespace Manifold3.SeifertIsotopy

/-- The slot `x` of `2 * N` counted from the slot `σ`. -/
def slotShift (N σ x : ℕ) : ℕ :=
  if x < σ then x + 2 * N - σ else x - σ

variable {N σ : ℕ}

theorem slotShift_lt (hσ : σ ≤ 2 * N) {x : ℕ} (hx : x < 2 * N) : slotShift N σ x < 2 * N := by
  unfold slotShift
  split_ifs <;> omega

theorem injOn_slotShift (hσ : σ ≤ 2 * N) : Set.InjOn (slotShift N σ) (Set.Iio (2 * N)) :=
  fun x (hx : x < 2 * N) y (hy : y < 2 * N) e => by
    unfold slotShift at e
    split_ifs at e <;> omega

/-- The loops of a part with the slots counted from another. -/
theorem IsPartLoop.shift {s m₀ m₁ m₂ : ℕ} {g₀ g₁ g₂ g : ℤ} {x y : ℕ} (hσ : σ ≤ 2 * N)
    (hN : m₀ + m₁ + m₂ = N) (hs : s < 2 * N)
    (h : IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g) :
    IsPartLoop N (slotShift N σ s) m₀ m₁ m₂ g₀ g₁ g₂ (slotShift N σ x) (slotShift N σ y) g := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨slotShift_lt hσ hx, slotShift_lt hσ hy, ?_⟩
  have key : ∀ {o m u v : ℕ}, o + m ≤ N → u < 2 * N → v < 2 * N → IsBlockLoop N (s + o) m u v →
      IsBlockLoop N (slotShift N σ s + o) m (slotShift N σ u) (slotShift N σ v) := by
    rintro o m u v hom hu hv ⟨i, hi, h₁, h₂⟩
    refine ⟨i, hi, ?_, ?_⟩ <;> unfold slotShift <;> split_ifs <;> omega
  have k₀ : ∀ {u v}, u < 2 * N → v < 2 * N → IsBlockLoop N s m₀ u v →
      IsBlockLoop N (slotShift N σ s) m₀ (slotShift N σ u) (slotShift N σ v) :=
    fun hu hv h => key (o := 0) (by omega) hu hv h
  have k₁ : ∀ {u v}, u < 2 * N → v < 2 * N → IsBlockLoop N (s + m₀) m₁ u v →
      IsBlockLoop N (slotShift N σ s + m₀) m₁ (slotShift N σ u) (slotShift N σ v) :=
    fun hu hv h => key (by omega) hu hv h
  have k₂ : ∀ {u v}, u < 2 * N → v < 2 * N → IsBlockLoop N (s + m₀ + m₁) m₂ u v →
      IsBlockLoop N (slotShift N σ s + m₀ + m₁) m₂ (slotShift N σ u) (slotShift N σ v) :=
    fun hu hv h => by
      rw [add_assoc] at h ⊢
      exact key (by omega) hu hv h
  exact h.imp (Or.imp (And.imp_left (k₀ hx hy)) (Or.imp (And.imp_left (k₁ hx hy))
      (And.imp_left (k₂ hx hy))))
    (Or.imp (And.imp_left (k₀ hy hx)) (Or.imp (And.imp_left (k₁ hy hx))
      (And.imp_left (k₂ hy hx))))

/-- **Two blocks turned to halves**: with the steps `e` and `e + 1` alone, some turn puts the
starts of the higher step and the ends of the lower in the first half, each facing its partner. -/
theorem exists_half_slots {P : Type*} {e j : ℤ} {m₀ m₁ m₂ : ℕ} {S T : P → ℕ} {x y : P → ℤ}
    (hN : m₀ + m₁ + m₂ = N) (hm₂ : m₂ = 0) (hy : ∀ p, y p = e ∨ y p = e + 1)
    (h : ∀ p, ∃ o m i : ℕ, i < m ∧ S p = o + i ∧ T p + i + 1 = N + o + m ∧
      (o = 0 ∧ m = m₀ ∧ x p = 1 ∧ y p = j ∨ o = m₀ ∧ m = m₁ ∧ x p = 1 ∧ y p = j + 1 ∨
        o = m₀ + m₁ ∧ m = m₂ ∧ x p = 0 ∧ y p = 1)) :
    ∃ σ b : ℕ, σ ≤ 2 * N ∧ b ≤ N ∧ ∀ p,
      slotShift N σ (S p) < 2 * N ∧ slotShift N σ (T p) < 2 * N ∧
      halfPartner N b (slotShift N σ (S p)) = slotShift N σ (T p) ∧
      halfPartner N b (slotShift N σ (T p)) = slotShift N σ (S p) ∧
      (y p = e + 1 → slotShift N σ (S p) < N ∧ ¬slotShift N σ (T p) < N) ∧
      (y p = e → slotShift N σ (T p) < N ∧ ¬slotShift N σ (S p) < N) := by
  have close : ∀ {p : P} {b u v : ℕ} (σ : ℕ), slotShift N σ (S p) = u → slotShift N σ (T p) = v →
      u < 2 * N → v < 2 * N → halfPartner N b u = v → halfPartner N b v = u →
      (y p = e + 1 ∧ u < N ∧ ¬v < N ∨ y p = e ∧ v < N ∧ ¬u < N) →
      slotShift N σ (S p) < 2 * N ∧ slotShift N σ (T p) < 2 * N ∧
      halfPartner N b (slotShift N σ (S p)) = slotShift N σ (T p) ∧
      halfPartner N b (slotShift N σ (T p)) = slotShift N σ (S p) ∧
      (y p = e + 1 → slotShift N σ (S p) < N ∧ ¬slotShift N σ (T p) < N) ∧
      (y p = e → slotShift N σ (T p) < N ∧ ¬slotShift N σ (S p) < N) := by
    intro p b u v σ hu hv h₁ h₂ h₃ h₄ h₅
    rw [hu, hv]
    exact ⟨h₁, h₂, h₃, h₄, fun g => by omega, fun g => by omega⟩
  have pair : ∀ {b u v : ℕ}, b ≤ N → u < b ∧ v + u + 1 = N + b ∨
      b ≤ u ∧ u < N ∧ v + u + 1 = 2 * N + b → halfPartner N b u = v ∧ halfPartner N b v = u := by
    intro b u v hb g
    simp only [halfPartner]
    constructor <;> split_ifs <;> omega
  rcases lt_trichotomy j e with hje | rfl | hje
  · refine ⟨N + m₀, m₁, by omega, by omega, fun p => ?_⟩
    obtain ⟨o, m, i, hi, hS, hT, hc⟩ := h p
    have hyp := hy p
    obtain ⟨rfl, rfl, -, e₀⟩ : o = m₀ ∧ m = m₁ ∧ x p = 1 ∧ y p = j + 1 := by
      rcases hc with ⟨-, -, -, g⟩ | g | ⟨-, g, -, -⟩
      exacts [absurd g (by omega), g, absurd hi (by omega)]
    obtain ⟨g, g'⟩ := pair (u := m - 1 - i) (v := N + i) (show m ≤ N by omega) (by omega)
    exact close _ (by unfold slotShift; split_ifs <;> omega)
      (by unfold slotShift; split_ifs <;> omega)
      (by omega) (by omega) g' g (by omega)
  · refine ⟨m₀, m₁, by omega, by omega, fun p => ?_⟩
    obtain ⟨o, m, i, hi, hS, hT, hc⟩ := h p
    rcases hc with ⟨rfl, rfl, -, e₀⟩ | ⟨rfl, rfl, -, e₀⟩ | ⟨-, g, -, -⟩
    · obtain ⟨g, g'⟩ := pair (u := N - 1 - i) (v := 2 * N - m + i) (show m₁ ≤ N by omega) (by omega)
      exact close _ (by unfold slotShift; split_ifs <;> omega)
        (by unfold slotShift; split_ifs <;> omega) (by omega) (by omega) g' g (by omega)
    · obtain ⟨g, g'⟩ := pair (u := i) (v := N + m - 1 - i) (show m ≤ N by omega) (by omega)
      exact close _ (by unfold slotShift; split_ifs <;> omega)
        (by unfold slotShift; split_ifs <;> omega) (by omega) (by omega) g g' (by omega)
    · exact absurd hi (by omega)
  · refine ⟨0, m₀, by omega, by omega, fun p => ?_⟩
    obtain ⟨o, m, i, hi, hS, hT, hc⟩ := h p
    have hyp := hy p
    obtain ⟨rfl, rfl, -, e₀⟩ : o = 0 ∧ m = m₀ ∧ x p = 1 ∧ y p = j := by
      rcases hc with g | ⟨-, -, -, g⟩ | ⟨-, g, -, -⟩
      exacts [g, absurd g (by omega), absurd hi (by omega)]
    obtain ⟨g, g'⟩ := pair (u := i) (v := N + m - 1 - i) (show m ≤ N by omega) (by omega)
    exact close _ (by unfold slotShift; split_ifs <;> omega)
      (by unfold slotShift; split_ifs <;> omega)
      (by omega) (by omega) g g' (by omega)

/-- The pairs of neighbours in a cycle read off a range. -/
theorem exists_of_mem_cyclicPairs_range {α : Type*} (f : ℕ → α) {n : ℕ} {q : α × α}
    (h : q ∈ ((List.range n).map f).cyclicPairs) :
    ∃ i < n, q = (f i, f ((i + 1) % n)) := by
  have key : ∀ (n : ℕ) (a : α) (q : α × α), q ∈ ((List.range n).map f).succPairs a →
      ∃ i < n, q = (f i, if i + 1 = n then a else f (i + 1)) := by
    intro n
    induction n with
    | zero => simp [succPairs]
    | succ n ih =>
      intro a q hq
      rw [range_succ, map_append, map_singleton, succPairs_append, mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := ih (f n) q hq
        refine ⟨i, by omega, ?_⟩
        rw [if_neg (show i + 1 ≠ n + 1 by omega)]
        split_ifs with g
        · rw [g]
        · rfl
      · simp only [succPairs, mem_singleton] at hq
        exact ⟨n, by omega, by simpa using hq⟩
  cases n with
  | zero => simp [cyclicPairs] at h
  | succ n =>
    have e : ((List.range (n + 1)).map f) = f 0 :: ((List.range n).map fun i => f (i + 1)) := by
      rw [range_succ_eq_map]
      simp [Function.comp_def]
    rw [e, cyclicPairs, ← e] at h
    obtain ⟨i, hi, rfl⟩ := key _ _ _ h
    refine ⟨i, hi, ?_⟩
    split_ifs with g
    · rw [g, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]

/-- A word in turn in the two letters as a product of pairs. -/
theorem prod_alternating (z : ℕ → ℤ) (n : ℕ) :
    ((List.range (2 * n)).map
        fun p => (FreeGroup.of (if Even p then 0 else 1 : Fin 2)) ^ z p).prod =
      ((List.range n).map fun i => FreeGroup.of (0 : Fin 2) ^ z (2 * i) *
        FreeGroup.of (1 : Fin 2) ^ z (2 * i + 1)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, range_succ (n := 2 * n + 1),
      range_succ (n := 2 * n), range_succ (n := n)]
    simp [ih]

/-- A word in turn in the two letters, the first with exponents `±1`, as syllables. -/
theorem syllableProd_alternating {z : ℕ → ℤ} {n : ℕ} {sgn : ℕ → Bool}
    (h : ∀ i < n, z (2 * i) = if sgn i then 1 else -1) :
    syllableProd ((List.range n).map fun i => (sgn i, z (2 * i + 1))) =
      ((List.range (2 * n)).map fun p =>
        (FreeGroup.of (if Even p then 0 else 1 : Fin 2)) ^ z p).prod := by
  rw [prod_alternating, syllableProd, map_map]
  refine congrArg List.prod (map_congr_left fun i hi => ?_)
  rw [h i (mem_range.1 hi)]
  cases hs : sgn i <;> simp [syllableVal, hs, FreeGroup.of, inv_mk, invRev]

/-- **The word on the slots.** A run in turn through pieces that face each other in halves, with
their signs, and the loops of a part of three classes does not spell a word of the orbit of the
commutator. -/
theorem false_of_slotWord (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ} (hn : n ≠ 0) {b s : ℕ}
    (hb : b ≤ N) (hs : s < 2 * N) {m₀ m₁ m₂ : ℕ} (hN : m₀ + m₁ + m₂ = N) (hm₀₁ : 3 ≤ m₀ + m₁)
    (hm₂ : 0 < m₂) {u R : ℤ} (hR : 3 ≤ |R|) (hu : ¬R ∣ u) {S : ℕ → ℕ} {z : ℕ → ℤ}
    (hS : Set.InjOn S (Set.Iio (2 * N)))
    (hq : ∀ p < N, halfPartner N b (S (2 * p)) = S (2 * p + 1) ∧ S (2 * p) < 2 * N ∧
      (S (2 * p) < N ∧ z (2 * p) = 1 ∨ ¬S (2 * p) < N ∧ z (2 * p) = -1))
    (hr : ∀ p < N, IsPartLoop N s m₀ m₁ m₂ u (u + R) R (S (2 * p + 1))
      (S ((2 * p + 2) % (2 * N))) (z (2 * p + 1)))
    (h : IsConj ((List.range (2 * N)).map fun p =>
        (FreeGroup.of (if Even p then 0 else 1 : Fin 2)) ^ z p).prod
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) : False := by
  refine false_of_returnWord φ hn hb hs hN hm₀₁ hm₂ hR hu
    (w := (List.range N).map fun i => (S (2 * i), z (2 * i + 1))) ?_ ?_ ?_
  · have hlen : ((List.range N).map fun i => (S (2 * i), z (2 * i + 1))).length = N := by simp
    refine ((List.subperm_of_subset ?_ fun x hx => ?_).perm_of_length_le (by simp)).trans .rfl
    · rw [map_map]
      refine nodup_range.map_on fun i hi j hj he => ?_
      rw [mem_range] at hi hj
      simp only [Function.comp_apply] at he
      obtain ⟨hi₁, -, -⟩ := hq i hi
      obtain ⟨hj₁, -, -⟩ := hq j hj
      rw [hi₁, hj₁] at he
      split_ifs at he <;>
        have := hS (show _ < 2 * N by omega) (show _ < 2 * N by omega) he <;> omega
    · simp only [map_map, List.mem_map, mem_range, Function.comp_apply] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨-, hi₂, -⟩ := hq i hi
      have := halfPartner_spec hb hi₂
      rw [mem_range]
      split_ifs with g
      · exact g
      · exact this.2.1.2 g
  · intro q hq'
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_cyclicPairs_range _ hq'
    obtain ⟨hi₁, -, -⟩ := hq i hi
    have e : 2 * ((i + 1) % N) = (2 * i + 2) % (2 * N) := by
      rw [← Nat.mul_mod_mul_left]
      ring_nf
    simp only [hi₁, e]
    exact hr i hi
  · rw [map_map]
    convert h using 1
    exact syllableProd_alternating (sgn := fun i => decide (S (2 * i) < N)) fun i hi => by
      rcases (hq i hi).2.2 with ⟨g, e⟩ | ⟨g, e⟩ <;> simp [g, e]

end Manifold3.SeifertIsotopy
