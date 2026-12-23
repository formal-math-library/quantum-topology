/-
The syllables of a word with empty windings between equal ones.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.MeridianWord

/-!
# A word with empty windings

Let a word in `x` and `y` be a product of `x ^ a * y ^ b` with `b ≠ 0`, where before and after an
exponent `a = 0` the exponents of `y` are equal. Then the gaps between the letters `x` are
multiples of exponents of `y`, none empty, so the syllables of the word are tight, and those of
a start with exponents `± 1` of `x` keep the exponents of `y`, the last up to a multiple.

## Main results

* `Manifold3.SeifertIsotopy.exists_merge`
* `Manifold3.SeifertIsotopy.exists_tight_syllables`
-/

open List

namespace Manifold3.SeifertIsotopy

open FreeGroup (of syllableProd IsTight)

/-- **Merged gaps.** -/
theorem exists_merge : ∀ (l : List (ℤ × ℤ)) (u : ℤ × ℤ), u.2 ≠ 0 → (∀ v ∈ l, v.2 ≠ 0) →
    (u :: l).IsChain (fun p q => q.1 = 0 → p.2 = q.2) →
    ∃ (n : ℕ) (m : List (ℤ × ℤ)), 1 ≤ n ∧ (∀ v ∈ m, v.1 ≠ 0 ∧ v.2 ≠ 0) ∧
      (m = [] → ∀ v ∈ l, v.2 = u.2) ∧
      of 1 ^ u.2 * (l.map fun v => of 0 ^ v.1 * of 1 ^ v.2).prod =
        (of 1 : FreeGroup (Fin 2)) ^ ((n : ℤ) * u.2) *
          (m.map fun v => of 0 ^ v.1 * of 1 ^ v.2).prod
  | [], u, _, _, _ => ⟨1, [], le_rfl, by simp, by simp, by simp⟩
  | v :: l, u, _, hl, hc => by
    rw [isChain_cons_cons] at hc
    rw [forall_mem_cons] at hl
    obtain ⟨n, m, hn, hm, hlast, he⟩ := exists_merge l v hl.1 hl.2 hc.2
    rcases eq_or_ne v.1 0 with h0 | h0
    · refine ⟨n + 1, m, by omega, hm, fun e => forall_mem_cons.2 ⟨(hc.1 h0).symm, fun w hw =>
        (hlast e w hw).trans (hc.1 h0).symm⟩, ?_⟩
      rw [map_cons, prod_cons, h0, zpow_zero, one_mul, he, ← mul_assoc, ← zpow_add, hc.1 h0]
      push_cast
      ring_nf
    · refine ⟨1, (v.1, (n : ℤ) * v.2) :: m, le_rfl, ?_, fun e => absurd e (cons_ne_nil _ _), ?_⟩
      · simp only [forall_mem_cons]
        exact ⟨⟨h0, mul_ne_zero (by omega) hl.1⟩, hm⟩
      · simp only [map_cons, prod_cons, Nat.cast_one, one_mul]
        rw [mul_assoc (of 0 ^ v.1), he]
        group

/-- **Tight syllables of such a word**, with those of a start of single letters `x`. -/
theorem exists_tight_syllables {pre : List (ℤ × ℤ)} {u : ℤ × ℤ} {post : List (ℤ × ℤ)}
    (hpre : ∀ v ∈ pre, (v.1 = 1 ∨ v.1 = -1) ∧ v.2 ≠ 0) (hu : (u.1 = 1 ∨ u.1 = -1) ∧ u.2 ≠ 0)
    (hpost : ∀ v ∈ post, v.2 ≠ 0)
    (hchain : (u :: post).IsChain fun p q => q.1 = 0 → p.2 = q.2) :
    ∃ (n : ℕ) (rest : List (Bool × ℤ)), 1 ≤ n ∧ (rest = [] → ∀ v ∈ post, v.2 = u.2) ∧
      IsTight ((pre.map fun v => (decide (0 < v.1), v.2)) ++
        (decide (0 < u.1), (n : ℤ) * u.2) :: rest) ∧
      syllableProd ((pre.map fun v => (decide (0 < v.1), v.2)) ++
          (decide (0 < u.1), (n : ℤ) * u.2) :: rest) =
        ((pre ++ u :: post).map fun v => of 0 ^ v.1 * of 1 ^ v.2).prod := by
  obtain ⟨n, m, hn, hm, hlast, he⟩ := exists_merge post u hu.2 hpost hchain
  set block : ℤ × ℤ → List (Bool × ℤ) := fun v =>
    replicate (v.1.natAbs - 1) (decide (0 < v.1), (0 : ℤ)) ++ [(decide (0 < v.1), v.2)] with hblock
  have hone : ∀ v : ℤ × ℤ, (v.1 = 1 ∨ v.1 = -1) → block v = [(decide (0 < v.1), v.2)] := by
    rintro ⟨a, b⟩ (h | h) <;> simp only at h <;> subst h <;> simp [hblock]
  have hflat : ∀ l : List (ℤ × ℤ), (∀ v ∈ l, v.1 = 1 ∨ v.1 = -1) →
      l.flatMap block = l.map fun v => (decide (0 < v.1), v.2) := fun l hl => by
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [flatMap_cons, map_cons, hone v (hl v (by simp)), ih fun w hw => hl w (by simp [hw])]
      rfl
  set w := pre ++ (u.1, (n : ℤ) * u.2) :: m with hw
  refine ⟨n, m.flatMap block, hn, fun e => hlast ?_, ?_⟩
  · rcases m with - | ⟨v, m⟩
    · rfl
    · simp [hblock] at e
  have hs : (pre.map fun v => (decide (0 < v.1), v.2)) ++
      (decide (0 < u.1), (n : ℤ) * u.2) :: m.flatMap block = w.flatMap block := by
    rw [hw, flatMap_append, hflat pre fun v hv => (hpre v hv).1, flatMap_cons,
      hone (u.1, (n : ℤ) * u.2) hu.1]
    rfl
  rw [hs]
  have hne : ∀ v ∈ w, v.1 ≠ 0 ∧ v.2 ≠ 0 := by
    simp only [hw, forall_mem_append, forall_mem_cons]
    exact ⟨fun v hv => ⟨by rcases (hpre v hv).1 with h | h <;> omega, (hpre v hv).2⟩,
      ⟨by rcases hu.1 with h | h <;> omega, mul_ne_zero (by omega) hu.2⟩, hm⟩
  refine ⟨?_, ?_⟩
  · intro q hq h0
    rcases hl : w.flatMap block with - | ⟨b, l⟩
    · simp [hl, cyclicPairs] at hq
    · rw [hl, cyclicPairs, ← hl] at hq
      exact eq_of_succPairs_blocks (fun v => decide (0 < v.1)) _ Prod.snd
        (fun v hv => (hne v hv).2) q hq h0
  · rw [FreeGroup.syllableProd_flatMap, map_congr_left fun v hv =>
      syllableVal_replicate v.1 v.2 (hne v hv).1, hw]
    simp only [map_append, map_cons, prod_append, prod_cons, mul_assoc, he]

end Manifold3.SeifertIsotopy
