import Canon.Other.Proofs.Lemmas.Algebra.CrossingFamily

/-!
# The top term of a cycle word

Past a full cycle word `T (n - 1) ⋯ T 0` a dot becomes a dot and the crossing `T (a + 1)` becomes
`T a`, up to products with shorter cycle words.

## Main statements

* `Canon.IsCrossingFamily.cycleProd_mul_sub_mem`: dots past a cycle word.
* `Canon.IsCrossingFamily.cycleProd_mul_crossing_sub_mem`: crossings past a full cycle word.
-/

noncomputable section

namespace Canon.IsCrossingFamily

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {B : Subalgebra k A} {T : ℕ → A}

variable (B T) in
/-- The span of the products of `strandSpan B T n` with the cycle words shorter than `d`. -/
def shorterSpan (n d : ℕ) : Submodule k A :=
  Subalgebra.toSubmodule (strandSpan B T n) * Submodule.span k (cycleProd T n '' {l | l < d})

/-- A product with a shorter cycle word lies in the span. -/
lemma mul_cycleProd_mem_shorterSpan {n d l : ℕ} {b : A} (hb : b ∈ strandSpan B T n) (h : l < d) :
    b * cycleProd T n l ∈ shorterSpan B T n d :=
  Submodule.mul_mem_mul hb (Submodule.subset_span ⟨l, h, rfl⟩)

/-- The spans of cycle words up to `e` lie in those of the words shorter than `d` for `e < d`. -/
lemma cycleSpan_le_shorterSpan {n d e : ℕ} (h : e < d) :
    cycleSpan B T n e ≤ shorterSpan B T n d :=
  Submodule.mul_le.2 fun _ hb _ hw => Submodule.mul_mem_mul hb
    (Submodule.span_mono (Set.image_mono fun _ (hl : _ ≤ e) => lt_of_le_of_lt hl h) hw)

/-- Dots pass a cycle word up to shorter ones. -/
theorem cycleProd_mul_sub_mem (hT : IsCrossingFamily B T) {n : ℕ} : ∀ {d : ℕ}, d ≤ n →
    ∀ {p : A}, p ∈ B →
      ∃ p' ∈ B, cycleProd T n d * p - p' * cycleProd T n d ∈ shorterSpan B T n d
  | 0, _, p, hp => ⟨p, hp, by simp [cycleProd]⟩
  | d + 1, hd, p, hp => by
    obtain ⟨p₁, h1, p₂, h2, h⟩ := hT.pass (n - 1 - d) p hp
    obtain ⟨q, hq, hmem⟩ := cycleProd_mul_sub_mem hT (Nat.le_of_succ_le hd) h1
    refine ⟨q, hq, ?_⟩
    have e : cycleProd T n (d + 1) * p - q * cycleProd T n (d + 1) =
        (cycleProd T n d * p₁ - q * cycleProd T n d) * T (n - 1 - d) +
          cycleProd T n d * p₂ := by
      simp only [cycleProd, mul_assoc, h, mul_add, sub_mul]
      abel
    rw [e]
    refine add_mem ?_ (cycleSpan_le_shorterSpan (Nat.lt_succ_self d)
      (cycleProd_mul_mem hT (Nat.le_of_succ_le hd) h2))
    refine Submodule.mul_induction_on (C := fun y => y * T (n - 1 - d) ∈ shorterSpan B T n (d + 1))
      hmem (fun b hb w hw => ?_) fun y z hy hz => by rw [add_mul]; exact add_mem hy hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, hl, rfl⟩ := hw
      rw [Set.mem_ofPred_eq] at hl
      rw [mul_assoc, ← (commute_cycleProd hT (by omega)).eq, ← mul_assoc]
      exact mul_cycleProd_mem_shorterSpan (mul_mem hb (mem_strandSpan (by omega))) (by omega)
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- A full cycle word carries `T (a + 1)` to `T a` up to shorter ones. -/
theorem cycleProd_mul_crossing_sub_mem (hT : IsCrossingFamily B T) {n a : ℕ} (ha : a + 2 ≤ n) :
    cycleProd T n n * T (a + 1) - T a * cycleProd T n n ∈ shorterSpan B T n n := by
  obtain ⟨e, he⟩ : ∃ e, n = e + (a + 2) := ⟨n - (a + 2), by omega⟩
  refine cycleSpan_le_shorterSpan (e := e) (by omega) ?_
  suffices key : ∀ j ≤ a, cycleProd T n (e + 2 + j) * T (a + 1) - T a * cycleProd T n (e + 2 + j) ∈
      cycleSpan B T n e by
    have h := key a le_rfl
    rwa [show e + 2 + a = n by omega] at h
  intro j hj
  induction j with
  | zero =>
    have hq := hT.braid a
    set q := T a * T (a + 1) * T a - T (a + 1) * T a * T (a + 1) with hq'
    have e1 : cycleProd T n (e + 2) * T (a + 1) - T a * cycleProd T n (e + 2) =
        cycleProd T n e * (-q) := by
      simp only [cycleProd, show n - 1 - e = a + 1 by omega, show n - 1 - (e + 1) = a by omega]
      rw [← mul_assoc (T a), ← mul_assoc (T a), (commute_cycleProd hT (by omega)).eq, hq']
      simp only [mul_assoc, mul_sub, mul_neg]
      abel
    rw [e1]
    exact cycleProd_mul_mem hT (by omega) (neg_mem hq)
  | succ j ih =>
    have hc : T (n - 1 - (e + 2 + j)) * T (a + 1) = T (a + 1) * T (n - 1 - (e + 2 + j)) :=
      hT.comm (by omega)
    rw [show e + 2 + (j + 1) = e + 2 + j + 1 by ring, cycleProd, mul_assoc, hc, ← mul_assoc,
      ← mul_assoc (T a), ← sub_mul]
    refine cycleSpan_induction (C := fun y => y * T (n - 1 - (e + 2 + j)) ∈ cycleSpan B T n e)
      (ih (by omega)) (fun b hb l hl => ?_) fun y z hy hz => by rw [add_mul]; exact add_mem hy hz
    rw [mul_assoc, ← (commute_cycleProd hT (by omega)).eq, ← mul_assoc]
    exact mul_cycleProd_mem (mul_mem hb (mem_strandSpan (by omega))) hl

end Canon.IsCrossingFamily

end
