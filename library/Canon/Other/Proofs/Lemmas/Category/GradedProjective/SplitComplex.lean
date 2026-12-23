import Canon.Other.Proofs.Category.GradedProjective.Shift
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.IdempotentSum

/-!
# The classes along a split complex of idempotents

Let degree zero idempotents `E a`, `a ≤ n`, be joined by `U (a + 1)` and `V (a + 1)` of opposite
degrees with `U * U = 0` and `U * V + V * U = E a`. Each `E a` is the sum of the orthogonal
idempotents `U a * V a` and `V (a + 1) * U (a + 1)`, and the second is conjugate to the first one
of `E (a + 1)`. So the alternating sum of the classes vanishes.

## Main statements

* `Canon.GradedProjective.K0.sum_of_ofIdempotent_eq_zero`
-/

noncomputable section

namespace Canon.GradedProjective

universe u v

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜]

/-- The alternating sum of the classes of the idempotents of a split complex vanishes. -/
theorem K0.sum_of_ofIdempotent_eq_zero (n : ℕ) {E U V : ℕ → A} (t : ℕ → ℤ)
    (hE : ∀ a ≤ n, E a * E a = E a ∧ E a ∈ 𝒜 0)
    (hU₀ : U 0 = 0) (hV₁ : V (n + 1) = 0)
    (hrel : ∀ a < n, E (a + 1) * U (a + 1) = U (a + 1) ∧ U (a + 1) * E a = U (a + 1) ∧
      E a * V (a + 1) = V (a + 1) ∧ V (a + 1) * E (a + 1) = V (a + 1) ∧
      U (a + 1) ∈ 𝒜 (t (a + 1) - t a) ∧ V (a + 1) ∈ 𝒜 (t a - t (a + 1)))
    (hUU : ∀ a ≤ n, U (a + 1) * U a = 0) (hUV : ∀ a ≤ n, U a * V a + V (a + 1) * U (a + 1) = E a) :
    ∑ a ∈ (Finset.range (n + 1)).attach, (-1 : LaurentPolynomial ℤ) ^ (a : ℕ) •
      K0.of (ofIdempotent (t a) (E a)
        (hE a (Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2))).2
        (hE a (Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2))).1) = 0 := by
  classical
  have hmem {d d' d'' : ℤ} {x y : A} (h : d + d' = d'') (hx : x ∈ 𝒜 d) (hy : y ∈ 𝒜 d') :
      x * y ∈ 𝒜 d'' := h ▸ SetLike.GradedMul.mul_mem hx hy
  have hEp : ∀ a ≤ n, E a * (U a * V a) = U a * V a ∧ U a * V a * E a = U a * V a ∧
      U a * V a ∈ 𝒜 0 := by
    intro a ha
    rcases a with - | a
    · simp [hU₀]
    obtain ⟨h₁, -, -, h₄, h₅, h₆⟩ := hrel a ha
    exact ⟨by rw [← mul_assoc, h₁], by rw [mul_assoc, h₄], hmem (by ring) h₅ h₆⟩
  have hEq : ∀ a ≤ n, E a * (V (a + 1) * U (a + 1)) = V (a + 1) * U (a + 1) ∧
      V (a + 1) * U (a + 1) * E a = V (a + 1) * U (a + 1) ∧ V (a + 1) * U (a + 1) ∈ 𝒜 0 := by
    intro a ha
    rcases ha.lt_or_eq with ha | rfl
    · obtain ⟨-, h₂, h₃, -, h₅, h₆⟩ := hrel a ha
      exact ⟨by rw [← mul_assoc, h₃], by rw [mul_assoc, h₂], hmem (by ring) h₆ h₅⟩
    · simp [hV₁]
  have hqp : ∀ a ≤ n, V (a + 1) * U (a + 1) * (U a * V a) = 0 := fun a ha => by
    rw [mul_assoc, ← mul_assoc (U (a + 1)), hUU a ha, zero_mul, mul_zero]
  have hpp : ∀ a ≤ n, U a * V a * (U a * V a) = U a * V a := fun a ha => by
    have h := (hEp a ha).1
    rwa [← hUV a ha, add_mul, hqp a ha, add_zero] at h
  have hqq : ∀ a ≤ n, V (a + 1) * U (a + 1) * (V (a + 1) * U (a + 1)) = V (a + 1) * U (a + 1) :=
    fun a ha => by
      have h := (hEq a ha).2.1
      rwa [← hUV a ha, mul_add, hqp a ha, zero_add] at h
  have hpq : ∀ a ≤ n, U a * V a * (V (a + 1) * U (a + 1)) = 0 := fun a ha => by
    have h := (hEp a ha).2.1
    rw [← hUV a ha, mul_add, hpp a ha] at h
    exact left_eq_add.1 h.symm
  let G (a : ℕ) : K0 𝒜 :=
    if h : a ≤ n then K0.of (ofIdempotent (t a) (U a * V a) (hEp a h).2.2 (hpp a h)) else 0
  have hzero : ∀ {d : ℤ} {x : A} (hx : x ∈ 𝒜 0) (hxx : x * x = x), x = 0 →
      K0.of (ofIdempotent d x hx hxx) = 0 := fun hx hxx h0 => by
    rw [K0.of_ofIdempotent_eq_sum (ι := Empty) (b := Empty.elim) (f := Empty.elim)
      (hf := fun r => r.elim) (hff := fun r => r.elim) Empty.elim Empty.elim (fun r => r.elim)
      (fun r => r.elim) (fun r => r.elim) (fun r => r.elim) (fun r => r.elim) (fun r => r.elim)
      (by simp [h0]) fun r => r.elim]
    rfl
  have hsplit : ∀ a, ∀ h : a ≤ n,
      K0.of (ofIdempotent (t a) (E a) (hE a h).2 (hE a h).1) = G a + G (a + 1) := by
    intro a ha
    obtain ⟨p₁, p₂, p₃⟩ := hEp a ha
    obtain ⟨q₁, q₂, q₃⟩ := hEq a ha
    let f (r : Bool) : A := bif r then U a * V a else V (a + 1) * U (a + 1)
    have hf : ∀ r, f r ∈ 𝒜 0 := fun r => by cases r; exacts [q₃, p₃]
    have hff : ∀ r, f r * f r = f r := fun r => by cases r; exacts [hqq a ha, hpp a ha]
    rw [K0.of_ofIdempotent_eq_sum (b := fun _ : Bool => t a) (hf := hf) (hff := hff) f f
      (fun r => by rw [sub_self]; exact hf r) (fun r => by rw [sub_self]; exact hf r)
      (fun r => by cases r; exacts [q₁, p₁]) hff hff (fun r => by cases r; exacts [q₂, p₂])
      (by simp only [Fintype.sum_bool, f, cond_true, cond_false, hpp a ha, hqq a ha, hUV a ha])
      (fun r r' => by
        cases r <;> cases r'
        exacts [hqq a ha, hqp a ha, hpq a ha, hpp a ha]), Fintype.sum_bool]
    refine congrArg₂ _ ?_ ?_
    · simp only [G, dif_pos ha]
      rfl
    rcases ha.lt_or_eq with h | rfl
    · simp only [G, dif_pos (show a + 1 ≤ n from h)]
      obtain ⟨-, -, -, -, h₅, h₆⟩ := hrel a h
      set W := V (a + 1) * U (a + 1)
      have hW : W * W = W := hqq a ha
      have hp : U (a + 1) * V (a + 1) * (U (a + 1) * V (a + 1)) = U (a + 1) * V (a + 1) :=
        hpp (a + 1) h
      rw [K0.of_ofIdempotent_eq_sum (ι := Unit) (b := fun _ => t (a + 1))
        (f := fun _ => U (a + 1) * V (a + 1)) (hf := fun _ => (hEp (a + 1) h).2.2)
        (hff := fun _ => hp) (fun _ => W * V (a + 1)) (fun _ => U (a + 1) * W)
        (fun _ => hmem (zero_add _) q₃ h₆) (fun _ => hmem (add_zero _) h₅ q₃)
        (fun _ => by rw [← mul_assoc]; exact congrArg (· * _) hW)
        (fun _ => by
          rw [mul_assoc, ← mul_assoc (V (a + 1)), ← mul_assoc]
          exact congrArg (· * _) hW)
        (fun _ => by rw [mul_assoc, ← mul_assoc (V (a + 1))]; exact congrArg (_ * ·) hW)
        (fun _ => by rw [mul_assoc]; exact congrArg (_ * ·) hW)
        (by
          show ∑ _r : Unit, W * V (a + 1) * (U (a + 1) * W) = W
          simp only [Finset.univ_unique, Finset.sum_singleton, mul_assoc]
          rw [← mul_assoc (V (a + 1)) (U (a + 1)) W]
          exact (congrArg (W * ·) hW).trans hW)
        (fun _ _ => by
          rw [if_pos rfl, mul_assoc, ← mul_assoc W W, hW]
          show U (a + 1) * (V (a + 1) * U (a + 1) * V (a + 1)) = _
          rw [mul_assoc, ← mul_assoc (U (a + 1))]
          exact hp)]
      exact (Fintype.sum_unique _).trans rfl
    · simp only [G, dif_neg (show ¬a + 1 ≤ a by omega)]
      exact hzero q₃ (hqq a ha) (by rw [hV₁, zero_mul])
  let H (a : ℕ) : K0 𝒜 := (-1 : LaurentPolynomial ℤ) ^ a • G a
  have hH₀ : H 0 = 0 := by
    simp only [H, G, dif_pos (Nat.zero_le n)]
    rw [hzero _ _ (by rw [hU₀, zero_mul]), smul_zero]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg _
    (hsplit a (Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2)))) ?_
  refine (Finset.sum_attach _ fun a => (-1 : LaurentPolynomial ℤ) ^ a • (G a + G (a + 1))).trans ?_
  rw [Finset.sum_congr rfl (g := fun a => H a - H (a + 1)) fun a _ => by
    simp only [H, pow_succ, mul_neg_one, neg_smul, smul_add, sub_neg_eq_add], Finset.sum_range_sub',
    hH₀, zero_sub, neg_eq_zero]
  simp [H, G]

end Canon.GradedProjective

end
