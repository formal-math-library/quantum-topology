import Canon.Other.Proofs.Braid.Dehornoy

/-!
# First properties of σ-positive braids
-/

namespace Canon

variable {n : ℕ} {i : Fin (n - 1)} {v w : BraidWord n}

theorem BraidGroup.ofWord_invRev (w : BraidWord n) :
    ofWord (FreeGroup.invRev w) = (ofWord w)⁻¹ := by
  induction w with
  | nil => simp [FreeGroup.invRev]
  | cons l w ih =>
    rw [show FreeGroup.invRev (l :: w) = FreeGroup.invRev w ++ [(l.1, !l.2)] by
      simp [FreeGroup.invRev], ofWord_append, ih]
    obtain ⟨j, b⟩ := l
    cases b <;> simp

theorem IsSigmaPositiveWord.append_right (hv : IsSigmaPositiveWord i v)
    (hw : ∀ l ∈ w, i ≤ l.1 ∧ (l.1 = i → l.2 = true)) : IsSigmaPositiveWord i (v ++ w) :=
  ⟨List.mem_append_left _ hv.1, fun l hl => (List.mem_append.1 hl).elim (hv.2 l) (hw l)⟩

theorem IsSigmaPositiveWord.append_left (hw : IsSigmaPositiveWord i w)
    (hv : ∀ l ∈ v, i ≤ l.1 ∧ (l.1 = i → l.2 = true)) : IsSigmaPositiveWord i (v ++ w) :=
  ⟨List.mem_append_right _ hw.1, fun l hl => (List.mem_append.1 hl).elim (hv l) (hw.2 l)⟩

namespace BraidGroup

variable {β γ : BraidGroup n} {j : Fin (n - 1)}

theorem isSigmaPositiveAt_ofWord (h : IsSigmaPositiveWord i w) :
    IsSigmaPositiveAt i (ofWord w) :=
  ⟨w, h, rfl⟩

theorem isSigmaPositiveAt_σ (i : Fin (n - 1)) : IsSigmaPositiveAt i (σ i) :=
  ⟨[(i, true)], by simp [IsSigmaPositiveWord], by simp⟩

theorem isSigmaPositive_σ (i : Fin (n - 1)) : IsSigmaPositive (σ i) :=
  ⟨i, isSigmaPositiveAt_σ i⟩

theorem IsSigmaPositiveAt.mul (hβ : IsSigmaPositiveAt i β) (hγ : IsSigmaPositiveAt i γ) :
    IsSigmaPositiveAt i (β * γ) := by
  obtain ⟨v, hv, rfl⟩ := hβ
  obtain ⟨w, hw, rfl⟩ := hγ
  exact ⟨v ++ w, hv.append_right hw.2, ofWord_append v w⟩

theorem IsSigmaPositiveAt.mul_of_lt (hij : i < j) (hβ : IsSigmaPositiveAt i β)
    (hγ : IsSigmaPositiveAt j γ) : IsSigmaPositiveAt i (β * γ) := by
  obtain ⟨v, hv, rfl⟩ := hβ
  obtain ⟨w, hw, rfl⟩ := hγ
  refine ⟨v ++ w, hv.append_right fun l hl => ?_, ofWord_append v w⟩
  have hlt : i < l.1 := hij.trans_le (hw.2 l hl).1
  exact ⟨hlt.le, fun h => absurd h hlt.ne'⟩

theorem IsSigmaPositiveAt.mul_of_gt (hji : j < i) (hβ : IsSigmaPositiveAt i β)
    (hγ : IsSigmaPositiveAt j γ) : IsSigmaPositiveAt j (β * γ) := by
  obtain ⟨v, hv, rfl⟩ := hβ
  obtain ⟨w, hw, rfl⟩ := hγ
  refine ⟨v ++ w, hw.append_left fun l hl => ?_, ofWord_append v w⟩
  have hlt : j < l.1 := hji.trans_le (hv.2 l hl).1
  exact ⟨hlt.le, fun h => absurd h hlt.ne'⟩

/-- A product of `σ`-positive braids is `σ`-positive. -/
theorem IsSigmaPositive.mul (hβ : IsSigmaPositive β) (hγ : IsSigmaPositive γ) :
    IsSigmaPositive (β * γ) := by
  obtain ⟨i, hi⟩ := hβ
  obtain ⟨j, hj⟩ := hγ
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨i, hi.mul_of_lt h hj⟩
  · exact ⟨i, hi.mul hj⟩
  · exact ⟨j, hi.mul_of_gt h hj⟩

theorem isSigmaNegative_iff : IsSigmaNegative β ↔ IsSigmaPositive β⁻¹ := Iff.rfl

/-- The Dehornoy relation is preserved by multiplication on the left. -/
theorem dehornoyLT_mul_left_iff {α : BraidGroup n} :
    dehornoyLT (α * β) (α * γ) ↔ dehornoyLT β γ := by
  simp [dehornoyLT, mul_assoc]

theorem one_dehornoyLT_iff : dehornoyLT 1 β ↔ IsSigmaPositive β := by simp [dehornoyLT]

theorem dehornoyLT_trans {α : BraidGroup n} (h₁ : dehornoyLT α β) (h₂ : dehornoyLT β γ) :
    dehornoyLT α γ := by
  simpa [dehornoyLT, mul_assoc] using IsSigmaPositive.mul h₁ h₂

/-- Against the last generator, a positive braid is positive by its exponent sum. -/
theorem IsSigmaPositiveAt.exponentSum_pos (hlast : (i : ℕ) + 2 = n)
    (hβ : IsSigmaPositiveAt i β) : 0 < (exponentSum β).toAdd := by
  obtain ⟨w, ⟨hmem, hall⟩, rfl⟩ := hβ
  have key : ∀ v : BraidWord n, (∀ l ∈ v, i ≤ l.1 ∧ (l.1 = i → l.2 = true)) →
      (exponentSum (ofWord v)).toAdd = v.length := by
    intro v
    induction v with
    | nil => simp
    | cons l v ih =>
      intro hv
      obtain ⟨j, b⟩ := l
      obtain ⟨hle, hb⟩ := hv _ List.mem_cons_self
      have hjeq : j = i := Fin.ext (by have h1 := j.2; have h2 : (i : ℕ) ≤ j := hle; omega)
      obtain rfl : b = true := hb hjeq
      have := ih fun l hl => hv l (List.mem_cons_of_mem _ hl)
      simp [this]
      omega
  rw [key w hall]
  exact_mod_cast List.length_pos_of_mem hmem

end BraidGroup

end Canon
