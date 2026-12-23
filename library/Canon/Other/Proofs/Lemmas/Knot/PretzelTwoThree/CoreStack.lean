import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightLink

/-!
# Stacks of parallel cores in straight coordinates

Horizontal circles at the angles `0` and `1 / 2` round the inner circle, at distinct times.

## Main definitions

* `Canon.PretzelTwoThree.coreCircle`, `Canon.PretzelTwoThree.coreStack`

## Main results

* `Canon.PretzelTwoThree.isStraightSet_coreStack`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PretzelTwoThree

/-- The circle at the angle `w` and the time `θ`. -/
def coreCircle (w θ t : ℝ) : ℝ × ℝ × ℝ := (t, w, θ)

/-- `a` cores at the angle zero and `b` at one half, the `k`-th of each at the time `τ k`. -/
def coreStack (τ : ℕ → ℝ) (a b : ℕ) : Set (ℝ × ℝ × ℝ) :=
  (⋃ k < a, range (coreCircle 0 (τ k))) ∪ ⋃ k < b, range (coreCircle (1 / 2) (τ k))

variable {τ : ℕ → ℝ} {a b : ℕ}

@[simp] lemma coreStack_zero (τ : ℕ → ℝ) : coreStack τ 0 0 = ∅ := by simp [coreStack]

lemma coreStack_succ_left (τ : ℕ → ℝ) (a b : ℕ) :
    coreStack τ (a + 1) b = coreStack τ a b ∪ range (coreCircle 0 (τ a)) := by
  rw [coreStack, coreStack, biUnion_lt_succ fun k => range (coreCircle 0 (τ k))]
  ac_rfl

lemma coreStack_succ_right (τ : ℕ → ℝ) (a b : ℕ) :
    coreStack τ a (b + 1) = coreStack τ a b ∪ range (coreCircle (1 / 2) (τ b)) := by
  rw [coreStack, coreStack, biUnion_lt_succ fun k => range (coreCircle (1 / 2) (τ k)), union_assoc]

lemma mem_periodShifts_coreStack {y : ℝ × ℝ × ℝ} :
    y ∈ periodShifts (coreStack τ a b) ↔
      (∃ l : ℤ, y.2.1 + l = 0 ∧ ∃ k < a, y.2.2 = τ k) ∨
        ∃ l : ℤ, y.2.1 + l = 1 / 2 ∧ ∃ k < b, y.2.2 = τ k := by
  simp only [periodShifts, coreStack, mem_ofPred_eq, mem_union, mem_iUnion, mem_range, coreCircle,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]
  constructor
  · rintro ⟨-, l, ⟨j, hj, -, -, h2, h3⟩ | ⟨j, hj, -, -, h2, h3⟩⟩
    · exact .inl ⟨l, h2.symm, j, hj, h3.symm⟩
    · exact .inr ⟨l, h2.symm, j, hj, h3.symm⟩
  · rintro (⟨l, h2, j, hj, h3⟩ | ⟨l, h2, j, hj, h3⟩)
    · exact ⟨0, l, .inl ⟨j, hj, _, rfl, h2.symm, h3.symm⟩⟩
    · exact ⟨0, l, .inr ⟨j, hj, _, rfl, h2.symm, h3.symm⟩⟩

/-- A core is a knot off the sides. -/
lemma isStraightKnot_coreCircle {w θ : ℝ} (hw : w = 0 ∨ w = 1 / 2)
    (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    IsStraightKnot (coreCircle w θ) ∧ AvoidsSides (coreCircle w θ) := by
  refine ⟨⟨contDiff_id.prodMk contDiff_const, fun _ => hθ,
    fun t => ⟨1, 0, by simp [coreCircle]⟩, fun p q ⟨k, l, e⟩ => ⟨-k, ?_⟩, fun t => .inl ?_⟩,
    fun t k l => ?_⟩
  · simp only [coreCircle, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
    push_cast
    linarith [e.1]
  · have : HasDerivAt (coreCircle w θ) (1, 0, 0) t :=
      (hasDerivAt_id' t).prodMk ((hasDerivAt_const t w).prodMk (hasDerivAt_const t θ))
    rw [this.deriv]
    exact one_ne_zero
  · have : ∀ q : ℝ, (q = 1 / 4 ∨ q = 3 / 4) → w ≠ q + l := fun q hq e => by
      have a1 : ((l : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; rcases hq with rfl | rfl <;> rcases hw with rfl | rfl <;> linarith
      have a2 : ((-1 : ℤ) : ℝ) < ((l : ℤ) : ℝ) := by
        push_cast; rcases hq with rfl | rfl <;> rcases hw with rfl | rfl <;> linarith
      have := Int.cast_lt.1 a1
      have := Int.cast_lt.1 a2
      obtain rfl : l = 0 := by omega
      rcases hq with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num at e
    exact ⟨fun e => this _ (.inl rfl) (congrArg Prod.snd e),
      fun e => this _ (.inr rfl) (congrArg Prod.snd e)⟩

/-- Cores at distinct times form a link. -/
theorem isStraightSet_coreStack {n : ℤ} (hτ : Injective τ)
    (hmem : ∀ k, τ k ∈ Icc (3 / 20 : ℝ) (9 / 20)) (a b : ℕ) :
    IsStraightSet n (coreStack τ a b) := by
  have half : ∀ {l l' : ℤ} {x : ℝ}, x + l = 0 → x + l' = 1 / 2 → False := fun {l l' x} h h' => by
    have e : ((2 * (l' - l) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 e
    omega
  induction a with
  | zero =>
    induction b with
    | zero => simpa using isStraightSet_empty
    | succ b ih =>
      rw [coreStack_succ_right]
      obtain ⟨hk, hs⟩ := isStraightKnot_coreCircle (.inr rfl) (hmem b)
      refine ih.union (hk.isStraightSet hs) (disjoint_right.2 ?_)
      rintro _ ⟨t, rfl⟩ h
      rcases mem_periodShifts_coreStack.1 h with ⟨-, -, j, hj, -⟩ | ⟨-, -, j, hj, e⟩
      · exact Nat.not_lt_zero j hj
      · exact hj.ne' (hτ e)
  | succ a ih =>
    rw [coreStack_succ_left]
    obtain ⟨hk, hs⟩ := isStraightKnot_coreCircle (.inl rfl) (hmem a)
    refine ih.union (hk.isStraightSet hs) (disjoint_right.2 ?_)
    rintro _ ⟨t, rfl⟩ h
    rcases mem_periodShifts_coreStack.1 h with ⟨-, -, j, hj, e⟩ | ⟨l, hl, -⟩
    · exact hj.ne' (hτ e)
    · exact half (x := (0 : ℝ)) (l := 0) (l' := l) (by simp) (by simpa [coreCircle] using hl)

end Canon.PretzelTwoThree

end
