/-
Definitions and first lemmas: level maps.
-/
import Canon.Lemmas.StableMappingClass.Twists.HandleTwist

/-!
# Level maps: definitions and first lemmas

## Main results

* `StableMappingClass.Torelli.levelA_apply`, `levelB_apply`, `levelC_apply`, `halfTurn_apply`
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

/-- The twist `b k ↦ b k (a k)⁻¹`. -/
def levelA (g k : ℕ) : wordStabilizer g := Twists.chainTwist g (2 * k)

/-- The twist `a k ↦ a k b k`. -/
def levelB (g k : ℕ) : wordStabilizer g := Twists.handleTwist g k

/-- The twist between the handles `k` and `k + 1`. -/
def levelC (g k : ℕ) : wordStabilizer g := Twists.chainTwist g (2 * k + 1)

/-- The twist of class `a (s + 1) - a s` that fixes `a s`. -/
def levelD (g s : ℕ) : wordStabilizer g :=
  (levelB g s * levelB g (s + 1))⁻¹ * levelC g s * (levelB g s * levelB g (s + 1))

/-- The push of the handle `s + 1` along `a s`. -/
def push (g s : ℕ) : wordStabilizer g :=
  levelD g s * (levelA g s)⁻¹ * (levelA g (s + 1))⁻¹

/-- The half turn `A B A` of the handle `k`. -/
def halfTurn (g k : ℕ) : wordStabilizer g := levelA g k * levelB g k * levelA g k

/-! ### Values -/

/-- The twist `levelA` on the handles. -/
theorem levelA_apply {k i : ℕ} (hk : k < g) (hi : i < g) :
    (levelA g k : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (levelA g k : MulAut (HandleFree g)) (handleB g i) =
        if i = k then handleB g k * (handleA g k)⁻¹ else handleB g i := by
  have e := Twists.chainTwist_even (g := g) ⟨k, hk⟩
  have h₁ := e (.inl ⟨i, hi⟩)
  have h₂ := e (.inr ⟨i, hi⟩)
  simp only [levelA, handleA, handleB, dif_pos hi, dif_pos hk]
  refine ⟨h₁.trans (if_neg (by simp)), h₂.trans ?_⟩
  simp [Fin.ext_iff]

/-- The twist `levelB` on the handles. -/
theorem levelB_apply {k i : ℕ} (hk : k < g) (hi : i < g) :
    (levelB g k : MulAut (HandleFree g)) (handleA g i) =
        (if i = k then handleA g k * handleB g k else handleA g i) ∧
      (levelB g k : MulAut (HandleFree g)) (handleB g i) = handleB g i := by
  have e := Twists.handleTwist_of (g := g) ⟨k, hk⟩
  have h₁ := e (.inl ⟨i, hi⟩)
  have h₂ := e (.inr ⟨i, hi⟩)
  simp only [levelB, handleA, handleB, dif_pos hi, dif_pos hk]
  refine ⟨h₁.trans ?_, h₂.trans (if_neg (by simp))⟩
  simp [Fin.ext_iff]

/-- The word of the gap after the handle `k`. -/
def gapWord (g k : ℕ) : HandleFree g :=
  (handleA g k)⁻¹ * (handleB g k)⁻¹ * handleA g (k + 1) * handleB g (k + 1)

/-- The twist `levelC` on the handles. -/
theorem levelC_apply {k i : ℕ} (hk : k + 1 < g) (hi : i < g) :
    (levelC g k : MulAut (HandleFree g)) (handleA g i) =
        (if i = k then handleA g k * (gapWord g k)⁻¹
        else if i = k + 1 then gapWord g k * handleA g (k + 1) else handleA g i) ∧
      (levelC g k : MulAut (HandleFree g)) (handleB g i) =
        (if i = k then gapWord g k * handleB g k
        else if i = k + 1 then handleB g (k + 1) * (gapWord g k)⁻¹ else handleB g i) := by
  have hk' : k < g := by omega
  have e := Twists.chainTwist_odd (g := g) (k := ⟨k, hk'⟩) (k' := ⟨k + 1, hk⟩) rfl
  have h₁ := e (.inl ⟨i, hi⟩)
  have h₂ := e (.inr ⟨i, hi⟩)
  simp only [levelC, gapWord, handleA, handleB, dif_pos hi, dif_pos hk, dif_pos hk']
  exact ⟨h₁.trans (by simp [Fin.ext_iff]), h₂.trans (by simp [Fin.ext_iff])⟩

/-- The half turn on its handle. -/
theorem halfTurn_apply {k : ℕ} (hk : k < g) :
    (halfTurn g k : MulAut (HandleFree g)) (handleA g k) =
        handleA g k * handleB g k * (handleA g k)⁻¹ ∧
      (halfTurn g k : MulAut (HandleFree g)) (handleB g k) = (handleA g k)⁻¹ := by
  simp only [halfTurn, Subgroup.coe_mul, MulAut.mul_apply, levelA_apply hk hk, levelB_apply hk hk,
    if_pos, map_mul, map_inv]
  constructor <;> group

/-- The half turn fixes the other handles. -/
theorem halfTurn_out {k i : ℕ} (hk : k < g) (hi : i < g) (hne : i ≠ k) :
    (halfTurn g k : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (halfTurn g k : MulAut (HandleFree g)) (handleB g i) = handleB g i := by
  simp only [halfTurn, Subgroup.coe_mul, MulAut.mul_apply, levelA_apply hk hi, levelB_apply hk hi,
    if_neg hne, and_self]

end StableMappingClass.Torelli
