import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexBraid

/-!
# Rebracketing a tensor power around a first block of factors

For a block `X` of the first `p` factors and the others the product of the associators
`Φ_{X,(V_p⋯V_{m-1}),V_m}` leads from the left bracketing of all places to `X` times the left
bracketing of the others. The pentagon and naturality show that it carries each braid operator away
from the block to the one whose block omits it.

## Main definitions

* `Canon.FiniteType.KZ.rebracket`: the product of the associators.

## Main results

* `Canon.FiniteType.KZ.rebracket_mul_assocBraid`: the conjugation of the braid operators.
-/

open scoped TensorProduct
open Set

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

open LinearExpansion (mat)

open SimplePole

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ}

/-- The places from `p` on and before `m`. -/
def middlePlaces (n p m : ℕ) : Finset (Fin n) := {a | p ≤ (a : ℕ) ∧ (a : ℕ) < m}

/-- The block of the places before `p` and before `m`. -/
def firstBlock (n p m : ℕ) : Finset (Fin n) := {a | (a : ℕ) < p ∧ (a : ℕ) < m}

/-- The place `m`, if there is one. -/
def placeAt (n m : ℕ) : Finset (Fin n) := {a | (a : ℕ) = m}

variable (V) in
/-- The associator of the block of the first `p` places, the places between it and `m`, and the
place `m`. -/
def rebracketStep (p : ℕ) (t : g ⊗[ℂ] g) (m : ℕ) (ℏ : ℂ) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  endPhi ((ℏ / (2 * Real.pi * Complex.I)) •
      blockSum V t (firstBlock n p m) (middlePlaces n p m))
    ((ℏ / (2 * Real.pi * Complex.I)) • blockSum V t (middlePlaces n p m) (placeAt n m))

variable (V n) in
/-- The rebracketing of the first `m` places around the first one. -/
def rebracket (p : ℕ) (t : g ⊗[ℂ] g) (ℏ : ℂ) : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin n, V)
  | 0 => 1
  | m + 1 => rebracketStep V p t m ℏ * rebracket p t ℏ m

variable {p : ℕ} {t : g ⊗[ℂ] g} {ℏ : ℂ} {i : Fin (n - 1)}

omit [FiniteDimensional ℂ V] in
/-- The two blocks of a step are disjoint. -/
theorem disjoint_step (m : ℕ) : Disjoint (firstBlock n p m) (middlePlaces n p m) ∧
    Disjoint (middlePlaces n p m) (placeAt n m) := by
  refine ⟨Finset.disjoint_left.2 fun a ha hb => ?_, Finset.disjoint_left.2 fun a ha hb => ?_⟩ <;>
    simp [firstBlock, middlePlaces, placeAt] at ha hb <;> omega

/-- An operator commuting with both block sums commutes with a step. -/
theorem commute_rebracketStep (hℏ : ℏ ∈ braidDomain V n t) {m : ℕ}
    {X : Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
    (h₁ : Commute X (blockSum V t (firstBlock n p m) (middlePlaces n p m)))
    (h₂ : Commute X (blockSum V t (middlePlaces n p m) (placeAt n m))) :
    Commute X (rebracketStep V p t m ℏ) :=
  have h := mem_endNonResonant_blockSum (t := t) hℏ (disjoint_step (n := n) m).1
  have h' := mem_endNonResonant_blockSum (t := t) hℏ (disjoint_step (n := n) m).2
  endPhi_intertwine h₁.eq h₂.eq h h' h h'

/-- A step commutes with the braid operator of a block `S` when its three blocks lie inside `S` or
have the places of the operator among the middle ones. -/
theorem commute_step_assocBraidFrom (ht : IsQuasitriangularTensor t)
    (hℏ : ℏ ∈ braidDomain V n t) {S : Finset (Fin n)} (hS : BraidGroup.left i ∉ S)
    (hS' : BraidGroup.right i ∉ S) {m : ℕ}
    (h : firstBlock n p m ∪ middlePlaces n p m ∪ placeAt n m ⊆ S ∨
      insert (BraidGroup.left i) (insert (BraidGroup.right i) S) ⊆ middlePlaces n p m) :
    Commute (rebracketStep V p t m ℏ) (assocBraidFrom V t S i ℏ) := by
  refine commute_assocBraidFrom hℏ hS ?_ ?_ ?_ <;>
    refine (commute_rebracketStep hℏ ?_ ?_).symm
  all_goals rcases h with h | h
  all_goals simp only [Finset.union_subset_iff, Finset.insert_subset_iff] at h
  -- exchange
  · exact commute_exchange_blockSum i (iff_of_false (fun e => hS (h.1.1 e)) fun e => hS' (h.1.1 e))
      (iff_of_false (fun e => hS (h.1.2 e)) fun e => hS' (h.1.2 e))
  · exact commute_exchange_blockSum i
      (iff_of_false (Finset.disjoint_right.1 (disjoint_step m).1 h.1)
        (Finset.disjoint_right.1 (disjoint_step m).1 h.2.1)) (iff_of_true h.1 h.2.1)
  · exact commute_exchange_blockSum i (iff_of_false (fun e => hS (h.1.2 e)) fun e => hS' (h.1.2 e))
      (iff_of_false (fun e => hS (h.2 e)) fun e => hS' (h.2 e))
  · exact commute_exchange_blockSum i (iff_of_true h.1 h.2.1)
      (iff_of_false (Finset.disjoint_left.1 (disjoint_step m).2 h.1)
        (Finset.disjoint_left.1 (disjoint_step m).2 h.2.1))
  -- block sum
  · exact (commute_blockSum ht h.1.1 h.1.2 (Finset.disjoint_singleton_right.2 hS)).symm
  · rw [blockSum_comm ht (firstBlock n p m)]
    exact commute_blockSum ht h.2.2 (Finset.singleton_subset_iff.2 h.1) (disjoint_step m).1.symm
  · exact (commute_blockSum ht h.1.2 h.2 (Finset.disjoint_singleton_right.2 hS)).symm
  · exact commute_blockSum ht h.2.2 (Finset.singleton_subset_iff.2 h.1) (disjoint_step m).2
  -- chord
  · rw [← blockSum_singleton]
    exact commute_blockSum_of_disjoint ht (Finset.disjoint_left.2 fun a ha hb => by
      simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
      rcases hb with hb | hb <;> have := ha <;> rcases this with rfl | rfl
      exacts [hS (h.1.1 hb), hS' (h.1.1 hb), hS (h.1.2 hb), hS' (h.1.2 hb)])
  · rw [blockSum_comm ht (firstBlock n p m)]
    exact commute_chord_blockSum ht h.1 h.2.1 (disjoint_step m).1.symm
  · rw [← blockSum_singleton]
    exact commute_blockSum_of_disjoint ht (Finset.disjoint_left.2 fun a ha hb => by
      simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
      rcases hb with hb | hb <;> have := ha <;> rcases this with rfl | rfl
      exacts [hS (h.1.2 hb), hS' (h.1.2 hb), hS (h.2 hb), hS' (h.2 hb)])
  · exact commute_chord_blockSum ht h.1 h.2.1 (disjoint_step m).2

/-- The pentagon: two steps across the places of a braid operator move the first block out of its
block. -/
theorem two_steps_mul_assocBraid (ht : IsQuasitriangularTensor t) (hℏ : ℏ ∈ braidDomain V n t)
    (hi : p ≤ (i : ℕ)) :
    rebracketStep V p t (i + 1) ℏ * rebracketStep V p t i ℏ * assocBraid V t i ℏ =
      assocBraidFrom V t (middlePlaces n p i) i ℏ *
        (rebracketStep V p t (i + 1) ℏ * rebracketStep V p t i ℏ) := by
  set l := BraidGroup.left i with hl
  set r := BraidGroup.right i with hr
  set o := firstBlock n p i with ho
  set W := middlePlaces n p i with hW
  have hlv : (l : ℕ) = i := rfl
  have hrv : (r : ℕ) = i + 1 := rfl
  have hlr := left_ne_right i
  have eA : Finset.Iio l = o ∪ W := by
    ext a; simp [ho, hW, firstBlock, middlePlaces, Fin.lt_def, hlv]; omega
  have eW : middlePlaces n p (i + 1) = W ∪ {l} := by
    ext a; simp [hW, middlePlaces, Fin.ext_iff, hlv]; omega
  have eo : firstBlock n p (i + 1) = o := by
    ext a; simp [ho, firstBlock]; omega
  have eP : placeAt n i = {l} := by
    ext a; simp [placeAt, Fin.ext_iff, hlv]
  have eP' : placeAt n ((i : ℕ) + 1) = {r} := by
    ext a; simp [placeAt, Fin.ext_iff, hrv]
  have d₁ : Disjoint o W := (disjoint_step (i : ℕ)).1
  have d₂ : Disjoint o {l} := by simp [ho, firstBlock, hlv]
  have d₃ : Disjoint o {r} := by simp [ho, firstBlock, hrv]
  have d₄ : Disjoint W {l} := by simp [hW, middlePlaces, hlv]
  have d₅ : Disjoint W {r} := by simp [hW, middlePlaces, hrv]
  have d₆ : Disjoint ({l} : Finset (Fin n)) {r} := by simpa using hlr
  set z := ℏ / (2 * (Real.pi : ℂ) * Complex.I) with hz
  set P := endPhi (z • blockSum V t o W) (z • blockSum V t W ({l} ∪ {r}))
  set Φ := endPhi (z • blockSum V t (o ∪ W) {l}) (z • chord V t l r) with hΦ
  set Φi := endPhi (z • chord V t l r) (z • blockSum V t (o ∪ W) {l})
  set Φ' := endPhi (z • blockSum V t W {l}) (z • chord V t l r)
  set Φ'i := endPhi (z • chord V t l r) (z • blockSum V t W {l})
  have n₁ := mem_endNonResonant_blockSum (t := t) hℏ (S := o) (T := W) d₁
  have n₂ := mem_endNonResonant_blockSum (t := t) hℏ (S := W) (T := {l} ∪ {r})
    (Finset.disjoint_union_right.2 ⟨d₄, d₅⟩)
  have n₃ := mem_endNonResonant_blockSum (t := t) hℏ (S := o ∪ W) (T := {l})
    (Finset.disjoint_union_left.2 ⟨d₂, d₄⟩)
  have n₄ := mem_endNonResonant_chord (t := t) hℏ hlr
  have n₅ := mem_endNonResonant_blockSum (t := t) hℏ (S := W) (T := {l}) d₄
  have n₆ := mem_endNonResonant_blockSum (t := t) hℏ (S := o) (T := W ∪ {l})
    (Finset.disjoint_union_right.2 ⟨d₁, d₂⟩)
  have n₇ := mem_endNonResonant_blockSum (t := t) hℏ (S := W ∪ {l}) (T := {r})
    (Finset.disjoint_union_left.2 ⟨d₅, d₆⟩)
  have n₈ : z ∈ endNonResonant (blockSum V t W {l}) := n₅
  let T : Fin 4 → Fin 4 → Module.End ℂ (⨂[ℂ] _ : Fin n, V) := fun a b =>
    if a = b then 0 else blockSum V t (![o, W, {l}, {r}] a) (![o, W, {l}, {r}] b)
  have hT : IsInfinitesimalBraidFamily T := isInfinitesimalBraidFamily_blockSum ht _ fun a b hab =>
      by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | simpa [disjoint_comm] using d₁
      | simpa [disjoint_comm] using d₂
      | simpa [disjoint_comm] using d₃
      | simpa [disjoint_comm] using d₄
      | simpa [disjoint_comm] using d₅
      | simpa [disjoint_comm, eq_comm] using d₆
  have hpent : P * Φ = Φ' * rebracketStep V p t (i + 1) ℏ * rebracketStep V p t i ℏ := by
    have hTn : ∀ a b, a ≠ b →
        T a b = blockSum V t (![o, W, {l}, {r}] a) (![o, W, {l}, {r}] b) := fun a b h => if_neg h
    have e₁ : T 1 2 + T 1 3 = blockSum V t W ({l} ∪ {r}) := by
      rw [hTn 1 2 (by decide), hTn 1 3 (by decide), blockSum_union_right d₆]; rfl
    have e₂ : T 0 2 + T 1 2 = blockSum V t (o ∪ W) {l} := by
      rw [hTn 0 2 (by decide), hTn 1 2 (by decide), blockSum_union_left d₁]; rfl
    have e₃ : T 0 1 + T 0 2 = blockSum V t o (W ∪ {l}) := by
      rw [hTn 0 1 (by decide), hTn 0 2 (by decide), blockSum_union_right d₄]; rfl
    have e₄ : T 1 3 + T 2 3 = blockSum V t (W ∪ {l}) {r} := by
      rw [hTn 1 3 (by decide), hTn 2 3 (by decide), blockSum_union_left d₄]; rfl
    have e₀ : T 0 1 = blockSum V t o W := hTn 0 1 (by decide)
    have e₅ : T 1 2 = blockSum V t W {l} := hTn 1 2 (by decide)
    have e₆ : T 2 3 = chord V t l r := (hTn 2 3 (by decide)).trans (blockSum_singleton l r)
    have := endPhi_pentagon hT (z := z) (by rw [e₀]; exact n₁) (by rw [e₁]; exact n₂)
      (by rw [e₂]; exact n₃) (by rw [e₆]; exact n₄) (by rw [e₅]; exact n₈)
      (by rw [e₃]; exact n₆) (by rw [e₄]; exact n₇)
    rw [e₁, e₂, e₃, e₄, e₀, e₅, e₆] at this
    simpa only [P, Φ, Φ', rebracketStep, eW, eP, eP', eo, hz, ← hW, ← ho] using this
  have hX : Commute P (exchange V i * endExp ((ℏ / 2) • chord V t l r)) := by
    have c₁ : Commute (chord V t l r) (blockSum V t o W) := by
      rw [← blockSum_singleton]
      exact commute_blockSum_of_disjoint ht (by
        simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
        exact ⟨⟨d₂.symm, d₃.symm⟩, d₄.symm, d₅.symm⟩)
    have c₂ : Commute (chord V t l r) (blockSum V t W ({l} ∪ {r})) := by
      rw [blockSum_comm ht W]
      exact commute_chord_blockSum ht (by simp) (by simp)
        (Finset.disjoint_union_left.2 ⟨d₄.symm, d₅.symm⟩)
    have o₁ : l ∉ o ∧ r ∉ o ∧ l ∉ W ∧ r ∉ W :=
      ⟨by simpa using d₂, by simpa using d₃, by simpa using d₄, by simpa using d₅⟩
    refine Commute.mul_right ?_ ?_
    · exact (endPhi_intertwine
        (commute_exchange_blockSum i (iff_of_false o₁.1 o₁.2.1) (iff_of_false o₁.2.2.1 o₁.2.2.2)).eq
        (commute_exchange_blockSum i (iff_of_false o₁.2.2.1 o₁.2.2.2)
          (iff_of_true (by simp [hl]) (by simp [hr]))).eq n₁ n₂ n₁ n₂ :
        Commute (exchange V i) P).symm
    · refine endExp_intertwine (Commute.smul_right (Commute.symm ?_) _).eq
      exact endPhi_intertwine c₁.eq c₂.eq n₁ n₂ n₁ n₂
  have hinv : ∀ {A B : Module.End ℂ (⨂[ℂ] _ : Fin n, V)}, z ∈ endNonResonant A →
      z ∈ endNonResonant B → ∀ Y, endPhi (z • B) (z • A) * (endPhi (z • A) (z • B) * Y) = Y :=
    fun hA hB Y => by rw [← mul_assoc, endPhi_swap_mul hA hB, one_mul]
  set M := rebracketStep V p t (i + 1) ℏ * rebracketStep V p t i ℏ
  have hM : M = Φ'i * (P * Φ) := by
    rw [hpent, mul_assoc Φ', hinv n₈ n₄]
  have eB : assocBraid V t i ℏ = Φi * (exchange V i * endExp ((ℏ / 2) • chord V t l r)) * Φ := by
    rw [assocBraid, assocBraidFrom, ← hl, eA]
  have eB' : assocBraidFrom V t W i ℏ =
      Φ'i * (exchange V i * endExp ((ℏ / 2) • chord V t l r)) * Φ' := rfl
  calc M * assocBraid V t i ℏ
      = Φ'i * (P * ((exchange V i * endExp ((ℏ / 2) • chord V t l r)) * Φ)) := by
        rw [hM, eB]
        simp only [mul_assoc]
        rw [← mul_assoc Φ Φi, show Φ * Φi = 1 from endPhi_swap_mul n₄ n₃, one_mul]
    _ = Φ'i * ((exchange V i * endExp ((ℏ / 2) • chord V t l r)) * (P * Φ)) := by
        rw [← mul_assoc P, hX.eq, mul_assoc]
    _ = assocBraidFrom V t W i ℏ * M := by
        rw [eB', hpent, mul_assoc Φ']
        simp only [mul_assoc, M]

/-- The rebracketing up to any place beyond a braid operator away from the block conjugates it to
the one whose block omits the block. -/
theorem rebracket_mul_assocBraid (ht : IsQuasitriangularTensor t) (hℏ : ℏ ∈ braidDomain V n t)
    (hi : p ≤ (i : ℕ)) {m : ℕ} (hm : (i : ℕ) + 2 ≤ m) :
    rebracket V n p t ℏ m * assocBraid V t i ℏ =
      assocBraidFrom V t (middlePlaces n p i) i ℏ * rebracket V n p t ℏ m := by
  have hlv : (BraidGroup.left i : ℕ) = i := rfl
  have hrv : (BraidGroup.right i : ℕ) = i + 1 := rfl
  have hlow : ∀ m, m ≤ (i : ℕ) →
      Commute (rebracket V n p t ℏ m) (assocBraid V t i ℏ) := by
    intro m hm
    induction m with
    | zero => exact Commute.one_left _
    | succ m ih =>
      refine Commute.mul_left (commute_step_assocBraidFrom ht hℏ (by simp)
        (by simp [Fin.le_def, hlv, hrv]) (Or.inl ?_)) (ih (by omega))
      intro a ha
      simp [firstBlock, middlePlaces, placeAt, Fin.lt_def, hlv] at ha ⊢
      omega
  have hhigh : ∀ m, (i : ℕ) + 2 ≤ m → rebracket V n p t ℏ m * assocBraid V t i ℏ =
      assocBraidFrom V t (middlePlaces n p i) i ℏ * rebracket V n p t ℏ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      show rebracketStep V p t ((i : ℕ) + 1) ℏ * (rebracketStep V p t i ℏ * rebracket V n p t ℏ i) *
        _ = _ * (rebracketStep V p t ((i : ℕ) + 1) ℏ *
          (rebracketStep V p t i ℏ * rebracket V n p t ℏ i))
      rw [← mul_assoc, mul_assoc _ (rebracket V n p t ℏ i), (hlow i le_rfl).eq,
        ← mul_assoc, two_steps_mul_assocBraid ht hℏ hi, mul_assoc]
    | succ m hm ih =>
      have hc := commute_step_assocBraidFrom (V := V) (p := p) (m := m) (i := i)
        (S := middlePlaces n p i)
        ht hℏ (by simp [middlePlaces, hlv]) (by simp [middlePlaces, hrv]) (Or.inr (fun a ha => by
          simp [middlePlaces, Fin.ext_iff, hlv, hrv] at ha ⊢; omega))
      show rebracketStep V p t m ℏ * rebracket V n p t ℏ m * _ = _
      rw [mul_assoc, ih, ← mul_assoc, hc.eq, mul_assoc]
      rfl
  exact hhigh m hm

/-- The rebracketing is invertible on the domain. -/
theorem isUnit_rebracket (hℏ : ℏ ∈ braidDomain V n t) (m : ℕ) :
    IsUnit (rebracket V n p t ℏ m) := by
  induction m with
  | zero => exact isUnit_one
  | succ m ih =>
    exact (IsUnit.of_mul_eq_one _ (endPhi_swap_mul
      (mem_endNonResonant_blockSum hℏ (disjoint_step m).2)
      (mem_endNonResonant_blockSum hℏ (disjoint_step m).1))).mul ih

end Canon.FiniteType.KZ
