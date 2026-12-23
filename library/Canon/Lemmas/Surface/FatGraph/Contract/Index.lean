/-
The vertex of a fat graph numbered along its rotation.
-/
import Canon.Lemmas.Surface.FatGraph.CyclicOrder
import Canon.Lemmas.Surface.FatGraph.Contract.Pairing

/-!
# Numberings of a vertex

* `Surface.FatGraph.sameVertex_and_btw_of_index`: a numbering which the rotation increases modulo
  the number of darts tells the vertex and its cyclic order.
* `Surface.FatGraph.steps_σ_right`: the steps from a fixed dart to the rotated one.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The steps from a fixed dart to the rotated one. -/
theorem steps_σ_right {r d : G.Dart} (h : G.SameVertex r d) :
    G.steps r (G.σ d) = G.steps r d % G.steps r r + 1 := by
  have hd := pow_steps h
  have hle := steps_le_self h
  have hpos := steps_pos (SameVertex.refl G r)
  rcases hle.eq_or_lt with e | e
  · rw [e, Nat.mod_self, zero_add]
    rw [e, pow_steps (SameVertex.refl G r)] at hd
    rw [← hd, steps_σ_self]
  · rw [Nat.mod_eq_of_lt e]
    conv_lhs => rw [← hd, ← Equiv.Perm.mul_apply, ← pow_succ']
    simpa using steps_pow_pow (a := r) (i := 0) (j := G.steps r d + 1) (by omega) (by omega)

/-- A numbering of a set of darts which the rotation increases modulo their number tells the
vertex and the cyclic order. -/
theorem sameVertex_and_btw_of_index {P : Set G.Dart} {idx : G.Dart → ℕ} {L : ℕ}
    (hP : ∀ d ∈ P, G.σ d ∈ P) (hlt : ∀ d ∈ P, idx d < L) (hinj : Set.InjOn idx P)
    (hσ : ∀ d ∈ P, idx (G.σ d) = (idx d + 1) % L) {a : G.Dart} (ha : a ∈ P) :
    (∀ b, G.SameVertex a b ↔ b ∈ P) ∧
      ∀ b c, G.Btw a b c ↔ b ∈ P ∧ c ∈ P ∧ Cyclic idx a b c := by
  have hL : 0 < L := Nat.zero_lt_of_lt (hlt a ha)
  have hpow : ∀ k : ℕ, (G.σ ^ k) a ∈ P ∧ idx ((G.σ ^ k) a) = (idx a + k) % L := by
    intro k
    induction k with
    | zero => exact ⟨ha, (Nat.mod_eq_of_lt (hlt a ha)).symm⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨hP _ ih.1, ?_⟩
      rw [hσ _ ih.1, ih.2, Nat.mod_add_mod, Nat.add_assoc]
  let gap : G.Dart → ℕ := fun b =>
    if idx a < idx b then idx b - idx a else idx b + L - idx a
  have hgap : ∀ b ∈ P, 0 < gap b ∧ gap b ≤ L ∧ (G.σ ^ gap b) a = b := by
    intro b hb
    have ha' := hlt a ha
    have hb' := hlt b hb
    have hsum : idx a + gap b = idx b ∨ idx a + gap b = idx b + L := by
      simp only [gap]
      split_ifs <;> omega
    refine ⟨by simp only [gap]; split_ifs <;> omega, by simp only [gap]; split_ifs <;> omega,
      hinj (hpow _).1 hb ?_⟩
    rcases hsum with e | e <;> rw [(hpow _).2, e]
    · exact Nat.mod_eq_of_lt hb'
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb']
  have hv : ∀ b, G.SameVertex a b ↔ b ∈ P := fun b => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← pow_steps h]
      exact (hpow _).1
    · rw [← (hgap b h).2.2]
      exact sameVertex_σ_pow a _
  have hsteps : ∀ b ∈ P, G.steps a b = gap b := by
    intro b hb
    obtain ⟨h₁, h₂, h₃⟩ := hgap b hb
    have hle := steps_le h₁ h₃
    have hpos := steps_pos ((hv b).2 hb)
    have h := (hpow (G.steps a b)).2
    rw [pow_steps ((hv b).2 hb)] at h
    have ha' := hlt a ha
    simp only [gap] at h₁ h₂ hle ⊢
    rcases Nat.lt_or_ge (idx a + G.steps a b) L with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at h
      split_ifs at h₁ h₂ hle ⊢ <;> omega
    · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at h
      split_ifs at h₁ h₂ hle ⊢ <;> omega
  refine ⟨hv, fun b c => ?_⟩
  simp only [Btw, hv]
  refine ⟨fun ⟨hb, hc, hne, hne', h⟩ => ⟨hb, hc, ?_⟩, fun ⟨hb, hc, h⟩ => ⟨hb, hc, ?_, ?_, ?_⟩⟩
  · have : idx a ≠ idx b := fun e => hne (hinj ha hb e)
    have : idx a ≠ idx c := fun e => hne' (hinj ha hc e)
    have := hlt b hb
    have := hlt c hc
    rw [hsteps b hb, hsteps c hc] at h
    simp only [gap, Cyclic] at h ⊢
    split_ifs at h <;> omega
  · rintro rfl
    simp [Cyclic] at h
    omega
  · rintro rfl
    simp [Cyclic] at h
    omega
  · have := hlt a ha
    have := hlt b hb
    have := hlt c hc
    rw [hsteps b hb, hsteps c hc]
    simp only [gap, Cyclic] at h ⊢
    split_ifs <;> omega

end FatGraph

end Surface

end
