import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Tripling
import Canon.Other.Proofs.Lemmas.GroupTheory.LowerCentralLie

/-!
# Inverses modulo deep braids

Every short-circuit closure has a partner such that the two, one after the other, are the closure
of a braid of `γₙ`. The braid times its inverse moved away is, up to braids absorbed by the maxima
and the minima, a commutator one step deeper, and this descends to depth `n`.

## Main results

* `Canon.SlicedTangle.exists_shortCircuit_inverse`
-/

namespace Canon.SlicedTangle

open BraidGroup (ofWord ofWord_invRev pureBraidGroup pureGamma shift shift_mem_pureBraidGroup
  shift_mem_pureGamma)
open scoped commutatorElement

theorem pureGamma_antitone {m n N : ℕ} (h : m ≤ n) : pureGamma n N ≤ pureGamma m N :=
  Subgroup.map_mono (Subgroup.lowerCentralSeries_antitone _ (by omega))

/-- A commutator of braids of `γᵢ` and `γⱼ` is in `γᵢ₊ⱼ`. -/
theorem commutator_mem_pureGamma_add {i j N : ℕ} {a b : BraidGroup N} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ha : a ∈ pureGamma i N) (hb : b ∈ pureGamma j N) : ⁅a, b⁆ ∈ pureGamma (i + j) N := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨⁅x, y⁆, commutator_mem_lowerCentralSeries hx hy (by omega),
    by simp [map_commutatorElement]⟩

/-- A commutator with a braid of `γₙ` is in `γₙ₊₁`. -/
theorem commutator_mem_pureGamma {n N : ℕ} {a b : BraidGroup N} (hn : 1 ≤ n)
    (ha : a ∈ pureGamma n N) (hb : b ∈ pureBraidGroup N) : ⁅a, b⁆ ∈ pureGamma (n + 1) N :=
  commutator_mem_pureGamma_add hn le_rfl ha ⟨⟨b, hb⟩, by simp, rfl⟩

/-- A pure word followed by the moved inverse is, up to isotopy of the closure, a commutator one
step deeper. -/
theorem exists_deeper {j k : ℕ} (hj : 1 ≤ j) {w : BraidWord (2 * k + 1)}
    (hw : ofWord w ∈ pureGamma j _) :
    ∃ (m : ℕ) (x : BraidWord (2 * m + 1)), ofWord x ∈ pureGamma (j + 1) _ ∧
      PlainIsotopic [downEnd] [downEnd] (shortCircuitWord x)
        (shortCircuitWord w ++ shortCircuitWord (FreeGroup.invRev w)) := by
  obtain ⟨t, b, ht, hb, gt, gb, e⟩ := exists_isGammaTwist_shift k hw
  have hv : ofWord (FreeGroup.invRev w) ∈ pureBraidGroup (2 * k + 1) := by
    rw [ofWord_invRev]; exact inv_mem (pureGamma_le_pure _ _ hw)
  let v₀ : BraidWord (2 * (k + k) + 1) := shiftWord 0 (by omega) (FreeGroup.invRev w)
  let w₀ : BraidWord (2 * (k + k) + 1) := shiftWord 0 (by omega) w
  have ev : ofWord v₀ = (shift 0 (by omega) (ofWord w))⁻¹ := by
    simp only [v₀, ofWord_shiftWord, ofWord_invRev, map_inv]
  have hx : ofWord (FreeGroup.invRev t ++ (v₀ ++ (t ++ w₀))) ∈ pureGamma (j + 1) _ := by
    have := commutator_mem_pureGamma hj (inv_mem gt) (inv_mem (shift_mem_pureBraidGroup
      (k := 0) (N := 2 * (k + k) + 1) (by omega) (pureGamma_le_pure _ _ hw)))
    simp only [BraidGroup.ofWord_append, ev, ofWord_invRev, w₀, ofWord_shiftWord]
    simpa [commutatorElement_def, mul_assoc] using this
  refine ⟨k + k, FreeGroup.invRev t ++ (v₀ ++ (t ++ w₀)), hx, ?_⟩
  have hxp := pureGamma_le_pure _ _ hx
  have hxb : ofWord ((FreeGroup.invRev t ++ (v₀ ++ (t ++ w₀))) ++ b) ∈ pureBraidGroup _ := by
    rw [BraidGroup.ofWord_append]; exact mul_mem hxp (pureGamma_le_pure _ _ gb)
  have hu : ofWord (v₀ ++ shiftWord (2 * k) (by omega) w) ∈
      pureBraidGroup (2 * (k + k) + 1) := by
    rw [BraidGroup.ofWord_append, ev, ofWord_shiftWord]
    exact mul_mem (inv_mem (shift_mem_pureBraidGroup _ (pureGamma_le_pure _ _ hw)))
      (shift_mem_pureBraidGroup _ (pureGamma_le_pure _ _ hw))
  refine ((plainIsotopic_shortCircuitWord_bottomFree hb hxp).symm.trans
    ((plainIsotopic_shortCircuitWord_topFree ht hxb).symm.trans
      (plainIsotopic_shortCircuitWord_congr hu ?_).symm)).trans
    (plainIsotopic_shortCircuit_splice (pureGamma_le_pure _ _ hw) hv)
  simp only [BraidGroup.ofWord_append, ofWord_shiftWord, ofWord_invRev, ev, w₀, e]
  group

/-- **Existence of inverses.** Every pure short-circuit word has a partner of which the splice with
it is the word of a braid of `γₙ`. -/
theorem exists_shortCircuit_inverse (n : ℕ) {k : ℕ} {w : BraidWord (2 * k + 1)}
    (hw : ofWord w ∈ pureBraidGroup (2 * k + 1)) :
    ∃ (l m : ℕ) (w' : BraidWord (2 * l + 1)) (h : BraidWord (2 * m + 1)),
      ofWord w' ∈ pureBraidGroup _ ∧ ofWord h ∈ pureGamma n _ ∧
        PlainIsotopic [downEnd] [downEnd] (shortCircuitWord w ++ shortCircuitWord w')
          (shortCircuitWord h) := by
  suffices H : ∀ d j : ℕ, 1 ≤ j → n ≤ j + d → ∀ (k : ℕ) (w : BraidWord (2 * k + 1)),
      ofWord w ∈ pureGamma j _ → ∃ (l m : ℕ) (w' : BraidWord (2 * l + 1))
        (h : BraidWord (2 * m + 1)), ofWord w' ∈ pureGamma j _ ∧ ofWord h ∈ pureGamma n _ ∧
          PlainIsotopic [downEnd] [downEnd] (shortCircuitWord w ++ shortCircuitWord w')
            (shortCircuitWord h) by
    obtain ⟨l, m, w', h, h₁, h₂, h₃⟩ := H n 1 le_rfl (by omega) k w
      ⟨⟨_, hw⟩, by simp, rfl⟩
    exact ⟨l, m, w', h, pureGamma_le_pure _ _ h₁, h₂, h₃⟩
  intro d
  induction d with
  | zero =>
    intro j _ hn k w hw
    refine ⟨0, k, [], w, ?_, pureGamma_antitone (by omega) hw, ?_⟩
    · rw [BraidGroup.ofWord_nil]
      exact one_mem _
    have := (isPath_shortCircuitWord (pureGamma_le_pure _ _ hw))
    simpa [shortCircuitWord, shortCircuitBottom, shortCircuitTop, braidSlices] using
      PlainIsotopic.refl this
  | succ d ih =>
    intro j hj hn k w hw
    obtain ⟨m, x, hx, ix⟩ := exists_deeper hj hw
    obtain ⟨l, m', y, h, hy, hh, iy⟩ := ih (j + 1) (by omega) (by omega) m x hx
    have hy' := pureGamma_le_pure _ _ hy
    have hv : ofWord (FreeGroup.invRev w) ∈ pureGamma j (2 * k + 1) := by
      rw [ofWord_invRev]; exact inv_mem hw
    refine ⟨l + k, m', shiftWord 0 (by omega) y ++ shiftWord (2 * l) (by omega)
      (FreeGroup.invRev w), h, ?_, hh, ?_⟩
    · rw [BraidGroup.ofWord_append, ofWord_shiftWord, ofWord_shiftWord]
      exact mul_mem (pureGamma_antitone (Nat.le_succ j) (shift_mem_pureGamma _ hy))
        (shift_mem_pureGamma _ hv)
    have h₁ := (PlainIsotopic.refl (isPath_shortCircuitWord (pureGamma_le_pure _ _ hw))).append
      (plainIsotopic_shortCircuit_splice (pureGamma_le_pure _ _ hv) hy')
    have h₂ := ix.append (PlainIsotopic.refl (isPath_shortCircuitWord hy'))
    rw [← List.append_assoc] at h₁
    exact h₁.trans (h₂.symm.trans iy)

end Canon.SlicedTangle
