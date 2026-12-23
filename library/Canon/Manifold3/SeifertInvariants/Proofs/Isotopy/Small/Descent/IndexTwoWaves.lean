/-
Waves of the circle of a bottom disc that rise.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPair
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Tautness

/-!
# Rising waves

A wave of a taut circle along the meridian rises in the circle or in the circle run backwards, and
thinness, levels and the absence of stretches back pass to the reversed circle.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsWave`: a wave with what the closures need.
* `Manifold3.SeifertIsotopy.LevelFrame.HasNoTurnBack`: no return comes back on a line.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_rising_wave`
* `Manifold3.SeifertIsotopy.LevelFrame.HasNoTurnBack.exists_isStraightWave`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Complex

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' E : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- A wave of a circle that runs once round the circle of `E`. -/
structure IsWave (F : LevelFrame L A A' D D' α β) (E : Set M) (γ : C(ℝ, L)) (a b : ℝ)
    (c : ℝ → ℂ) : Prop where
  taut : F.IsTautCircle γ
  range_eq : range (fun t => (γ t : M)) = E ∩ L
  periodic : Periodic (fun t => (γ t : M)) 1
  injOn : ∀ x, InjOn (fun t => (γ t : M)) (Ico x (x + 1))
  isReturn : F.IsReturn (fun t => (γ t : M)) a b c
  short : b < a + 1
  left_mem : (γ a : M) ∈ D
  right_mem : (γ b : M) ∈ D
  notMem : ∀ t ∈ Ioo a b, (γ t : M) ∉ D

/-- No return of the circle comes back on a line. -/
def HasNoTurnBack (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) : Prop :=
  ∀ a' b' c', F.IsReturn (fun t => (γ t : M)) a' b' c' → ∀ u w, a' < u → u < w → w < b' →
    ∀ m : ℤ, (c' u).re = (m : ℝ) / 2 → (∀ t ∈ Ioo u w, ∀ i : ℤ, (c' t).re ≠ (i : ℝ) / 2) →
      (c' w).re ≠ (m : ℝ) / 2

variable {γ : C(ℝ, L)} {a b : ℝ} {c : ℝ → ℂ}

/-- A circle run backwards has no return back on a line if the circle has none. -/
theorem HasNoTurnBack.reverseCircle (h : F.HasNoTurnBack γ) :
    F.HasNoTurnBack (Manifold3.SeifertIsotopy.reverseCircle γ) := by
  intro a' b' c' hret u w hau huw hwb m hu hoff hw
  have hret' := hret.reverseCircle
  rw [reverseCircle_reverseCircle] at hret'
  exact h _ _ _ hret' (-w) (-u) (by linarith) (by linarith) (by linarith) m (by simpa using hw)
    (fun t ht i => hoff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ i) (by simpa using hu)

/-- A wave run backwards. -/
theorem IsWave.reverseCircle (h : F.IsWave E γ a b c) :
    F.IsWave E (Manifold3.SeifertIsotopy.reverseCircle γ) (-b) (-a) fun t => c (-t) where
  taut := h.taut.reverseCircle
  range_eq := by
    rw [← h.range_eq]
    exact (Equiv.neg ℝ).surjective.range_comp fun t => (γ t : M)
  periodic t := by
    show (γ (-(t + 1)) : M) = γ (-t)
    rw [neg_add]
    exact h.periodic.sub_eq (-t)
  injOn x s hs t ht e := by
    by_contra hne
    refine hne (neg_inj.1 (h.taut.isCrossingCircle.eq_of_abs_lt (Subtype.ext e) (abs_lt.2 ?_)))
    exact ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩
  isReturn := h.isReturn.reverseCircle
  short := by linarith [h.short]
  left_mem := by simpa using h.right_mem
  right_mem := by simpa using h.left_mem
  notMem t ht := by simpa using h.notMem (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **A wave along `v` rises in the circle or in the circle run backwards**, at spots of the same
class, with the same crossings and as thin and as level. -/
theorem exists_rising_wave (h : F.IsWave E γ a b c) {v : ℂ} (hv : c b = c a + v ∨ c b = c a - v) :
    ∃ (γ' : C(ℝ, L)) (a' b' : ℝ) (c' : ℝ → ℂ),
      (γ' = γ ∨ γ' = Manifold3.SeifertIsotopy.reverseCircle γ) ∧
      F.IsWave E γ' a' b' c' ∧ c' b' = c' a' + v ∧ latticeClass (c' a') = latticeClass (c a) ∧
      (∀ i, IsThinIn α β i c' a' b' ↔ IsThinIn α β i c a b) ∧
      ∀ d i, IsLevelThrough d i c' a' b' → IsLevelThrough d i c a b := by
  rcases hv with hv | hv
  · exact ⟨γ, a, b, c, .inl rfl, h, hv, rfl, fun i => .rfl, fun d i => id⟩
  refine ⟨_, -b, -a, fun t => c (-t), .inr rfl, h.reverseCircle, by simp [hv],
    by simpa using h.isReturn.class_eq.symm, fun i => ⟨fun g => ?_, IsThinIn.comp_neg⟩,
    fun d i => IsLevelThrough.of_comp_neg⟩
  simpa using g.comp_neg

/-- A return without stretches back is straight. -/
theorem HasNoTurnBack.exists_isStraightWave [T2Space M] (hno : F.HasNoTurnBack γ)
    (h : F.IsWave E γ a b c) (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {P α₀ : ℤ} (hP : 1 ≤ P)
    (hrise : c b = c a + (P + α₀ * I)) :
    ∃ k a₁ b₁ s, (c a).re = (k : ℤ) / (2 : ℝ) ∧ F.IsStraightWave γ a a₁ b₁ b c k P α₀ s := by
  obtain ⟨k, -, hk, -⟩ := id h.isReturn.mem_start
  obtain ⟨a₁, b₁, s, hw⟩ := h.isReturn.exists_isStraightWave h.taut hP h.short.le hk hrise
    (h.isReturn.finite_sideTimes h.taut.isCrossingCircle h.short.le hfin) (hno a b c h.isReturn)
  exact ⟨k, a₁, b₁, s, hk, hw⟩

/-- The parity of the line on which a wave starts is its class. -/
theorem stripPart_of_class {z : ℂ} {k : ℤ} (hk : z.re = (k : ℝ) / 2) :
    (latticeClass z = latticeClass 0 → stripPart k = 1) ∧
      (latticeClass z = latticeClass (1 / 2 : ℝ) → stripPart k = 2) := by
  constructor <;> intro h <;> obtain ⟨m, n, e⟩ := latticeClass_eq_iff.1 h.symm <;>
    have e' := congrArg Complex.re e <;> simp [hk] at e'
  · obtain rfl : k = 2 * m := by exact_mod_cast (show (k : ℝ) = 2 * m by linarith)
    simp [stripPart]
  · obtain rfl : k = 2 * m + 1 := by exact_mod_cast (show (k : ℝ) = 2 * m + 1 by linarith)
    simp [stripPart, parity_simps]

end Manifold3.SeifertIsotopy.LevelFrame

end
