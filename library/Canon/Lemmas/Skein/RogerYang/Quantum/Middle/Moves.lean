/-
Isotopies of the standard ball along one coordinate which keep the axis.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Skein.Fibred.CompactLinear
import Canon.Lemmas.Skein.PillarSlide
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Bands
import Canon.Lemmas.Skein.RogerYang.Quantum.Shift

/-!
# Moves in the standard ball

The contents of the ball in the congruence of three strands are carried onto each other by
compactly supported isotopies which keep the axis, composed of cut-off translations along the
coordinates.

## Main definitions and statements

* `Skein.RogerYang.Quantum.Middle.beside`: a factor which is `0` on the axis.
* `Skein.RogerYang.Quantum.Middle.Moves A B`: such an isotopy carries `A` onto `B`.
* `Skein.RogerYang.Quantum.Middle.exists_isBallMotion_shift`: the cut-off translation.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

open PillarSlide (plateau_eq_one plateau_eq_zero)

/-- An isotopy supported in the standard ball which keeps the third axis. -/
structure IsBallMotion (D : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  isCompactIsotopy : Fibred.IsCompactIsotopy D standardBall
  axis_iff : ∀ s p, (D s p 0 = 0 ∧ D s p 1 = 0) ↔ (p 0 = 0 ∧ p 1 = 0)

/-- An isotopy of the standard ball which keeps the axis carries `A` onto `B`. -/
def Moves (A B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ D, IsBallMotion D ∧ D 1 '' A = B

theorem IsBallMotion.comp {D D' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsBallMotion D) (h' : IsBallMotion D') : IsBallMotion fun s => D s ∘ D' s :=
  ⟨by simpa using h.isCompactIsotopy.comp h'.isCompactIsotopy,
    fun s p => (h.axis_iff s (D' s p)).trans (h'.axis_iff s p)⟩

theorem Moves.trans {A B C : Set (EuclideanSpace ℝ (Fin 3))} (h : Moves A B) (h' : Moves B C) :
    Moves A C := by
  obtain ⟨D, hD, rfl⟩ := h
  obtain ⟨D', hD', rfl⟩ := h'
  exact ⟨_, hD'.comp hD, image_comp _ _ _⟩

/-- **A cut-off translation along the `k`-th coordinate.**  It fixes the zeros of `b` and moves a
point to the point with another `k`-th coordinate when `b` is their difference on the segment
between them. -/
theorem exists_isBallMotion_shift {b : EuclideanSpace ℝ (Fin 3) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hsupp : ∀ p, (∃ i, 3 ≤ |p i|) → b p = 0) (k : Fin 3)
    (hax : k ≠ 2 → ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = 0 → p 1 = 0 → b p = 0) :
    ∃ D, IsBallMotion D ∧ (∀ s p, ∀ i, i ≠ k → D s p i = p i) ∧ (∀ s p, b p = 0 → D s p = p) ∧
      ∀ p q : EuclideanSpace ℝ (Fin 3), (∀ i, i ≠ k → q i = p i) →
        (∀ r : EuclideanSpace ℝ (Fin 3), (∀ i, i ≠ k → r i = p i) → r k ∈ uIcc (p k) (q k) →
          b r = q k - p k) → D 1 p = q := by
  have hsb : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  have hsupp' : ∀ p, p ∉ standardBall → b p = 0 := fun p hp => by
    simp only [standardBall, mem_ofPred_eq, not_forall, not_le] at hp
    exact hsupp p (hp.imp fun _ h => h.le)
  obtain ⟨D, hD, hkeep, hfix, hmove⟩ := exists_shift hb hsb hsupp' k
  refine ⟨D, ⟨hD, fun s p => ?_⟩, hkeep, hfix, fun p q hpq hseg => ?_⟩
  · by_cases hk : k = 2
    · rw [hkeep s p 0 (by simp [hk]), hkeep s p 1 (by simp [hk])]
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [show p = D s p from (hD.2.2.1 s).1 (hfix s _ (hax hk _ h.1 h.2)).symm]
        exact h
      · rw [hfix s p (hax hk p h.1 h.2)]
        exact h
  · have hq : p + (q k - p k) • EuclideanSpace.single k (1 : ℝ) = q := by
      ext i
      rcases eq_or_ne i k with rfl | hi
      · simp
      · simp [hi, hpq i hi]
    rw [hmove p (q k - p k) fun τ hτ => hseg _ (fun i hi => by simp [hi]) ?_, hq]
    rcases mem_uIcc.1 hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine mem_uIcc.2 ?_
    · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
    · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩

theorem half_le_smoothTransition {t : ℝ} (h : 1 / 2 ≤ t) :
    1 / 2 ≤ Real.smoothTransition t :=
  Real.smoothTransition_half.ge.trans (Real.smoothTransition.monotone h)

theorem half_le_hill {x : ℝ} (h : |x| ≤ 1 / 2) : 1 / 2 ≤ hill x :=
  half_le_smoothTransition (by nlinarith [sq_abs x, abs_nonneg x])

/-- The rounded corner coordinates of a band are within the ball. -/
theorem abs_turn_sub_le {t : ℝ} (h : t ∈ Icc (-81) 112) :
    |turnIn t / 128 - 1 / 8| ≤ 1 ∧ |turnOut t / 128 - 1 / 8| ≤ 1 := by
  obtain ⟨a, b⟩ := h
  have h1 := turnIn_nonpos t
  have h2 := turnOut_nonneg t
  have h3 := turnOut_add_turnIn t
  have h4 := turnOut_sub_turnIn t
  have h5 := smoothAbs_le t
  constructor <;> rw [abs_le] <;> constructor <;>
    rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

theorem contDiff_coord (k : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

theorem plateau_of_three_le {y : ℝ} (h : 3 ≤ |y|) : plateau y = 0 :=
  plateau_eq_zero (by nlinarith [sq_abs y, abs_nonneg y])

/-- `0` at the axis, `1` near the strands which pass beside it on the south side. -/
def beside (x y : ℝ) : ℝ :=
  1 - hill (8 * x) * Real.smoothTransition (16 * y + 2)

theorem beside_of_le {x y : ℝ} (h : |x| ≤ 1 / 8 → y ≤ -(1 / 8)) : beside x y = 1 := by
  rcases le_or_gt |x| (1 / 8) with hx | hx
  · rw [beside, Real.smoothTransition.zero_of_nonpos (by linarith [h hx]), mul_zero, sub_zero]
  · rw [beside, hill_of_one_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith),
      zero_mul, sub_zero]

@[simp]
theorem beside_zero : beside 0 0 = 0 := by
  simp [beside, hill_zero, Real.smoothTransition.one_of_one_le]

theorem contDiff_beside :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => beside (p 0) (p 1) := by
  exact contDiff_const.sub ((contDiff_hill.comp (contDiff_const.mul (contDiff_coord 0))).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_coord 1)).add contDiff_const)))

theorem abs_le_one_of_mem_uIcc {a b t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : t ∈ uIcc a b) :
    |t| ≤ 1 := by
  have := abs_le.1 ha
  have := abs_le.1 hb
  rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem plateau_of_mem_uIcc {a b t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : t ∈ uIcc a b) :
    plateau t = 1 :=
  plateau_eq_one (by
    have := abs_le_one_of_mem_uIcc ha hb ht
    nlinarith [sq_abs t, abs_nonneg t])

theorem abs_neg_hill_le (x : ℝ) : |-hill x| ≤ 1 := by
  rw [abs_neg, abs_of_nonneg (hill_nonneg x)]
  exact hill_le_one x

end Skein.RogerYang.Quantum.Middle
