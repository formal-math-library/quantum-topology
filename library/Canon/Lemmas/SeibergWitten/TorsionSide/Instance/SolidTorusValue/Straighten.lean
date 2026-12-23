/-
Every field of a flat cylinder is conjugate to the first field of its flat frame.
-/
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.SolidTorusValue.Model

/-!
# Straightening the fields of a flat cylinder

Sliding along the line moves the part where a field differs from the first field of the flat frame
out of any part of bounded height.  So on such a part the two are conjugate, and composing with a
retraction onto it which keeps the side of the end makes them conjugate everywhere.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.FlatCylinder.exists_conjugating`: the conjugation.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Manifold Module AlgebraicTopology Quaternion

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.FlatCylinder

open Cylinder

/-- A retraction of the line onto a bounded interval which keeps the two outer sides. -/
theorem exists_retraction {a : ℝ} (ha : 1 / 2 ≤ a) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, |t| ≤ a + 1 / 2 → χ t = t) ∧ (∀ t, |χ t| ≤ a + 1) ∧
      (∀ t, a < |t| → a < |χ t|) ∧ ∀ t, a < |t| → heightAngle (χ t) = heightAngle t := by
  set den := (a + 1) ^ 2 - (a + 1 / 2) ^ 2
  have hden : 0 < den := by simp only [den]; nlinarith
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (((a + 1) ^ 2 - t ^ 2) / den)
  set σ : ℝ → ℝ := fun t => 2 * Real.smoothTransition (t + 1 / 2) - 1
  set χ : ℝ → ℝ := fun t => φ t * t + (1 - φ t) * ((a + 1 / 2) * σ t)
  have hφs : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hσs : ContDiff ℝ ∞ σ := (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub contDiff_const
  have hφ0 : ∀ t, a + 1 ≤ |t| → φ t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hden.le)
    nlinarith [sq_abs t, mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ a + 1) ht]
  have hid : ∀ t, |t| ≤ a + 1 / 2 → χ t = t := fun t ht => by
    have h1 : φ t = 1 := by
      refine Real.smoothTransition.one_of_one_le ((one_le_div hden).2 ?_)
      simp only [den]
      nlinarith [sq_abs t, mul_self_le_mul_self (abs_nonneg t) ht]
    simp only [χ, h1]
    ring
  have hout : ∀ t, a + 1 / 2 < |t| → (0 < t ∧ a < χ t ∧ χ t ≤ a + 1) ∨
      (t < 0 ∧ -(a + 1) ≤ χ t ∧ χ t < -a) := fun t ht => by
    have h0 : 0 ≤ φ t := Real.smoothTransition.nonneg _
    have h1 : φ t ≤ 1 := Real.smoothTransition.le_one _
    rcases lt_abs.1 ht with h | h
    · have hσ : σ t = 1 := by
        simp only [σ, Real.smoothTransition.one_of_one_le (show 1 ≤ t + 1 / 2 by linarith)]
        norm_num
      refine Or.inl ⟨by linarith, ?_, ?_⟩ <;> simp only [χ, hσ]
      · nlinarith
      · rcases le_or_gt (a + 1) t with h2 | h2
        · rw [hφ0 t (h2.trans (le_abs_self t))]
          linarith
        · nlinarith
    · have hσ : σ t = -1 := by
        simp only [σ, Real.smoothTransition.zero_of_nonpos (show t + 1 / 2 ≤ 0 by linarith)]
        norm_num
      refine Or.inr ⟨by linarith, ?_, ?_⟩ <;> simp only [χ, hσ]
      · rcases le_or_gt (a + 1) (-t) with h2 | h2
        · rw [hφ0 t (h2.trans (neg_le_abs t))]
          linarith
        · nlinarith
      · nlinarith
  refine ⟨χ, (hφs.mul contDiff_id).add ((contDiff_const.sub hφs).mul (contDiff_const.mul hσs)),
    hid, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases h : |t| ≤ a + 1 / 2
    · rw [hid t h]
      linarith
    · rcases hout t (not_le.1 h) with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases h : |t| ≤ a + 1 / 2
    · rwa [hid t h]
    · rcases hout t (not_le.1 h) with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
      · exact h1.trans_le (le_abs_self _)
      · exact lt_abs.2 (Or.inr (by linarith))
  · by_cases h : |t| ≤ a + 1 / 2
    · rw [hid t h]
    · rcases hout t (not_le.1 h) with ⟨h0, h1, _⟩ | ⟨h0, _, h2⟩
      · rw [(heightAngle_of_le (t := χ t) (by linarith)).1, (heightAngle_of_le (t := t)
          (by rw [abs_of_pos h0] at ht; linarith)).1]
      · rw [(heightAngle_of_le_neg (t := χ t) (by linarith)).1, (heightAngle_of_le_neg (t := t)
          (by rw [abs_of_neg h0] at ht; linarith)).1]

variable {W : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ W.H} {x : Fin n → ℝ}
  (K : W.FlatCylinder b x)

theorem shift_zero (p : W.carrier) : K.shift 0 p = p := by
  obtain ⟨y, rfl⟩ := K.surjective_cover p
  simp [K.shift_cover]

theorem height_shift (t : ℝ) (p : W.carrier) : K.height (K.shift t p) = K.height p + t := by
  obtain ⟨y, rfl⟩ := K.surjective_cover p
  simp [K.shift_cover, K.height_cover]

/-- The direction of the first flat field in the model frame. -/
theorem direction_frame (p : W.carrier) :
    direction K.isModelFrame (K.frame 0) p = turnMatrix (K.angle p) *ᵥ Pi.single 0 1 :=
  (direction_turnedFrame K.isFrame p).trans (turnMatrix_mulVec_single _).symm

/-- **Every field is conjugate to the first field of the flat frame.** -/
theorem exists_conjugating {u : W.Field} (hu : IsEndField K.isModelFrame (K.frame 0) u) :
    ∃ (g : W.carrier → ℍ[ℝ]) (a : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
      (∀ p, normSq (g p) = 1) ∧
      (∀ p, a < |K.height p| → direction K.isModelFrame u p =
        direction K.isModelFrame (K.frame 0) p) ∧
      ∀ p, imQ (direction K.isModelFrame (K.frame 0) p) =
        star (g p) * imQ (direction K.isModelFrame u p) * g p := by
  set nu := direction K.isModelFrame u with hnu
  set nv := direction K.isModelFrame (K.frame 0) with hnv
  obtain ⟨C, hC, hCu⟩ := hu.exists_compact
  obtain ⟨a₁, ha₁⟩ := (hC.image K.contMDiff_height.continuous.abs).bddAbove
  set a := max a₁ (1 / 2)
  have hfar : ∀ p, a < |K.height p| → nu p = nv p := fun p hp => hCu p fun hpC =>
    not_lt.2 ((ha₁ ⟨p, hpC, rfl⟩).trans (le_max_left _ _)) hp
  have ha : 1 / 2 ≤ a := le_max_right _ _
  have hnu' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ nu :=
    contMDiff_direction _ u hu.contMDiff hu.ne_zero
  have hnu1 : ∀ p, nu p ⬝ᵥ nu p = 1 := fun p =>
    dotProduct_direction_self _ u (hu.ne_zero p)
  have hnv1 : ∀ p, nv p ⬝ᵥ nv p = 1 := fun p =>
    dotProduct_direction_self _ _ (K.isEndField_frame.ne_zero p)
  set c := 2 * a + 2
  let N : ℝ → W.carrier → Fin 3 → ℝ := fun s p => turnMatrix (K.angle p) *ᵥ
    ((turnMatrix (K.angle (K.shift (s * c) p)))ᵀ *ᵥ nu (K.shift (s * c) p))
  have hM : Continuous turnMatrix :=
    continuous_matrix fun i j => (contDiff_turnMatrix i j).continuous
  have hN : Continuous fun q : ℝ × W.carrier => N q.1 q.2 := by
    have hs : Continuous fun q : ℝ × W.carrier => K.shift (q.1 * c) q.2 :=
      K.contMDiff_shift.continuous.comp ((continuous_fst.mul continuous_const).prodMk
        continuous_snd)
    have hθ := K.contMDiff_angle.continuous
    exact (hM.comp (hθ.comp continuous_snd)).matrix_mulVec
      ((hM.comp (hθ.comp hs)).matrix_transpose.matrix_mulVec (hnu'.continuous.comp hs))
  have hinv : ∀ t v, turnMatrix t *ᵥ ((turnMatrix t)ᵀ *ᵥ v) = v := fun t v => by
    rw [Matrix.mulVec_mulVec, (turnMatrix_orthogonal t).1, Matrix.one_mulVec]
  have hinv' : ∀ t v, (turnMatrix t)ᵀ *ᵥ (turnMatrix t *ᵥ v) = v := fun t v => by
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (turnMatrix_orthogonal t).1, Matrix.one_mulVec]
  obtain ⟨V, g, hV, hKV, hg, hgV⟩ := exists_conjugating_of_continuousOn
    (K.isCompact_height_le (a + 1)) hN.continuousOn (fun s _ p _ => by
      rw [dotProduct_mulVec_mulVec (mul_eq_one_comm.1 (turnMatrix_orthogonal _).1),
        dotProduct_mulVec_mulVec ((congrArg (· * _) (Matrix.transpose_transpose _)).trans
          (turnMatrix_orthogonal _).1), hnu1])
    hnu' (contMDiffOn_univ.1 K.isParallelRegion.contMDiffOn_direction) hnu1 hnv1
    (fun p _ => by simp only [N, zero_mul, K.shift_zero, hinv])
    (fun p (hp : |K.height p| ≤ a + 1) => by
      have h : a < |K.height (K.shift (1 * c) p)| := by
        rw [K.height_shift, one_mul]
        have := abs_le.1 hp
        exact lt_of_lt_of_le (by simp only [c]; linarith) (le_abs_self _)
      simp only [N, hfar _ h, hnv, K.direction_frame, hinv'])
  obtain ⟨χ, hχ, hχid, hχle, hχlt, hχθ⟩ := exists_retraction ha
  let σ : W.carrier → W.carrier := fun p => K.shift (χ (K.height p) - K.height p) p
  have hσ : ContMDiff (𝓡 3) (𝓡 3) ∞ σ := K.contMDiff_shift.comp
    (((hχ.comp_contMDiff K.contMDiff_height).sub K.contMDiff_height).prodMk contMDiff_id)
  have hσh : ∀ p, K.height (σ p) = χ (K.height p) := fun p => by
    simp only [σ, K.height_shift, add_sub_cancel]
  have hσV : ∀ p, σ p ∈ V := fun p => hKV (by
    show |K.height (σ p)| ≤ a + 1
    rw [hσh]
    exact hχle _)
  refine ⟨g ∘ σ, a, hg.comp_contMDiff hσ hσV, fun p => (hgV _ (hσV p)).1, hfar, fun p => ?_⟩
  rcases le_or_gt |K.height p| a with h | h
  · have e : σ p = p := by
      simp only [σ, hχid _ (by linarith : |K.height p| ≤ a + 1 / 2), sub_self, K.shift_zero]
    show imQ (nv p) = star (g (σ p)) * imQ (nu p) * g (σ p)
    rw [e]
    exact (hgV p (by rw [← e]; exact hσV p)).2
  · have hv : nv (σ p) = nv p := by
      simp only [hnv, K.direction_frame, angle, hσh, hχθ _ h]
    show imQ (nv p) = star (g (σ p)) * imQ (nu p) * g (σ p)
    rw [hfar p h, ← hv]
    conv_rhs => rw [← hfar (σ p) (by rw [hσh]; exact hχlt _ h)]
    exact (hgV _ (hσV p)).2

end SeibergWitten.TorsionSide.TorusManifold.FlatCylinder

end
