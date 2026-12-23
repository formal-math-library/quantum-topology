/-
Full turns of a band about its core in the framed HOMFLYPT skein.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.OrientedFraming

/-!
# Full turns of a band about its core

A band which makes `k` full right-handed turns in a tube around its core represents `a ^ k` times
the band which stays level in the tube, `a` being the value of one twist of the framing.

## Main definitions

* `SkeinStructure.Meridian.turnStair j`: the angle of `j` turns, all made near the half integers.

## Main results

* `SkeinStructure.Meridian.mk_update_angleStrip`: the value of a band with `k` turns.
-/

noncomputable section

namespace SkeinStructure.Meridian

open Skein Set Homfly
open scoped Manifold ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The angle which gains `j` full turns near every half integer and is a multiple of a full turn
near every integer. -/
def turnStair (j : ℤ) (s : ℝ) : ℝ := j * (2 * π) * twistStair (1 / 8) (s - 1 / 2)

/-- The staircase of turns is smooth. -/
theorem contDiff_turnStair (j : ℤ) : ContDiff ℝ ∞ (turnStair j) :=
  contDiff_const.mul
    ((contDiff_twistStair (by norm_num) (by norm_num)).comp (contDiff_id.sub contDiff_const))

/-- Over a period the staircase gains `j` turns. -/
theorem turnStair_add_one (j : ℤ) (s : ℝ) :
    turnStair j (s + 1) = turnStair j s + j * (2 * π) := by
  rw [turnStair, turnStair, show s + 1 - 1 / 2 = s - 1 / 2 + 1 by ring, twistStair_add_one]
  ring

/-- Near the integer `0` the staircase is a whole number of turns. -/
theorem turnStair_flat (j : ℤ) {s : ℝ} (hs : |s| ≤ 3 * (1 / 20)) :
    Real.cos (turnStair j s) = 1 ∧ Real.sin (turnStair j s) = 0 := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 hs
  obtain ⟨i, hi⟩ : ∃ i : ℤ, twistStair (1 / 8) (s - 1 / 2) = i := by
    refine twistStair_of_one_le ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), one_le_div (by norm_num)]
    rcases lt_or_ge (round (s - 1 / 2)) 0 with h | h
    · have h' : (round (s - 1 / 2) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith [le_abs_self (s - 1 / 2 - round (s - 1 / 2))]
    · have h' : (0 : ℝ) ≤ (round (s - 1 / 2) : ℝ) := by exact_mod_cast h
      linarith [neg_abs_le (s - 1 / 2 - round (s - 1 / 2))]
  rw [turnStair, hi, show (j : ℝ) * (2 * π) * i = ((j * i : ℤ) : ℝ) * (2 * π) by push_cast; ring]
  exact ⟨Real.cos_int_mul_two_pi _, by simpa using Real.sin_add_int_mul_two_pi 0 (j * i)⟩

variable [T2Space M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}
  {n : ℕ} {c : Fin n → ℝ × ℝ → M} {i : Fin n} {π₀ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A band with `k` turns about its core.**  If the tube `π₀` is missed by the bands other than
`c i`, the band of the tube which turns `k` times represents `a ^ k` times the level one. -/
theorem mk_update_angleStrip (hc : IsBandFamily I c)
    (hπ : IsLatticeCover I π₀
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π₀)
    (hdisj : ∀ j, j ≠ i → ∀ s t, |t| ≤ 1 → c j (s, t) ∉ range π₀) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * π)) :
    FramedSkein.mk o (a : R) z δ (Function.update c i fun p => π₀ (StripSurgery.angleStrip θ p))
        (isBandFamily_update_angleStrip hc hπ hdisj hθ hθk) =
      ((a ^ k : Rˣ) : R) • FramedSkein.mk o (a : R) z δ
        (Function.update c i fun p => π₀ (StripSurgery.angleStrip (fun _ => 0) p))
        (isBandFamily_update_angleStrip hc hπ hdisj contDiff_const (k := 0) (by simp)) := by
  set V : ℤ → FramedSkein o (a : R) z δ := fun j =>
    FramedSkein.mk o (a : R) z δ
      (Function.update c i fun p => π₀ (StripSurgery.angleStrip (turnStair j) p))
      (isBandFamily_update_angleStrip hc hπ hdisj (contDiff_turnStair j) (turnStair_add_one j))
  have hiso : ∀ {θ θ' : ℝ → ℝ} {k : ℤ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
      (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * π)) (hθ'k : ∀ s, θ' (s + 1) = θ' s + k * (2 * π)),
      FramedSkein.mk o (a : R) z δ (Function.update c i fun p => π₀ (StripSurgery.angleStrip θ p))
          (isBandFamily_update_angleStrip hc hπ hdisj hθ hθk) =
        FramedSkein.mk o (a : R) z δ
          (Function.update c i fun p => π₀ (StripSurgery.angleStrip θ' p))
          (isBandFamily_update_angleStrip hc hπ hdisj hθ' hθ'k) := fun hθ hθ' hθk hθ'k =>
    FramedSkein.mk_congr o _ z δ
      (Quotient.sound (OrientedFramedLink.isotopic_update_angleStrip hc hπ hdisj hθ hθ' hθk hθ'k))
  have hone : ∀ j, V (j + 1) = (a : R) • V j := fun j => by
    have hl : (0 : ℝ) < 1 / 20 := by norm_num
    have hsum : ContDiff ℝ ∞ fun s => turnStair j s + 2 * π * twistStair (1 / 20) s :=
      (contDiff_turnStair j).add (contDiff_const.mul (contDiff_twistStair hl (by norm_num)))
    have hsumk : ∀ s, turnStair j (s + 1) + 2 * π * twistStair (1 / 20) (s + 1) =
        turnStair j s + 2 * π * twistStair (1 / 20) s + ((j + 1 : ℤ) : ℝ) * (2 * π) := fun s => by
      rw [turnStair_add_one, twistStair_add_one]
      push_cast
      ring
    have htw := hπ.isFramingTwistAt_angleStrip hc ho hdisj (contDiff_turnStair j)
      (turnStair_add_one j) hl (by norm_num) fun s hs => turnStair_flat j hs
    have key := FramedSkein.mk_twist (a := (a : R)) (z := z) (δ := δ)
      (isBandFamily_update_angleStrip hc hπ hdisj (contDiff_turnStair j) (turnStair_add_one j))
      htw.2.1 htw
    simp only [Function.update_idem] at key
    exact (hiso (contDiff_turnStair (j + 1)) hsum (turnStair_add_one _) hsumk).trans key
  have hpow : ∀ j : ℤ, V j = ((a ^ j : Rˣ) : R) • V 0 := fun j => by
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih => rw [hone, ih, smul_smul, zpow_add_one, Units.val_mul, mul_comm]
    | pred j ih =>
      have h := hone (-(j : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      calc V (-(j : ℤ) - 1) = ((a⁻¹ : Rˣ) : R) • ((a : R) • V (-(j : ℤ) - 1)) := by
            rw [smul_smul, Units.inv_mul, one_smul]
        _ = _ := by
            rw [← h, smul_smul, zpow_sub_one, Units.val_mul, mul_comm]
  calc _ = V k := hiso hθ (contDiff_turnStair k) hθk (turnStair_add_one k)
    _ = _ := by
      rw [hpow k]
      exact congrArg _ (hiso (contDiff_turnStair 0) contDiff_const (turnStair_add_one 0) (by simp))

end SkeinStructure.Meridian
