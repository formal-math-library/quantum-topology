/-
Scaled velocities of a collapsed pair over feet, heights and width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RestFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.ScaledPair
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalTame

/-!
# Scaled velocities at a collapsed pair

A velocity which respects the scales scales the two heights, the separation and the width of a
pair by one factor up to their sum.  So where the two points move together along the seam on the
stratum, the scaled velocities are, over feet, heights and width, tame for the pair, and tame at
the diagonal where the heights are within fifteen widths.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.feetHeights`: feet, heights and width of two points.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsSeamTame.exists_pairScaling`
* `QuantisationTheory.BVBFV.ClusterLimit.norm_feetHeights_radiusScale_le`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_tame_feetHeights`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set BVBFV
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **One factor for two heights, a separation and the width**: a tame velocity scales them by it
up to their sum. -/
theorem IsSeamTame.exists_pairScaling {H : J → Z →L[ℝ] ℝ}
    {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {C h : ℝ} {z : Z} {v : Z × ℝ}
    (hv : IsSeamTame H D C z h v) (hh : 0 ≤ h) (j j' : J) (a : K) :
    let m := h + |H j z| + |H j' z| + coordinateNorm (D a z)
    ∃ lam : ℝ, |lam| * √m ≤ 2 * √|C| ∧ |v.2 - lam * h| ≤ |C| * m ∧
      |H j v.1 - lam * H j z| ≤ |C| * m ∧ |H j' v.1 - lam * H j' z| ≤ |C| * m ∧
      coordinateNorm (D a v.1 - lam • D a z) ≤ |C| * m := by
  intro m
  obtain ⟨-, -, σ, lam, hlam, -, hsq, hlow, hhigh, hH, hD⟩ := hv
  have hcn : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ coordinateNorm x := fun x => norm_nonneg _
  have hcn0 : coordinateNorm (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by simp [coordinateNorm]
  have hm : 0 ≤ m := by have := hcn (D a z); positivity
  by_cases hall : h ≤ σ ∧ |H j z| ≤ σ ∧ |H j' z| ≤ σ ∧ coordinateNorm (D a z) ≤ σ
  · obtain ⟨h1, h2, h3, h4⟩ := hall
    refine ⟨lam, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg hlam, ← Real.sqrt_sq hlam, ← Real.sqrt_mul (sq_nonneg lam),
        show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have : m ≤ 4 * σ := by linarith
      nlinarith [le_abs_self C, sq_nonneg lam]
    · rw [hlow h1, sub_self, abs_zero]; positivity
    · rw [(hH j).1 h2, sub_self, abs_zero]; positivity
    · rw [(hH j').1 h3, sub_self, abs_zero]; positivity
    · rw [(hD a).1 h4, sub_self, hcn0]; positivity
  have hle : lam * σ ≤ |C| * m := by
    have key : ∀ x, 0 ≤ x → x ≤ m → lam * σ ≤ C * x → lam * σ ≤ |C| * m := fun x hx hxm h =>
      h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hx).trans
        (mul_le_mul_of_nonneg_left hxm (abs_nonneg C)))
    simp only [not_and_or, not_le] at hall
    have h2 := abs_nonneg (H j z)
    have h3 := abs_nonneg (H j' z)
    have h4 := hcn (D a z)
    rcases hall with h1 | h1 | h1 | h1
    · exact key h hh (by linarith) (hhigh h1).2
    · exact key _ h2 (by linarith) ((hH j).2 h1).2
    · exact key _ h3 (by linarith) ((hH j').2 h1).2
    · exact key _ h4 (by linarith) ((hD a).2 h1).2
  have hone : ∀ x y : ℝ, 0 ≤ x → x ≤ m → (x ≤ σ → y ≤ lam * x) → (σ < x → y ≤ C * x) →
      y ≤ |C| * m := fun x y hx hxm h1 h2 => by
    rcases le_or_gt x σ with hxσ | hxσ
    · exact (h1 hxσ).trans ((mul_le_mul_of_nonneg_left hxσ hlam).trans hle)
    · exact (h2 hxσ).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hx).trans
        (mul_le_mul_of_nonneg_left hxm (abs_nonneg C)))
  have hmul : ∀ x : ℝ, |lam * x| = lam * |x| := fun x => by rw [abs_mul, abs_of_nonneg hlam]
  have h2 := abs_nonneg (H j z)
  have h3 := abs_nonneg (H j' z)
  have h4 := hcn (D a z)
  refine ⟨0, by simp, ?_, ?_, ?_, ?_⟩
  · rw [zero_mul, sub_zero]
    exact hone h _ hh (by linarith) (fun hx => (by rw [hlow hx, hmul, abs_of_nonneg hh]))
      fun hx => (hhigh hx).1
  · rw [zero_mul, sub_zero]
    exact hone _ _ h2 (by linarith) (fun hx => (by rw [(hH j).1 hx, hmul]))
      fun hx => ((hH j).2 hx).1
  · rw [zero_mul, sub_zero]
    exact hone _ _ h3 (by linarith) (fun hx => (by rw [(hH j').1 hx, hmul]))
      fun hx => ((hH j').2 hx).1
  · rw [zero_smul, sub_zero]
    exact hone _ _ h4 (by linarith)
      (fun hx => (by rw [(hD a).1 hx, coordinateNorm_smul, abs_of_nonneg hlam]))
      fun hx => ((hD a).2 hx).1

variable (n) in
/-- The feet, heights and width of two points. -/
def feetHeights (pu pv : Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    Z × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × ℝ × ℝ) :=
  (((horizontal.comp pu).prod (horizontal.comp pv)).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
    ((((coordsHeight n).comp pu).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
      ((((coordsHeight n).comp pv).comp (ContinuousLinearMap.fst ℝ Z ℝ)).prod
        (ContinuousLinearMap.snd ℝ Z ℝ)))

/-- Its value. -/
theorem feetHeights_apply (pu pv : Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) (x : Z × ℝ) :
    feetHeights n pu pv x = ((horizontal (pu x.1), horizontal (pv x.1)),
      (coordsHeight n (pu x.1), coordsHeight n (pv x.1), x.2)) :=
  rfl

/-- **A scaled pair is of the order of the radius**: where the two points move together along the
seam on the kernel of `R`. -/
theorem norm_feetHeights_radiusScale_le {R : Z →L[ℝ] Z}
    {pu pv : Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))} (heq : ∀ w, pu (w - R w) = pv (w - R w))
    (hseam : ∀ w, coordsHeight n (pv (w - R w)) = 0) {w : Z} {σ r : ℝ} (hw : ‖R w‖ ≤ 1)
    (hσ : σ ∈ Ioc (0 : ℝ) 1) (hr : 0 ≤ r) :
    let x := feetHeights n pu pv (radiusScale R r w, r * σ)
    ‖x.1.1 - x.1.2‖ + ‖x.2‖ ≤ r * (3 * ‖feetHeights n pu pv‖) := by
  intro x
  set y := feetHeights n pu pv (R w, σ)
  have hy : ‖y‖ ≤ ‖feetHeights n pu pv‖ :=
    ((feetHeights n pu pv).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (norm_prod_le_iff.2 ⟨hw, by rw [Real.norm_eq_abs, abs_of_pos hσ.1]; exact hσ.2⟩))
  have hx : x = feetHeights n pu pv (w - R w, 0) + r • y := by
    rw [← map_smul, ← map_add]
    exact congrArg (feetHeights n pu pv) (Prod.ext (radiusScale_apply R r w) (zero_add _).symm)
  rw [hx, feetHeights_apply, heq, hseam]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_sub_add_left_eq_sub,
    Prod.mk_zero_zero, zero_add, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hr
  linarith [norm_sub_le y.1.1 y.1.2, norm_fst_le y.1, norm_snd_le y.1, norm_fst_le y,
    norm_snd_le y]

/-- **Scaled velocities at a collapsed pair are tame**: where the two points move together along
the seam on the kernel of `R`, they are tame for the pair, and tame at the diagonal where both
heights are within fifteen widths. -/
theorem exists_tame_feetHeights {H : J → Z →L[ℝ] ℝ}
    {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))} {R : Z →L[ℝ] Z}
    {pu pv : Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))} {j j' : J} {a : K}
    (hj : H j = (coordsHeight n).comp pu) (hj' : H j' = (coordsHeight n).comp pv)
    (ha : D a = pu - pv) (heq : ∀ w, pu (w - R w) = pv (w - R w))
    (hseam : ∀ w, coordsHeight n (pv (w - R w)) = 0) {q : ℕ} (C : ℝ) :
    ∃ C', 15 ≤ C' ∧ ∀ (w : Z) (σ : ℝ), σ ∈ Ioc (0 : ℝ) 1 → ∀ u : Fin q → Z × ℝ,
      (∀ i, IsSeamTame H D C w σ (u i)) → ∀ r ∈ Ioc (0 : ℝ) 1,
        IsPairTame C' (feetHeights n pu pv (radiusScale R r w, r * σ)).1
            (feetHeights n pu pv (radiusScale R r w, r * σ)).2
            (fun i => feetHeights n pu pv (scaleVelocity R r (u i))) ∧
          (|coordsHeight n (pu (radiusScale R r w))| ≤ 15 * (r * σ) →
            |coordsHeight n (pv (radiusScale R r w))| ≤ 15 * (r * σ) →
              IsDiagonalTame C' (feetHeights n pu pv (radiusScale R r w, r * σ)).1
                (feetHeights n pu pv (radiusScale R r w, r * σ)).2
                fun i => feetHeights n pu pv (scaleVelocity R r (u i))) := by
  obtain ⟨L, hL, hLn⟩ := exists_norm_le_coordinateNorm (n := n + 1)
  obtain ⟨A₀, hA₀, hsqrt⟩ := IsSeamTame.exists_sqrt_bound (H := H) (D := D) (C := C) (B := 15)
  set M := ‖feetHeights n pu pv‖ * ((1 + 2 * ‖R‖) * |C| + |C|)
  set K₁ := 2 * √|C| * √(L + 1)
  set K₂ := 65 * L * |C|
  set K₃ := (A₀ + 2 * √|C|) * √15
  refine ⟨15 + M + K₁ + K₂ + K₃, ?_, fun w σ hσ u hu r hr => ?_⟩
  · have : 0 ≤ K₂ := mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hL)) (abs_nonneg C)
    linarith [show 0 ≤ M + K₁ + K₃ by positivity]
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hL
  have hM0 : 0 ≤ M := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (mul_nonneg (by norm_num) hL0) (abs_nonneg C)
  have hK₃0 : 0 ≤ K₃ := by positivity
  -- the parts which vanish on the kernel of `R` scale with the radius
  have hscale : ∀ x, coordsHeight n (pu (radiusScale R r x)) = r * coordsHeight n (pu x) ∧
      coordsHeight n (pv (radiusScale R r x)) = r * coordsHeight n (pv x) ∧
      horizontal (pu (radiusScale R r x)) - horizontal (pv (radiusScale R r x)) =
        r • horizontal (pu x - pv x) := fun x => by
    have h1 := heq x
    have h2 := hseam x
    have h3 : coordsHeight n (pu (x - R x)) = 0 := by rw [h1]; exact h2
    rw [map_sub, map_sub, sub_eq_zero] at h2 h3
    rw [map_sub, map_sub, sub_eq_iff_eq_add] at h1
    simp only [radiusScale_apply, map_add, map_sub, map_smul, smul_eq_mul]
    refine ⟨by rw [h3, sub_self, zero_add], by rw [h2, sub_self, zero_add], ?_⟩
    rw [h1]
    simp only [map_add, map_sub]
    module
  have hsmall : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      coordinateNorm x ≤ |coordsHeight n x| + ‖horizontal x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_trans (by simpa using PiLp.norm_apply_le (horizontal x) i)
        (le_add_of_nonneg_left (abs_nonneg _))
  set δ := horizontal (pu w - pv w) with hδ
  set x₁ := coordsHeight n (pu w)
  set x₂ := coordsHeight n (pv w)
  set v := (feetHeights n pu pv (radiusScale R r w, r * σ)).1
  have hv : v.1 - v.2 = r • δ := (hscale w).2.2
  have hh : (feetHeights n pu pv (radiusScale R r w, r * σ)).2 = r • (x₁, x₂, σ) := by
    rw [feetHeights_apply, Prod.smul_mk, Prod.smul_mk, (hscale w).1, (hscale w).2.1]
    rfl
  set u' := fun i => feetHeights n pu pv (scaleVelocity R r (u i))
  have hu2 : ∀ i lam, (u' i).2 - lam • (feetHeights n pu pv (radiusScale R r w, r * σ)).2 =
      r • (coordsHeight n (pu (u i).1) - lam * x₁, coordsHeight n (pv (u i).1) - lam * x₂,
        (u i).2 - lam * σ) := fun i lam => by
    show (feetHeights n pu pv (radiusScale R r (u i).1, r * (u i).2)).2 - _ = _
    rw [hh, feetHeights_apply, (hscale _).1, (hscale _).2.1]
    simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have hu1 : ∀ i lam, (u' i).1.1 - (u' i).1.2 - lam • (v.1 - v.2) =
      r • horizontal (pu (u i).1 - pv (u i).1 - lam • (pu w - pv w)) := fun i lam => by
    show horizontal (pu (radiusScale R r (u i).1)) - horizontal (pv (radiusScale R r (u i).1))
      - _ = _
    rw [hv, (hscale _).2.2, hδ, map_sub horizontal (pu (u i).1 - pv (u i).1), map_smul]
    module
  set m := σ + |x₁| + |x₂| + coordinateNorm (pu w - pv w) with hm_def
  have hcn0 : 0 ≤ coordinateNorm (pu w - pv w) := norm_nonneg _
  have hm0 : 0 ≤ m := by have := hσ.1; positivity
  have hδm : ‖δ‖ ≤ L * m :=
    ((norm_horizontal_le _).trans (hLn _)).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x₁, abs_nonneg x₂, hσ.1]) hL0)
  have hsize : ∀ y : ℝ, y ≤ m → ‖δ‖ + y ≤ (L + 1) * m := fun y hy => by
    rw [add_one_mul]; exact add_le_add hδm hy
  have hnorm : ‖((x₁, x₂, σ) : ℝ × ℝ × ℝ)‖ ≤ m ∧ |x₁| ≤ ‖((x₁, x₂, σ) : ℝ × ℝ × ℝ)‖ ∧
      |x₂| ≤ ‖((x₁, x₂, σ) : ℝ × ℝ × ℝ)‖ ∧ σ ≤ ‖((x₁, x₂, σ) : ℝ × ℝ × ℝ)‖ := by
    refine ⟨norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩, norm_fst_le (x₁, x₂, σ),
      (norm_fst_le (x₂, σ)).trans (norm_snd_le (x₁, x₂, σ)),
      (le_abs_self σ).trans ((norm_snd_le (x₂, σ)).trans (norm_snd_le (x₁, x₂, σ)))⟩ <;>
    · simp only [Real.norm_eq_abs, abs_of_pos hσ.1]
      linarith [abs_nonneg x₁, abs_nonneg x₂, hσ.1]
  have hmle : m ≤ ‖δ‖ + 5 * ‖((x₁, x₂, σ) : ℝ × ℝ × ℝ)‖ := by
    have h1 := hsmall (pu w - pv w)
    rw [map_sub] at h1
    linarith [abs_sub x₁ x₂, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2]
  have hscaled : ∀ i, ∃ lam, |lam| * √m ≤ 2 * √|C| ∧
      ‖horizontal (pu (u i).1 - pv (u i).1 - lam • (pu w - pv w))‖ ≤ L * (|C| * m) ∧
      ‖((coordsHeight n (pu (u i).1) - lam * x₁, coordsHeight n (pv (u i).1) - lam * x₂,
        (u i).2 - lam * σ) : ℝ × ℝ × ℝ)‖ ≤ |C| * m := fun i => by
    obtain ⟨lam, h1, h2, h3, h4, h5⟩ := (hu i).exists_pairScaling hσ.1.le j j' a
    simp only [hj, hj', ha, sub_apply, ContinuousLinearMap.comp_apply] at h1 h2 h3 h4 h5
    exact ⟨lam, h1, (norm_horizontal_le _).trans ((hLn _).trans
      (mul_le_mul_of_nonneg_left h5 hL0)), norm_prod_le_iff.2 ⟨h3, norm_prod_le_iff.2 ⟨h4, h2⟩⟩⟩
  have hvel : ∀ i, ‖(u' i).1‖ ≤ M := fun i => by
    refine (norm_fst_le (u' i)).trans (((feetHeights n pu pv).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 ⟨?_, ?_⟩) (norm_nonneg _)))
    · exact (norm_radiusScale_le ⟨hr.1.le, hr.2⟩ ((hu i).1.trans (le_abs_self C))).trans
        (le_add_of_nonneg_right (abs_nonneg C))
    · show ‖r * (u i).2‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) hr.2).trans
        ((hu i).2.1.trans (le_abs_self C))).trans (le_add_of_nonneg_left (by positivity))
  have hfactor : ∀ {lam y : ℝ}, |lam| * √m ≤ 2 * √|C| → y ≤ (L + 1) * m →
      |lam| * √(r * y) ≤ K₁ := fun {lam y} h1 h2 => by
    calc |lam| * √(r * y) ≤ |lam| * (√(L + 1) * √m) := by
          rw [← Real.sqrt_mul (by linarith)]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
          exact (mul_le_mul_of_nonneg_left h2 hr.1.le).trans
            (mul_le_of_le_one_left (by positivity) hr.2)
      _ = |lam| * √m * √(L + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hbound : ∀ {x y : ℝ}, 0 ≤ y → m ≤ 61 * y → x ≤ L * (|C| * m) →
      r * x ≤ (15 + M + K₁ + K₂ + K₃) * (r * y) := fun {x y} hy h1 h2 => by
    calc r * x ≤ r * (L * (|C| * (61 * y))) := mul_le_mul_of_nonneg_left (h2.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg C)) hL0)) hr.1.le
      _ = 61 * L * |C| * (r * y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have : 0 ≤ L * |C| := by positivity
          simp only [K₂]; linarith) (mul_nonneg hr.1.le hy)
  have hCm : |C| * m ≤ L * (|C| * m) := le_mul_of_one_le_left (by positivity) hL
  have hn : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E), ‖r • x‖ = r * ‖x‖ :=
    fun x => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
  refine ⟨fun i => ?_, fun hw₁ hw₂ i => ?_⟩
  · obtain ⟨lam, h1, h2, h3⟩ := hscaled i
    refine ⟨(hvel i).trans (by linarith), lam, ?_, ?_, ?_⟩
    · rw [hv, hh, hn, hn, ← mul_add]
      exact (hfactor h1 (hsize _ hnorm.1)).trans (by linarith)
    · rw [hu1, hv, hh, hn, hn, hn, ← mul_add]
      exact hbound (by positivity) (hmle.trans (by
        linarith [norm_nonneg δ, norm_nonneg ((x₁, x₂, σ) : ℝ × ℝ × ℝ)])) h2
    · rw [hu2, hv, hh, hn, hn, hn, ← mul_add]
      exact hbound (by positivity) (hmle.trans (by
        linarith [norm_nonneg δ, norm_nonneg ((x₁, x₂, σ) : ℝ × ℝ × ℝ)])) (h3.trans hCm)
  rw [(hscale w).1, abs_mul, abs_of_pos hr.1, mul_left_comm,
    mul_le_mul_iff_right₀ hr.1] at hw₁
  rw [(hscale w).2.1, abs_mul, abs_of_pos hr.1, mul_left_comm,
    mul_le_mul_iff_right₀ hr.1] at hw₂
  obtain ⟨lam, h1, h2, h3⟩ := hscaled i
  have hscaleW : windowScale v (r * σ) = r * (‖δ‖ + σ) := by
    rw [windowScale, hv, hn, mul_add]
  have hy0 : 0 ≤ ‖δ‖ + σ := add_nonneg (norm_nonneg δ) hσ.1.le
  have hm61 : m ≤ 61 * (‖δ‖ + σ) := by
    have h1 := hsmall (pu w - pv w)
    rw [map_sub] at h1
    linarith [abs_sub x₁ x₂, norm_nonneg δ, hσ.1]
  refine ⟨(hvel i).trans (by linarith), lam, ?_, ?_, ?_⟩
  · rw [hh]
    show |lam| * √(windowScale v (r * σ)) ≤ _
    rw [hscaleW]
    exact (hfactor h1 (hsize σ (by linarith [abs_nonneg x₁, abs_nonneg x₂]))).trans (by linarith)
  · rw [hu1, hh, hn]
    show _ ≤ _ * windowScale v (r * σ)
    rw [hscaleW]
    exact hbound hy0 hm61 h2
  · rw [hu2, hn]
    show _ ≤ _ * heightOrder v (feetHeights n pu pv (radiusScale R r w, r * σ)).2.2.2
    rw [hh]
    show _ ≤ _ * heightOrder v (r * σ)
    rw [heightOrder, mul_min_of_nonneg _ _ (by positivity), hscaleW]
    refine le_min (hbound hy0 hm61 (h3.trans hCm)) ?_
    -- the heights and the width move at most like the square root of the width
    have hlam : ∀ x, 0 ≤ x → x ≤ m → |lam| * x ≤ 2 * √|C| * √x := fun x hx hxm => by
      calc |lam| * x = |lam| * √x * √x := by rw [mul_assoc, Real.mul_self_sqrt hx]
        _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hxm) (abs_nonneg _)).trans h1) (Real.sqrt_nonneg _)
    have hpart : ∀ {x : ℝ} (y : ℝ), |x| ≤ m → |x| ≤ 15 * σ → |y| ≤ A₀ * √|x| →
        |y - lam * x| ≤ K₃ * √σ := fun {x} y hxm hx hy => by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add hy (hlam _ (abs_nonneg x) hxm)).trans ?_
      rw [← add_mul, show K₃ * √σ = (A₀ + 2 * √|C|) * (√15 * √σ) by simp only [K₃]; ring,
        ← Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (by positivity)
    obtain ⟨hsσ, hsH⟩ := hsqrt w σ (u i) (hu i) hσ.1.le (hσ.2.trans (by norm_num))
    have e1 := hsH j
    have e2 := hsH j'
    simp only [hj, hj', ContinuousLinearMap.comp_apply] at e1 e2
    have hbd : ‖((coordsHeight n (pu (u i).1) - lam * x₁, coordsHeight n (pv (u i).1) - lam * x₂,
        (u i).2 - lam * σ) : ℝ × ℝ × ℝ)‖ ≤ K₃ * √σ := by
      refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩ <;> rw [Real.norm_eq_abs]
      · exact hpart _ (by linarith [abs_nonneg x₂, hσ.1]) hw₁
          (e1 (hw₁.trans (by linarith [hσ.2])))
      · exact hpart _ (by linarith [abs_nonneg x₁, hσ.1]) hw₂
          (e2 (hw₂.trans (by linarith [hσ.2])))
      · refine hpart _ ?_ ?_ ?_ <;> rw [abs_of_pos hσ.1] <;>
          [linarith [abs_nonneg x₁, abs_nonneg x₂]; linarith [hσ.1]; exact hsσ]
    calc r * _ ≤ r * (K₃ * √σ) := mul_le_mul_of_nonneg_left hbd hr.1.le
      _ = K₃ * (r * √σ) := by ring
      _ ≤ K₃ * √(r * σ) := by
          rw [Real.sqrt_mul hr.1.le]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.le_sqrt_of_sq_le (by nlinarith [hr.1, hr.2])) (Real.sqrt_nonneg _)) hK₃0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end QuantisationTheory.BVBFV.ClusterLimit

end
