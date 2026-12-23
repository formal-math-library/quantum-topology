import Canon.HigherFusion.Ribbon.Tube
import Canon.Lemmas.Bordism.Higher.FlatFamily

/-!
# Surfaces over a profile

A function `h` of one variable, which may depend on parameters, gives the point `u` of `ℝ³` the
times `(u₀ / 2, u₁² + h(u₀), u₂)`.  These are the times of a surface times a line: critical points
of the second time are those of `h`, on the plane `u₁ = 0`.  So all conditions on the cuts are
conditions on `h`.

## Main definitions

* `Supplements.profileTime h`: the times.

## Main results

* `Supplements.isTimeMap_profileTime`: these times are independent at the cuts.
-/

open scoped ContDiff
open HigherBord HigherFusion Set

noncomputable section

namespace Supplements

variable {l : ℕ} {k : Fin 3 → ℕ}

/-- The times `(u₀ / 2, u₁² + h(u₀), u₂)` of the point `u` of `ℝ³`. -/
def profileTime (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) :
    Fin 3 → ℝ :=
  ![q.1 0 / 2, q.1 1 ^ 2 + h (q.1 0, q.2), q.1 2]

variable {h : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- The times are smooth. -/
theorem contDiff_profileTime (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (profileTime h) := by
  refine contDiff_pi.2 fun i => ?_
  have e (j : Fin 3) : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => q.1 j :=
    (contDiff_apply ℝ ℝ j).comp contDiff_fst
  fin_cases i
  · exact (e 0).div_const 2
  · exact ((e 1).pow 2).add (hh.comp ((e 0).prodMk contDiff_snd))
  · exact e 2

/-- The derivative of the times in a direction of `ℝ³`. -/
theorem fderiv_profileTime (hh : ContDiff ℝ ∞ h) (u : Fin 3 → ℝ) (s : Fin (l + 1) → ℝ)
    (v : Fin 3 → ℝ) : fderiv ℝ (profileTime h) (u, s) (v, 0) =
      ![v 0 / 2, 2 * u 1 * v 1 + deriv (fun x => h (x, s)) (u 0) * v 0, v 2] := by
  have hline : HasDerivAt (fun t : ℝ => ((u + t • v, s) : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)))
      (v, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h₁ : HasDerivAt (fun t : ℝ => profileTime h (u + t • v, s))
      (fderiv ℝ (profileTime h) (u, s) (v, 0)) 0 := by
    have h₀ : HasFDerivAt (profileTime h) (fderiv ℝ (profileTime h) (u, s))
        (u + (0 : ℝ) • v, s) := by
      rw [zero_smul, add_zero]
      exact (((contDiff_profileTime hh).differentiable (by simp)) (u, s)).hasFDerivAt
    exact h₀.comp_hasDerivAt (0 : ℝ) hline
  have hx : HasDerivAt (fun x => h (x, s)) (deriv (fun x => h (x, s)) (u 0)) (u 0 + 0 * v 0) := by
    rw [zero_mul, add_zero]
    exact (((hh.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _).hasDerivAt
  have e (j : Fin 3) : HasDerivAt (fun t : ℝ => u j + t * v j) (v j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (u j)
  refine h₁.unique (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (e 0).div_const 2
  · exact (((e 1).pow 2).add (hx.comp (0 : ℝ) (e 0))).congr_deriv (show _ =
      2 * u 1 * v 1 + deriv (fun x => h (x, s)) (u 0) * v 0 by simp)
  · exact e 2

/-- Off the plane `u₁ = 0` all times are independent. -/
theorem exists_fderiv_profileTime (hh : ContDiff ℝ ∞ h) {u : Fin 3 → ℝ} (hu : u 1 ≠ 0)
    (s : Fin (l + 1) → ℝ) (w : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, fderiv ℝ (profileTime h) (u, s) (v, 0) = w := by
  refine ⟨![2 * w 0, (w 1 - deriv (fun x => h (x, s)) (u 0) * (2 * w 0)) / (2 * u 1), w 2], ?_⟩
  rw [fderiv_profileTime hh]
  funext j
  fin_cases j
  · simp
  · simp
    field_simp
    ring
  · simp

/-- Where the profile is regular the last two times are independent. -/
theorem exists_fderiv_profileTime_of_deriv (hh : ContDiff ℝ ∞ h) {u : Fin 3 → ℝ}
    {s : Fin (l + 1) → ℝ} (hu : u 1 ≠ 0 ∨ deriv (fun x => h (x, s)) (u 0) ≠ 0) (w : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, ∀ j : Fin 3, 1 ≤ j → fderiv ℝ (profileTime h) (u, s) (v, 0) j = w j := by
  rcases hu with hu | hu
  · obtain ⟨v, hv⟩ := exists_fderiv_profileTime hh hu s w
    exact ⟨v, fun j _ => congrFun hv j⟩
  · refine ⟨![w 1 / deriv (fun x => h (x, s)) (u 0), 0, w 2], fun j hj => ?_⟩
    rw [fderiv_profileTime hh]
    fin_cases j
    · exact absurd hj (by decide)
    · simp
      field_simp
    · simp

variable {I : ∀ i : Fin 3, IntSimplex (k i) l}

/-- The points with times in the box, by their coordinates. -/
theorem flatTime_profileTime_mem_boxFamily {q : SpacePoint l} :
    flatTime (profileTime h) q ∈ boxFamily I ↔
      q.1 0 / 2 ∈ Ioo ((I 0).a 0 q.2) ((I 0).b (Fin.last _) q.2) ∧
      q.1 1 ^ 2 + h (q.1 0, q.2.1) ∈ Ioo ((I 1).a 0 q.2) ((I 1).b (Fin.last _) q.2) ∧
      q.1 2 ∈ Ioo ((I 2).a 0 q.2) ((I 2).b (Fin.last _) q.2) :=
  Fin.forall_fin_succ.trans (and_congr_right fun _ => Fin.forall_fin_two)

/-- **Times over a profile.** The times of a surface over the profile `h` are independent at the
cuts if, over the box of the first direction, `h` is regular at its values in the cuts of the second
direction, and, over the cuts of the first direction, it takes no values in the box of the
second. -/
theorem isTimeMap_profileTime (hh : ContDiff ℝ ∞ h) {R : ℝ}
    (hI : ∀ i s, -R ≤ (I i).a 0 s ∧ (I i).b (Fin.last _) s ≤ R)
    (hR : ∀ (s : ExtSimplex l) x, x / 2 ∈ Ioo ((I 0).a 0 s) ((I 0).b (Fin.last _) s) →
      -R ≤ h (x, s.1))
    (h₀ : ∀ j (s : ExtSimplex l) x, (I 0).a j s ≤ x / 2 → x / 2 ≤ (I 0).b j s →
      h (x, s.1) ∉ Ioo ((I 1).a 0 s) ((I 1).b (Fin.last _) s))
    (h₁ : ∀ j (s : ExtSimplex l) x, x / 2 ∈ Ioo ((I 0).a 0 s) ((I 0).b (Fin.last _) s) →
      (I 1).a j s ≤ h (x, s.1) → h (x, s.1) ≤ (I 1).b j s → deriv (fun x => h (x, s.1)) x ≠ 0) :
    IsTimeMap I (profileTime h) univ where
  smooth := contDiff_profileTime hh
  isOpen := isOpen_univ
  isClosed _ _ _ := mem_univ _
  bounded := by
    refine isBounded_iff_forall_norm_le.2 ⟨2 * |R| + 2, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨h₂, h₃⟩, ⟨-, h₅⟩, h₆, h₇⟩ := flatTime_profileTime_mem_boxFamily.1 hq.2
    have hR' := hR q.2 (q.1 0) ⟨h₂, h₃⟩
    have i₀ := hI 0 q.2
    have i₁ := hI 1 q.2
    have i₂ := hI 2 q.2
    have hle := le_abs_self R
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    · refine abs_le_of_sq_le_sq ?_ (by positivity)
      change q.1 1 ^ 2 ≤ _
      nlinarith [abs_nonneg R]
    · exact abs_le.2 ⟨by simp; linarith [abs_nonneg R], by simp; linarith [abs_nonneg R]⟩
  cut i j q hq ha hb w := by
    obtain ⟨h₂, h₃, -⟩ := flatTime_profileTime_mem_boxFamily.1 hq.2
    match i with
    | 0 =>
      have hy : q.1 1 ≠ 0 := fun hy => h₀ j q.2 (q.1 0) ha hb (by simpa [hy] using h₃)
      obtain ⟨v, hv⟩ := exists_fderiv_profileTime hh hy q.2.1 w
      exact ⟨v, fun j _ => congrFun hv j⟩
    | 1 =>
      refine exists_fderiv_profileTime_of_deriv hh (or_iff_not_imp_left.2 fun hy => ?_) w
      rw [not_not] at hy
      exact h₁ j q.2 (q.1 0) h₂ (by simpa [profileTime, hy] using ha)
        (by simpa [profileTime, hy] using hb)
    | 2 =>
      refine ⟨![0, 0, w 2], fun j' hj => ?_⟩
      rw [fderiv_profileTime hh]
      match j' with
      | 0 => exact absurd hj (by decide)
      | 1 => exact absurd hj (by decide)
      | 2 => rfl

end Supplements
