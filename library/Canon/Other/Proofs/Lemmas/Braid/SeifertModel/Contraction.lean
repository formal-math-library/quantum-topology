import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.HandlePattern

/-!
# Curves of several blocks contracted towards the points of the blocks

Curves beside the round circle come in blocks, each block with a direction in the disc and an arc
of angles about the circle. Each point is in the arc of its block or leans far to the direction of
its block, and none leans far to another. Then the points of the disc can all be moved linearly
towards points in the directions of the blocks.

## Main definitions

* `Canon.leaning`: the component of a point in a direction;
* `Canon.turningCurve`, `Canon.contracted`: the curves and their contraction.

## Main results

* `Canon.exists_direction_gap`;
* `Canon.chartIsotopic_contraction`.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff Real ComplexConjugate

namespace Canon

/-- The component of a point in a direction. -/
def leaning (e w : ℂ) : ℝ := (w * conj e).re

@[simp] theorem leaning_add (e w w' : ℂ) : leaning e (w + w') = leaning e w + leaning e w' := by
  simp [leaning, add_mul]

@[simp] theorem leaning_real_mul (e w : ℂ) (c : ℝ) : leaning e (c * w) = c * leaning e w := by
  simp [leaning, mul_assoc]

theorem leaning_sub (e e' w : ℂ) : leaning (e - e') w = leaning e w - leaning e' w := by
  simp [leaning, mul_sub]

theorem leaning_exp (θ θ' : ℝ) :
    leaning (exp (θ' * I)) (exp (θ * I)) = Real.cos (θ - θ') := by
  rw [leaning, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add,
    show (θ : ℂ) * I + θ' * -I = ((θ - θ' : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]

theorem abs_leaning_le (e w : ℂ) : |leaning e w| ≤ ‖w‖ * ‖e‖ := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_conj]

/-- Angles in the middle third of one of `N` equal sectors lean to its middle further than to
that of any other. -/
theorem exists_direction_gap (N : ℕ) :
    ∃ κ > 0, ∀ i < N, ∀ j < N, i ≠ j → ∀ θ : ℝ,
      |θ - 2 * π * ((i + 1 / 2) / N)| ≤ π / (3 * N) →
        κ ≤ Real.cos (θ - 2 * π * ((i + 1 / 2) / N)) -
          Real.cos (θ - 2 * π * ((j + 1 / 2) / N)) := by
  rcases lt_or_ge N 2 with hN | hN
  · exact ⟨1, one_pos, fun i hi j hj hij => absurd (by omega : i = j) hij⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 5 * π / (3 * N) ≤ π := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have ha : π / (3 * N) < 5 * π / (3 * N) := by
    gcongr; linarith [Real.pi_pos]
  refine ⟨Real.cos (π / (3 * N)) - Real.cos (5 * π / (3 * N)), ?_, fun i hi j hj hij θ hθ => ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hb ha
    linarith
  set d := θ - 2 * π * ((i + 1 / 2) / N) with hd
  have h1 : Real.cos (π / (3 * N)) ≤ Real.cos d := by
    rw [← Real.cos_abs d]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (ha.le.trans hb) hθ
  suffices h2 : Real.cos (θ - 2 * π * ((j + 1 / 2) / N)) ≤ Real.cos (5 * π / (3 * N)) by linarith
  have hstep : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ N → ∀ d' : ℝ, |d'| ≤ π / (3 * N) →
      Real.cos (d' + 2 * π * k / N) ≤ Real.cos (5 * π / (3 * N)) := by
    intro k hk hkN d' hd'
    obtain ⟨hl, hu⟩ := abs_le.1 hd'
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkN' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
    have e1 : 2 * π / N ≤ 2 * π * k / N := by
      rw [div_le_div_iff_of_pos_right (by linarith)]; nlinarith [Real.pi_pos]
    have e2 : 2 * π * k / N ≤ 2 * π - 2 * π / N := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have e3 : 2 * π / N - π / (3 * N) = 5 * π / (3 * N) := by field_simp; ring
    rcases le_or_gt (d' + 2 * π * k / N) π with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h (by linarith)
    · rw [← Real.cos_two_pi_sub (d' + 2 * π * k / N)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    rw [← Real.cos_neg, show -(θ - 2 * π * ((((i + k : ℕ) : ℝ) + 1 / 2) / N)) =
      -d + 2 * π * k / N by rw [hd]; push_cast; ring]
    exact hstep k (by omega) (by omega) (-d) (by rwa [abs_neg])
  · obtain ⟨k, rfl⟩ : ∃ k, i = j + k := ⟨i - j, by omega⟩
    rw [show θ - 2 * π * ((((j : ℕ) : ℝ) + 1 / 2) / N) = d + 2 * π * k / N by
      rw [hd]; push_cast; ring]
    exact hstep k (by omega) (by omega) d hθ

variable {n : ℕ} {ι : Type*} {b : Fin n → ι}

/-- Curves with the angle `φ` about the circle and the point `m` times the turning direction. -/
def turningCurve (φ m : Fin n → ℝ → ℝ) (k : Fin n) (t : ℝ) : ℝ × ℂ :=
  (φ k t, (m k t : ℂ) * exp ((2 * π * t : ℝ) * I))

/-- The curves contracted by `v` towards the points of their blocks. -/
def contracted (b : Fin n → ι) (φ m : Fin n → ℝ → ℝ) (Y : ι → ℂ) (v : ℝ) (k : Fin n) (t : ℝ) :
    ℝ × ℂ :=
  (φ k t, ((1 - v : ℝ) : ℂ) * (turningCurve φ m k t).2 + (v : ℂ) * Y (b k))

/-- The contraction of curves that keep to the arcs or the directions of their blocks. -/
theorem chartIsotopic_contraction {φ m : Fin n → ℝ → ℝ} {Y e : ι → ℂ} {A : ι → Set Circle}
    {κ v₁ : ℝ} (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (hφp : ∀ k, Periodic (φ k) 1)
    (hm : ∀ k, ContDiff ℝ ∞ (m k)) (hmp : ∀ k, Periodic (m k) 1) (hm0 : ∀ k t, 0 < m k t)
    (hm1 : ∀ k t, m k t < 1) (hv₀ : 0 ≤ v₁) (hv₁ : v₁ < 1) (hY : ∀ i, ‖Y i‖ < 1)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hA1 : ∀ i, (1 : Circle) ∉ A i)
    (hYe : ∀ i, 0 < leaning (e i) (Y i))
    (hYgap : ∀ i j, i ≠ j → κ ≤ leaning (e i - e j) (Y i)) (hκ : 0 < κ)
    (hlow : ∀ k t j, j ≠ b k → -κ < leaning (e (b k) - e j) (turningCurve φ m k t).2)
    (hcase : ∀ k t, Circle.exp (π * φ k t) ∈ A (b k) ∨
      0 < leaning (e (b k)) (turningCurve φ m k t).2 ∧
        ∀ j, j ≠ b k → κ ≤ leaning (e (b k) - e j) (turningCurve φ m k t).2)
    (hinj : ∀ k l s t, b k = b l → m k s = m l t → (∃ i : ℤ, t = s + i) →
      Circle.exp (π * φ k s) = Circle.exp (π * φ l t) → k = l) :
    ChartIsotopic (contracted b φ m Y 0) (contracted b φ m Y v₁) := by
  have h01 := chartIsotopic_of_family (fun u k t => contracted b φ m Y (u * v₁) k t)
    (fun k => ?_) fun u hu => ?_
  · simpa using h01
  · have hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => exp ((2 * π * p.2 : ℝ) * I) :=
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp
    exact ((hφ k).comp contDiff_snd).prodMk (((ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_fst.mul contDiff_const))).mul
        ((ofRealCLM.contDiff.comp ((hm k).comp contDiff_snd)).mul hE)).add
      ((ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul contDiff_const))
  set v := u * v₁
  have hv : v ∈ Icc 0 v₁ := ⟨mul_nonneg hu.1 hv₀, mul_le_of_le_one_left hv₀ hu.2⟩
  have hv' : 0 < 1 - v := by linarith [hv.2]
  have hw : ∀ (f : ℂ) k t, leaning f (contracted b φ m Y v k t).2 =
      (1 - v) * leaning f (turningCurve φ m k t).2 + v * leaning f (Y (b k)) := fun f k t => by
    simp [contracted, -ofReal_sub]
  have hpos : ∀ k t, (0 < leaning (e (b k)) (turningCurve φ m k t).2) →
      0 < leaning (e (b k)) (contracted b φ m Y v k t).2 := fun k t h => by
    rw [hw]; nlinarith [hYe (b k), hv.1]
  have hgap : ∀ k l s t, b k ≠ b l → (contracted b φ m Y v k s).2 = (contracted b φ m Y v l t).2 →
      (∀ j, j ≠ b k → κ ≤ leaning (e (b k) - e j) (turningCurve φ m k s).2) → False := by
    intro k l s t hne heq hk
    have h1 : κ ≤ leaning (e (b k) - e (b l)) (contracted b φ m Y v k s).2 := by
      rw [hw]; nlinarith [hk _ hne.symm, hYgap _ _ hne, hv.1]
    have h2 : -κ < leaning (e (b l) - e (b k)) (contracted b φ m Y v l t).2 := by
      rw [hw]; nlinarith [hlow l t _ hne, hYgap _ _ hne.symm, hv.1]
    rw [heq] at h1
    simp only [leaning_sub] at h1 h2
    linarith
  refine ⟨fun k => ?_, fun k t => ?_, fun k t => ⟨?_, fun h => ?_⟩, fun k t h => ?_,
    fun k l s t h1 h2 => ?_⟩
  · exact (hφ k).prodMk ((contDiff_const.mul ((ofRealCLM.contDiff.comp (hm k)).mul
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)).add
        contDiff_const)
  · simp only [contracted, turningCurve, hφp k t, hmp k t, HandleTarget.periodic_exp_two_pi]
  · refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hv', abs_of_nonneg hv.1,
      norm_exp_ofReal_mul_I, mul_one, turningCurve, abs_of_pos (hm0 k t)]
    nlinarith [hm1 k t, (hY (b k)).le, hv.1]
  · rcases hcase k t with hc | ⟨hc, -⟩
    · exact fun e1 => hA1 _ (e1 ▸ hc)
    · have := hpos k t hc
      rw [h, show leaning (e (b k)) 0 = 0 by simp [leaning]] at this
      exact absurd this (lt_irrefl 0)
  · have hP : ContDiff ℝ ∞ (contracted b φ m Y v k) := (hφ k).prodMk
      ((contDiff_const.mul ((ofRealCLM.contDiff.comp (hm k)).mul
        ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)).add
          contDiff_const)
    have hD := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
      (hP.differentiable (by simp) t).hasDerivAt).sub_const ((v : ℂ) * Y (b k))
    have hfun : (fun z : ℝ => (contracted b φ m Y v k z).2 - (v : ℂ) * Y (b k)) =
        fun z : ℝ => (((1 - v) * m k z : ℝ) : ℂ) * exp ((2 * π * z : ℝ) * I) := by
      funext z; simp [contracted, turningCurve, mul_assoc]
    refine HandleTarget.deriv_mul_exp_ne_zero
      (((hm k).differentiable (by simp) t).hasDerivAt.const_mul (1 - v))
      (mul_pos hv' (hm0 k t)).ne' (hfun ▸ hD) (by simp [h])
  · by_cases hb : b k = b l
    · have h3 : ((((1 - v) * m k s : ℝ)) : ℂ) * exp ((2 * π * s : ℝ) * I) =
          (((1 - v) * m l t : ℝ) : ℂ) * exp ((2 * π * t : ℝ) * I) := by
        simp only [contracted, turningCurve, hb, add_left_inj] at h1
        simpa [mul_assoc] using h1
      obtain ⟨e1, hi⟩ := HandleTarget.eq_of_mul_exp_eq (mul_pos hv' (hm0 k s))
        (mul_pos hv' (hm0 l t)) h3
      exact ⟨hinj k l s t hb (mul_left_cancel₀ hv'.ne' e1) hi h2, hi⟩
    · exfalso
      rcases hcase k s with hk | ⟨-, hk⟩
      · rcases hcase l t with hl | ⟨-, hl⟩
        · simp only [contracted] at h2
          exact disjoint_left.1 (hA hb) hk (by rwa [h2])
        · exact hgap l k t s (Ne.symm hb) h1.symm hl
      · exact hgap k l s t hb h1 hk

end Canon

end
