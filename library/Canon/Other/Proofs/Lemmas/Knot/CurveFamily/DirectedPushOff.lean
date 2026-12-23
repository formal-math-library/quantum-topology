import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop

/-!
# Push-offs of moving closed curves with a direction

A direction for a closed curve is a field along it in which nearby points of the curve are
separated in proportion to their parameters. Short shifts along a field at right angles to a
direction miss the curve, uniformly along a continuous motion, so the linking number with them
does not change in a motion.

## Main results

* `Canon.exists_forall_ne_of_directed`
* `Canon.exists_forall_loopLinking_eq_of_directed`
-/

noncomputable section

open Set Filter Function
open scoped Topology RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {H v w : ℝ → ℝ → E} {c r : ℝ}

/-- Short shifts along a field at right angles to a direction miss the moving curve. -/
theorem exists_forall_ne_of_directed (hH : Continuous (uncurry H)) (hHp : ∀ u, Periodic (H u) 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, H u s = H u t → ∃ k : ℤ, t = s + k)
    (hc : 0 < c) (hr : 0 < r) (hdir : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t - s| < r →
      c * |t - s| ≤ |⟪v u s, H u t - H u s⟫|)
    (hw : Continuous (uncurry w)) (hwp : ∀ u, Periodic (w u) 1)
    (hperp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ⟪v u t, w u t⟫ = 0)
    (hw0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, w u t ≠ 0) :
    ∃ s₁ > (0 : ℝ), ∀ s ∈ Ioc 0 s₁, ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b,
      H u a ≠ H u b + s • w u b := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hw.continuousOn
  set r' := min r (1 / 2)
  have hr' : 0 < r' := lt_min hr (by norm_num)
  let K : Set (ℝ × ℝ × ℝ) :=
    Icc 0 1 ×ˢ Icc 0 1 ×ˢ (Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {d | r' ≤ |d|})
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)))
  have hH' : Continuous fun p : ℝ × ℝ => H p.1 p.2 := hH
  obtain ⟨m, hm0, hm⟩ := hK.exists_forall_le' (a := 0)
    (f := fun q => ‖H q.1 (q.2.1 + q.2.2) - H q.1 q.2.1‖)
    ((hH'.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 + q.2.2)) (by fun_prop)).sub
      (hH'.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop))).norm.continuousOn
    fun q ⟨hu, _, hd⟩ => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
      obtain ⟨k, hk⟩ := hinj q.1 hu _ _ e.symm
      have h2 : |q.2.2| ≤ 1 / 2 := abs_le.2 hd.1
      have hk1 : |(k : ℝ)| < 1 := by rw [show (k : ℝ) = q.2.2 by linarith]; linarith
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      have h3 : r' ≤ |q.2.2| := hd.2
      simp [hk0] at hk
      simp [hk] at h3
      linarith)
  refine ⟨m / (|M| + 1), div_pos hm0 (by positivity), fun s hs u hu a b e => ?_⟩
  -- move both parameters into one period
  set b' := Int.fract b
  set n := round (a - b) with hn
  set d := a - b - n with hd
  have hd2 : |d| ≤ 1 / 2 := abs_sub_round (a - b)
  have hHa : H u (b' + d) = H u a := by
    rw [show b' + d = a - ((⌊b⌋ + n : ℤ) : ℝ) * 1 by
      push_cast [b', Int.fract, hd]; ring]
    exact (hHp u).sub_int_mul_eq _
  have hHb : H u b' = H u b := by
    rw [show b' = b - (⌊b⌋ : ℝ) * 1 by rw [mul_one]; rfl]
    exact (hHp u).sub_int_mul_eq _
  have hwb : w u b' = w u b := by
    rw [show b' = b - (⌊b⌋ : ℝ) * 1 by rw [mul_one]; rfl]
    exact (hwp u).sub_int_mul_eq _
  have hb : b' ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩
  have e' : H u (b' + d) - H u b' = s • w u b' := by
    rw [hHa, hHb, hwb, e, add_sub_cancel_left]
  rcases lt_or_ge |d| r' with h | h
  · have h1 := hdir u hu b' (b' + d) (by simpa using h.trans_le (min_le_left _ _))
    rw [add_sub_cancel_left, e', real_inner_smul_right, hperp u hu, mul_zero, abs_zero] at h1
    have hd0 : d = 0 := abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right h1 hc)
    rw [hd0, add_zero, sub_self] at e'
    exact hw0 u hu b' ((smul_eq_zero.1 e'.symm).resolve_left hs.1.ne')
  · have h1 := hm (u, b', d) ⟨hu, hb, abs_le.1 hd2, h⟩
    simp only [e', norm_smul, Real.norm_of_nonneg hs.1.le] at h1
    have h2 : ‖w u b'‖ ≤ |M| := (hM (u, b') ⟨hu, hb⟩).trans (le_abs_self M)
    have h3 := (le_div_iff₀ (show (0 : ℝ) < |M| + 1 by positivity)).1 hs.2
    nlinarith [hs.1, mul_le_mul_of_nonneg_left h2 hs.1.le]

/-- The linking number with a short shift at right angles to a direction is constant in a
motion. -/
theorem exists_forall_loopLinking_eq_of_directed (hH : Continuous (uncurry H))
    (hHp : ∀ u, Periodic (H u) 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, H u s = H u t → ∃ k : ℤ, t = s + k)
    (hc : 0 < c) (hr : 0 < r) (hdir : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t - s| < r →
      c * |t - s| ≤ |⟪v u s, H u t - H u s⟫|)
    (hw : Continuous (uncurry w)) (hwp : ∀ u, Periodic (w u) 1)
    (hperp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ⟪v u t, w u t⟫ = 0)
    (hw0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, w u t ≠ 0) :
    ∃ s₁ > (0 : ℝ), ∀ s ∈ Ioc 0 s₁,
      loopLinking (H 0) (fun t => H 0 t + s • w 0 t) =
        loopLinking (H 1) (fun t => H 1 t + s • w 1 t) := by
  obtain ⟨s₁, hs₁, hne⟩ := exists_forall_ne_of_directed hH hHp hinj hc hr hdir hw hwp hperp hw0
  exact ⟨s₁, hs₁, fun s hs => loopLinking_eq_of_homotopy (Γ := H)
    (Δ := fun u t => H u t + s • w u t) hH (hH.add (hw.const_smul s)) hHp
    (fun u t => by simp [hHp u t, hwp u t]) (hne s hs)⟩

end Canon
