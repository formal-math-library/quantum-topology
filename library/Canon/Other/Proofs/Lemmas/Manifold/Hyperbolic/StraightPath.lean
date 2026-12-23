import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology

/-!
# Straight paths in the upper half-space

The straight Euclidean segment between two points of the upper half-space depends continuously on
its end and is Lipschitz for the hyperbolic distance. A function on an interval that near each
point does not fall to the right and does not rise to the left is larger at the right end.

## Main results

* `Canon.UpperHalfSpace3.exists_dist_segmentPath_le`
-/

noncomputable section

open Set Filter Topology Real

namespace Canon.UpperHalfSpace3

/-- A function that near each point does not fall to the right and does not rise to the left is
larger at the right end of an interval. -/
theorem le_of_locally_monotone {H : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ s ∈ Icc 0 τ, ∀ᶠ s' in 𝓝[Icc 0 τ] s, (s ≤ s' → H s ≤ H s') ∧ (s' ≤ s → H s' ≤ H s)) :
    H 0 ≤ H τ := by
  set S := {s ∈ Icc 0 τ | H 0 ≤ H s}
  have h0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 hτ, le_rfl⟩
  have hbdd : BddAbove S := ⟨τ, fun s hs => hs.1.2⟩
  set s := sSup S
  have hs : s ∈ Icc 0 τ := ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun a ha => ha.1.2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h s hs)
  obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self s hδ)
  have hle := le_csSup hbdd ha
  have hsS : H 0 ≤ H s := ha.2.trans ((hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, ha.1⟩).2 hle)
  rcases hs.2.eq_or_lt with he | he
  · exact he ▸ hsS
  · set b := min τ (s + δ / 2)
    have hb : s < b := lt_min he (by linarith)
    have hbI : b ∈ Icc 0 τ := ⟨hs.1.trans hb.le, min_le_left _ _⟩
    have := (hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right τ (s + δ / 2)], hbI⟩).1 hb.le
    exact absurd (le_csSup hbdd ⟨hbI, hsS.trans this⟩) hb.not_ge

/-- The straight path from a point to another in the upper half-space, constant outside the unit
interval. -/
def segmentPath (x y : UpperHalfSpace3) (s : ℝ) : UpperHalfSpace3 where
  base := (1 - (projIcc 0 1 zero_le_one s : ℝ)) • x.base + (projIcc 0 1 zero_le_one s : ℝ) • y.base
  height := (1 - (projIcc 0 1 zero_le_one s : ℝ)) * x.height +
    (projIcc 0 1 zero_le_one s : ℝ) * y.height
  height_pos := by
    obtain ⟨h0, h1⟩ := (projIcc 0 1 zero_le_one s).2
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using x.height_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) x.height_pos.le)
        (mul_pos h y.height_pos)

theorem continuous_segmentPath (x : UpperHalfSpace3) :
    Continuous fun q : UpperHalfSpace3 × ℝ => segmentPath x q.1 q.2 := by
  refine isInducing_toEuclidean.continuous_iff.2 ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  have hP : Continuous fun q : UpperHalfSpace3 × ℝ => (projIcc 0 1 zero_le_one q.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  have hc : ∀ k : Fin 3, Continuous fun q : UpperHalfSpace3 × ℝ => q.1.toEuclidean k := fun k =>
    (EuclideanSpace.proj k).continuous.comp (continuous_toEuclidean.comp continuous_fst)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [toEuclidean] at h0 h1 h2
  simp at h0 h1 h2
  fin_cases k <;> simp [segmentPath] <;> fun_prop

/-- Straight paths are Lipschitz on the unit interval. -/
theorem exists_dist_segmentPath_le (x y : UpperHalfSpace3) : ∃ L, 0 ≤ L ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      dist (segmentPath x y s) (segmentPath x y s') ≤ L * |s - s'| := by
  set h := min x.height y.height
  have hh : 0 < h := lt_min x.height_pos y.height_pos
  refine ⟨dist x.toEuclidean y.toEuclidean / h, by positivity, fun s hs s' hs' => ?_⟩
  have hlow : ∀ r ∈ Icc (0 : ℝ) 1, h ≤ (segmentPath x y r).height := fun r hr => by
    simp only [segmentPath, projIcc_of_mem zero_le_one hr]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left x.height y.height) (sub_nonneg.2 hr.2),
      mul_le_mul_of_nonneg_left (min_le_right x.height y.height) hr.1]
  have hd := sinh_half_dist (segmentPath x y s) (segmentPath x y s')
  set d := dist (segmentPath x y s) (segmentPath x y s')
  have he : dist (segmentPath x y s).toEuclidean (segmentPath x y s').toEuclidean =
      |s - s'| * dist x.toEuclidean y.toEuclidean := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, sq_dist_toEuclidean,
      sq_dist_toEuclidean]
    simp [segmentPath, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one hs']
    ring
  rw [he] at hd
  have hsq : h ≤ √((segmentPath x y s).height * (segmentPath x y s').height) := by
    rw [Real.le_sqrt hh.le (mul_pos (segmentPath x y s).height_pos
      (segmentPath x y s').height_pos).le]
    nlinarith [hlow s hs, hlow s' hs']
  have hsinh : d / 2 ≤ |s - s'| * dist x.toEuclidean y.toEuclidean / (2 * h) := by
    refine (self_le_sinh_iff.2 (div_nonneg dist_nonneg zero_le_two)).trans (hd.trans_le ?_)
    gcongr
  calc d = 2 * (d / 2) := by ring
    _ ≤ 2 * (|s - s'| * dist x.toEuclidean y.toEuclidean / (2 * h)) := by linarith
    _ = _ := by field_simp

end Canon.UpperHalfSpace3

end
