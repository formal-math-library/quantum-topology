import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Revolution

/-!
# The profiles of the cap and of the sphere

The paraboloid `x² + y² = 2t - 1` born at time `1/2` and the round sphere of radius `1/4` about
the point at the origin at time `1/2`, with their coordinates.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Revolution

/-- The squared radius of the cap at time `t`. -/
def capRadiusSq (t : ℝ) : ℝ := 2 * t - 1

/-- The squared radius of the sphere at time `t`. -/
def sphereRadiusSq (t : ℝ) : ℝ := 1 / 16 - (t - 1 / 2) ^ 2

theorem contDiff_capRadiusSq : ContDiff ℝ ∞ capRadiusSq := by unfold capRadiusSq; fun_prop

theorem contDiff_sphereRadiusSq : ContDiff ℝ ∞ sphereRadiusSq := by unfold sphereRadiusSq; fun_prop

theorem deriv_capRadiusSq (t : ℝ) : deriv capRadiusSq t = 2 :=
  (((hasDerivAt_id t).const_mul 2).sub_const 1).deriv.trans (mul_one 2)

theorem deriv_sphereRadiusSq (t : ℝ) : deriv sphereRadiusSq t = -(2 * (t - 1 / 2)) :=
  ((((hasDerivAt_id t).sub_const (1 / 2)).pow 2).const_sub (1 / 16)).deriv.trans (by simp)

/-- The radius squared is never negative on a surface. -/
theorem radiusSq_nonneg {w : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ surface w) : 0 ≤ w p.2 := hp.2.2 ▸ by positivity

/-- The cap has coordinates as a cobordism needs. -/
theorem exists_chart_cap {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ surface capRadiusSq) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ surface capRadiusSq ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  rcases (radiusSq_nonneg hp).lt_or_eq with h | h
  · exact exists_chart_rim contDiff_capRadiusSq hp h
  · refine exists_chart_axis contDiff_capRadiusSq hp h.symm (J := Ioo 0 1)
      (T := Ioo (-1) 1) (g := fun v => (v + 1) / 2) isOpen_Ioo subset_rfl isOpen_Ioo ?_ ?_ ?_
      ?_ (ContDiff.contDiffOn (by fun_prop)) ?_
    · intro t ht
      simp only [capRadiusSq, mem_Ioo] at ht ⊢
      constructor <;> linarith
    · intro v hv
      simp only [mem_Ioo] at hv ⊢
      constructor <;> linarith
    · intro t _
      simp [capRadiusSq]
    · intro v _
      simp [capRadiusSq]
      ring
    · simp only [capRadiusSq] at h
      simp only [mem_Ioo]
      constructor <;> linarith

/-- The derivative of the squared radius of the sphere does not vanish on the axis. -/
theorem deriv_sphereRadiusSq_ne_zero {t : ℝ} (h : sphereRadiusSq t = 0) :
    deriv sphereRadiusSq t ≠ 0 := by
  rw [deriv_sphereRadiusSq]
  intro h0
  simp only [sphereRadiusSq] at h
  nlinarith

/-- The sphere has coordinates as a cobordism needs. -/
theorem exists_chart_sphere {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ surface sphereRadiusSq) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ surface sphereRadiusSq ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  rcases (radiusSq_nonneg hp).lt_or_eq with h | h
  · exact exists_chart_rim contDiff_sphereRadiusSq hp h
  obtain ⟨h0, h1⟩ := hp.2.1
  have h' : (p.2 - 1 / 2) ^ 2 = 1 / 16 := by simp only [sphereRadiusSq] at h; linarith
  have hne : p.2 - 1 / 2 ≠ 0 := fun e => by norm_num [e] at h'
  have hT : ∀ v ∈ Ioo (-3 / 16 : ℝ) (1 / 16), 0 < Real.sqrt (1 / 16 - v) ∧
      Real.sqrt (1 / 16 - v) < 1 / 2 := fun v hv =>
    ⟨Real.sqrt_pos.2 (by linarith [hv.2]), (Real.sqrt_lt' (by norm_num)).2
      (by linarith [hv.1])⟩
  have hg : ContDiffOn ℝ ∞ (fun v : ℝ => Real.sqrt (1 / 16 - v)) (Ioo (-3 / 16) (1 / 16)) :=
    ContDiffOn.sqrt (ContDiff.contDiffOn (by fun_prop)) fun v hv => by linarith [hv.2]
  rcases hne.lt_or_gt with hlt | hgt
  · refine exists_chart_axis contDiff_sphereRadiusSq hp h.symm (J := Ioo 0 (1 / 2))
      (T := Ioo (-3 / 16) (1 / 16)) (g := fun v => 1 / 2 - Real.sqrt (1 / 16 - v)) isOpen_Ioo
      (Ioo_subset_Ioo le_rfl (by norm_num)) isOpen_Ioo ?_ ?_ ?_ ?_ (contDiffOn_const.sub hg) ?_
    · intro t ht
      simp only [sphereRadiusSq, mem_Ioo] at ht ⊢
      constructor <;> nlinarith
    · intro v hv
      obtain ⟨a, b⟩ := hT v hv
      exact ⟨by linarith, by linarith⟩
    · intro t ht
      simp only [sphereRadiusSq, sub_sub_cancel]
      rw [Real.sqrt_sq_eq_abs, abs_of_neg (by linarith [ht.2])]
      ring
    · intro v hv
      simp only [sphereRadiusSq, sub_sub_cancel_left, neg_sq,
        Real.sq_sqrt (by linarith [hv.2] : (0 : ℝ) ≤ 1 / 16 - v), sub_sub_cancel]
    · exact ⟨by nlinarith, by linarith⟩
  · refine exists_chart_axis contDiff_sphereRadiusSq hp h.symm (J := Ioo (1 / 2) 1)
      (T := Ioo (-3 / 16) (1 / 16)) (g := fun v => 1 / 2 + Real.sqrt (1 / 16 - v)) isOpen_Ioo
      (Ioo_subset_Ioo (by norm_num) le_rfl) isOpen_Ioo ?_ ?_ ?_ ?_ (contDiffOn_const.add hg) ?_
    · intro t ht
      simp only [sphereRadiusSq, mem_Ioo] at ht ⊢
      constructor <;> nlinarith
    · intro v hv
      obtain ⟨a, b⟩ := hT v hv
      exact ⟨by linarith, by linarith⟩
    · intro t ht
      simp only [sphereRadiusSq, sub_sub_cancel]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith [ht.1])]
      ring
    · intro v hv
      simp only [sphereRadiusSq, add_sub_cancel_left,
        Real.sq_sqrt (by linarith [hv.2] : (0 : ℝ) ≤ 1 / 16 - v), sub_sub_cancel]
    · exact ⟨by linarith, by nlinarith⟩

end Canon.Revolution
