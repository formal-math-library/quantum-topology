/-
The simplex that runs over the closed disc.
-/
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# The simplex of the disc and the collapse onto the sphere

The map `JHolomorphic.discSimplex` of the standard triangle onto the closed disc is continuous
and sends the faces into the circle; the collapse of the disc onto the sphere is the end of a
deformation of the inclusion which stays outside the open disc on the circle.

## Main results

* `JHolomorphic.continuous_discSimplex`, `norm_discSimplex_le_one`,
  `norm_discSimplex_face`: continuity, values, faces.
* `JHolomorphic.continuousOn_collapseAt`: continuity of the deformation.
-/

open Set Metric Filter Topology
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_coe sphereInv_coe_of_ne
  continuous_sphereInv)

noncomputable section

namespace JHolomorphic

/-- The point of the plane of a point of the triangle before stretching. -/
def trianglePoint (t : stdSimplex ℝ (Fin 3)) : ℂ :=
  ∑ k : Fin 3, (t.1 k : ℂ) * Complex.exp (2 * Real.pi * ((k : ℕ) : ℂ) / 3 * Complex.I)

/-- The point before stretching vanishes at the centre alone. -/
theorem trianglePoint_eq_zero_iff {t : stdSimplex ℝ (Fin 3)} :
    trianglePoint t = 0 ↔ t.1 0 = t.1 1 ∧ t.1 1 = t.1 2 := by
  have hs : (Real.sqrt 3) ≠ 0 := by positivity
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : Complex.exp (2 * Real.pi * ((1 : ℕ) : ℂ) / 3 * Complex.I) =
      ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
    rw [show (2 * Real.pi * ((1 : ℕ) : ℂ) / 3 * Complex.I) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.exp_mul_I]
    apply Complex.ext <;>
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
        Real.sin_pi_div_three] <;> ring
  have h2 : Complex.exp (2 * Real.pi * ((2 : ℕ) : ℂ) / 3 * Complex.I) =
      ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
    rw [show (2 * Real.pi * ((2 : ℕ) : ℂ) / 3 * Complex.I) = (2 * Real.pi * ((1 : ℕ) : ℂ) / 3 *
        Complex.I) + (2 * Real.pi * ((1 : ℕ) : ℂ) / 3 * Complex.I) by push_cast; ring,
      Complex.exp_add, h1]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im] <;>
        first | ring1 | linear_combination (-(1 / 4 : ℝ)) * h3
  have hp : trianglePoint t = ⟨t.1 0 - t.1 1 / 2 - t.1 2 / 2,
      Real.sqrt 3 / 2 * (t.1 1 - t.1 2)⟩ := by
    rw [trianglePoint, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h1, h2, Nat.cast_zero, mul_zero, zero_div,
      zero_mul, Complex.exp_zero]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] <;> ring
  constructor
  · intro h
    rw [hp, Complex.ext_iff] at h
    obtain ⟨hre, him⟩ := h
    have := (mul_eq_zero.1 him).resolve_left (by positivity)
    simp only [Complex.zero_re] at hre
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    rw [hp, ha, hb]
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> ring

/-- The stretching factor lies between `0` and `1`. -/
theorem stretch_mem_Icc (t : stdSimplex ℝ (Fin 3)) :
    1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2)) ∈ Icc (0 : ℝ) 1 := by
  have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by
    rw [← Fin.sum_univ_three fun k => t.1 k]
    exact t.2.2
  have h0 := le_min (t.2.1 0) (le_min (t.2.1 1) (t.2.1 2))
  have hA : min (t.1 0) (min (t.1 1) (t.1 2)) ≤ t.1 0 := min_le_left _ _
  have hB : min (t.1 0) (min (t.1 1) (t.1 2)) ≤ t.1 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hC : min (t.1 0) (min (t.1 1) (t.1 2)) ≤ t.1 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- The modulus of the simplex of the disc is the stretching factor. -/
theorem norm_discSimplex (t : stdSimplex ℝ (Fin 3)) :
    ‖discSimplex t‖ = 1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2)) := by
  have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by
    rw [← Fin.sum_univ_three fun k => t.1 k]
    exact t.2.2
  show ‖((1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2))) / ‖trianglePoint t‖) • trianglePoint t‖ = _
  rcases eq_or_ne (trianglePoint t) 0 with h | h
  · obtain ⟨ha, hb⟩ := trianglePoint_eq_zero_iff.1 h
    rw [h, ha, hb, min_self, min_self]
    simp only [norm_zero, smul_zero]
    linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h),
      abs_of_nonneg (stretch_mem_Icc t).1]

/-- The simplex of the disc takes its values in the closed disc. -/
theorem norm_discSimplex_le_one (t : stdSimplex ℝ (Fin 3)) : ‖discSimplex t‖ ≤ 1 :=
  norm_discSimplex t ▸ (stretch_mem_Icc t).2

/-- The simplex of the disc takes its values in the closed disc. -/
theorem discSimplex_mem_closedBall (t : stdSimplex ℝ (Fin 3)) :
    discSimplex t ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_discSimplex_le_one t)

/-- The simplex of the disc is continuous. -/
theorem continuous_discSimplex : Continuous discSimplex := by
  have hc : ∀ k : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) => t.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have hp : Continuous trianglePoint :=
    continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp (hc k)).mul continuous_const
  have hs : Continuous fun t : stdSimplex ℝ (Fin 3) =>
      1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2)) :=
    continuous_const.sub (continuous_const.mul ((hc 0).min ((hc 1).min (hc 2))))
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne (trianglePoint t) 0 with h | h
  · have h0 : discSimplex t = 0 := by
      show ((1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2))) / ‖trianglePoint t‖) • trianglePoint t = 0
      rw [h, smul_zero]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_discSimplex]
    have h1 := hs.tendsto t
    rwa [← norm_discSimplex, h0, norm_zero] at h1
  · exact (hs.continuousAt.div hp.continuousAt.norm (norm_ne_zero_iff.2 h)).smul hp.continuousAt

/-- The faces of the simplex of the disc lie on the circle. -/
theorem norm_discSimplex_face (i : Fin 3) (s : SingularSubdivision.Splx 1) :
    ‖discSimplex (SingularSubdivision.face 1 i s)‖ = 1 := by
  have hi : (SingularSubdivision.face 1 i s).1 i = 0 := by
    show FunOnFinite.linearMap ℝ ℝ i.succAbove s.1 i = 0
    rw [FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact absurd hk (Fin.succAbove_ne i k)
  have hnn := fun k => (SingularSubdivision.face 1 i s).2.1 k
  rw [norm_discSimplex]
  have : min ((SingularSubdivision.face 1 i s).1 0)
      (min ((SingularSubdivision.face 1 i s).1 1) ((SingularSubdivision.face 1 i s).1 2)) = 0 := by
    refine le_antisymm ?_ (le_min (hnn 0) (le_min (hnn 1) (hnn 2)))
    rw [← hi]
    fin_cases i
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  rw [this, mul_zero, sub_zero]

/-- The deformation of the inclusion of the disc into the sphere to the collapse: `z ↦ z` at time
`0` and `z ↦ z / (1 - |z|)` at time `1`. -/
def collapseAt (s : ℝ) (z : ℂ) : OnePoint ℂ :=
  if s * ‖z‖ < 1 then ((z / (1 - s * ‖z‖ : ℝ) : ℂ) : OnePoint ℂ) else OnePoint.infty

/-- At time `0` the deformation is the inclusion. -/
theorem collapseAt_zero (z : ℂ) : collapseAt 0 z = (z : OnePoint ℂ) := by
  simp [collapseAt]

/-- At time `1` the deformation is the collapse. -/
theorem collapseAt_one (z : ℂ) : collapseAt 1 z = discCollapse z := by
  simp [collapseAt, discCollapse]

/-- Before time `1` and on the circle the deformation stays outside the open disc. -/
theorem collapseAt_of_norm_eq_one {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : ‖z‖ = 1) :
    collapseAt s z = OnePoint.infty ∨ ∃ w : ℂ, 1 ≤ ‖w‖ ∧ collapseAt s z = (w : OnePoint ℂ) := by
  rw [collapseAt, hz, mul_one]
  split_ifs with h
  · refine Or.inr ⟨_, ?_, rfl⟩
    rw [norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 h),
      le_div_iff₀ (sub_pos.2 h), one_mul]
    linarith
  · exact Or.inl rfl

/-- The deformation is continuous on the times up to `1` and the closed disc. -/
theorem continuousOn_collapseAt :
    ContinuousOn (fun p : ℝ × ℂ => collapseAt p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1) := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · refine ContinuousAt.continuousWithinAt ?_
    have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, 0), p.1 * ‖p.2‖ < 1 :=
      ((continuous_fst.mul continuous_snd.norm).tendsto (s, (0 : ℂ))).eventually
        (gt_mem_nhds (by simp))
    have hc : ContinuousAt
        (fun p : ℝ × ℂ => ((p.2 / (1 - p.1 * ‖p.2‖ : ℝ) : ℂ) : OnePoint ℂ)) (s, 0) := by
      refine OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.div continuousAt_snd ?_ ?_)
      · exact Complex.continuous_ofReal.continuousAt.comp
          (continuous_const.sub (continuous_fst.mul continuous_snd.norm)).continuousAt
      · simp
    refine hc.congr (hev.mono fun p hp => ?_)
    simp [collapseAt, hp]
  · have hev : ∀ᶠ p : ℝ × ℂ in 𝓝[Icc 0 1 ×ˢ closedBall 0 1] (s, z),
        sphereInv (((1 - p.1 * ‖p.2‖ : ℝ) / p.2 : ℂ) : OnePoint ℂ) = collapseAt p.1 p.2 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((continuousAt_snd.eventually_ne hz0) : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, z),
          p.2 ≠ 0)] with p hp hp0
      have hle : p.1 * ‖p.2‖ ≤ 1 :=
        mul_le_one₀ hp.1.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 hp.2)
      rw [collapseAt]
      rcases hle.lt_or_eq with h | h
      · rw [if_pos h, sphereInv_coe_of_ne (div_ne_zero (by
          exact_mod_cast (sub_pos.2 h).ne') hp0), inv_div]
      · rw [if_neg h.not_lt, h]
        simp
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (hev.mono fun _ h => h.symm)
      (hev.self_of_nhdsWithin ⟨hs, hz⟩).symm
    refine (continuous_sphereInv.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp
      (ContinuousAt.div ?_ continuousAt_snd hz0))).continuousWithinAt
    exact Complex.continuous_ofReal.continuousAt.comp
      (continuous_const.sub (continuous_fst.mul continuous_snd.norm)).continuousAt

end JHolomorphic
