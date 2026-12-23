/-
Any two Whitney disks of the plane between the real axis and a punctured circle are homotopic.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Collar
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Mathlib.Topology.Homotopy.Affine

/-!
# Classes of Whitney disks between a line and an arc of a circle

The real axis and the unit circle without `-i` are contractible, as is the plane, so the Whitney
disks with given ends are all homotopic.
-/

noncomputable section

open Set Metric Complex HeegaardFloer
namespace Supplements.TwoPlanes

/-- The real axis. -/
abbrev line : Set ℂ := {w | w.im = 0}

/-- The unit circle without `-i`. -/
abbrev arc : Set ℂ := {w | ‖w‖ = 1 ∧ w ≠ -I}

/-- The angle from `i` to a point of the circle. -/
def angle (w : ℂ) : ℝ := arg (-I * w)

theorem mem_slitPlane_of_mem_arc {w : ℂ} (hw : w ∈ arc) : -I * w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h1
  have h2 : w.re = 0 := by simpa using h1.2
  have h3 : w.im ≤ 0 := by simpa using h1.1
  have h4 : w.im ^ 2 = 1 := by
    have := normSq_eq_norm_sq w
    rw [hw.1, normSq_apply, h2] at this
    linarith
  exact hw.2 (Complex.ext (by simp [h2]) (by
    rcases sq_eq_one_iff.1 h4 with h5 | h5
    · linarith
    · simp [h5]))

theorem continuousOn_angle : ContinuousOn angle arc := fun w hw =>
  ((continuousAt_arg (mem_slitPlane_of_mem_arc hw)).comp (f := fun w => -I * w)
    (by fun_prop)).continuousWithinAt

theorem I_mul_exp_angle {w : ℂ} (hw : w ∈ arc) : I * exp (angle w * I) = w := by
  rw [angle, ModelDisk.exp_arg_mul_I (slitPlane_ne_zero (mem_slitPlane_of_mem_arc hw))]
  simp only [norm_mul, norm_neg, norm_I, hw.1, mul_one, ofReal_one, div_one]
  linear_combination -w * I_mul_I

theorem I_mul_exp_mem_arc {θ : ℝ} (hθ : |θ| < Real.pi) : I * exp (θ * I) ∈ arc := by
  refine ⟨by simp [norm_exp_ofReal_mul_I], fun h => ?_⟩
  have h1 : exp (θ * I) = -1 := mul_left_cancel₀ I_ne_zero (by rw [h]; ring)
  have h2 := congrArg arg h1
  rw [arg_exp_mul_I, arg_neg_one, (toIocMod_eq_self _).2 ⟨(abs_lt.1 hθ).1, by
    linarith [(abs_lt.1 hθ).2]⟩] at h2
  exact (abs_lt.1 hθ).2.ne h2

theorem abs_angle_lt {w : ℂ} (hw : w ∈ arc) : |angle w| < Real.pi :=
  (abs_arg_le_pi _).lt_of_ne fun h => by
    rcases (abs_eq Real.pi_pos.le).1 h with h | h
    · exact slitPlane_arg_ne_pi (mem_slitPlane_of_mem_arc hw) h
    · exact (neg_pi_lt_arg _).ne' h

variable {x y : ℂ}

/-- A map of the disc is a Whitney disk as soon as its boundary is that of one. -/
theorem isWhitneyDisk_of_boundary {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hx : x ∈ line ∩ arc) (hy : y ∈ line ∩ arc)
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ((z : ℂ) = -I → u z = x) ∧
      ((z : ℂ) = I → u z = y) ∧ (0 ≤ (z : ℂ).re → u z ∈ line) ∧ ((z : ℂ).re < 0 → u z ∈ arc)) :
    IsWhitneyDisk line arc x y u := by
  refine ⟨fun z hz => (h z (by simp [hz])).1 hz, fun z hz => (h z (by simp [hz])).2.1 hz,
    fun z hz => (h z hz).2.2.1, fun z hz hre => ?_⟩
  rcases hre.lt_or_eq with hre | hre
  · exact (h z hz).2.2.2 hre
  · have him : |(z : ℂ).im| = 1 := by
      rwa [Complex.norm_def, normSq_apply, hre, mul_zero, zero_add,
        Real.sqrt_mul_self_eq_abs] at hz
    rcases (abs_eq zero_le_one).1 him with h' | h'
    · rw [(h z hz).2.1 (Complex.ext (by simp [hre]) (by simp [h']))]
      exact hy.2
    · rw [(h z hz).1 (Complex.ext (by simp [hre]) (by simp [h']))]
      exact hx.2

/-- Any two Whitney disks between the line and the arc are homotopic. -/
theorem homotopicWith_of_isWhitneyDisk {u v : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk line arc x y u) (hv : IsWhitneyDisk line arc x y v) :
    u.HomotopicWith v (IsWhitneyDisk line arc x y) := by
  have hx : x ∈ line ∩ arc := by
    rw [← hu.1 ⟨-I, by simp⟩ rfl]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  have hy : y ∈ line ∩ arc := by
    rw [← hu.2.1 ⟨I, by simp⟩ rfl]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  let i : sphere (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z => ⟨z, sphere_subset_closedBall z.2⟩
  have hi : Continuous i := by fun_prop
  have hn : ∀ z : sphere (0 : ℂ) 1, ‖(i z : ℂ)‖ = 1 := fun z => mem_sphere_zero_iff_norm.1 z.2
  let HA : unitInterval × sphere (0 : ℂ) 1 → ℂ := fun p =>
    (1 - (p.1 : ℝ)) * u (i p.2) + (p.1 : ℝ) * v (i p.2)
  let HB : unitInterval × sphere (0 : ℂ) 1 → ℂ := fun p =>
    I * exp (((1 - (p.1 : ℝ)) * angle (u (i p.2)) + (p.1 : ℝ) * angle (v (i p.2)) : ℝ) * I)
  have hHA : Continuous HA := by fun_prop
  have hHB : ContinuousOn HB {p | (p.2 : ℂ).re ≤ 0} := by
    have h : ∀ w : C(closedBall (0 : ℂ) 1, ℂ), IsWhitneyDisk line arc x y w →
        ContinuousOn (fun p : unitInterval × sphere (0 : ℂ) 1 => angle (w (i p.2)))
          {p | (p.2 : ℂ).re ≤ 0} := fun w hw =>
      continuousOn_angle.comp (by fun_prop) fun p hp => hw.2.2.2 _ (hn _) hp
    have h1 := h u hu
    have h2 := h v hv
    fun_prop
  have hpole : ∀ (r : unitInterval) (z : sphere (0 : ℂ) 1) (w : ℂ), w ∈ arc → u (i z) = w →
      v (i z) = w → HA (r, z) = w ∧ HB (r, z) = w := fun r z w hw h1 h2 => by
    constructor
    · simp only [HA, h1, h2]
      ring
    · simp only [HB, h1, h2, sub_mul, one_mul, sub_add_cancel]
      exact I_mul_exp_angle hw
  have hends : ∀ (r : unitInterval) (z : sphere (0 : ℂ) 1), ((z : ℂ) = -I → HA (r, z) = x ∧
      HB (r, z) = x) ∧ ((z : ℂ) = I → HA (r, z) = y ∧ HB (r, z) = y) := fun r z =>
    ⟨fun hz => hpole r z x hx.2 (hu.1 _ hz) (hv.1 _ hz),
      fun hz => hpole r z y hy.2 (hu.2.1 _ hz) (hv.2.1 _ hz)⟩
  have hre : ∀ (r : unitInterval) (z : sphere (0 : ℂ) 1), (z : ℂ).re = 0 →
      HA (r, z) = HB (r, z) := fun r z h => by
    have him : |(z : ℂ).im| = 1 := by
      have h1 := mem_sphere_zero_iff_norm.1 z.2
      rwa [Complex.norm_def, normSq_apply, h, mul_zero, zero_add,
        Real.sqrt_mul_self_eq_abs] at h1
    rcases (abs_eq zero_le_one).1 him with h' | h'
    · have := (hends r z).2 (Complex.ext (by simp [h]) (by simp [h']))
      rw [this.1, this.2]
    · have := (hends r z).1 (Complex.ext (by simp [h]) (by simp [h']))
      rw [this.1, this.2]
  classical
  let H : C(unitInterval × sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun p => if 0 ≤ (p.2 : ℂ).re then HA p else HB p,
      continuous_if_le continuous_const (by fun_prop) hHA.continuousOn
        (hHB.mono fun p hp => hp) fun p hp => hre p.1 p.2 hp.symm⟩
  have hH0 : ∀ z, H (0, z) = u ⟨z.1, sphere_subset_closedBall z.2⟩ := fun z => by
    simp only [H, ContinuousMap.coe_mk]
    split_ifs with h
    · simp [HA, i]
    · simp only [HB, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      exact I_mul_exp_angle (hu.2.2.2 _ (hn z) (not_le.1 h).le)
  have hH1 : ∀ z, H (1, z) = v ⟨z.1, sphere_subset_closedBall z.2⟩ := fun z => by
    simp only [H, ContinuousMap.coe_mk]
    split_ifs with h
    · simp [HA, i]
    · simp only [HB, Set.Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
      exact I_mul_exp_angle (hv.2.2.2 _ (hn z) (not_le.1 h).le)
  obtain ⟨U, hU0, hU1⟩ := FloerAnalysis.DomainDetermines.exists_homotopy_extension u H hH0
  have hW : ∀ r : unitInterval, IsWhitneyDisk line arc x y ⟨fun z => U (r, z), by fun_prop⟩ :=
    fun r => isWhitneyDisk_of_boundary hx hy fun z hz => by
      have hz' : (z : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
      simp only [ContinuousMap.coe_mk, hU1 r z hz, H]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [if_pos (by simp [h])]
        exact ((hends r ⟨z, hz'⟩).1 h).1
      · rw [if_pos (by simp [h])]
        exact ((hends r ⟨z, hz'⟩).2 h).1
      · rw [if_pos h]
        have h1 : (u z).im = 0 := hu.2.2.1 z hz h
        have h2 : (v z).im = 0 := hv.2.2.1 z hz h
        simp [HA, i, h1, h2]
      · rw [if_neg (not_le.2 h)]
        exact I_mul_exp_mem_arc (abs_lt.2 (convex_Ioo (-Real.pi) Real.pi
          (abs_lt.1 (abs_angle_lt (hu.2.2.2 z hz h.le)))
          (abs_lt.1 (abs_angle_lt (hv.2.2.2 z hz h.le))) (sub_nonneg.2 r.2.2) r.2.1
          (sub_add_cancel _ _)))
  refine ContinuousMap.HomotopicWith.trans (g := ⟨fun z => U (1, z), by fun_prop⟩)
    ⟨{ toContinuousMap := U, map_zero_left := hU0, map_one_left := fun z => rfl, prop' := hW }⟩
    ⟨{ toHomotopy := ContinuousMap.Homotopy.affine _ v, prop' := fun t => ?_ }⟩
  have hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      AffineMap.lineMap (U (1, z)) (v z) (t : ℝ) = v z := fun z hz => by
    rw [hU1 1 z hz, hH1, AffineMap.lineMap_same_apply]
  exact ⟨fun z hz => (hb z (by simp [hz])).trans (hv.1 z hz),
    fun z hz => (hb z (by simp [hz])).trans (hv.2.1 z hz),
    fun z hz hre => (hb z hz).symm ▸ hv.2.2.1 z hz hre,
    fun z hz hre => (hb z hz).symm ▸ hv.2.2.2 z hz hre⟩

end Supplements.TwoPlanes
