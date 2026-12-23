import Canon.Other.Proofs.Knot.Concordance.SmoothlySlice
import Canon.Other.Proofs.Lemmas.Knot.ConcordanceGlue
import Canon.Other.Proofs.Lemmas.Knot.EquatorialDisc
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A knot concordant to the unknot is slice

A concordance to the round unknot, shrunk radially into the shell between the spheres of radius
one half and one, is capped by the flat disc. A collar at the inner end makes the union smooth.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology
open Set Filter

namespace Canon.SliceOfConcordant

open EquatorialDisc (E4 E2)

/-- A smooth map whose derivative at a point is bijective is a diffeomorphism near the point. -/
lemma exists_diffeo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) {a : E} (hinj : Function.Injective (fderiv ℝ f a))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : OpenPartialHomeomorph E F, a ∈ e.source ∧ ⇑e = f ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] F :=
    ((fderiv ℝ f a).toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] F) = fderiv ℝ f a := by
    ext v; simp [L]
  have hd : HasFDerivAt f (L : E →L[ℝ] F) a := hL ▸ (hf.differentiable (by simp) a).hasFDerivAt
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  let U : Set E := fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  refine ⟨e.restrOpen U hU,
    ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), ⟨L, hL⟩⟩,
    rfl, hf.contDiffOn, fun y hy => ?_⟩
  obtain ⟨L', hL'⟩ := ((e.restrOpen U hU).map_target hy).2
  refine ((e.restrOpen U hU).contDiffAt_symm (f₀' := L') hy ?_ hf.contDiffAt).contDiffWithinAt
  rw [hL']
  exact (hf.differentiable (by simp) _).hasFDerivAt

/-- The unit circle in the plane of the first two axes. -/
def circ (s : ℝ) : E4 := !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0]

/-- The point of the plane with polar coordinates `(2πs, ρ)`. -/
def planePolar (z : ℝ × ℝ) : E2 :=
  !₂[z.2 * Real.cos (2 * Real.pi * z.1), z.2 * Real.sin (2 * Real.pi * z.1)]

lemma norm_circ (s : ℝ) : ‖circ s‖ = 1 := by
  rw [EquatorialDisc.norm_eq_one_iff, EquatorialDisc.norm_sq_four]; simp [circ]

lemma circ_add_one (s : ℝ) : circ (s + 1) = circ s := by
  simp [circ, mul_add]

lemma norm_planePolar (z : ℝ × ℝ) : ‖planePolar z‖ = |z.2| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
  simp [EquatorialDisc.norm_sq_two, planePolar, sq_abs, mul_pow]
  linear_combination z.2 ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * z.1)

lemma exists_angle {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) :
    ∃ s, r * Real.cos (2 * Real.pi * s) = a ∧ r * Real.sin (2 * Real.pi * s) = b := by
  refine ⟨Complex.arg ⟨a, b⟩ / (2 * Real.pi), ?_⟩
  rw [mul_div_cancel₀ _ (by positivity)]
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr).1 (by rw [Complex.sq_norm, Complex.normSq_mk]; linarith)
  rw [← hn]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

/-- The share of the collar's slope in the profile of the cap. -/
def blend (c ρ : ℝ) : ℝ := (1 - c) * Real.smoothTransition (8 * ρ - 1)

/-- The radius in the ball of the cap's circle of parameter `ρ`. -/
def radius (c ρ : ℝ) : ℝ := ρ + blend c ρ * (1 / 2 - ρ)

variable {c : ℝ}

lemma continuous_radius : Continuous (radius c) := by
  unfold radius blend; fun_prop

lemma radius_zero : radius c 0 = 0 := by
  simp [radius, blend, Real.smoothTransition.zero_of_nonpos]

lemma radius_half : radius c (1 / 2) = 1 / 2 := by simp [radius]

lemma radius_of_ge {ρ : ℝ} (h : 1 / 4 ≤ ρ) : radius c ρ = 1 / 2 + c * (ρ - 1 / 2) := by
  rw [radius, blend, Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma radius_strictMonoOn (hc : c ∈ Ioo (0 : ℝ) 1) : StrictMonoOn (radius c) (Iic (1 / 2)) := by
  intro x hx y (hy : y ≤ 1 / 2) hxy
  have hm : blend c x ≤ blend c y :=
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by linarith [hc.2])
  have h1 : blend c y ≤ 1 - c := by
    simpa [blend] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (8 * y - 1))
      (by linarith [hc.2] : 0 ≤ 1 - c)
  simp only [radius, mem_Iic] at *
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hx),
    mul_pos (sub_pos.2 hxy) (by linarith [hc.1] : 0 < 1 - blend c y)]

/-- A concordance to the unknot whose far end is a product collar of slope `c`. -/
structure Collared (K : Knot) where
  /-- The concordance. -/
  G : Concordance K Knot.unknot
  /-- The slope. -/
  c : ℝ
  /-- The width of the collar. -/
  η : ℝ
  hc : c ∈ Ioo (0 : ℝ) 1
  hη : 0 < η
  collar : ∀ s t, 1 - η ≤ t → G.toFun (s, t) = (circ s, 1 + c * (t - 1))

variable {K : Knot}

lemma nonempty_collared (F : Concordance K Knot.unknot) : Nonempty (Collared K) := by
  obtain ⟨ε, hε, h⟩ := F.exists_collar
  obtain ⟨G, η, hη, hG⟩ := h (min ε 1 / 2) ⟨by positivity, by linarith [min_le_left ε 1]⟩
  refine ⟨⟨G, min ε 1 / 2, η, ⟨by positivity, by linarith [min_le_right ε 1]⟩, hη,
    fun s t ht => ?_⟩⟩
  rw [hG s t ht]
  refine Prod.ext ?_ rfl
  rw [← Knot.unknot.curve_apply ⟨0, Nat.one_pos⟩,
    show Knot.unknot.1.curve ⟨0, Nat.one_pos⟩ = (Link.unlink 1).curve ⟨0, Nat.one_pos⟩ from rfl,
    EquatorialDisc.unlink_one_curve]
  exact EquatorialDisc.toSphereThree_unitCircleAt s

variable (A : Collared K)

namespace Collared

/-- The sphere coordinate of the annulus at the parameter `(s, ρ)`. -/
def dir (z : ℝ × ℝ) : E4 := (A.G.toFun (z.1, 2 * (1 - z.2))).1

/-- The level of the annulus at the parameter `(s, ρ)`. -/
def level (z : ℝ × ℝ) : ℝ := (A.G.toFun (z.1, 2 * (1 - z.2))).2

/-- The concordance shrunk into the shell between the radii one half and one. -/
def outer (z : ℝ × ℝ) : E4 := (1 - A.level z / 2) • A.dir z

/-- The capped surface in polar parameters. -/
def polar (z : ℝ × ℝ) : E4 := if z.2 < 1 / 2 then radius A.c z.2 • circ z.1 else A.outer z

/-- The disc. -/
def surface : Set E4 := A.polar '' (univ ×ˢ Icc 0 1)

lemma contDiff_reparam : ContDiff ℝ ∞ fun z : ℝ × ℝ => A.G.toFun (z.1, 2 * (1 - z.2)) :=
  A.G.smooth.comp (contDiff_fst.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_snd)))

lemma contDiff_dir : ContDiff ℝ ∞ A.dir := A.contDiff_reparam.fst

lemma contDiff_level : ContDiff ℝ ∞ A.level := A.contDiff_reparam.snd

lemma contDiff_outer : ContDiff ℝ ∞ A.outer :=
  (contDiff_const.sub (A.contDiff_level.div_const 2)).smul A.contDiff_dir

lemma polar_of_gt {z : ℝ × ℝ} (h : 1 / 4 < z.2) : A.polar z = A.outer z := by
  unfold polar
  split_ifs with h'
  · simp only [outer, dir, level, A.collar z.1 (2 * (1 - z.2)) (by linarith [A.hη])]
    rw [radius_of_ge h.le]
    congr 1; ring
  · rfl

lemma polar_of_lt {z : ℝ × ℝ} (h : z.2 < 1 / 2) : A.polar z = radius A.c z.2 • circ z.1 := if_pos h

lemma continuous_polar : Continuous A.polar := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases lt_or_ge z.2 (1 / 2) with h | h
  · have hev : A.polar =ᶠ[𝓝 z] fun w => radius A.c w.2 • circ w.1 :=
      (continuous_snd.tendsto z).eventually (eventually_lt_nhds h)
        |>.mono fun w hw => A.polar_of_lt hw
    refine ContinuousAt.congr ?_ hev.symm
    refine (((continuous_radius.comp continuous_snd).smul ?_)).continuousAt
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · have hev : A.polar =ᶠ[𝓝 z] A.outer :=
      (continuous_snd.tendsto z).eventually (eventually_gt_nhds (show 1 / 4 < z.2 by linarith))
        |>.mono fun w hw => A.polar_of_gt hw
    exact A.contDiff_outer.continuous.continuousAt.congr hev.symm

lemma polar_add_one (s ρ : ℝ) : A.polar (s + 1, ρ) = A.polar (s, ρ) := by
  simp [polar, outer, dir, level, circ_add_one, A.G.periodic]

lemma polar_add_int (k : ℤ) (s ρ : ℝ) : A.polar (s + k, ρ) = A.polar (s, ρ) :=
  (show Function.Periodic (fun s => A.polar (s, ρ)) 1 from fun s => A.polar_add_one s ρ).int_mul k s
    |>.trans rfl |> fun h => by simpa using h

lemma time_mem {ρ : ℝ} (h : ρ ∈ Icc (1 / 2 : ℝ) 1) : 2 * (1 - ρ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

lemma level_mem (s : ℝ) {ρ : ℝ} (h : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    A.level (s, ρ) ∈ Icc (0 : ℝ) 1 := (A.G.mem_cylinder s _ (time_mem h)).2

lemma norm_outer (s : ℝ) {ρ : ℝ} (h : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    ‖A.outer (s, ρ)‖ = 1 - A.level (s, ρ) / 2 := by
  rw [outer, norm_smul, show ‖A.dir (s, ρ)‖ = 1 from (A.G.mem_cylinder s _ (time_mem h)).1, mul_one,
    Real.norm_of_nonneg (by linarith [(A.level_mem s h).2])]

lemma radius_mem {ρ : ℝ} (h : ρ ∈ Ico (0 : ℝ) (1 / 2)) : radius A.c ρ ∈ Ico (0 : ℝ) (1 / 2) := by
  have hm := radius_strictMonoOn A.hc
  refine ⟨?_, radius_half (c := A.c) ▸ hm h.2.le (le_refl (1 / 2 : ℝ)) h.2⟩
  rcases h.1.eq_or_lt with e | e
  · rw [← e, radius_zero]
  · exact (radius_zero (c := A.c) ▸ hm (by norm_num : (0 : ℝ) ∈ Iic (1 / 2)) h.2.le e).le

lemma norm_polar_of_lt (s : ℝ) {ρ : ℝ} (h : ρ ∈ Ico (0 : ℝ) (1 / 2)) :
    ‖A.polar (s, ρ)‖ = radius A.c ρ := by
  rw [A.polar_of_lt h.2, norm_smul, norm_circ, mul_one, Real.norm_of_nonneg (A.radius_mem h).1]

lemma half_le_norm_polar (s : ℝ) {ρ : ℝ} (h : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    1 / 2 ≤ ‖A.polar (s, ρ)‖ ∧ ‖A.polar (s, ρ)‖ ≤ 1 := by
  rw [A.polar_of_gt (by linarith [h.1] : 1 / 4 < (s, ρ).2), A.norm_outer s h]
  exact ⟨by linarith [(A.level_mem s h).2], by linarith [(A.level_mem s h).1]⟩

lemma norm_polar_eq_one (s : ℝ) {ρ : ℝ} (h : ρ ∈ Icc (0 : ℝ) 1) :
    ‖A.polar (s, ρ)‖ = 1 ↔ ρ = 1 := by
  rcases lt_or_ge ρ (1 / 2) with hlt | hge
  · rw [A.norm_polar_of_lt s ⟨h.1, hlt⟩]
    exact iff_of_false (by linarith [(A.radius_mem ⟨h.1, hlt⟩).2]) (by linarith)
  rw [A.polar_of_gt (by linarith : 1 / 4 < (s, ρ).2), A.norm_outer s ⟨hge, h.2⟩]
  constructor
  · intro e
    by_contra hne
    have hρ : ρ < 1 := lt_of_le_of_ne h.2 hne
    rcases hge.eq_or_lt with e' | e'
    · subst e'
      have : A.level (s, 1 / 2) = 1 := by
        simp only [level]
        rw [A.collar s _ (by linarith [A.hη])]; ring
      linarith
    · linarith [(A.G.mem_interior s (2 * (1 - ρ)) ⟨by linarith, by linarith⟩).1,
        show A.level (s, ρ) = (A.G.toFun (s, 2 * (1 - ρ))).2 from rfl]
  · rintro rfl
    simp [level, A.G.map_zero_curve]

lemma norm_polar_le (s : ℝ) {ρ : ℝ} (h : ρ ∈ Icc (0 : ℝ) 1) : ‖A.polar (s, ρ)‖ ≤ 1 := by
  rcases lt_or_ge ρ (1 / 2) with hlt | hge
  · rw [A.norm_polar_of_lt s ⟨h.1, hlt⟩]; linarith [(A.radius_mem ⟨h.1, hlt⟩).2]
  · exact (A.half_le_norm_polar s ⟨hge, h.2⟩).2

lemma planePolar_eq_iff {z w : ℝ × ℝ} (hz : 0 < z.2) (hw : 0 ≤ w.2) :
    planePolar z = planePolar w ↔ z.2 = w.2 ∧ ∃ k : ℤ, w.1 = z.1 + k := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [norm_planePolar, norm_planePolar, abs_of_pos hz, abs_of_nonneg hw] at hn
    refine ⟨hn, ?_⟩
    have h0 := congrArg (fun x : E2 => x 0) h
    have h1 := congrArg (fun x : E2 => x 1) h
    simp [planePolar, ← hn, hz.ne'] at h0 h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj h0 h1 :
        ((2 * Real.pi * z.1 : ℝ) : Real.Angle) = ((2 * Real.pi * w.1 : ℝ) : Real.Angle))
    refine ⟨-k, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
    push_cast
    linear_combination -hk
  · rintro ⟨he, k, hk⟩
    simp [planePolar, he, hk, mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      mul_comm (2 * Real.pi) (k : ℝ)]

/-- The surface is the image of the disc, one to one. -/
lemma polar_eq_iff {s s' ρ ρ' : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hρ' : ρ' ∈ Icc (0 : ℝ) 1) :
    A.polar (s, ρ) = A.polar (s', ρ') ↔ planePolar (s, ρ) = planePolar (s', ρ') := by
  constructor
  · intro h
    have hn := congrArg norm h
    rcases lt_or_ge ρ (1 / 2) with hl | hl <;> rcases lt_or_ge ρ' (1 / 2) with hl' | hl'
    · rw [A.norm_polar_of_lt s ⟨hρ.1, hl⟩, A.norm_polar_of_lt s' ⟨hρ'.1, hl'⟩] at hn
      obtain rfl := (radius_strictMonoOn A.hc).injOn hl.le hl'.le hn
      rw [A.polar_of_lt hl, A.polar_of_lt hl'] at h
      rcases hρ.1.eq_or_lt with e | e
      · simp [planePolar, ← e]
      have hr : radius A.c ρ ≠ 0 := by
        rw [← radius_zero (c := A.c)]
        exact ((radius_strictMonoOn A.hc) (by norm_num : (0 : ℝ) ∈ Iic (1 / 2)) hl.le e).ne'
      have he := smul_right_injective E4 hr h
      have h0 := congrArg (fun x : E4 => x 0) he
      have h1 := congrArg (fun x : E4 => x 1) he
      simp [circ] at h0 h1
      simp [planePolar, h0, h1]
    · linarith [A.norm_polar_of_lt s ⟨hρ.1, hl⟩, (A.radius_mem ⟨hρ.1, hl⟩).2,
        (A.half_le_norm_polar s' ⟨hl', hρ'.2⟩).1]
    · linarith [A.norm_polar_of_lt s' ⟨hρ'.1, hl'⟩, (A.radius_mem ⟨hρ'.1, hl'⟩).2,
        (A.half_le_norm_polar s ⟨hl, hρ.2⟩).1]
    · rw [A.polar_of_gt (by linarith : 1 / 4 < (s, ρ).2),
        A.polar_of_gt (by linarith : 1 / 4 < (s', ρ').2)] at h hn
      rw [A.norm_outer s ⟨hl, hρ.2⟩, A.norm_outer s' ⟨hl', hρ'.2⟩] at hn
      have hlev : A.level (s, ρ) = A.level (s', ρ') := by linarith
      simp only [outer, ← hlev] at h
      have hdir := smul_right_injective E4
        (show 1 - A.level (s, ρ) / 2 ≠ 0 by linarith [(A.level_mem s ⟨hl, hρ.2⟩).2]) h
      obtain ⟨ht, k, hk⟩ := A.G.eq_imp s s' _ (time_mem ⟨hl, hρ.2⟩) _ (time_mem ⟨hl', hρ'.2⟩)
        (Prod.ext hdir hlev)
      exact (planePolar_eq_iff (by linarith : 0 < (s, ρ).2) hρ'.1).2 ⟨by linarith, k, hk⟩
  · intro h
    rcases hρ.1.eq_or_lt with e | e
    · have hn := congrArg norm h
      rw [norm_planePolar, norm_planePolar] at hn
      subst e
      obtain rfl : ρ' = 0 := by simpa using hn.symm
      simp [polar, radius_zero]
    · obtain ⟨he, k, hk⟩ := (planePolar_eq_iff (z := (s, ρ)) e hρ'.1).1 h
      dsimp only at he hk
      rw [he, hk, A.polar_add_int]

lemma polar_one (s : ℝ) : A.polar (s, 1) = (toSphereThree (K.curve s)).1 := by
  rw [A.polar_of_gt (by norm_num : (1 : ℝ) / 4 < (s, (1 : ℝ)).2)]
  simp [outer, dir, level, A.G.map_zero_curve]

lemma range_polar_one :
    range (fun s => A.polar (s, 1)) = Subtype.val '' K.1.sphereImage := by
  simp only [polar_one]
  rw [Link.sphereImage, Knot.image_eq_range K, ← range_comp, ← range_comp]
  rfl

lemma surface_inter_sphere :
    A.surface ∩ Metric.sphere 0 1 = Subtype.val '' K.1.sphereImage := by
  rw [← A.range_polar_one]
  ext x
  constructor
  · rintro ⟨⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩, hx⟩
    obtain rfl := (A.norm_polar_eq_one s hρ).1 (mem_sphere_zero_iff_norm.1 hx)
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨⟨(s, 1), ⟨mem_univ _, by norm_num⟩, rfl⟩,
      mem_sphere_zero_iff_norm.2 ((A.norm_polar_eq_one s (by norm_num)).2 rfl)⟩

/-- Inside the sphere of radius one half the surface is the equatorial plane. -/
lemma mem_surface_iff_of_lt {x : E4} (hx : ‖x‖ < 1 / 2) :
    x ∈ A.surface ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · rintro ⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩
    have hl : ρ < 1 / 2 := by
      by_contra h
      linarith [(A.half_le_norm_polar s ⟨not_lt.1 h, hρ.2⟩).1]
    simp [A.polar_of_lt (z := (s, ρ)) hl, circ]
  · rintro ⟨h2, h3⟩
    have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
      rw [EquatorialDisc.norm_sq_four, h2, h3]; ring
    obtain ⟨s, hc, hs⟩ := exists_angle (norm_nonneg x) hsq
    obtain ⟨ρ, hρ, hr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      continuous_radius.continuousOn
      (show ‖x‖ ∈ Icc (radius A.c 0) (radius A.c (1 / 2)) by
        rw [radius_zero, radius_half]; exact ⟨norm_nonneg x, hx.le⟩)
    have hl : ρ < 1 / 2 := lt_of_le_of_ne hρ.2 fun e => by rw [e, radius_half] at hr; linarith
    refine ⟨(s, ρ), ⟨mem_univ _, hρ.1, by linarith⟩, ?_⟩
    rw [A.polar_of_lt hl, hr]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [circ, hc, hs, h2, h3]

/-- Where the sphere coordinate has unit length, its derivative is orthogonal to it. -/
lemma inner_dir_fderiv (s : ℝ) {ρ : ℝ} (h : ρ ∈ Icc (1 / 2 : ℝ) 1) (v : ℝ × ℝ) :
    ⟪A.dir (s, ρ), fderiv ℝ A.dir (s, ρ) v⟫ = 0 := by
  have hd := (A.contDiff_dir.differentiable (by simp) (s, ρ)).hasFDerivAt.norm_sq
  have hu : UniqueDiffWithinAt ℝ (univ ×ˢ Icc (1 / 2 : ℝ) 1) (s, ρ) :=
    uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Icc (by norm_num) ρ h)
  have h1 : HasFDerivWithinAt (fun z => ‖A.dir z‖ ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (univ ×ˢ Icc (1 / 2 : ℝ) 1) (s, ρ) := by
    refine (hasFDerivWithinAt_const (1 : ℝ) _ _).congr (fun z hz => ?_) ?_
    · rw [show ‖A.dir z‖ = 1 from (A.G.mem_cylinder z.1 _ (time_mem hz.2)).1, one_pow]
    · rw [show ‖A.dir (s, ρ)‖ = 1 from (A.G.mem_cylinder s _ (time_mem h)).1, one_pow]
  simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (hu.eq hd.hasFDerivWithinAt h1)

/-- The shrunk concordance is immersed, and the squared radius changes at the outer end. -/
lemma fderiv_outer (s : ℝ) {ρ : ℝ} (h : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    Function.Injective (fderiv ℝ A.outer (s, ρ)) ∧
      ∀ v, ⟪A.outer (s, ρ), fderiv ℝ A.outer (s, ρ) v⟫ =
        -(1 - A.level (s, ρ) / 2) * fderiv ℝ A.level (s, ρ) v / 2 := by
  have hX := (A.contDiff_dir.differentiable (by simp) (s, ρ)).hasFDerivAt
  have hτ := (A.contDiff_level.differentiable (by simp) (s, ρ)).hasFDerivAt
  have hs : HasFDerivAt (fun z => 1 - A.level z / 2)
      (-((2 : ℝ)⁻¹ • fderiv ℝ A.level (s, ρ))) (s, ρ) :=
    (hτ.mul_const (2 : ℝ)⁻¹).const_sub 1
  have ho : HasFDerivAt A.outer _ (s, ρ) := hs.smul hX
  have hn : ‖A.dir (s, ρ)‖ = 1 := (A.G.mem_cylinder s _ (time_mem h)).1
  have hpos : 0 < 1 - A.level (s, ρ) / 2 := by linarith [(A.level_mem s h).2]
  have hdot : ∀ v, ⟪A.dir (s, ρ), fderiv ℝ A.outer (s, ρ) v⟫ = -fderiv ℝ A.level (s, ρ) v / 2 := by
    intro v
    rw [ho.fderiv]
    simp [inner_add_right, inner_smul_right, A.inner_dir_fderiv s h v,
      hn]
    ring
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩
  · have h0 : fderiv ℝ A.level (s, ρ) v = 0 := by
      have := hdot v
      rw [hv, inner_zero_right] at this
      linarith
    rw [ho.fderiv] at hv
    simp [h0, hpos.ne'] at hv
    have hR : HasFDerivAt (fun z : ℝ × ℝ => (z.1, 2 * (1 - z.2)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • -ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, ρ) :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_sub 1).const_mul 2)
    have hG := (A.G.differentiableAt_toFun (s, 2 * (1 - ρ))).hasFDerivAt.comp (s, ρ) hR
    have e1 : fderiv ℝ A.dir (s, ρ) = _ := hG.fst.fderiv
    have e2 : fderiv ℝ A.level (s, ρ) = _ := hG.snd.fderiv
    rw [e1] at hv
    rw [e2] at h0
    have hz : fderiv ℝ A.G.toFun (s, 2 * (1 - ρ)) (v.1, 2 * -v.2) = 0 :=
      Prod.ext (by simpa using hv) (by simpa using h0)
    have := A.G.immersion s (2 * (1 - ρ)) (time_mem h) (hz.trans (map_zero _).symm)
    simpa [Prod.ext_iff] using this
  · rw [show A.outer (s, ρ) = (1 - A.level (s, ρ) / 2) • A.dir (s, ρ) from rfl,
      real_inner_smul_left, hdot]
    ring

/-- The parametrisation of the surface by the plane. -/
def map (y : E2) : E4 := A.polar ((⟨y 0, y 1⟩ : ℂ).arg / (2 * Real.pi), ‖y‖)

lemma planePolar_arg (y : E2) :
    planePolar ((⟨y 0, y 1⟩ : ℂ).arg / (2 * Real.pi), ‖y‖) = y := by
  have hn : ‖(⟨y 0, y 1⟩ : ℂ)‖ = ‖y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      rw [Complex.sq_norm, Complex.normSq_mk, EquatorialDisc.norm_sq_two]; ring)
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [planePolar, mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity), ← hn,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

/-- The surface only depends on the point of the plane with the given polar coordinates. -/
lemma polar_congr {z w : ℝ × ℝ} (hz : 0 ≤ z.2) (hw : 0 ≤ w.2)
    (h : planePolar z = planePolar w) : A.polar z = A.polar w := by
  obtain ⟨s, ρ⟩ := z
  obtain ⟨s', ρ'⟩ := w
  rcases hz.eq_or_lt with e | e
  · have hn := congrArg norm h
    rw [norm_planePolar, norm_planePolar, ← e, abs_zero, abs_of_nonneg hw] at hn
    simp only at e hn
    subst e; subst hn
    simp [polar, radius_zero]
  · obtain ⟨he, k, hk⟩ := (planePolar_eq_iff e hw).1 h
    dsimp only at he hk
    rw [← he, hk, A.polar_add_int]

lemma map_planePolar (s : ℝ) {ρ : ℝ} (h : 0 ≤ ρ) : A.map (planePolar (s, ρ)) = A.polar (s, ρ) :=
  A.polar_congr (norm_nonneg _) h (planePolar_arg _)

lemma contDiff_planePolar : ContDiff ℝ ∞ planePolar := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [planePolar] <;> fun_prop

/-- Away from the centre the polar coordinates are coordinates. -/
lemma fderiv_planePolar_injective {z : ℝ × ℝ} (hz : z.2 ≠ 0) :
    Function.Injective (fderiv ℝ planePolar z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hθ : HasFDerivAt (fun w : ℝ × ℝ => 2 * Real.pi * w.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.const_mul (2 * Real.pi)
  have hd := (contDiff_planePolar.differentiable (by simp) z).hasFDerivAt
  have hi : ∀ i : Fin 2, HasFDerivAt (fun w => planePolar w i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ planePolar z)) z := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hd
  have e0 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) ((hi 0).unique
    (show HasFDerivAt (fun w => planePolar w 0) _ z from hasFDerivAt_snd.mul hθ.cos))
  have e1 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) ((hi 1).unique
    (show HasFDerivAt (fun w => planePolar w 1) _ z from hasFDerivAt_snd.mul hθ.sin))
  simp [hv] at e0 e1
  set C := Real.cos (2 * Real.pi * z.1)
  set S := Real.sin (2 * Real.pi * z.1)
  have hcs : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h2 : v.2 = 0 := by linear_combination (-C) * e0 + (-S) * e1 - v.2 * hcs
  have h1 : z.2 * (2 * Real.pi) * v.1 = 0 := by
    linear_combination S * e0 - C * e1 - z.2 * (2 * Real.pi) * v.1 * hcs
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (by positivity)) h2

lemma contDiff_radius (c : ℝ) : ContDiff ℝ ∞ (radius c) := by
  have hb : ContDiff ℝ ∞ (blend c) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  exact contDiff_id.add (hb.mul (contDiff_const.sub contDiff_id))

/-- The profile of the cap has positive slope. -/
lemma deriv_radius_pos {ρ : ℝ} (h : ρ ≤ 1 / 2) : 0 < deriv (radius A.c) ρ := by
  have hb : DifferentiableAt ℝ (blend A.c) ρ :=
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).differentiable
        (n := ∞) (by simp)) ρ
  have hd : HasDerivAt (radius A.c)
      (1 + (deriv (blend A.c) ρ * (1 / 2 - ρ) + blend A.c ρ * -1)) ρ :=
    (hasDerivAt_id ρ).add (hb.hasDerivAt.mul ((hasDerivAt_id ρ).const_sub (1 / 2)))
  have hc := A.hc
  have hmono : Monotone (blend A.c) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by linarith [hc.2])
  have h1 : blend A.c ρ ≤ 1 - A.c := by
    simpa [blend] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (8 * ρ - 1))
      (by linarith [hc.2] : 0 ≤ 1 - A.c)
  rw [hd.deriv]
  nlinarith [hmono.deriv_nonneg (x := ρ), hc.1]

lemma contDiff_circ : ContDiff ℝ ∞ circ := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [circ] <;> fun_prop

lemma contDiffAt_polar (z : ℝ × ℝ) : ContDiffAt ℝ ∞ A.polar z := by
  rcases lt_or_ge z.2 (1 / 2) with h | h
  · exact (((contDiff_radius A.c).comp contDiff_snd).smul
      (contDiff_circ.comp contDiff_fst)).contDiffAt.congr_of_eventuallyEq
        ((continuous_snd.tendsto z).eventually (eventually_lt_nhds h)
          |>.mono fun w hw => A.polar_of_lt hw)
  · exact A.contDiff_outer.contDiffAt.congr_of_eventuallyEq
      ((continuous_snd.tendsto z).eventually (eventually_gt_nhds (show 1 / 4 < z.2 by linarith))
        |>.mono fun w hw => A.polar_of_gt hw)

/-- The surface is immersed in polar parameters away from the centre. -/
lemma fderiv_polar_injective (s : ℝ) {ρ : ℝ} (h : ρ ∈ Ioc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ A.polar (s, ρ)) := by
  rcases lt_or_ge ρ (1 / 2) with hl | hl
  · have hev : A.polar =ᶠ[𝓝 (s, ρ)] fun w => radius A.c w.2 • circ w.1 :=
      (continuous_snd.tendsto (s, ρ)).eventually (eventually_lt_nhds hl)
        |>.mono fun w hw => A.polar_of_lt hw
    rw [hev.fderiv_eq]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hθ : HasFDerivAt (fun w : ℝ × ℝ => 2 * Real.pi * w.1)
        ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, ρ) :=
      hasFDerivAt_fst.const_mul (2 * Real.pi)
    have hr : HasFDerivAt (fun w : ℝ × ℝ => radius A.c w.2)
        (deriv (radius A.c) ρ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, ρ) :=
      HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (s, ρ)
        ((contDiff_radius A.c).differentiable (by simp) (s, ρ).2).hasDerivAt
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, ρ)))
    have hd := ((((contDiff_radius A.c).comp (contDiff_snd (E := ℝ) (F := ℝ))).smul
      (contDiff_circ.comp (contDiff_fst (E := ℝ) (F := ℝ)))).differentiable
        (by simp) (s, ρ)).hasFDerivAt
    have hi : ∀ i : Fin 4, HasFDerivAt (fun w : ℝ × ℝ => (radius A.c w.2 • circ w.1) i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (fderiv ℝ (fun w : ℝ × ℝ => radius A.c w.2 • circ w.1) (s, ρ))) (s, ρ) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (s, ρ) hd
    have e0 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) ((hi 0).unique
      (show HasFDerivAt (fun w : ℝ × ℝ => (radius A.c w.2 • circ w.1) 0) _ (s, ρ) from
        hr.mul hθ.cos))
    have e1 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) ((hi 1).unique
      (show HasFDerivAt (fun w : ℝ × ℝ => (radius A.c w.2 • circ w.1) 1) _ (s, ρ) from
        hr.mul hθ.sin))
    simp [hv] at e0 e1
    simp only [circ, Matrix.cons_val] at e0 e1
    set C := Real.cos (2 * Real.pi * s)
    set S := Real.sin (2 * Real.pi * s)
    set d := deriv (radius A.c) ρ
    set r := radius A.c ρ
    have hcs : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have h2 : d * v.2 = 0 := by linear_combination (-C) * e0 + (-S) * e1 - d * v.2 * hcs
    have h1 : r * (2 * Real.pi) * v.1 = 0 := by
      linear_combination S * e0 - C * e1 - r * (2 * Real.pi) * v.1 * hcs
    have hr0 : r ≠ 0 := by
      have := (radius_strictMonoOn A.hc) (by norm_num : (0 : ℝ) ∈ Iic (1 / 2)) hl.le h.1
      rw [radius_zero] at this
      exact this.ne'
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (by positivity))
      ((mul_eq_zero.1 h2).resolve_left (A.deriv_radius_pos hl.le).ne')
  · have hev : A.polar =ᶠ[𝓝 (s, ρ)] A.outer :=
      (continuous_snd.tendsto (s, ρ)).eventually
        (eventually_gt_nhds (show 1 / 4 < (s, ρ).2 by linarith))
        |>.mono fun w hw => A.polar_of_gt hw
    rw [hev.fderiv_eq]
    exact (A.fderiv_outer s ⟨hl, h.2⟩).1

/-- Near the centre the surface is the plane. -/
lemma map_eventuallyEq_incl {y : E2} (h : ‖y‖ < 1 / 8) :
    A.map =ᶠ[𝓝 y] EquatorialDisc.inclₗ := by
  filter_upwards [(continuous_norm.tendsto y).eventually (eventually_lt_nhds h)] with x hx
  conv_rhs => rw [← planePolar_arg x]
  rw [map, A.polar_of_lt (by linarith : (_, ‖x‖).2 < (1 : ℝ) / 2)]
  have hr : radius A.c ‖x‖ = ‖x‖ := by
    simp [radius, blend,
      Real.smoothTransition.zero_of_nonpos (show 8 * ‖x‖ - 1 ≤ 0 by linarith)]
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [hr, circ, planePolar, EquatorialDisc.coe_inclₗ, EquatorialDisc.incl]

lemma exists_polar_chart {y : E2} (hy : y ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) E2, y ∈ e.target ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (e.symm y).2 = ‖y‖ ∧ ∀ᶠ x in 𝓝 y, A.map x = A.polar (e.symm x) := by
  set z : ℝ × ℝ := ((⟨y 0, y 1⟩ : ℂ).arg / (2 * Real.pi), ‖y‖) with hz
  have hz2 : 0 < z.2 := norm_pos_iff.2 hy
  obtain ⟨e, he, hef, -, hes⟩ := exists_diffeo contDiff_planePolar
    (fderiv_planePolar_injective hz2.ne') (by simp)
  have hzy : e z = y := by rw [hef]; exact planePolar_arg y
  refine ⟨e, hzy ▸ e.map_source he, hes, ?_, ?_⟩
  · rw [← hzy, e.left_inv he]; exact hzy ▸ rfl
  have ht : ∀ᶠ x in 𝓝 y, x ∈ e.target := e.open_target.mem_nhds (hzy ▸ e.map_source he)
  have hp : ∀ᶠ x in 𝓝 y, 0 < (e.symm x).2 := by
    have hc := continuous_snd.continuousAt.comp
      (e.continuousAt_symm (hzy ▸ e.map_source he))
    refine hc.eventually (eventually_gt_nhds ?_)
    show 0 < (e.symm y).2
    rw [← hzy, e.left_inv he]; exact hz2
  filter_upwards [ht, hp] with x hx hx'
  have h := e.right_inv hx
  rw [hef] at h
  exact A.polar_congr (norm_nonneg _) hx'.le ((planePolar_arg x).trans h.symm)

lemma contDiff_map : ContDiff ℝ ∞ A.map := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y = 0
  · exact EquatorialDisc.inclₗ.contDiff.contDiffAt.congr_of_eventuallyEq
      (A.map_eventuallyEq_incl (by simp [hy]))
  · obtain ⟨e, hyt, hes, -, hev⟩ := A.exists_polar_chart hy
    exact ((A.contDiffAt_polar _).comp y
      (hes.contDiffAt (e.open_target.mem_nhds hyt))).congr_of_eventuallyEq hev

lemma fderiv_map_injective {y : E2} (hy1 : ‖y‖ ≤ 1) :
    Function.Injective (fderiv ℝ A.map y) := by
  by_cases hy : y = 0
  · rw [(A.map_eventuallyEq_incl (by simp [hy] : ‖y‖ < 1 / 8)).fderiv_eq,
      EquatorialDisc.inclₗ.fderiv]
    exact EquatorialDisc.incl_injective
  · obtain ⟨e, hyt, hes, hnorm, hev⟩ := A.exists_polar_chart hy
    set z : ℝ × ℝ := ((⟨y 0, y 1⟩ : ℂ).arg / (2 * Real.pi), ‖y‖) with hz
    have hz2 : 0 < z.2 := norm_pos_iff.2 hy
    have hzy : planePolar z = y := planePolar_arg y
    have heq : A.map ∘ planePolar =ᶠ[𝓝 z] A.polar :=
      (continuous_snd.tendsto z).eventually (eventually_gt_nhds hz2)
        |>.mono fun w hw => A.map_planePolar w.1 hw.le
    have hpI := fderiv_planePolar_injective hz2.ne'
    have hp : Function.Surjective (fderiv ℝ planePolar z) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ planePolar z).toLinearMap) (by simp)).1 hpI
    have hcomp : fderiv ℝ A.polar z = (fderiv ℝ A.map y).comp (fderiv ℝ planePolar z) := by
      rw [← heq.fderiv_eq, fderiv_comp z (A.contDiff_map.differentiable (by simp) _)
        (contDiff_planePolar.differentiable (by simp) z), hzy]
    intro a b hab
    obtain ⟨a', rfl⟩ := hp a
    obtain ⟨b', rfl⟩ := hp b
    exact congrArg _ (A.fderiv_polar_injective z.1 (ρ := ‖y‖) ⟨hz2, hy1⟩
      ((DFunLike.congr_fun hcomp a').trans (hab.trans (DFunLike.congr_fun hcomp b').symm)))

lemma injOn_map : InjOn A.map (Metric.closedBall 0 1) := by
  intro y hy y' hy' h
  have := (A.polar_eq_iff ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hy⟩
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hy'⟩).1 h
  rwa [planePolar_arg, planePolar_arg] at this

lemma image_map : A.map '' Metric.closedBall 0 1 = A.surface := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨mem_univ _, norm_nonneg _, mem_closedBall_zero_iff.1 hy⟩, rfl⟩
  · rintro ⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩
    exact ⟨planePolar (s, ρ), mem_closedBall_zero_iff.2 <| by
      rw [norm_planePolar, abs_of_nonneg hρ.1]; exact hρ.2, A.map_planePolar s hρ.1⟩

lemma rim : A.map '' Metric.sphere 0 1 = Subtype.val '' K.1.sphereImage := by
  rw [← A.range_polar_one]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(⟨y 0, y 1⟩ : ℂ).arg / (2 * Real.pi), ?_⟩
    simp [map, mem_sphere_zero_iff_norm.1 hy]
  · rintro ⟨s, rfl⟩
    refine ⟨planePolar (s, 1), mem_sphere_zero_iff_norm.2 (by simp [norm_planePolar]), ?_⟩
    exact A.map_planePolar s zero_le_one

lemma fderiv_level_one (s : ℝ) : fderiv ℝ A.level (s, 1) (0, 1) < 0 := by
  have h1 : HasDerivAt (fun ρ : ℝ => (s, ρ)) ((0, 1) : ℝ × ℝ) 1 :=
    (hasDerivAt_const (1 : ℝ) s).prodMk (hasDerivAt_id 1)
  have h2 := (A.contDiff_level.differentiable (by simp) (s, 1)).hasFDerivAt.comp_hasDerivAt 1 h1
  have ht : HasDerivAt (fun t => (A.G.toFun (s, t)).2)
      (deriv (fun t => (A.G.toFun (s, t)).2) 0) (2 * (1 - id (1 : ℝ))) := by
    rw [show 2 * (1 - id (1 : ℝ)) = (0 : ℝ) by simp]
    exact ((A.G.smooth.comp (contDiff_const.prodMk contDiff_id)).snd.differentiable
      (by simp) (0 : ℝ)).hasDerivAt
  have h3 := ht.comp (1 : ℝ) (h := fun ρ => 2 * (1 - id ρ))
    (((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul 2)
  have := h2.unique (show HasDerivAt (A.level ∘ fun ρ : ℝ => (s, ρ)) _ 1 from h3)
  rw [this]
  linarith [A.G.transverse_zero s]

/-- Coordinates of `ℝ⁴` along the shrunk concordance, in which the nearby points of the surface
are those on the parameter plane. -/
lemma exists_tube (s₀ : ℝ) {ρ₀ : ℝ} (h : ρ₀ ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ (N : E2 →L[ℝ] E4) (e : OpenPartialHomeomorph ((ℝ × ℝ) × E2) E4) (U : Set E4),
      IsOpen U ∧ A.polar (s₀, ρ₀) ∈ U ∧ ((s₀, ρ₀), 0) ∈ e.source ∧
      (⇑e = fun w => A.outer w.1 + N w.2) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ w ∈ e.source, 1 / 4 < w.1.2) ∧
      ∀ x ∈ U, x ∈ A.surface →
        ∃ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 ∧ (z, (0 : E2)) ∈ e.source ∧ e (z, 0) = x := by
  have hinj := (A.fderiv_outer s₀ h).1
  set q : ℝ × ℝ := (s₀, ρ₀) with hq
  set L := fderiv ℝ A.outer q with hLdef
  obtain ⟨W, hW⟩ := (LinearMap.range L.toLinearMap).exists_isCompl
  have hWd : Module.finrank ℝ W = 2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [LinearMap.finrank_range_of_inj hinj] at h1
    simp at h1; omega
  let N : E2 →L[ℝ] E4 := W.subtypeL.comp
    (LinearEquiv.ofFinrankEq E2 W (by simp [hWd])).toContinuousLinearEquiv.toContinuousLinearMap
  have hN : Function.Injective N := W.injective_subtype.comp
    (LinearEquiv.ofFinrankEq E2 W (by simp [hWd])).toContinuousLinearEquiv.injective
  let f : (ℝ × ℝ) × E2 → E4 := fun w => A.outer w.1 + N w.2
  have hf : ContDiff ℝ ∞ f :=
    (A.contDiff_outer.comp contDiff_fst).add (N.contDiff.comp contDiff_snd)
  have hd : HasFDerivAt f (L.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E2) +
      N.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E2)) (q, 0) :=
    ((show HasFDerivAt A.outer L (q, (0 : E2)).1 from
        (A.contDiff_outer.differentiable (by simp) q).hasFDerivAt).comp (q, (0 : E2))
      (hasFDerivAt_fst (p := (q, (0 : E2))))).add
      (N.hasFDerivAt.comp (q, (0 : E2)) (hasFDerivAt_snd (p := (q, (0 : E2)))))
  obtain ⟨e₀, he₀, hfe, hs, ht⟩ := exists_diffeo hf (a := (q, 0)) (by
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hw' : L w.1 = -N w.2 := eq_neg_of_add_eq_zero_left hw
      have hm : L w.1 ∈ LinearMap.range L.toLinearMap ⊓ W :=
        ⟨⟨w.1, rfl⟩, hw' ▸ W.neg_mem (Subtype.coe_prop _)⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hm
      rw [hm, eq_comm, neg_eq_zero] at hw'
      exact Prod.ext (hinj (hm.trans (map_zero _).symm)) (hN (hw'.trans (map_zero _).symm)))
    (by simp)
  let e := e₀.restrOpen {w | 1 / 4 < w.1.2} (isOpen_lt continuous_const (by fun_prop))
  have hqe : (q, (0 : E2)) ∈ e.source := ⟨he₀, show 1 / 4 < ρ₀ by linarith [h.1]⟩
  let V : Set (ℝ × ℝ) := ⋃ k : ℤ, {z | ((z.1 + k, z.2), (0 : E2)) ∈ e.source}
  have hV : IsOpen V := isOpen_iUnion fun k => e.open_source.preimage (by fun_prop)
  let C := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ V
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).diff hV
  refine ⟨N, e, (A.polar '' C)ᶜ, (hC.image A.continuous_polar).isClosed.isOpen_compl, ?_, hqe, hfe,
    hs.mono inter_subset_left, ht.mono inter_subset_left, fun w hw => hw.2, ?_⟩
  · rintro ⟨⟨s, ρ⟩, ⟨⟨-, hρ⟩, hzV⟩, hz⟩
    obtain ⟨he, k, hk⟩ := (planePolar_eq_iff (z := (s₀, ρ₀)) (by linarith [h.1]) hρ.1).1
      ((A.polar_eq_iff ⟨by linarith [h.1], h.2⟩ hρ).1 hz.symm)
    dsimp only at he hk
    refine hzV (mem_iUnion.2 ⟨-k, ?_⟩)
    show ((s + ((-k : ℤ) : ℝ), ρ), (0 : E2)) ∈ e.source
    rw [hk, ← he, Int.cast_neg, add_neg_cancel_right]
    exact hqe
  · rintro x hx ⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩
    have hper : A.polar (Int.fract s, ρ) = A.polar (s, ρ) := by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, A.polar_add_int]
    have hzV : (Int.fract s, ρ) ∈ V := by
      by_contra hn
      exact hx ⟨(Int.fract s, ρ), ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hρ⟩, hn⟩, hper⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzV
    refine ⟨(Int.fract s + k, ρ), hρ, hk, ?_⟩
    show e₀ ((Int.fract s + k, ρ), 0) = A.polar (s, ρ)
    rw [hfe]
    show A.outer _ + N 0 = _
    rw [map_zero, add_zero]
    rw [← A.polar_of_gt hk.2, A.polar_add_int, hper]

lemma exists_chart_inner {p : E4} (hp : ‖p‖ < 1 / 2) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x ∈ Metric.closedBall 0 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ A.surface ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  refine ⟨EquatorialDisc.innerChart.restrOpen (Metric.ball 0 (1 / 2)) Metric.isOpen_ball,
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 hp⟩,
    (contDiff_id.add contDiff_const).contDiffOn, (contDiff_id.sub contDiff_const).contDiffOn, ?_⟩
  have key : ∀ x : E4, ‖x‖ < 1 / 2 → 0 ≤ x 0 + 2 := fun x hx => by
    have := EquatorialDisc.norm_sq_four x
    nlinarith [norm_nonneg x, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := mem_ball_zero_iff.1 hx.2
    simp [EquatorialDisc.innerChart, key x h1, (by linarith : ‖x‖ ≤ 1)]
  · have h1 := mem_ball_zero_iff.1 hx.2
    simp [EquatorialDisc.innerChart, key x h1, A.mem_surface_iff_of_lt h1]

lemma exists_chart_shell (s₀ : ℝ) {ρ₀ : ℝ} (h : ρ₀ ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ φ : OpenPartialHomeomorph E4 E4, A.polar (s₀, ρ₀) ∈ φ.source ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x ∈ Metric.closedBall 0 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ A.surface ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  obtain ⟨N, e, U, hU, hpU, hqe, he, hs, ht, hlow, hsurf⟩ := A.exists_tube s₀ ⟨h.1, h.2.le⟩
  let a : (ℝ × ℝ) × E2 → E4 := fun w => !₂[w.1.2 + 1, w.1.1, w.2 0, w.2 1]
  let b : E4 → (ℝ × ℝ) × E2 := fun y => ((y 1, y 0 - 1), !₂[y 2, y 3])
  have ha : ContDiff ℝ ∞ a := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [a] <;> fun_prop
  have hb : ContDiff ℝ ∞ b := by
    refine ((contDiff_euclidean.1 contDiff_id 1).prodMk
      ((contDiff_euclidean.1 contDiff_id 0).sub contDiff_const)).prodMk
      (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  let l : ((ℝ × ℝ) × E2) ≃ₜ E4 :=
    { toFun := a
      invFun := b
      left_inv := fun w => by
        refine Prod.ext (Prod.ext (by simp [a, b]) (by simp [a, b])) (PiLp.ext fun i => ?_)
        fin_cases i <;> simp [a, b]
      right_inv := fun y => PiLp.ext fun i => by fin_cases i <;> simp [a, b]
      continuous_toFun := ha.continuous
      continuous_invFun := hb.continuous }
  let φ₀ := e.symm.trans l.toOpenPartialHomeomorph
  let O : Set E4 := U ∩ Metric.ball 0 1 ∩ (e.target ∩ e.symm ⁻¹' {w | w.1.2 < 1})
  have hO : IsOpen O := (hU.inter Metric.isOpen_ball).inter
    (e.symm.continuousOn.isOpen_inter_preimage e.open_target
      (isOpen_lt (by fun_prop) continuous_const))
  have hp : A.polar (s₀, ρ₀) = e ((s₀, ρ₀), 0) := by
    rw [he]; simp [A.polar_of_gt (show 1 / 4 < (s₀, ρ₀).2 by linarith [h.1])]
  have hpt : A.polar (s₀, ρ₀) ∈ e.target := hp ▸ e.map_source hqe
  refine ⟨φ₀.restrOpen O hO, ⟨⟨hpt, mem_univ _⟩, ⟨hpU, ?_⟩, hpt, ?_⟩,
    (ha.comp_contDiffOn (ht.mono fun x hx => hx.1.1)),
    (hs.comp (hb.contDiffOn (s := φ₀.target)) fun y hy => hy.2).mono inter_subset_left, ?_, ?_⟩
  · refine mem_ball_zero_iff.2 (lt_of_le_of_ne (A.norm_polar_le s₀ ⟨by linarith [h.1], h.2.le⟩) ?_)
    exact fun e' => h.2.ne ((A.norm_polar_eq_one s₀ ⟨by linarith [h.1], h.2.le⟩).1 e')
  · show (e.symm (A.polar (s₀, ρ₀))).1.2 < 1
    rw [hp, e.left_inv hqe]; exact h.2
  · intro x hx
    have h1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx.2.1.2
    have h2 : 1 / 4 < (e.symm x).1.2 := hlow _ (e.map_target hx.1.1)
    refine iff_of_true (mem_closedBall_zero_iff.2 h1.le) ?_
    show 0 ≤ a (e.symm x) 0
    simp [a]; linarith
  · intro x hx
    have h2 : 1 / 4 < (e.symm x).1.2 := hlow _ (e.map_target hx.1.1)
    have h3 : (e.symm x).1.2 < 1 := hx.2.2.2
    show _ ↔ 0 ≤ a (e.symm x) 0 ∧ a (e.symm x) 2 = 0 ∧ a (e.symm x) 3 = 0
    constructor
    · intro hS
      obtain ⟨z, hz, hzs, rfl⟩ := hsurf x hx.2.1.1 hS
      rw [e.left_inv hzs]
      exact ⟨by simp [a]; linarith [hz.1], by simp [a], by simp [a]⟩
    · rintro ⟨-, h2', h3'⟩
      simp [a] at h2' h3'
      have h0 : (e.symm x).2 = 0 := PiLp.ext fun i => by fin_cases i <;> simp [h2', h3']
      refine ⟨(e.symm x).1, ⟨mem_univ _, by linarith, h3.le⟩, ?_⟩
      conv_rhs => rw [← e.right_inv hx.1.1, he]
      simp [h0, A.polar_of_gt h2]

lemma exists_chart_rim (s₀ : ℝ) :
    ∃ φ : OpenPartialHomeomorph E4 E4, A.polar (s₀, 1) ∈ φ.source ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x ∈ Metric.closedBall 0 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ A.surface ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  obtain ⟨N, e, U, hU, hpU, hqe, he, hs, ht, hlow, hsurf⟩ :=
    A.exists_tube s₀ (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 by norm_num)
  set q : ℝ × ℝ := (s₀, 1) with hq
  let g : ℝ × ℝ → ℝ := fun z => ‖A.outer z‖ ^ 2
  have hg : ContDiff ℝ ∞ g := A.contDiff_outer.norm_sq ℝ
  have hgd : ∀ z, HasFDerivAt g ((2 : ℕ) • (innerSL ℝ (A.outer z)).comp (fderiv ℝ A.outer z)) z :=
    fun z => (A.contDiff_outer.differentiable (by simp) z).hasFDerivAt.norm_sq
  have hpos : 0 < fderiv ℝ g q (0, 1) := by
    rw [(hgd q).fderiv]
    simp [innerSL_apply_apply, (A.fderiv_outer s₀ (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 by norm_num)).2,
      q, level, A.G.map_zero_curve]
    have := A.fderiv_level_one s₀
    linarith
  let θ : (ℝ × ℝ) × E2 → E4 := fun w =>
    !₂[1 - ‖A.outer w.1 + N w.2‖ ^ 2, w.1.1, w.2 0, w.2 1]
  have hθ : ContDiff ℝ ∞ θ := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [θ]
    · exact contDiff_const.sub (((A.contDiff_outer.comp contDiff_fst).add
        (N.contDiff.comp contDiff_snd)).norm_sq ℝ)
    all_goals fun_prop
  have hθd : Function.Injective (fderiv ℝ θ (q, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hD := (hθ.differentiable (by simp) (q, 0)).hasFDerivAt
    have hi : ∀ i : Fin 4, HasFDerivAt (fun u => θ u i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ θ (q, 0))) (q, 0) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (q, (0 : E2)) hD
    have h1 : w.1.1 = 0 := by
      have := (hi 1).unique ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E2)).hasFDerivAt
      simpa [hw] using (congrArg (fun T => T w) this).symm
    have h2 : w.2 = 0 := PiLp.ext fun j => by
      fin_cases j
      · have := (hi 2).unique ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E2)).hasFDerivAt
        simpa [hw] using (congrArg (fun T => T w) this).symm
      · have := (hi 3).unique ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E2)).hasFDerivAt
        simpa [hw] using (congrArg (fun T => T w) this).symm
    have hw' : w = w.1.2 • ((0, 1), (0 : E2)) := by
      ext <;> simp [h1, h2]
    rw [hw', map_smul] at hw
    rcases smul_eq_zero.1 hw with h | h
    · rw [hw', h, zero_smul]
    exfalso
    have hl : HasDerivAt (fun u : ℝ => ((s₀, u), (0 : E2))) ((0, 1), (0 : E2)) 1 :=
      ((hasDerivAt_const (1 : ℝ) s₀).prodMk (hasDerivAt_id 1)).prodMk (hasDerivAt_const 1 0)
    have hcomp := (hi 0).comp_hasDerivAt 1 hl
    rw [ContinuousLinearMap.comp_apply, h, map_zero] at hcomp
    have hgl : HasDerivAt (fun u : ℝ => g (s₀, u)) (fderiv ℝ g q (0, 1)) 1 :=
      (hg.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt 1
        ((hasDerivAt_const (1 : ℝ) s₀).prodMk (hasDerivAt_id 1))
    rw [show ((fun u => θ u 0) ∘ fun u : ℝ => ((s₀, u), (0 : E2))) = fun u => 1 - g (s₀, u) from
      funext fun u => by simp [θ, g]] at hcomp
    have := hcomp.unique (hgl.const_sub 1)
    linarith
  obtain ⟨T, htθ, hte, hts, htt⟩ := exists_diffeo hθ hθd (by simp)
  let P : Set (ℝ × ℝ) := {z | 0 < fderiv ℝ g z (0, 1)}
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const ((hg.continuous_fderiv (by simp)).clm_apply continuous_const) :
      IsOpen P) q hpos
  let φ₀ := (e.symm.trans (T.restrOpen {w | dist w.1 q < min δ (3 / 4)}
    (isOpen_lt (by fun_prop) continuous_const)))
  have hmono : ∀ z : ℝ × ℝ, dist z q < δ → (g z ≤ 1 ↔ z.2 ≤ 1) := by
    intro z hz
    rw [Prod.dist_eq, max_lt_iff] at hz
    have hmem : ∀ u ∈ Metric.ball (1 : ℝ) δ, 0 < fderiv ℝ g (z.1, u) (0, 1) := fun u hu =>
      hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hz.1 hu)
    have hsm : StrictMonoOn (fun u => g (z.1, u)) (Metric.ball (1 : ℝ) δ) := by
      refine strictMonoOn_of_deriv_pos (convex_ball 1 δ)
        (hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn fun u hu => ?_
      have hd : HasDerivAt (fun u => g (z.1, u)) (fderiv ℝ g (z.1, u) (0, 1)) u :=
        (hg.differentiable (by simp) (z.1, u)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_const u z.1).prodMk (hasDerivAt_id u))
      rw [hd.deriv]
      exact hmem u (interior_subset hu)
    have e1 : g (z.1, 1) = 1 := by
      simp [g, ← A.polar_of_gt (show 1 / 4 < (z.1, (1 : ℝ)).2 by norm_num),
        (A.norm_polar_eq_one z.1 (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)).2 rfl]
    simpa [e1] using hsm.le_iff_le hz.2 (Metric.mem_ball_self hδ)
  have hp : A.polar (s₀, 1) = e (q, 0) := by
    rw [he]; simp [q, A.polar_of_gt (show 1 / 4 < (s₀, (1 : ℝ)).2 by norm_num)]
  have hval : ∀ x ∈ e.target, φ₀ x 0 = 1 - ‖x‖ ^ 2 := fun x hx => by
    show T (e.symm x) 0 = _
    rw [hte]
    conv_rhs => rw [← e.right_inv hx, he]
    simp [θ]
  refine ⟨φ₀.restrOpen U hU, ⟨⟨hp ▸ e.map_source hqe, ?_⟩, hpU⟩,
    hts.comp (ht.mono fun x hx => hx.1.1) fun x hx => hx.1.2.1,
    hs.comp (htt.mono fun y hy => hy.1.1.1) fun y hy => hy.1.2, ?_, ?_⟩
  · show e.symm (A.polar (s₀, 1)) ∈ T.source ∩ {w | dist w.1 q < min δ (3 / 4)}
    rw [hp, e.left_inv hqe]
    exact ⟨htθ, by simp [hδ]⟩
  · intro x hx
    show _ ↔ 0 ≤ φ₀ x 0
    rw [hval x hx.1.1, mem_closedBall_zero_iff, sub_nonneg, EquatorialDisc.norm_le_one_iff]
  · intro x hx
    have hxt := hx.1.1
    have hd : dist (e.symm x).1 q < min δ (3 / 4) := hx.1.2.2
    show _ ↔ 0 ≤ φ₀ x 0 ∧ T (e.symm x) 2 = 0 ∧ T (e.symm x) 3 = 0
    rw [hte, hval x hxt]
    constructor
    · intro hS
      obtain ⟨z, hz, hzs, rfl⟩ := hsurf x hx.2 hS
      rw [e.left_inv hzs]
      refine ⟨?_, by simp [θ], by simp [θ]⟩
      have h4 : 1 / 4 < z.2 := hlow _ hzs
      rw [sub_nonneg, ← EquatorialDisc.norm_le_one_iff, he]
      simpa [← A.polar_of_gt h4] using A.norm_polar_le z.1 hz
    · rintro ⟨hn, h2, h3⟩
      simp [θ] at h2 h3
      have h0 : (e.symm x).2 = 0 := PiLp.ext fun i => by fin_cases i <;> simp [h2, h3]
      have hxe : x = A.outer (e.symm x).1 := by
        conv_lhs => rw [← e.right_inv hxt, he]
        simp [h0]
      have hle : (e.symm x).1.2 ≤ 1 :=
        (hmono _ (hd.trans_le (min_le_left _ _))).1 (by
          show ‖A.outer _‖ ^ 2 ≤ 1; rw [← hxe]; linarith)
      have hge : 1 / 4 < (e.symm x).1.2 := hlow _ (e.map_target hxt)
      exact ⟨(e.symm x).1, ⟨mem_univ _, by linarith, hle⟩, by rw [A.polar_of_gt hge, ← hxe]⟩

lemma isNeat : IsNeatSurfaceInBall A.surface := by
  refine ⟨A.image_map ▸ (isCompact_closedBall _ _).image A.contDiff_map.continuous, ?_, ?_⟩
  · rintro _ ⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 (A.norm_polar_le s hρ)
  rintro _ ⟨⟨s, ρ⟩, ⟨-, hρ⟩, rfl⟩
  rcases lt_or_ge ρ (1 / 2) with hl | hl
  · exact A.exists_chart_inner
      (by rw [A.norm_polar_of_lt s ⟨hρ.1, hl⟩]; exact (A.radius_mem ⟨hρ.1, hl⟩).2)
  rcases hρ.2.eq_or_lt with h1 | h1
  · subst h1; exact A.exists_chart_rim s
  · exact A.exists_chart_shell s ⟨hl, h1⟩

end Collared

end Canon.SliceOfConcordant

namespace Canon.Knot

/-- A knot concordant to the unknot is smoothly slice. -/
theorem IsConcordant.isSmoothlySlice {K : Knot} (h : K.IsConcordant Knot.unknot) :
    K.IsSmoothlySlice := by
  obtain ⟨A⟩ := SliceOfConcordant.nonempty_collared h.some
  exact ⟨A.surface, A.map, A.contDiff_map, A.injOn_map,
    fun y hy => A.fderiv_map_injective (mem_closedBall_zero_iff.1 hy), A.image_map, A.isNeat,
    A.surface_inter_sphere, A.rim⟩

end Canon.Knot
