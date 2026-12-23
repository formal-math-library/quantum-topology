import Canon.Models.PantsTrace.Header
import Mathlib.Analysis.Real.Pi.Bounds

open Set Function Metric Topology Module Manifold ClosedOrientedManifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "S0" => sphere (0 : EuclideanSpace ℝ (Fin 1)) 1
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

namespace PantsTrace

/-- The first coordinate of the core. -/
@[simp] theorem coreAmb_zero (x y : ℝ) : coreAmb x y 0 = y * (a - Real.cos x) := by
  simp only [coreAmb, pt_zero]

/-- The second coordinate of the core. -/
@[simp] theorem coreAmb_one (x y : ℝ) : coreAmb x y 1 = -Real.sin x := by
  simp only [coreAmb, pt_one]

/-- On `|x| ≤ 1`, `cos x > 0`. -/
theorem cos_pos_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 hx).1, Real.pi_gt_three],
    by linarith [(abs_le.1 hx).2, Real.pi_gt_three]⟩

/-- The core maps the square into the pants. -/
theorem coreAmb_mem {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : coreAmb x y ∈ pantsSet := by
  have hc := cos_pos_of_abs_le_one hx
  have hc1 := Real.cos_le_one x
  have hs := Real.sin_sq_add_cos_sq x
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hd : 0 ≤ a - Real.cos x := by norm_num [a]; linarith
  have h1 : Real.cos x ≤ a - y * (a - Real.cos x) := by nlinarith
  have h2 : Real.cos x ≤ a + y * (a - Real.cos x) := by nlinarith
  rw [mem_pantsSet_iff, coreAmb_zero, coreAmb_one]
  refine ⟨?_, ?_, ?_⟩
  · have hy2' : y ^ 2 ≤ 1 := by nlinarith
    have hd2 : (a - Real.cos x) ^ 2 ≤ 2 := by norm_num [a] at hd ⊢; nlinarith
    have : (y * (a - Real.cos x)) ^ 2 ≤ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (a - Real.cos x)]
    norm_num [R]; nlinarith
  · nlinarith
  · nlinarith

/-- A point of the closed unit ball of `ℝ¹` has coordinate in `[-1, 1]`. -/
theorem abs_coord_le {y : E1} (hy : y ∈ closedBall (0 : E1) 1) : |y 0| ≤ 1 :=
  abs_le_of_mem_closedBall hy

/-- The band lies in the pants. -/
theorem bandSet_subset : bandSet ⊆ pantsSet := by
  rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
  exact coreAmb_mem (abs_coord_le hw1) (abs_coord_le hw2)

/-- The core's planar formula `w ↦ coreAmb w₁ w₂` is smooth. -/
theorem contDiff_coreAmb : ContDiff ℝ ∞ (fun w : E1 × E1 => coreAmb (w.1 0) (w.2 0)) := by
  have h0 := contDiff_c1
  unfold coreAmb pt
  fun_prop

/-- The core is continuous on the square. -/
theorem continuousOn_core : ContinuousOn core (closedBall 0 1 ×ˢ closedBall 0 1) := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact contDiff_coreAmb.continuous.continuousOn.congr fun w hw => core_val hw bandSet_subset

/-- The core is injective on the square: `sin` is injective on `[-1, 1]`, then `y` is read off
the first coordinate since `a - cos x > 0`. -/
theorem injOn_core : InjOn core (closedBall 0 1 ×ˢ closedBall 0 1) := by
  intro w hw w' hw' h
  have he := congrArg Subtype.val h
  rw [core_val hw bandSet_subset, core_val hw' bandSet_subset] at he
  have hx := abs_coord_le hw.1
  have hx' := abs_coord_le hw'.1
  have hpi : ∀ {z : ℝ}, |z| ≤ 1 → z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun hz =>
    ⟨by linarith [(abs_le.1 hz).1, Real.pi_gt_three],
      by linarith [(abs_le.1 hz).2, Real.pi_gt_three]⟩
  have h1 := congrArg (fun v : E2 => v 1) he
  have h0 := congrArg (fun v : E2 => v 0) he
  simp only [coreAmb_zero, coreAmb_one, neg_inj] at h0 h1
  have hxx : w.1 0 = w'.1 0 := Real.injOn_sin (hpi hx) (hpi hx') h1
  rw [← hxx] at h0
  have hd : a - Real.cos (w.1 0) ≠ 0 := by
    norm_num [a]; linarith [Real.cos_le_one (w.1 0)]
  exact Prod.ext (ext1 hxx) (ext1 (mul_right_cancel₀ hd h0))

/-- The handle's arc `(x, v) ↦ c_v + (cos x, v sin x)` read through the outgoing end is the core's
edge `y = v`. -/
theorem inclOutAmb_hAmb (x : E1) (v : S0) :
    inclOutAmb (hAmb 1 (x, (v : E1))) = coreAmb (x 0) ((v : E1) 0) := by
  have hc := Real.neg_one_le_cos (x 0)
  have hc1 := Real.cos_le_one (x 0)
  have h0 : hAmb 1 (x, (v : E1)) 0 = 9 / 2 - 3 / 2 * (v : E1) 0 + Real.cos (x 0) := by
    simp only [hAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, smul_eq_mul]; ring
  have h1 : hAmb 1 (x, (v : E1)) 1 = (v : E1) 0 * Real.sin (x 0) := by
    simp only [hAmb, PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul]; ring
  rcases sphere_cases v with hv | hv
  · rw [inclOutAmb, if_pos (by rw [h0, hv]; linarith)]
    refine ext2 ?_ ?_ <;> simp only [pt_zero, pt_one, coreAmb_zero, coreAmb_one, h0, h1, hv]
      <;> ring
  · rw [inclOutAmb, if_neg (by rw [h0, hv]; linarith)]
    refine ext2 ?_ ?_ <;> simp only [pt_zero, pt_one, coreAmb_zero, coreAmb_one, h0, h1, hv]
      <;> ring

/-- The first coordinate of the framed sphere's formula. -/
theorem sAmb_zero (z : E1 × E1) : sAmb z 0 = 3 + z.1 0 * Real.cos (z.2 0 / 2) := by
  simp only [sAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, smul_eq_mul]; ring

/-- The second coordinate of the framed sphere's formula. -/
theorem sAmb_one (z : E1 × E1) : sAmb z 1 = Real.sin (z.2 0 / 2) := by
  simp only [sAmb, PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul]; ring

/-- The surgery map `z ↦ z²` in `ℝ²`: the upper half into the first circle, the lower half into
the second. -/
theorem tMap_val (x : Circles 1) :
    ((tMap x : Circles 2) : E2) = if 0 < x.1 1 then sqAmb 3 x.1 else sqAmb 6 x.1 := by
  unfold tMap
  split_ifs <;> simp only [br] <;> norm_num

/-- The first coordinate of `c + z²`. -/
theorem sqAmb_zero (c : ℝ) (q : E2) : sqAmb c q 0 = c + (q 0 - 3) ^ 2 - q 1 ^ 2 := by
  simp only [sqAmb, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, smul_eq_mul]; ring

/-- The second coordinate of `c + z²`. -/
theorem sqAmb_one (c : ℝ) (q : E2) : sqAmb c q 1 = 2 * ((q 0 - 3) * q 1) := by
  simp only [sqAmb, PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul]; ring

/-- At the four corners `(3 ± cos (1/2), ± sin (1/2))` of `Σ₁`, the outgoing end after the
surgery map is the core's corner `core (±1, ±1)`. -/
theorem corner_eq {q : E2} {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hc : q 0 - 3 = σ * Real.cos (1 / 2)) (hs : q 1 = τ * Real.sin (1 / 2)) :
    inclOutAmb (if 0 < q 1 then sqAmb 3 q else sqAmb 6 q) =
      coreAmb σ (2 * Real.arcsin (q 1)) := by
  have e : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have hh := Real.sin_sq_add_cos_sq (1 / 2 : ℝ)
  have hc1 : Real.cos 1 = Real.cos (1 / 2) ^ 2 - Real.sin (1 / 2) ^ 2 := by
    have := Real.cos_two_mul (1 / 2 : ℝ)
    rw [e] at this
    linear_combination this + hh
  have hs1 : Real.sin 1 = 2 * Real.sin (1 / 2) * Real.cos (1 / 2) := by
    have := Real.sin_two_mul (1 / 2 : ℝ)
    rwa [e] at this
  have hsp : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hcos := Real.cos_le_one 1
  have hcos' := Real.neg_one_le_cos 1
  have harc : Real.arcsin (Real.sin (1 / 2)) = 1 / 2 :=
    Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hq0 : (sqAmb 3 q) 0 = 3 + Real.cos 1 ∧ (sqAmb 6 q) 0 = 6 + Real.cos 1 := by
    rw [sqAmb_zero, sqAmb_zero, hc, hs, hc1]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> constructor <;> ring
  rcases hτ with rfl | rfl
  · rw [if_pos (by rw [hs]; linarith), inclOutAmb, if_pos (by rw [hq0.1]; linarith), hs,
      one_mul, harc, e]
    refine ext2 ?_ ?_ <;>
      simp only [pt_zero, pt_one, coreAmb_zero, coreAmb_one, sqAmb_zero, sqAmb_one, hc, hs]
    · rcases hσ with rfl | rfl <;> (try rw [Real.cos_neg]) <;> linear_combination hc1
    · rcases hσ with rfl | rfl
      · linear_combination hs1
      · rw [Real.sin_neg]; linear_combination -1 * hs1
  · rw [if_neg (by rw [hs]; linarith), inclOutAmb, if_neg (by rw [hq0.2]; linarith), hs,
      neg_one_mul, Real.arcsin_neg, harc]
    refine ext2 ?_ ?_ <;>
      simp only [pt_zero, pt_one, coreAmb_zero, coreAmb_one, sqAmb_zero, sqAmb_one, hc, hs]
    · rcases hσ with rfl | rfl <;> (try rw [Real.cos_neg]) <;> linear_combination -1 * hc1
    · rcases hσ with rfl | rfl
      · linear_combination hs1
      · rw [Real.sin_neg]; linear_combination -1 * hs1

/-- `|s| / s` is a sign when `s ≠ 0`, and `s = (|s| / s) |s|`. -/
theorem sign_of_ne {s : ℝ} (h : s ≠ 0) :
    (|s| / s = 1 ∨ |s| / s = -1) ∧ s = |s| / s * |s| := by
  refine ⟨?_, ?_⟩
  · rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact Or.inl (div_self h)
    · exact Or.inr (by rw [neg_div, div_self h])
  · rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rw [div_self h, one_mul]
    · rw [neg_div, div_self h]; ring

/-- The differential of the core's planar formula at `(x, y)` sends `(v₁, v₂)` to
`(v₂ (a - cos x) + y sin x v₁, -cos x v₁)`. -/
theorem fderiv_coreAmb (w v : E1 × E1) :
    fderiv ℝ (fun w : E1 × E1 => coreAmb (w.1 0) (w.2 0)) w v =
      pt (v.2 0 * (a - Real.cos (w.1 0)) + w.2 0 * (Real.sin (w.1 0) * v.1 0))
        (-(Real.cos (w.1 0) * v.1 0)) := by
  have hx1 : HasDerivAt (fun t : ℝ => w.1 0 + t * v.1 0) (v.1 0) 0 := by
    have := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (v.1 0)).const_add (w.1 0)
    rwa [one_mul] at this
  have hy1 : HasDerivAt (fun t : ℝ => w.2 0 + t * v.2 0) (v.2 0) 0 := by
    have := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (v.2 0)).const_add (w.2 0)
    rwa [one_mul] at this
  have hc : HasDerivAt (fun t : ℝ => a - Real.cos (w.1 0 + t * v.1 0))
      (Real.sin (w.1 0) * v.1 0) 0 :=
    (((Real.hasDerivAt_cos _).comp 0 hx1).const_sub a).congr_deriv
      (by rw [zero_mul, add_zero]; ring)
  have hs : HasDerivAt (fun t : ℝ => -Real.sin (w.1 0 + t * v.1 0))
      (-(Real.cos (w.1 0) * v.1 0)) 0 :=
    ((Real.hasDerivAt_sin _).comp 0 hx1).neg.congr_deriv (by rw [zero_mul, add_zero])
  have hf : HasDerivAt (fun t : ℝ => (w.2 0 + t * v.2 0) * (a - Real.cos (w.1 0 + t * v.1 0)))
      (v.2 0 * (a - Real.cos (w.1 0)) + w.2 0 * (Real.sin (w.1 0) * v.1 0)) 0 :=
    (hy1.mul hc).congr_deriv (by rw [zero_mul, add_zero, zero_mul, add_zero])
  have hfun : (fun t : ℝ => coreAmb ((w + t • v).1 0) ((w + t • v).2 0)) =
      fun t => pt ((w.2 0 + t * v.2 0) * (a - Real.cos (w.1 0 + t * v.1 0)))
        (-Real.sin (w.1 0 + t * v.1 0)) := by
    funext t
    simp only [coreAmb, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine fderiv_eq_of_curve ((contDiff_coreAmb.differentiable (by decide)) w) ?_
  rw [hfun]
  unfold pt
  exact (hf.smul_const eX).add (hs.smul_const eY)

/-- On `|x| ≤ 1` the differential of the core's planar formula is injective: its determinant is
`-(a - cos x) cos x ≠ 0`. -/
theorem injective_fderiv_coreAmb {w : E1 × E1} (hx : |w.1 0| ≤ 1) :
    Injective (fderiv ℝ (fun w : E1 × E1 => coreAmb (w.1 0) (w.2 0)) w) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_coreAmb] at hv
  have h0 := congrArg (fun u : E2 => u 0) hv
  have h1 := congrArg (fun u : E2 => u 1) hv
  simp only [pt_zero, pt_one, PiLp.zero_apply] at h0 h1
  have hc := cos_pos_of_abs_le_one hx
  have hd : 0 < a - Real.cos (w.1 0) := by norm_num [a]; linarith [Real.cos_le_one (w.1 0)]
  have hv1 : v.1 0 = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
    · linarith
    · exact h
  rw [hv1, mul_zero, mul_zero, add_zero] at h0
  have hv2 : v.2 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · linarith
  exact Prod.ext (ext1 (by rw [hv1]; rfl))
    (ext1 (by rw [hv2]; rfl))

/-- The square minus its four corners has unique derivatives at each of its points. -/
theorem uniqueDiffWithinAt_square {w : E1 × E1}
    (hw : w ∈ closedBall (0 : E1) 1 ×ˢ closedBall 0 1 \ sphere 0 1 ×ˢ sphere 0 1) :
    UniqueDiffWithinAt ℝ (closedBall (0 : E1) 1 ×ˢ closedBall 0 1 \ sphere 0 1 ×ˢ sphere 0 1)
      w := by
  have hi : (interior (closedBall (0 : E1) 1)).Nonempty :=
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos⟩
  have hu := uniqueDiffOn_convex (convex_closedBall (0 : E1) 1) hi
  have hC : (sphere (0 : E1) 1 ×ˢ sphere (0 : E1) 1)ᶜ ∈
      𝓝[closedBall (0 : E1) 1 ×ˢ closedBall 0 1] w :=
    mem_nhdsWithin_of_mem_nhds ((isClosed_sphere.prod isClosed_sphere).isOpen_compl.mem_nhds hw.2)
  refine (hu.prod hu w hw.1).mono_nhds ?_
  rw [sdiff_eq, nhdsWithin_inter_of_mem' hC]

section OverAtlas

variable [ChartedSpace HM Pants]

/-- The core is smooth on the square minus its corners (indeed on the whole square). -/
theorem contMDiffOn_core (hB : PantsBridge) :
    ContMDiffOn 𝓘(ℝ, E1 × E1) (𝓑 1) ∞ core
      (closedBall 0 1 ×ˢ closedBall 0 1 \ sphere 0 1 ×ˢ sphere 0 1) := by
  intro w hw
  refine (hB.1 𝓘(ℝ, E1 × E1) core _ w).2 ?_
  exact (contDiff_coreAmb.contMDiff w).contMDiffWithinAt.congr
    (fun y hy => core_val hy.1 bandSet_subset) (core_val hw.1 bandSet_subset)

/-- The core has injective differential on the square minus its corners: composed with the
injective `d val`, it is the planar differential, whose determinant never vanishes. -/
theorem injective_mfderivWithin_core (hB : PantsBridge) (w : E1 × E1)
    (hw : w ∈ closedBall (0 : E1) 1 ×ˢ closedBall 0 1 \ sphere 0 1 ×ˢ sphere 0 1) :
    Injective (mfderivWithin 𝓘(ℝ, E1 × E1) (𝓑 1) core
      (closedBall 0 1 ×ˢ closedBall 0 1 \ sphere 0 1 ×ˢ sphere 0 1) w) := by
  have hcore := ((contMDiffOn_core hB) w hw).mdifferentiableWithinAt (by decide)
  have hval : MDifferentiableAt (𝓑 1) 𝓘(ℝ, E2) Subtype.val (core w) :=
    (contMDiffWithinAt_univ.1 ((hB.1 (𝓑 1) id univ (core w)).1
      contMDiffWithinAt_id)).mdifferentiableAt (by decide)
  have hcomp := hval.hasMFDerivAt.comp_hasMFDerivWithinAt w hcore.hasMFDerivWithinAt
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at hcomp
  let dval := mfderiv (𝓑 1) 𝓘(ℝ, E2) Subtype.val (core w)
  let dcore := mfderivWithin 𝓘(ℝ, E1 × E1) (𝓑 1) core
    (closedBall 0 1 ×ˢ closedBall 0 1 \ sphere 0 1 ×ˢ sphere 0 1) w
  let L : E1 × E1 →L[ℝ] E2 := dval.comp dcore
  have hL : HasFDerivWithinAt (Subtype.val ∘ core) L
      (closedBall 0 1 ×ˢ closedBall 0 1 \ sphere 0 1 ×ˢ sphere 0 1) w := hcomp
  have hF := hL.congr (f₁ := fun w : E1 × E1 => coreAmb (w.1 0) (w.2 0))
    (fun y hy => (core_val hy.1 bandSet_subset).symm) (core_val hw.1 bandSet_subset).symm
  have heq := (uniqueDiffWithinAt_square hw).eq hF
    ((contDiff_coreAmb.differentiable (by decide)) w).hasFDerivAt.hasFDerivWithinAt
  have hinj : Injective L := by
    rw [heq]
    exact injective_fderiv_coreAmb (abs_coord_le hw.1.1)
  intro v v' hvv
  exact hinj (congrArg dval hvv)

end OverAtlas

end PantsTrace
