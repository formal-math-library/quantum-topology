import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Models.Published5.SuturedDecomposition.Caps
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.Models.BallLevels

/-!
# A vertical cylinder in the ball

The cylinder of radius `3/5` about the axis of the ball with one suture is a decomposing surface.
It is an annulus, with one boundary circle in `R₊` and one in `R₋`; both bound discs there.

## Main results

* `Published5.SuturedDecomposition.Test.exists_cylinder`
-/

open Function Set Topology Manifold Sutured Sutured.Test
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SuturedDecomposition.Test

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

theorem sq_norm_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- A function that is positive between the radii `1` and `3`. -/
def ringGauge (v : Plane) : ℝ := (‖v‖ ^ 2 - 1) * (9 - ‖v‖ ^ 2)

theorem contDiff_ringGauge : ContDiff ℝ ∞ ringGauge :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).mul (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem ringGauge_nonneg_iff {v : Plane} : 0 ≤ ringGauge v ↔ 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 3 := by
  have h := norm_nonneg v
  rw [ringGauge, mul_nonneg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by nlinarith, by nlinarith⟩

theorem ringGauge_eq_zero_iff {v : Plane} : ringGauge v = 0 ↔ (‖v‖ - 2) ^ 2 = 1 := by
  have h := norm_nonneg v
  rw [ringGauge, mul_eq_zero]
  constructor
  · rintro (h1 | h1)
    · have : ‖v‖ = 1 := by nlinarith
      rw [this]; norm_num
    · have : ‖v‖ = 3 := by nlinarith
      rw [this]; norm_num
  · intro h1
    have : (‖v‖ - 1) * (‖v‖ - 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · left; rw [sub_eq_zero.1 h2]; norm_num
    · right; rw [sub_eq_zero.1 h2]; norm_num

theorem surjective_mfderiv_ringGauge (v : Plane) (hv : ringGauge v = 0) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ringGauge v) := by
  have hn : HasFDerivAt (fun w : Plane => ‖w‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hd : HasFDerivAt ringGauge _ v := (hn.sub_const 1).mul (hn.const_sub 9)
  have he : fderiv ℝ ringGauge v v = (10 - 2 * ‖v‖ ^ 2) * (2 * ‖v‖ ^ 2) := by
    rw [hd.fderiv]
    simp
    ring
  have h0 : fderiv ℝ ringGauge v v ≠ 0 := by
    rw [he]
    rcases mul_eq_zero.1 hv with h | h
    · rw [show ‖v‖ ^ 2 = 1 by linarith]; norm_num
    · rw [show ‖v‖ ^ 2 = 9 by linarith]; norm_num
  rw [mfderiv_eq_fderiv]
  intro (r : ℝ)
  refine ⟨(r / fderiv ℝ ringGauge v v) • v, ?_⟩
  exact (map_smul (fderiv ℝ ringGauge v) _ v).trans (div_mul_cancel₀ r h0)

/-- The radius of the cylinder at the time `t`. -/
def radius (t : ℝ) : ℝ := 3 / 5 + meridianWidth t / 4

theorem radius_mem (t : ℝ) : 1 / 2 < radius t ∧ radius t < 7 / 10 := by
  have h := abs_lt.1 (abs_meridianWidth_lt t)
  constructor <;> rw [radius] <;> linarith [h.1, h.2]

theorem four_mul_radius (t : ℝ) : 4 * (radius t - 3 / 5) = meridianWidth t := by
  rw [radius]; ring

/-- The points of the cylinders in space. -/
def ringVec (p : Plane × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radius p.2 * (‖p.1‖⁻¹ * p.1 0), radius p.2 * (‖p.1‖⁻¹ * p.1 1),
    (‖p.1‖ - 2) * Real.sqrt (1 - radius p.2 ^ 2)]

theorem contDiffAt_ringVec {p : Plane × ℝ} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ ringVec p := by
  have hr : ContDiff ℝ ∞ radius := contDiff_const.add (contDiff_meridianWidth.div_const 4)
  have hn : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => ‖q.1‖) p := contDiffAt_fst.norm ℝ hp
  have hr' : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => radius q.2) p :=
    hr.contDiffAt.comp p contDiffAt_snd
  have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun q : Plane × ℝ => q.1 i) p := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp p contDiffAt_fst
  have hs : 1 - radius p.2 ^ 2 ≠ 0 := by
    have := radius_mem p.2
    nlinarith
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact hr'.mul ((hn.inv (norm_ne_zero_iff.2 hp)).mul (hc 0))
  · exact hr'.mul ((hn.inv (norm_ne_zero_iff.2 hp)).mul (hc 1))
  · exact (hn.sub contDiffAt_const).mul ((contDiffAt_const.sub (hr'.pow 2)).sqrt hs)

/-- The distance of a point of the cylinders from the axis. -/
theorem sq_add_sq_ringVec {p : Plane × ℝ} (hp : p.1 ≠ 0) :
    ringVec p 0 ^ 2 + ringVec p 1 ^ 2 = radius p.2 ^ 2 := by
  have h : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have h2 := sq_norm_plane p.1
  simp only [ringVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [← h2]

theorem sq_norm_ringVec {p : Plane × ℝ} (hp : p.1 ≠ 0) :
    ‖ringVec p‖ ^ 2 = 1 - (1 - (‖p.1‖ - 2) ^ 2) * (1 - radius p.2 ^ 2) := by
  have hs : 0 ≤ 1 - radius p.2 ^ 2 := by
    have := radius_mem p.2
    nlinarith
  have h3 : ringVec p 2 ^ 2 = (‖p.1‖ - 2) ^ 2 * (1 - radius p.2 ^ 2) := by
    simp [ringVec, mul_pow, Real.sq_sqrt hs]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sq_add_sq_ringVec hp, h3]
  ring

/-- The way back from the cylinders to the plane and the line. -/
def ringBack (q : EuclideanSpace ℝ (Fin 3)) : Plane × ℝ :=
  (((2 + q 2 / Real.sqrt (1 - rho q ^ 2)) / rho q) • !₂[q 0, q 1],
    meridianTime (4 * (rho q - 3 / 5)))

theorem rho_ringVec {p : Plane × ℝ} (hp : p.1 ≠ 0) : rho (ringVec p) = radius p.2 := by
  rw [rho, sq_add_sq_ringVec hp, Real.sqrt_sq (by linarith [(radius_mem p.2).1])]

theorem ringBack_ringVec {p : Plane × ℝ} (hp : p.1 ≠ 0) : ringBack (ringVec p) = p := by
  have h : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hr := radius_mem p.2
  have hr0 : radius p.2 ≠ 0 := by linarith
  have hs : Real.sqrt (1 - radius p.2 ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by nlinarith)
  have h2 : ringVec p 2 / Real.sqrt (1 - radius p.2 ^ 2) = ‖p.1‖ - 2 := by
    simp [ringVec, hs]
  rw [ringBack, rho_ringVec hp, h2]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [ringVec] <;> field_simp
  · show meridianTime (4 * (radius p.2 - 3 / 5)) = p.2
    rw [four_mul_radius, meridianTime_meridianWidth]

theorem contDiffAt_ringBack {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < rho q) (h1 : rho q < 1)
    (h2 : (4 * (rho q - 3 / 5)) ^ 2 < 1 / 16) : ContDiffAt ℝ ∞ ringBack q := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) => w i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hr : ContDiffAt ℝ ∞ rho q :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).contDiffAt.sqrt (Real.sqrt_pos.1 h0).ne'
  have hs : 1 - rho q ^ 2 ≠ 0 := by nlinarith
  have hv : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) => (!₂[w 0, w 1] : Plane) :=
    contDiff_piLp' 2 fun i => by fin_cases i; exacts [hc 0, hc 1]
  refine ContDiffAt.prodMk (ContDiffAt.smul (((contDiffAt_const.add ((hc 2).contDiffAt.div
    ((contDiffAt_const.sub (hr.pow 2)).sqrt hs) ?_)).div hr h0.ne')) hv.contDiffAt) ?_
  · exact Real.sqrt_ne_zero'.2 (by nlinarith)
  · exact (contDiffAt_meridianTime h2).comp q (contDiffAt_const.mul (hr.sub contDiffAt_const))

theorem sq_rho (q : EuclideanSpace ℝ (Fin 3)) : rho q ^ 2 = q 0 ^ 2 + q 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_ringBack {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 < rho q) :
    ‖(ringBack q).1‖ = |2 + q 2 / Real.sqrt (1 - rho q ^ 2)| := by
  have h : ‖(!₂[q 0, q 1] : Plane)‖ = rho q := by
    rw [← pow_left_inj₀ (norm_nonneg _) h0.le two_ne_zero, sq_norm_plane, sq_rho]
    simp
  rw [ringBack, norm_smul, h, Real.norm_eq_abs, abs_div, abs_of_pos h0, div_mul_cancel₀ _ h0.ne']

/-- The height of a point of the ball, compared with the greatest one over the same disc. -/
theorem abs_height_le {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) (h1 : rho q < 1)
    (h0 : 0 < rho q) : |q 2 / Real.sqrt (1 - rho q ^ 2)| ≤ 1 := by
  have hs : 0 < 1 - rho q ^ 2 := by nlinarith
  have h2 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h3 : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hs), div_le_one (Real.sqrt_pos.2 hs)]
  exact Real.abs_le_sqrt (by rw [sq_rho]; linarith)

theorem ringVec_ringBack {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) (h0 : 0 < rho q)
    (h1 : rho q < 1) (h2 : (4 * (rho q - 3 / 5)) ^ 2 < 1 / 16) : ringVec (ringBack q) = q := by
  have ha := abs_le.1 (abs_height_le hq h1 h0)
  have hn := norm_ringBack h0
  rw [abs_of_nonneg (by linarith [ha.1])] at hn
  have hr : radius (ringBack q).2 = rho q := by
    show 3 / 5 + meridianWidth (meridianTime (4 * (rho q - 3 / 5))) / 4 = rho q
    rw [meridianWidth_meridianTime h2]; ring
  have hs : Real.sqrt (1 - rho q ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by nlinarith)
  have hm : 2 + q 2 / Real.sqrt (1 - rho q ^ 2) ≠ 0 := by linarith [ha.1]
  ext i
  fin_cases i
  · simp only [ringVec, hr, hn]
    simp [ringBack]
    generalize 2 + q 2 / Real.sqrt (1 - rho q ^ 2) = m at hm ⊢
    field_simp
  · simp only [ringVec, hr, hn]
    simp [ringBack]
    generalize 2 + q 2 / Real.sqrt (1 - rho q ^ 2) = m at hm ⊢
    field_simp
  · simp only [ringVec, hr, hn]
    simp [hs]

/-- The closed ring in the plane. -/
def ring : Set Plane := {v | 0 ≤ ringGauge v}

theorem ne_zero_of_mem_ring {v : Plane} (hv : v ∈ ring) : v ≠ 0 :=
  norm_pos_iff.1 (by linarith [(ringGauge_nonneg_iff.1 hv).1])

/-- The neighbourhood of the cylinder in the ball. -/
def cylinderTube (p : ring × ℝ) : ClosedBall 3 :=
  ClosedBall.mk (ringVec (p.1, p.2)) (by
    have h := sq_norm_ringVec (p := ((p.1 : Plane), p.2)) (ne_zero_of_mem_ring p.1.2)
    have h1 := ringGauge_nonneg_iff.1 p.1.2
    have h2 := radius_mem p.2
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [h]
    have : 0 ≤ (1 - (‖(p.1 : Plane)‖ - 2) ^ 2) * (1 - radius p.2 ^ 2) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    linarith)

theorem val_cylinderTube (p : ring × ℝ) : (cylinderTube p).val = ringVec (p.1, p.2) := rfl

theorem isOpenEmbedding_cylinderTube_and_range : IsOpenEmbedding cylinderTube ∧
    range cylinderTube = {q | (4 * (rho q.val - 3 / 5)) ^ 2 < 1 / 16} := by
  have hrho : Continuous fun q : ClosedBall 3 => rho q.val := by
    have hc : ∀ i : Fin 3, Continuous fun q : ClosedBall 3 => q.val i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val
    exact (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt
  let U : Set (ClosedBall 3) := {q | (4 * (rho q.val - 3 / 5)) ^ 2 < 1 / 16}
  have hU : IsOpen U := isOpen_lt
    ((continuous_const.mul (hrho.sub continuous_const)).pow 2) continuous_const
  have hU0 : ∀ q ∈ U, 0 < rho q.val ∧ rho q.val < 1 := fun q hq => by
    have hq : (4 * (rho q.val - 3 / 5)) ^ 2 < 1 / 16 := hq
    constructor <;> nlinarith
  have hb : Continuous fun q : U => ringBack q.1.val := continuous_iff_continuousAt.2 fun q =>
    (contDiffAt_ringBack (hU0 q q.2).1 (hU0 q q.2).2 q.2).continuousAt.comp
      (f := fun q : U => q.1.val)
      (ClosedBall.continuous_val.comp continuous_subtype_val).continuousAt
  have hv : Continuous fun p : ring × ℝ => ringVec (p.1, p.2) :=
    continuous_iff_continuousAt.2 fun p =>
      (contDiffAt_ringVec (p := ((p.1 : Plane), p.2)) (ne_zero_of_mem_ring p.1.2)).continuousAt.comp
        (f := fun p : ring × ℝ => ((p.1 : Plane), p.2)) (by fun_prop)
  have hmem : ∀ p, cylinderTube p ∈ U := fun p => by
    show (4 * (rho (cylinderTube p).val - 3 / 5)) ^ 2 < 1 / 16
    rw [val_cylinderTube, rho_ringVec (p := ((p.1 : Plane), p.2)) (ne_zero_of_mem_ring p.1.2),
      four_mul_radius]
    exact sq_meridianWidth_lt _
  have hring : ∀ q : U, (ringBack q.1.val).1 ∈ ring := fun q => ringGauge_nonneg_iff.2 (by
    have h := abs_le.1 (abs_height_le q.1.norm_val_le (hU0 q q.2).2 (hU0 q q.2).1)
    rw [norm_ringBack (hU0 q q.2).1, abs_of_nonneg (by linarith [h.1])]
    constructor <;> linarith [h.1, h.2])
  have hcont : Continuous cylinderTube := by
    rw [ClosedBall.isEmbedding_val.continuous_iff]
    exact hv.congr fun p => (val_cylinderTube p).symm
  let e : ring × ℝ ≃ₜ U :=
    { toFun := fun p => ⟨cylinderTube p, hmem p⟩
      invFun := fun q => (⟨(ringBack q.1.val).1, hring q⟩, (ringBack q.1.val).2)
      left_inv := fun p => by
        have h := ringBack_ringVec (p := ((p.1 : Plane), p.2)) (ne_zero_of_mem_ring p.1.2)
        rw [← val_cylinderTube] at h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
      right_inv := fun q => Subtype.ext (ClosedBall.ext ((val_cylinderTube _).trans
        (ringVec_ringBack q.1.norm_val_le (hU0 q q.2).1 (hU0 q q.2).2 q.2)))
      continuous_toFun := hcont.subtype_mk _
      continuous_invFun := ((continuous_fst.comp hb).subtype_mk _).prodMk
        (continuous_snd.comp hb) }
  refine ⟨hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- A neighbourhood of a surface over the plane with a smooth left inverse has bijective
differential. -/
theorem bijective_mfderiv_of_leftInverse {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {ι : F → Plane} (hι : MDifferentiable (𝓡∂ 2) (𝓡 2) ι)
    (hb : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) ι x)) {f : F × ℝ → ClosedBall 3}
    {g : ClosedBall 3 → Plane × ℝ} {p : F × ℝ}
    (hf : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f p)
    (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, Plane × ℝ) g (f p))
    (hgf : ∀ q, g (f q) = (ι q.1, q.2)) :
    Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f p) := by
  set L := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f p
  have h1 : MDifferentiableAt (𝓡∂ 3) (𝓡 2) (fun q => (g q).1) (f p) :=
    ((ContinuousLinearMap.fst ℝ Plane ℝ).differentiableAt).comp_mdifferentiableAt hg
  have h2 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (f p) :=
    ((ContinuousLinearMap.snd ℝ Plane ℝ).differentiableAt).comp_mdifferentiableAt hg
  have hfst : (fun q => (g q).1) ∘ f = ι ∘ Prod.fst := funext fun q => congrArg Prod.fst (hgf q)
  have hsnd : (fun q => (g q).2) ∘ f = Prod.snd := funext fun q => congrArg Prod.snd (hgf q)
  have e1 := mfderiv_comp p h1 hf
  have e2 := mfderiv_comp p h2 hf
  rw [hfst, mfderiv_comp p (hι p.1) mdifferentiableAt_fst, mfderiv_fst] at e1
  rw [hsnd, mfderiv_snd] at e2
  have hinj : Injective L := fun a a' h => Prod.ext
    (hb p.1 ((congrArg (fun T => T a) e1).trans ((congrArg
      (mfderiv (𝓡∂ 3) (𝓡 2) (fun q => (g q).1) (f p)) h).trans (congrArg (fun T => T a') e1).symm)))
    ((congrArg (fun T => T a) e2).trans ((congrArg
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (f p)) h).trans
        (congrArg (fun T => T a') e2).symm))
  refine ⟨hinj, ?_⟩
  let L' : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := L.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') (by simp)).1 hinj

theorem cylinderTube_mem_boundary_iff (p : ring × ℝ) :
    cylinderTube p ∈ (𝓡∂ 3).boundary (ClosedBall 3) ↔ ringGauge p.1 = 0 := by
  have h := sq_norm_ringVec (p := ((p.1 : Plane), p.2)) (ne_zero_of_mem_ring p.1.2)
  have hr := radius_mem p.2
  have hs : 1 - radius p.2 ^ 2 ≠ 0 := by nlinarith
  rw [ClosedBall.boundary_eq, mem_ofPred_eq, val_cylinderTube, ringGauge_eq_zero_iff,
    ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, h, one_pow, sub_eq_self, mul_eq_zero,
    or_iff_left hs, sub_eq_zero, eq_comm]

/-- The two boundary circles lie in the caps. -/
theorem cylinderTube_strata {x : ring} (hx : ringGauge x = 0) (t : ℝ) :
    (cylinderTube (x, t) ∈ ballSutured.rPlus ↔ 2 ≤ ‖(x : Plane)‖) ∧
      (cylinderTube (x, t) ∈ ballSutured.rMinus ↔ ‖(x : Plane)‖ ≤ 2) ∧
      cylinderTube (x, t) ∉ ballSutured.annuli := by
  have hb := (cylinderTube_mem_boundary_iff (x, t)).2 hx
  rw [ClosedBall.boundary_eq, mem_ofPred_eq] at hb
  have hr := radius_mem t
  set m := Real.sqrt (1 - radius t ^ 2)
  have hm : (Real.sqrt 2)⁻¹ < m := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hp : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have h2 : (cylinderTube (x, t)).val 2 = (‖(x : Plane)‖ - 2) * m := by
    rw [val_cylinderTube, ringVec]; rfl
  have hA : cylinderTube (x, t) ∉ ballSutured.annuli ↔
      ¬ |(cylinderTube (x, t)).val 2| ≤ (Real.sqrt 2)⁻¹ := by
    rw [annuli_ballSutured, mem_ofPred_eq, and_iff_right hb]
  have hP : cylinderTube (x, t) ∈ ballSutured.rPlus ↔
      (Real.sqrt 2)⁻¹ ≤ (cylinderTube (x, t)).val 2 := by
    rw [show ballSutured.rPlus = cap 1 from rfl, cap, mem_ofPred_eq, and_iff_right hb, one_mul]
  have hM : cylinderTube (x, t) ∈ ballSutured.rMinus ↔
      (Real.sqrt 2)⁻¹ ≤ -(cylinderTube (x, t)).val 2 := by
    rw [show ballSutured.rMinus = cap (-1) from rfl, cap, mem_ofPred_eq, and_iff_right hb,
      neg_one_mul]
  rw [hA, hP, hM, h2]
  rcases mul_eq_zero.1 (show (‖(x : Plane)‖ - 3) * (‖(x : Plane)‖ - 1) = 0 by
    linarith [ringGauge_eq_zero_iff.1 hx]) with h | h <;> rw [sub_eq_zero.1 h]
  · refine ⟨iff_of_true ?_ (by norm_num), iff_of_false ?_ (by norm_num), ?_⟩
    · linarith
    · linarith
    · rw [not_le, abs_of_pos (by linarith)]; linarith
  · refine ⟨iff_of_false ?_ (by norm_num), iff_of_true ?_ (by norm_num), ?_⟩
    · linarith
    · linarith
    · rw [not_le, abs_of_neg (by linarith)]; linarith

/-- The cylinder of radius `3/5` about the axis is a decomposing surface of the ball with one
suture. -/
theorem exists_cylinder : ∃ S : DecomposingSurface ballSutured,
    S.carrier = {q | q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2} := by
  obtain ⟨_, _, hv, hvb, hbd, -⟩ := exists_manifold_superlevel (m := 1) (K := ring)
    contDiff_ringGauge.contMDiff (fun _ => Iff.rfl) surjective_mfderiv_ringGauge
  have : CompactSpace ring := isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const contDiff_ringGauge.continuous)
    ((Metric.isBounded_closedBall (x := (0 : Plane)) (r := 3)).subset fun v hv => by
      simpa using (ringGauge_nonneg_iff.1 hv).2))
  have hv' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane × ℝ) ∞
      fun p : ring × ℝ => ((p.1 : Plane), p.2) :=
    (hv.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hs : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ cylinderTube := by
    have h : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun p : ring × ℝ => ringVec ((p.1 : Plane), p.2) := fun p =>
      ContMDiffAt.comp (g := ringVec) p (contDiffAt_ringVec (p := ((p.1 : Plane), p.2))
        (ne_zero_of_mem_ring p.1.2)).contMDiffAt (hv' p)
    exact ClosedBall.contMDiff_mk (h.congr val_cylinderTube) fun p => (cylinderTube p).norm_val_le
  have hrho : ∀ p, rho (cylinderTube p).val = radius p.2 := fun p => by
    rw [val_cylinderTube, rho_ringVec (p := ((p.1 : Plane), p.2)) (ne_zero_of_mem_ring p.1.2)]
  refine ⟨{
    Surface := ring
    tube := cylinderTube
    isDecomposingTube := ⟨hs, isOpenEmbedding_cylinderTube_and_range.1, fun p => ?_, fun p => ?_,
      fun y hy => (show y ∈ (∅ : Set (ClosedBall 3)) from hy.2).elim, fun x hx t _ => ?_,
      fun i y hy => ?_⟩ }, ?_⟩
  · refine bijective_mfderiv_of_leftInverse (ι := Subtype.val) (hv.mdifferentiable (by simp))
      (fun x => (hvb x).1) (g := fun q => ringBack q.val) (hs.mdifferentiableAt (by simp)) ?_
      fun q => ?_
    · have hr := radius_mem p.2
      refine ((contDiffAt_ringBack (q := (cylinderTube p).val) ?_ ?_ ?_).comp_contMDiffAt
        (ClosedBall.contMDiff_val (cylinderTube p))).mdifferentiableAt (by simp)
      · rw [hrho]; linarith
      · rw [hrho]; linarith
      · rw [hrho, four_mul_radius]; exact sq_meridianWidth_lt _
    · rw [val_cylinderTube]
      exact ringBack_ringVec (p := ((q.1 : Plane), q.2)) (ne_zero_of_mem_ring q.1.2)
  · rw [cylinderTube_mem_boundary_iff, hbd]; rfl
  · rw [hbd] at hx
    obtain ⟨a, b, c⟩ := cylinderTube_strata hx t
    obtain ⟨a', b', c'⟩ := cylinderTube_strata hx 0
    exact ⟨a.trans a'.symm, b.trans b'.symm, iff_of_false c c'⟩
  · obtain ⟨⟨p, -, rfl⟩, hA⟩ := hy
    refine absurd (mem_iUnion.2 ⟨i, hA⟩) (cylinderTube_strata (x := p.1) ?_ p.2).2.2
    obtain ⟨z, -, hz⟩ := hA
    exact (cylinderTube_mem_boundary_iff p).1 (hz ▸ ballSutured.collar_subset i (mem_range_self z))
  · have h0 : radius 0 = 3 / 5 := by rw [radius, meridianWidth_zero, zero_div, add_zero]
    ext q
    constructor
    · rintro ⟨p, (hp : p.2 = 0), rfl⟩
      show (cylinderTube p).val 0 ^ 2 + (cylinderTube p).val 1 ^ 2 = _
      rw [← sq_rho, hrho, hp, h0]
    · intro (hq : q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2)
      have hr : rho q.val = 3 / 5 := by rw [rho, hq, Real.sqrt_sq (by norm_num)]
      obtain ⟨p, rfl⟩ : q ∈ range cylinderTube := by
        rw [isOpenEmbedding_cylinderTube_and_range.2, mem_ofPred_eq, hr]; norm_num
      refine ⟨p, ?_, rfl⟩
      rw [hrho, radius] at hr
      exact isOpenEmbedding_meridianWidth.injective (by rw [meridianWidth_zero]; linarith)

/-! ### The boundary circles -/

/-- The boundary of the cylinder is two parallels. -/
theorem cylinder_inter_boundary :
    {q : ClosedBall 3 | q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2} ∩ (𝓡∂ 3).boundary (ClosedBall 3) =
      {q | ‖q.val‖ = 1 ∧ (q.val 2 = 4 / 5 ∨ q.val 2 = -(4 / 5))} := by
  rw [ClosedBall.boundary_eq]
  ext q
  have key : ‖q.val‖ = 1 → (q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2 ↔
      q.val 2 = 4 / 5 ∨ q.val 2 = -(4 / 5)) := fun h => by
    have h1 := sum_sq_of_norm_eq_one h
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> intro <;> linarith
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, (key h2).1 h1⟩, fun ⟨h1, h2⟩ => ⟨(key h1).2 h2, h1⟩⟩

theorem exists_mem_upperCircle : ∃ y : ClosedBall 3, ‖y.val‖ = 1 ∧ y.val 2 = 4 / 5 := by
  have hn : ‖(!₂[3 / 5, 0, 4 / 5] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_eq_one_of_sum_sq (by simp; norm_num)
  exact ⟨ClosedBall.mk _ hn.le, hn, rfl⟩

/-- The parallel at the height `4/5` is connected. -/
theorem isPreconnected_upperCircle :
    IsPreconnected {q : ClosedBall 3 | ‖q.val‖ = 1 ∧ q.val 2 = 4 / 5} := by
  have h : bandHeight (4 / 3) = 4 / 5 := by
    rw [bandHeight, show (1 : ℝ) + (4 / 3) ^ 2 = (5 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [← h, ← levelCircle_eq]
  exact isPreconnected_levelCircle _

/-- The upper boundary circle of the cylinder. -/
theorem component_cylinder {y : ClosedBall 3} (hy : ‖y.val‖ = 1) (h : y.val 2 = 4 / 5) :
    connectedComponentIn ({q : ClosedBall 3 | q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2} ∩
      (𝓡∂ 3).boundary (ClosedBall 3)) y = {q | ‖q.val‖ = 1 ∧ q.val 2 = 4 / 5} := by
  rw [cylinder_inter_boundary]
  refine subset_antisymm (fun q hq => ?_)
    (isPreconnected_upperCircle.subset_connectedComponentIn ⟨hy, h⟩ fun q hq => ⟨hq.1, Or.inl hq.2⟩)
  have hq' := connectedComponentIn_subset _ _ hq
  refine ⟨hq'.1, hq'.2.resolve_right fun hn => ?_⟩
  have hc : Continuous fun q : ClosedBall 3 => q.val 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val
  obtain ⟨r, hr, h0⟩ := isPreconnected_connectedComponentIn.intermediate_value hq
    (mem_connectedComponentIn ⟨hy, Or.inl h⟩) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (q.val 2) (y.val 2) by rw [hn, h]; norm_num)
  rcases (connectedComponentIn_subset _ _ hr).2 with h1 | h1 <;>
    linarith [show r.val 2 = 0 from h0]

/-- It bounds a disc in `R₊`. -/
theorem boundsDisk_upperCircle : Surface.BoundsDisk (X := ↥ballSutured.surfaceR)
    (Subtype.val ⁻¹' {q | ‖q.val‖ = 1 ∧ q.val 2 = 4 / 5}) := by
  obtain ⟨e, he⟩ := exists_homeomorph_upper (c := 4 / 5) (by norm_num) (by norm_num)
  have hsub : ∀ x : {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ 4 / 5 ≤ x.val 2},
      x.1 ∈ ballSutured.surfaceR := fun x => Or.inl ⟨x.2.1, by
    rw [one_mul]
    refine le_trans ?_ x.2.2
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)⟩
  refine ⟨fun z => ⟨(e.symm z).1, hsub _⟩,
    (IsEmbedding.subtypeVal.comp e.symm.isEmbedding).codRestrict _ _, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(e.symm z).2.1, (he _).1 (by rwa [e.apply_symm_apply])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨e ⟨x, h1, h2.ge⟩, (he _).2 h2, Subtype.ext ?_⟩
    show (e.symm (e ⟨x.1, _⟩)).1 = x.1
    rw [e.symm_apply_apply]

/-! ### The cylinder is no disc -/

/-- No component of the cylinder is a disc: the angle about the axis is a map to the circle that
cannot be shrunk to a point. -/
theorem isEmpty_component_cylinder_homeomorph (x : ClosedBall 3) :
    IsEmpty (connectedComponentIn {q : ClosedBall 3 | q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2} x ≃ₜ
      Metric.closedBall (0 : ℂ) 1) := by
  refine ⟨fun e => ?_⟩
  set S : Set (ClosedBall 3) := {q | q.val 0 ^ 2 + q.val 1 ^ 2 = (3 / 5) ^ 2}
  have hx : x.val 0 ^ 2 + x.val 1 ^ 2 = (3 / 5) ^ 2 := by
    by_contra hx
    exact (connectedComponentIn_eq_empty (F := S) hx).le (e.symm ⟨0, by simp⟩).2
  have hz : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  have hn : ∀ z : Circle, ‖(!₂[3 / 5 * (z : ℂ).re, 3 / 5 * (z : ℂ).im, x.val 2] :
      EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := fun z => by
    refine le_trans (le_of_eq ?_) x.norm_val_le
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination (3 / 5) ^ 2 * hz z - hx
  let i : Circle → ClosedBall 3 := fun z => ClosedBall.mk _ (hn z)
  have hi : Continuous i := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      fin_cases k
      exacts [continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val),
        continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val),
        continuous_const])) _
  have hw : ‖(⟨5 / 3 * x.val 0, 5 / 3 * x.val 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    linear_combination (5 / 3) ^ 2 * hx
  have hxi : x ∈ range i := ⟨⟨_, mem_sphere_zero_iff_norm.2 hw⟩, ClosedBall.ext (by
    have h : ∀ t : ℝ, 3 / 5 * (5 / 3 * t) = t := fun t => by ring
    ext k; fin_cases k <;> simp [i, h])⟩
  have := Circle.connectedSpace
  have hsub : ∀ z, i z ∈ connectedComponentIn S x := fun z =>
    (isPreconnected_range hi).subset_connectedComponentIn hxi (by
      rintro _ ⟨z, rfl⟩
      show (3 / 5 * (z : ℂ).re) ^ 2 + (3 / 5 * (z : ℂ).im) ^ 2 = _
      linear_combination (3 / 5) ^ 2 * hz z) (mem_range_self z)
  have ha : ∀ q : connectedComponentIn S x,
      (⟨5 / 3 * q.1.val 0, 5 / 3 * q.1.val 1⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun q => by
    have : q.1.val 0 ^ 2 + q.1.val 1 ^ 2 = (3 / 5) ^ 2 := connectedComponentIn_subset S x q.2
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    linear_combination (5 / 3) ^ 2 * this
  have hc : ∀ k : Fin 3, Continuous fun q : connectedComponentIn S x => q.1.val k :=
    fun k => ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val).comp continuous_subtype_val
  let a : C(connectedComponentIn S x, Circle) := ⟨fun q => ⟨_, ha q⟩,
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul (hc 0)).prodMk (continuous_const.mul (hc 1)))).subtype_mk _⟩
  let j : C(Circle, connectedComponentIn S x) := ⟨fun z => ⟨i z, hsub z⟩, hi.subtype_mk _⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (connectedComponentIn S x) := e.contractibleSpace
  have haj : ∀ z, (a.comp j) z = z := fun z => Circle.ext (Complex.ext
    (show 5 / 3 * (3 / 5 * (z : ℂ).re) = _ by ring) (show 5 / 3 * (3 / 5 * (z : ℂ).im) = _ by ring))
  obtain ⟨c, hc⟩ := id_nullhomotopic (connectedComponentIn S x)
  exact Circle.not_nullhomotopic_of_odd (a.comp j) (fun z => by rw [haj, haj])
    ⟨a c, ContinuousMap.Homotopic.comp (.refl a) (hc.comp (.refl j))⟩

end Published5.SuturedDecomposition.Test
