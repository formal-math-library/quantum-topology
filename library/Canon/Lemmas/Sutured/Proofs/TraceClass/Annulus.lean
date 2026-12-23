/-
Circles in an annulus, seen in the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCross
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Surface.TorusHomeoTwist
import Canon.Lemmas.Sutured.Proofs.TraceClass.Regions
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Surface.Torus

/-!
# A circle in an annulus

The annulus of height `(-1, 1)` is part of the torus of two angles, in which the circle of second
angle `π` joins its two edges.  So the relation between regions and degrees in the torus describes
the circles in the annulus.

## Main results

* `Sutured.TraceClass.isBand_proj`: the band in the torus given by a positive map of planes.
* `Sutured.TraceClass.degree_firstAngle_eq_one_iff`: a circle in the annulus turns once round it
  exactly when it separates the edges and has the upper side of its band at the upper edge.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy Published2.Links.AttachingCircles
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

/-- A linear map of planes with positive determinant is bijective. -/
theorem bijective_of_signedArea_pos {L : ℝ × ℝ →L[ℝ] ℂ}
    (h : 0 < signedArea (L (1, 0)) (L (0, 1))) : Bijective L := by
  have hi : Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 := signedArea_map L v (0, 1)
    have h2 := signedArea_map L (1, 0) v
    rw [show L v = 0 from hv] at h1 h2
    simp only [signedArea, Complex.zero_re, Complex.zero_im, zero_mul, mul_zero, sub_zero, mul_one,
      one_mul] at h1 h2
    exact Prod.ext ((mul_eq_zero.1 h1.symm).resolve_right h.ne')
      ((mul_eq_zero.1 h2.symm).resolve_right h.ne')
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Complex.finrank_real_complex]; simp)).1 hi⟩

/-- A smooth map of the plane with positive Jacobian on the strip, injective there up to the period,
gives a positive band in the torus of two angles. -/
theorem isBand_proj {k : ℝ × ℝ → ℂ} (hk : ContDiff ℝ ∞ k)
    (hper : ∀ s t, AngleTorus.proj (k (s + 2 * π, t)) = AngleTorus.proj (k (s, t)))
    (hinj : ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → AngleTorus.proj (k p) = AngleTorus.proj (k q) →
      p.2 = q.2 ∧ ∃ n : ℤ, p.1 - q.1 = n * (2 * π))
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (fderiv ℝ k p (1, 0)) (fderiv ℝ k p (0, 1))) :
    IsBand (AngleTorus.proj ∘ k) ∧ IsPositiveAt (AngleTorus.proj ∘ k) 0 := by
  have hkd : ∀ p, DifferentiableAt ℝ k p := fun p => hk.differentiable (by simp) p
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (AngleTorus.proj ∘ k) := fun p =>
    (Stab.hasMFDerivAt_proj (k p)).1.comp p hk.contMDiff.contMDiffAt
  refine ⟨⟨hsm, hper, fun p hp => ?_, hinj⟩, ?_⟩
  · have := SmoothEmbedding.isManifold_real AngleTorus
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun q => hsm q) ?_
    have h := (Stab.hasMFDerivAt_proj (k p)).2.comp p (hkd p).hasFDerivAt.hasMFDerivAt
    rw [h.mfderiv]
    exact bijective_of_signedArea_pos (hpos p hp)
  · obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj (k (0, 0))) (k (0, 0))
      (mem_chart_source ℂ _)
    have h1 : (fun r => chartAt ℂ (AngleTorus.proj (k (0, 0))) (AngleTorus.proj (k r))) =ᶠ[𝓝 (0, 0)]
        fun r => k r + c := (hkd (0, 0)).continuousAt.eventually hc
    have h2 := ((hkd (0, 0)).hasFDerivAt.add_const c).congr_of_eventuallyEq h1
    show 0 < signedArea (fderiv ℝ (fun r => chartAt ℂ (AngleTorus.proj (k (0, 0)))
      (AngleTorus.proj (k r))) (0, 0) (1, 0)) (fderiv ℝ (fun r => chartAt ℂ
        (AngleTorus.proj (k (0, 0))) (AngleTorus.proj (k r))) (0, 0) (0, 1))
    rw [h2.fderiv]
    exact hpos (0, 0) (by simp)

/-- The coordinates of a band about the circle of second angle `π`. -/
def far (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + ((π + p.2 : ℝ) : ℂ) * Complex.I

theorem proj_far (p : ℝ × ℝ) :
    AngleTorus.proj (far p) = AngleTorus.mk (Circle.exp p.1) (Circle.exp (π + p.2)) :=
  AngleTorus.proj_ofReal_add _ _

theorem isBand_far : IsBand (AngleTorus.proj ∘ far) ∧ IsPositiveAt (AngleTorus.proj ∘ far) 0 := by
  have hd : ∀ p, HasFDerivAt far (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I) p := fun p =>
    (Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_snd.const_add π)).mul_const' Complex.I)
  refine isBand_proj ?_ (fun s t => ?_) (fun p q hp hq h => ?_) fun p _ => ?_
  · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_snd)).mul contDiff_const)
  · rw [proj_far, proj_far, Circle.exp_add_two_pi]
  · rw [proj_far, proj_far] at h
    have h1 : Circle.exp p.1 = Circle.exp q.1 := congrArg Prod.fst h
    have h2 : Circle.exp (π + p.2) = Circle.exp (π + q.2) := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨by linarith [Torus.eq_of_exp_eq_of_abs_sub_lt h2 (by
      rw [abs_lt] at hp hq ⊢
      constructor <;> linarith [Real.pi_gt_three])], m, by linarith⟩
  · rw [(hd p).fderiv]
    simp [signedArea]

variable {k : ℝ × ℝ → ℂ}

/-- The first angle of the torus. -/
def firstAngle : C(AngleTorus, Circle) := ⟨fun p => p.1, AngleTorus.continuous_fst⟩

/-- The circle of the second angle `π`. -/
def farCircle : C(Circle, AngleTorus) :=
  ⟨fun z => AngleTorus.mk z (Circle.exp π), AngleTorus.continuous_mk continuous_id continuous_const⟩

theorem core_far : core isBand_far.1 = farCircle := by
  ext1 z
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  rw [core_exp, comp_apply, proj_far, add_zero]
  rfl

/-- The band `k` and the band about the circle of second angle `π`. -/
def bandPair (k : ℝ × ℝ → ℂ) : Fin 2 → ℝ × ℝ → AngleTorus :=
  ![AngleTorus.proj ∘ k, AngleTorus.proj ∘ far]

theorem isBand_bandPair (hk : IsBand (AngleTorus.proj ∘ k)) (i : Fin 2) :
    IsBand (bandPair k i) := by
  fin_cases i
  exacts [hk, isBand_far.1]

theorem bandPair_disjoint (him : ∀ p : ℝ × ℝ, |p.2| < 1 → |(k p).im| < 1) (i j : Fin 2)
    (p q : ℝ × ℝ) (hp : |p.2| < 1) (hq : |q.2| < 1) (h : bandPair k i p = bandPair k j q) :
    i = j := by
  have key : ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 →
      AngleTorus.proj (k p) ≠ AngleTorus.proj (far q) := fun p q hp hq h => by
    have h1 : Circle.exp (k p).im = Circle.exp (π + q.2) := by
      rw [proj_far] at h
      exact congrArg Prod.snd h
    have h2 := abs_lt.1 (him p hp)
    rw [abs_lt] at hq
    have h3 := Torus.eq_of_exp_eq_of_abs_sub_lt h1 (by
      rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three])
    linarith [Real.pi_gt_three]
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h (key p q hp hq)
  · exact absurd h.symm (key q p hq hp)
  · rfl

/-- The points of second angle between `1` and `π` or between `-π` and `-1` lie off the circles. -/
theorem proj_notMem_cores (hk : IsBand (AngleTorus.proj ∘ k))
    (him : ∀ p : ℝ × ℝ, |p.2| < 1 → |(k p).im| < 1) {x y : ℝ} (h1 : 1 ≤ |y|) (h2 : |y| < π) :
    AngleTorus.proj (x + y * Complex.I) ∉ cores (isBand_bandPair hk) := fun h => by
  rw [AngleTorus.proj_ofReal_add] at h
  obtain ⟨i, θ, h⟩ := (mem_cores _).1 h
  rw [abs_lt] at h2
  fin_cases i
  · have h3 := abs_lt.1 (him (θ, 0) (by simp))
    have h4 := Torus.eq_of_exp_eq_of_abs_sub_lt (show Circle.exp (k (θ, 0)).im = Circle.exp y from
      congrArg Prod.snd h) (by
        rw [abs_lt]
        constructor <;> linarith [Real.pi_gt_three])
    exact absurd (h4 ▸ him (θ, 0) (by simp)) (not_lt.2 h1)
  · replace h : AngleTorus.proj (far (θ, 0)) = AngleTorus.mk (Circle.exp x) (Circle.exp y) := h
    rw [proj_far] at h
    have h4 := Torus.eq_of_exp_eq_of_abs_sub_lt (show Circle.exp (π + 0) = Circle.exp y from
      congrArg Prod.snd h) (abs_lt.2 ⟨by linarith, by linarith [Real.pi_gt_three]⟩)
    linarith

/-- The region does not change along the fibres above and below the annulus. -/
theorem region_proj_eq (hk : IsBand (AngleTorus.proj ∘ k))
    (him : ∀ p : ℝ × ℝ, |p.2| < 1 → |(k p).im| < 1) (z : AngleTorus) {a b x : ℝ}
    (hab : ∀ y ∈ uIcc a b, 1 ≤ |y| ∧ |y| < π) :
    region (isBand_bandPair hk) z (AngleTorus.proj (x + a * Complex.I)) =
      region (isBand_bandPair hk) z (AngleTorus.proj (x + b * Complex.I)) := by
  refine region_eq_of_isPreconnected _
    (T := (fun y : ℝ => AngleTorus.proj (x + y * Complex.I)) '' uIcc a b)
    (isPreconnected_uIcc.image _ ((AngleTorus.continuous_proj.comp (by fun_prop)).continuousOn)) ?_
    (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩
  exact proj_notMem_cores hk him (hab y hy).1 (hab y hy).2

/-- A circle that turns once about the first angle is homotopic to the far circle. -/
theorem homotopic_farCircle (hk : IsBand (AngleTorus.proj ∘ k))
    (him : ∀ p : ℝ × ℝ, |p.2| < 1 → |(k p).im| < 1) (hkc : Continuous k)
    (h : Circle.degree (firstAngle.comp (core hk)) = 1) : (core hk).Homotopic farCircle := by
  let β : C(Circle, Circle) := ⟨fun z => (core hk z).2,
    AngleTorus.continuous_snd.comp (core hk).continuous⟩
  have hF : Continuous fun θ : ℝ => (k (θ, 0)).im := by fun_prop
  have hβ : Circle.degree β = 0 := by
    have h1 := Circle.lift_add_two_pi (f := β) hF (fun θ => by
      show _ = (core hk (Circle.exp θ)).2
      rw [core_exp]
      rfl) 0
    have h2 := abs_lt.1 (him (0, 0) (by simp))
    have h3 := abs_lt.1 (him (0 + 2 * π, 0) (by simp))
    have h4 : |(Circle.degree β : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_gt_three]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  exact (Circle.homotopic_of_degree_eq (h.trans Circle.degree_id.symm)).prodMk
    (Circle.homotopic_of_degree_eq (g := .const _ (Circle.exp π))
      (hβ.trans (Circle.degree_const _).symm))

/-- **A circle in an annulus.**  A circle of the part of the torus with second angle in `(-1, 1)`,
given with a band, turns once about the first angle exactly when it separates the edges of this
part, the side of the band above it lying at the upper edge. -/
theorem degree_firstAngle_eq_one_iff (hk : IsBand (AngleTorus.proj ∘ k)) (hkc : Continuous k)
    (hpos : IsPositiveAt (AngleTorus.proj ∘ k) 0)
    (him : ∀ p : ℝ × ℝ, |p.2| < 1 → |(k p).im| < 1) :
    Circle.degree (firstAngle.comp (core hk)) = 1 ↔
      AngleTorus.proj (0 + (-1 : ℝ) * Complex.I) ∉ connectedComponentIn
          (cores (isBand_bandPair hk))ᶜ (AngleTorus.proj (0 + (1 : ℝ) * Complex.I)) ∧
        AngleTorus.proj (k (0, 1 / 2)) ∈ connectedComponentIn
          (cores (isBand_bandPair hk))ᶜ (AngleTorus.proj (0 + (1 : ℝ) * Complex.I)) := by
  have hG := isBand_bandPair hk
  have hd := bandPair_disjoint him
  have hpos' : ∀ i, IsPositiveAt (bandPair k i) 0 := Fin.forall_fin_two.2 ⟨hpos, isBand_far.2⟩
  set z := AngleTorus.proj (0 + (1 : ℝ) * Complex.I)
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hz : z ∉ cores hG := by
    have := proj_notMem_cores hk him (x := 0) (y := 1) (by simp)
      (by rw [abs_one]; linarith [Real.pi_gt_three])
    rwa [h0] at this
  have hz1 : region hG z z = 1 := (region_eq_one hG).2 (mem_connectedComponentIn hz)
  -- the far circle
  have hlow : region hG z (bandPair k 1 (0, -(1 / 2))) = 1 := by
    rw [← hz1]
    have := region_proj_eq hk him z (a := π + -(1 / 2)) (b := 1) (x := 0) fun y hy => by
      rw [uIcc_of_ge (by linarith [Real.pi_gt_three])] at hy
      rw [abs_of_pos (by linarith [hy.1])]
      exact ⟨hy.1, by linarith [hy.2]⟩
    rw [h0] at this
    refine Eq.trans ?_ this
    rfl
  have hup : region hG z (bandPair k 1 (0, 1 / 2)) =
      region hG z (AngleTorus.proj (0 + (-1 : ℝ) * Complex.I)) := by
    have := region_proj_eq hk him z (a := -π + 1 / 2) (b := -1) (x := 0) fun y hy => by
      rw [uIcc_of_le (by linarith [Real.pi_gt_three])] at hy
      rw [abs_of_neg (by linarith [hy.2])]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [h0] at this
    refine Eq.trans (congrArg _ ?_) this
    show AngleTorus.proj (far (0, 1 / 2)) = _
    rw [proj_far, ← h0, AngleTorus.proj_ofReal_add, show π + 1 / 2 = -π + 1 / 2 + 2 * π by ring,
      Circle.exp_add_two_pi]
  -- the relation
  have hrel := sum_mul_degree_eq_zero (isCurveFamily_core hG hd)
    (fun p hp => eventually_region hG z hp)
    (hasJump_core hG hpos' hd fun p hp => eventually_region hG z hp) firstAngle
  rw [Fin.sum_univ_two] at hrel
  have h1 : Circle.degree (firstAngle.comp farCircle) = 1 := Circle.degree_id
  rw [← core_far] at h1
  replace hrel : (region hG z (AngleTorus.proj (k (0, 1 / 2))) -
      region hG z (AngleTorus.proj (k (0, -(1 / 2))))) * Circle.degree (firstAngle.comp (core hk)) +
        (region hG z (bandPair k 1 (0, 1 / 2)) - region hG z (bandPair k 1 (0, -(1 / 2)))) *
          Circle.degree (firstAngle.comp (core isBand_far.1)) = 0 := hrel
  rw [h1, hlow, hup, mul_one] at hrel
  rw [← region_eq_one hG, ← region_eq_one hG]
  have a := region_eq_zero_or hG z (AngleTorus.proj (0 + (-1 : ℝ) * Complex.I))
  have b := region_eq_zero_or hG z (AngleTorus.proj (k (0, 1 / 2)))
  have c := region_eq_zero_or hG z (AngleTorus.proj (k (0, -(1 / 2))))
  constructor
  · intro h
    rw [h, mul_one] at hrel
    have hsep : ¬(region hG z (AngleTorus.proj (k (0, 1 / 2))) =
          region hG z (AngleTorus.proj (k (0, -(1 / 2)))) ∧
        region hG z (bandPair k 1 (0, 1 / 2)) = region hG z (bandPair k 1 (0, -(1 / 2)))) :=
      fun h' => by
        obtain ⟨u, hu⟩ := exists_degree_eq_ite
          (fun i => isSmoothEmbedding_core (hG i)) (disjoint_core hG hd)
          (isPreconnected_compl_cores hG hpos' hd hz (Fin.forall_fin_two.2 h'))
        have e0 : Circle.degree ((u 0).comp (core hk)) = 1 := (hu 0 0).trans (if_pos rfl)
        have e1 : Circle.degree ((u 0).comp (core isBand_far.1)) = 0 :=
          (hu 1 0).trans (if_neg (by simp))
        rw [core_far, ← Circle.degree_eq_of_homotopic
          ((ContinuousMap.Homotopic.refl (u 0)).comp (homotopic_farCircle hk him hkc h)), e0] at e1
        exact one_ne_zero e1
    rw [hlow, hup] at hsep
    omega
  · rintro ⟨h2, h3⟩
    rw [h3, a.resolve_right h2] at hrel
    rcases c with c | c <;> rw [c] at hrel <;> linarith

end Sutured.TraceClass
