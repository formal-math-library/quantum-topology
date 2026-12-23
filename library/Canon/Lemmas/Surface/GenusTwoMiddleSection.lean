/-
The section of the surface of genus two between its holes.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Surface.CutSystemCurves
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The section of the surface of genus two between its holes

The part of the section `y = 0` of the standard surface of genus two between the two holes is a
smooth simple closed curve.  It does not separate the surface, so it does not bound a disc, and it
meets the boundary circle of each hole once.

## Main results

* `Surface.BoundsDisk.not_isPreconnected_compl`: a curve that bounds a disc separates.
* `Surface.exists_framedLink_of_regular_curve`: the vertical band over a regular closed curve.
* `Surface.GenusTwo.isMulticurve_middleSection`: the section is a simple diagram.
* `Surface.GenusTwo.exists_framedLink_middleSection`: its vertical band is a framed link.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Surface

/-- A curve that bounds a disc separates a surface in which some simple closed curve is not
contractible. -/
theorem BoundsDisk.not_isPreconnected_compl {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {a C : Set X}
    (ha : IsSimpleClosedCurve a) (hac : ¬ IsContractibleCurve a) (h : BoundsDisk C) :
    ¬ IsPreconnected Cᶜ := by
  obtain ⟨f, hf, rfl⟩ := h
  intro hpre
  have hU : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) :=
    Brouwer.isOpen_image_ball_of_continuous_of_injective (F := EuclideanSpace ℝ (Fin 2)) (ι := id)
      (by simp [Complex.finrank_real_complex]) continuous_id Function.injective_id
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩) hf.continuous
      hf.injective
  have hcover : (f '' {z | ‖(z : ℂ)‖ = 1})ᶜ ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∪ (range f)ᶜ := by
    intro y hy
    refine or_iff_not_imp_right.2 fun hr => ?_
    obtain ⟨z, rfl⟩ := not_not.1 hr
    exact ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 => hy ⟨z, h1, rfl⟩, rfl⟩
  have h0 : f ⟨0, by simp⟩ ∈ (f '' {z | ‖(z : ℂ)‖ = 1})ᶜ := by
    rintro ⟨z, hz, hz0⟩
    obtain rfl := hf.injective hz0
    simp at hz
  have hV : ((f '' {z | ‖(z : ℂ)‖ = 1})ᶜ ∩ (range f)ᶜ).Nonempty := by
    by_contra hne
    have hr : range f = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact hne ⟨y, fun hy' => hy (image_subset_range _ _ hy'), hy⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace X :=
      (hf.toHomeomorph.trans ((Homeomorph.setCongr hr).trans
        (Homeomorph.Set.univ X))).symm.contractibleSpace
    exact hac ha.isContractibleCurve
  obtain ⟨y, -, hyU, hyV⟩ := hpre _ _ hU (isCompact_range hf.continuous).isClosed.isOpen_compl
    hcover ⟨_, h0, ⟨0, by simp⟩, by simp, rfl⟩ hV
  exact hyV (image_subset_range _ _ hyU)

/-- The vertical band over a regular closed curve of a standard surface is a framed link. -/
theorem exists_framedLink_of_regular_curve {g : ℕ} {c : ℝ → standard g}
    (hc : ContDiff ℝ ∞ fun t => (c t : EuclideanSpace ℝ (Fin 3))) (hper : Function.Periodic c 1)
    (himm : ∀ t, deriv (fun t => (c t : EuclideanSpace ℝ (Fin 3))) t ≠ 0)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) :
    ∃ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (standard g × ℝ),
      (L : Set (standard g × ℝ)) = range c ×ˢ Icc (-1 : ℝ) 1 := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := contMDiff_standard_of_comp_val g hc.contMDiff
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t ≠ 0 := fun t h => himm t (by
    have h1 := mfderiv_comp t ((contMDiff_standard_val g).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [h, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at h1
    rw [← fderiv_apply_one_eq_deriv]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h1)
  have hb := Skein.isBandFamily_verticalBand_const (I := 𝓡 2) (γ := fun _ : Fin 1 => c)
    (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos) (fun _ => hs) (fun _ => hper)
    (fun _ => hd) (fun _ => hinj) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨⟨_, _, _, hb, rfl⟩, (Skein.bandSet_verticalBand_const _ _ fun _ => one_pos).trans ?_⟩
  simp only [zero_sub, zero_add, iUnion_const]

namespace GenusTwo

/-- The section between the holes is a simple diagram. -/
theorem isMulticurve_middleSection : IsMulticurve (axisSection (-1 / 3) (1 / 3)) := by
  refine CutSystemSanity.isSimpleClosedCurve_middleSection.isMulticurve fun h => ?_
  refine h.not_isPreconnected_compl (isSimpleClosedCurve_range_holeLoop 0)
    (not_isContractibleCurve_range_holeLoop 0) (isConnected_compl_of_subset_axis_or_holes
      (isClosed_axisSection _ _) (fun p hp hy => (hy hp.1).elim) (q₀ := outerLoop 1) rfl
      fun hq => ?_).isPreconnected
  have h1 : (1 : ℝ) ≤ 1 / 3 := hq.2.2
  norm_num at h1

/-- The section between the holes misses the outer seam. -/
theorem disjoint_middleSection_range_outerLoop :
    Disjoint (axisSection (-1 / 3) (1 / 3)) (range outerLoop) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨hy, h1, h2⟩ ⟨z, rfl⟩
  change (z : ℂ).im = 0 at hy
  change -1 / 3 ≤ (z : ℂ).re at h1
  change (z : ℂ).re ≤ 1 / 3 at h2
  have h := re_sq_add_im_sq z
  rw [hy] at h
  nlinarith

/-- The vertical band over the section between the holes is a framed link. -/
theorem exists_framedLink_middleSection :
    ∃ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (standard 2 × ℝ),
      (L : Set (standard 2 × ℝ)) = axisSection (-1 / 3) (1 / 3) ×ˢ Icc (-1 : ℝ) 1 := by
  let x : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * t) / 3
  let r : ℝ → ℝ := fun t => Real.sqrt ((1 - x t ^ 2) * (4 / 9 - x t ^ 2))
  let z : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * t) / 3 * r t
  have hx : ∀ t, x t ^ 2 ≤ 1 / 9 := fun t => by
    have := Real.cos_sq_le_one (2 * Real.pi * t)
    simp only [x]
    nlinarith
  have hpos : ∀ t, 0 < (1 - x t ^ 2) * (4 / 9 - x t ^ 2) := fun t =>
    mul_pos (by linarith [hx t]) (by linarith [hx t])
  have hr : ∀ t, 0 < r t := fun t => Real.sqrt_pos.2 (hpos t)
  have hxs : ContDiff ℝ ∞ x := by fun_prop
  have hrs : ContDiff ℝ ∞ r := ContDiff.sqrt (by fun_prop) fun t => (hpos t).ne'
  have hzs : ContDiff ℝ ∞ z := by fun_prop
  let c : ℝ → standard 2 := fun t => ⟨!₂[x t, 0, z t], (mem_iff _).2 (by
    have h1 := Real.sq_sqrt (hpos t).le
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    change z t ^ 2 = (1 - x t ^ 2 - 0 ^ 2) *
      (((x t + 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36) * ((x t - 1 / 2) ^ 2 + 0 ^ 2 - 1 / 36))
    have h3 : z t ^ 2 = (1 / 9 - x t ^ 2) * ((1 - x t ^ 2) * (4 / 9 - x t ^ 2)) := by
      rw [← h1]
      simp only [z, x, r]
      linear_combination (1 / 9 : ℝ) * r t ^ 2 * h2
    rw [h3]
    ring)⟩
  have hcs : ContDiff ℝ ∞ fun t => (c t : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [hxs, contDiff_const, hzs]
  have hper : Function.Periodic c 1 := fun t => by
    have h1 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    have h2 : x (t + 1) = x t := by simp only [x, h1, Real.cos_add_two_pi]
    refine Subtype.ext (vec3_ext h2 rfl (?_ : z (t + 1) = z t))
    simp only [z, r, h2, h1, Real.sin_add_two_pi]
  have himm : ∀ t, deriv (fun t => (c t : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := fun t h => by
    have hd := (hcs.differentiable (by simp) t).hasDerivAt
    rw [h] at hd
    have h0 : HasDerivAt x 0 t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt z 0 t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    have ht : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hsin := h0.unique (ht.cos.div_const 3)
    have hcos := h2.unique ((ht.sin.div_const 3).mul (hrs.differentiable (by simp) t).hasDerivAt)
    have hs0 : Real.sin (2 * Real.pi * t) = 0 := by
      have h3 : Real.sin (2 * Real.pi * t) * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right (by positivity)
    rw [hs0, zero_div, zero_mul, add_zero] at hcos
    have hc0 : Real.cos (2 * Real.pi * t) = 0 := by
      have h3 := (mul_eq_zero.1 hcos.symm).resolve_right (hr t).ne'
      have h4 : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_right (by positivity)
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [hs0, hc0] at this
    norm_num at this
  have hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k := fun t t' h => by
    have h0 : x t = x t' := congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0) h
    have h2 : z t = z t' := congrArg (fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 2) h
    have h1 : r t = r t' := by simp only [r, h0]
    have hcos : Real.cos (2 * Real.pi * t') = Real.cos (2 * Real.pi * t) := by
      simp only [x] at h0
      linarith
    have hsin : Real.sin (2 * Real.pi * t') = Real.sin (2 * Real.pi * t) := by
      simp only [z, h1] at h2
      have := mul_right_cancel₀ (hr t').ne' h2
      linarith
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
    refine ⟨k, ?_⟩
    have h3 : 2 * Real.pi * (t' - t - k) = 0 := by linarith
    have h4 : t' - t - k = 0 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    linarith
  obtain ⟨L, hL⟩ := exists_framedLink_of_regular_curve hcs hper himm hinj
  refine ⟨L, hL.trans ?_⟩
  congr 1
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨rfl, ?_⟩) fun q ⟨hy, h1, h2⟩ => ?_
  · change -1 / 3 ≤ x t ∧ x t ≤ 1 / 3
    constructor <;> nlinarith [hx t]
  -- the parameter of a point of the section
  set X := (q : EuclideanSpace ℝ (Fin 3)) 0
  set Z := (q : EuclideanSpace ℝ (Fin 3)) 2
  have hR : 0 < (1 - X ^ 2) * (4 / 9 - X ^ 2) := mul_pos (by nlinarith) (by nlinarith)
  set s := Real.sqrt ((1 - X ^ 2) * (4 / 9 - X ^ 2))
  have hs : 0 < s := Real.sqrt_pos.2 hR
  have hZ : Z ^ 2 = (1 / 9 - X ^ 2) * s ^ 2 := by
    rw [Real.sq_sqrt hR.le]
    have := (mem_iff _).1 q.2
    rw [hy] at this
    linear_combination this
  have hone : (3 * X) ^ 2 + (3 * Z / s) ^ 2 = 1 := by
    rw [div_pow, mul_pow, mul_pow, hZ]
    field_simp
    ring
  obtain ⟨θ, hcos, hsin⟩ : ∃ θ : ℝ, Real.cos θ = 3 * X ∧ Real.sin θ = 3 * Z / s := by
    have hn : ‖(⟨3 * X, 3 * Z / s⟩ : ℂ)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_apply]
      linarith
    refine ⟨Complex.arg ⟨3 * X, 3 * Z / s⟩, ?_, ?_⟩
    · rw [Complex.cos_arg (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)), hn, div_one]
    · rw [Complex.sin_arg, hn, div_one]
  refine ⟨θ / (2 * Real.pi), ?_⟩
  have hθ : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ _ (by positivity)
  have h0 : x (θ / (2 * Real.pi)) = X := by
    simp only [x, hθ, hcos]
    ring
  refine Subtype.ext (vec3_ext h0 hy.symm (?_ : z (θ / (2 * Real.pi)) = Z))
  have h3 : r (θ / (2 * Real.pi)) = s := by simp only [r, h0, s]
  simp only [z, h3, hθ, hsin]
  field_simp

end GenusTwo

end Surface
