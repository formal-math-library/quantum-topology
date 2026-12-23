import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber

/-!
# Push-offs of the round circle

The Gauss integral of the horizontal unit circle with its small shifts is `0` upwards and `-1`
along the field that turns once from the radial towards the upward direction.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon.CircleFraming

open HopfPair GaussIntegral

lemma curve_unlink_one (i : Fin (Link.unlink 1).numComponents) :
    (Link.unlink 1).curve i = horizontalCircle := by
  funext t
  change Fin 1 at i
  fin_cases i
  ext j
  fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, horizontalCircle]

/-- The radial field turned once towards the upward direction as one runs round the circle. -/
def twistField (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (2 * π * t) ^ 2, cos (2 * π * t) * sin (2 * π * t), sin (2 * π * t)]

lemma isFraming_up : IsFraming horizontalCircle fun _ => up where
  smooth := contDiff_const
  periodic _ := rfl
  ne_smul_deriv t c h := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [up, deriv_horizontalCircle] at this

lemma isFraming_twistField : IsFraming horizontalCircle twistField where
  smooth := contDiff_euclidean.2 fun j => by fin_cases j <;> simp [twistField] <;> fun_prop
  periodic t := by
    ext j; fin_cases j <;> simp [twistField, mul_add, cos_add_two_pi, sin_add_two_pi]
  ne_smul_deriv t c h := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [twistField, deriv_horizontalCircle] at h0 h1 h2
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h2] at this h0
    simp at this h0
    simp [h0] at this

/-- The horizontal circle with the vertical framing. -/
def flatUnknot : SpatialFramedLink where
  toLink := Link.unlink 1
  framing _ _ := up
  isFraming i := by rw [curve_unlink_one]; exact isFraming_up

/-- The horizontal circle with the once twisted framing. -/
def twistedUnknot : SpatialFramedLink where
  toLink := Link.unlink 1
  framing _ := twistField
  isFraming i := by rw [curve_unlink_one]; exact isFraming_twistField

lemma eventually_gaussLinkingIntegral_up : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    gaussLinkingIntegral horizontalCircle (fun t => horizontalCircle t + ε • up) = 0 := by
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_
  have hz : ∀ s t, (horizontalCircle t + ε • up - horizontalCircle s) 2 = ε := fun s t => by
    simp [horizontalCircle, up]
  have h : AreDisjointLoops horizontalCircle fun t => horizontalCircle t + ε • up :=
    ⟨contDiff_horizontalCircle, contDiff_horizontalCircle.add contDiff_const,
      periodic_horizontalCircle, fun t => by simp [periodic_horizontalCircle t], fun s t e => by
        have := hz s t
        rw [← e, sub_self] at this
        exact hε.ne (by simpa using this)⟩
  have hp : ∀ t, IsPole horizontalCircle (fun t => horizontalCircle t + ε • up) up t := fun t s => by
    rw [inner_up, hz]
    exact (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'
  rw [gaussLinkingIntegral_eq_of_poles h norm_up norm_up (c := 1) ⟨zero_le_one, le_rfl⟩
    (fun t _ => hp t) (fun t _ => hp t)]
  simp [primitive, periodic_horizontalCircle.eq]

lemma areDisjointLoops_twist {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    AreDisjointLoops horizontalCircle fun t => horizontalCircle t + ε • twistField t where
  contDiff_left := contDiff_horizontalCircle
  contDiff_right :=
    contDiff_horizontalCircle.add ((isFraming_twistField.smooth.of_le (by simp)).const_smul ε)
  periodic_left := periodic_horizontalCircle
  periodic_right t := by simp [periodic_horizontalCircle t, isFraming_twistField.periodic t]
  apply_ne s t e := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp [horizontalCircle, twistField, hε.1.ne'] at h0 h1 h2
    have hs := sin_sq_add_cos_sq (2 * π * s)
    have ht := sin_sq_add_cos_sq (2 * π * t)
    rw [h2] at ht h1
    simp at ht h1
    rw [h1] at hs
    rcases ht with b | b <;> rcases sq_eq_one_iff.1 (by linarith : cos (2 * π * s) ^ 2 = 1)
      with a | a <;> rw [a, b] at h0 <;> nlinarith [hε.1, hε.2]

lemma gaussLinkingIntegral_twist :
    gaussLinkingIntegral horizontalCircle (fun t => horizontalCircle t + (1 : ℝ) • twistField t) =
      -1 := by
  set δ := fun t => horizontalCircle t + (1 : ℝ) • twistField t with hδ
  have h : AreDisjointLoops horizontalCircle δ := areDisjointLoops_twist ⟨one_pos, le_rfl⟩
  have hz : ∀ s t, (δ t - horizontalCircle s) 2 = sin (2 * π * t) := fun s t => by
    simp [hδ, horizontalCircle, twistField]
  have hnorm : ∀ s t, 0 < ‖δ t - horizontalCircle s‖ := fun s t =>
    norm_pos_iff.2 (sub_ne_zero.2 (h.apply_ne s t).symm)
  have hπ := pi_pos
  have hup : ∀ t ∈ Icc (0 : ℝ) (1 / 2), IsPole horizontalCircle δ up t := fun t ht s => by
    rw [inner_up, hz]
    exact (add_pos_of_pos_of_nonneg (hnorm s t)
      (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith [ht.2]))).ne'
  have hdown : ∀ t ∈ Icc (1 / 2 : ℝ) 1, IsPole horizontalCircle δ (-up) t := fun t ht s => by
    have h2 : sin (2 * π * t) = -sin (2 * π - 2 * π * t) := by rw [sin_two_pi_sub, neg_neg]
    rw [inner_neg_left, inner_up, hz, h2, neg_neg]
    exact (add_pos_of_pos_of_nonneg (hnorm s t)
      (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.2]) (by nlinarith [ht.1]))).ne'
  rw [gaussLinkingIntegral_eq_of_poles h norm_up (b := -up) (by rw [norm_neg, norm_up])
    (c := 1 / 2) (by norm_num) hup hdown,
    primitive_of_eq_centre (t := 1 / 2) ?_, primitive_of_eq_outside (t := 0) ?_,
    primitive_down (t := 1) ?_, primitive_down (t := 1 / 2) ?_,
    primitive_of_eq_centre (t := 1 / 2) ?_, primitive_of_eq_outside (t := 1) ?_]
  · field_simp
    ring
  all_goals try
    (ext j; fin_cases j <;> simp [hδ, horizontalCircle, twistField,
      show 2 * π * 2⁻¹ = π by ring] <;> norm_num)
  all_goals try
    (simp [hδ, horizontalCircle, twistField, show 2 * π * 2⁻¹ = π by ring])

lemma eventually_gaussLinkingIntegral_twist : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    gaussLinkingIntegral horizontalCircle (fun t => horizontalCircle t + ε • twistField t) = -1 := by
  refine Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun ε hε => ?_
  have hv := isFraming_twistField.smooth.of_le (m := 1) (by simp)
  have hvc := hv.continuous
  have hv' := hv.continuous_deriv le_rfl
  have hc := contDiff_horizontalCircle.continuous
  have hc' := contDiff_horizontalCircle.continuous_deriv le_rfl
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have hd : ∀ (x : Ioc (0 : ℝ) 1) t,
      deriv (fun t => horizontalCircle t + (x : ℝ) • twistField t) t =
        deriv horizontalCircle t + (x : ℝ) • deriv twistField t := fun x t =>
    (((contDiff_horizontalCircle.differentiable one_ne_zero t).hasDerivAt).add
      ((hv.differentiable one_ne_zero t).hasDerivAt.const_smul (x : ℝ))).deriv
  have h := gaussLinkingIntegral_eq_of_homotopy (X := Ioc (0 : ℝ) 1)
    (Γ := fun _ => horizontalCircle)
    (Δ := fun x t => horizontalCircle t + (x : ℝ) • twistField t) (by fun_prop) (by fun_prop)
    (by fun_prop) (by simp only [hd]; fun_prop) (fun x => areDisjointLoops_twist x.2)
    ⟨ε, hε⟩ ⟨1, one_pos, le_rfl⟩
  rw [h, gaussLinkingIntegral_twist]

end Canon.CircleFraming
