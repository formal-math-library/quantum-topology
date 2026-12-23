/-
Ribbons that turn about a round circle in a chart of a 3-manifold.
-/
import Canon.Lemmas.Checks.Manifold3.SeifertEmbedding
import Canon.Lemmas.Clasper.RoundTube
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.TwistedYLeaf
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Manifold.InverseFunction

/-!
# Ribbons about a round circle

A ribbon starts at the horizontal circle of radius `2` of `ℝ × ℂ` and leaves it at the angle `t` in
the direction `V(e^{it})` of the normal plane.  An embedding of `ℝ × ℂ` into an oriented 3-manifold
carries the circle to a knot, with the ribbon as a framing.

* `Published5.SpecialLeaf.ribbonTube V`: a tube about the circle whose parallel is the edge of the
  ribbon.
* `Published5.SpecialLeaf.hasFraming`: its framing is the number of turns of `V`.
* `Published5.SpecialLeaf.exists_ribbonKnot`: the knot, its tube and the disc that it bounds.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SpecialLeaf

open Clasper

/-! ### The ribbon -/

/-- The map `(t, w) ↦ (t, V(e^{it}) w)` of `ℝ × ℂ`. -/
def turnDisc (V : ℂ → ℂ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, V (Complex.exp (p.1 * Complex.I)) * p.2)

variable {V : ℂ → ℂ}

/-- A function which is smooth near the unit circle is a smooth function of the angle. -/
theorem contDiff_comp_exp (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e) :
    ContDiff ℝ ∞ fun t : ℝ => V (Complex.exp (t * Complex.I)) :=
  contDiff_iff_contDiffAt.2 fun t => (hV _ (Complex.norm_exp_ofReal_mul_I t)).comp t
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.contDiffAt

/-- The map `turnDisc V` is smooth. -/
theorem contDiff_turnDisc (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e) :
    ContDiff ℝ ∞ (turnDisc V) :=
  contDiff_fst.prodMk (((contDiff_comp_exp hV).comp contDiff_fst).mul contDiff_snd)

/-- The Jacobian determinant of `turnDisc V` at `(t, w)` is `|V(e^{it})|²`. -/
theorem det_fderiv_turnDisc (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e) (p : ℝ × ℂ) :
    (fderiv ℝ (turnDisc V) p).det = Complex.normSq (V (Complex.exp (p.1 * Complex.I))) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hv := ((contDiff_comp_exp hV).differentiable (by simp) p.1).hasDerivAt
  have h := h1.prodMk ((hv.hasFDerivAt.comp p h1).mul h2)
  have hst : HasFDerivAt (turnDisc V) _ p := h
  rw [hst.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, Complex.normSq_apply]

/-- The ribbon tube of `V` about the horizontal circle of radius `2`: the round solid torus, with
the disc coordinate compressed and then multiplied by `V`. -/
def ribbonTube (V : ℂ → ℂ) (p : ℝ × ℂ) : ℝ × ℂ := roundTube (turnDisc V (discMap discCompress p))

/-- Multiplication by a number of absolute value at most `1/4` carries the closed disc of radius
`2` into the open unit disc. -/
theorem norm_turnDisc_lt (hV4 : ∀ e : ℂ, ‖e‖ = 1 → ‖V e‖ ≤ 1 / 4) (p : ℝ × ℂ) :
    ‖(turnDisc V (discMap discCompress p)).2‖ < 1 := by
  have h1 := hV4 _ (Complex.norm_exp_ofReal_mul_I p.1)
  have h2 := isDiscCompression_discCompress.2.2.1 p.2
  show ‖V (Complex.exp (p.1 * Complex.I)) * discCompress p.2‖ < 1
  rw [norm_mul]
  nlinarith [norm_nonneg (V (Complex.exp (p.1 * Complex.I))), norm_nonneg (discCompress p.2)]

/-- On the closed unit disc nothing is compressed. -/
theorem ribbonTube_of_norm_le_one (V : ℂ → ℂ) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ribbonTube V (t, w) = roundTube (t, V (Complex.exp (t * Complex.I)) * w) := by
  show roundTube (t, V (Complex.exp (t * Complex.I)) * discCompress w) = _
  rw [discCompress_of_norm_le_one hw]

/-- The core of the ribbon tube is the circle of radius `2`. -/
theorem ribbonTube_zero (V : ℂ → ℂ) (t : ℝ) :
    ribbonTube V (t, 0) = (0, 2 * Complex.exp (t * Complex.I)) := by
  rw [ribbonTube_of_norm_le_one V t (by simp), mul_zero]
  simp [roundTube]

/-- The ribbon tube is smooth. -/
theorem contDiff_ribbonTube (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e) :
    ContDiff ℝ ∞ (ribbonTube V) :=
  contDiff_roundTube.comp ((contDiff_turnDisc hV).comp (contDiff_discMap
    isDiscCompression_discCompress))

/-- The ribbon tube has period `2π`. -/
theorem ribbonTube_add_two_pi (V : ℂ → ℂ) (t : ℝ) (w : ℂ) :
    ribbonTube V (t + 2 * Real.pi, w) = ribbonTube V (t, w) := by
  have h : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  show roundTube (t + 2 * Real.pi, V (Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) *
    discCompress w) = roundTube (t, V (Complex.exp (t * Complex.I)) * discCompress w)
  unfold roundTube
  simp only [h]

/-- The ribbon tube preserves the standard orientation. -/
theorem preservesAt_ribbonTube (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e)
    (hV0 : ∀ e : ℂ, ‖e‖ = 1 → V e ≠ 0) (hV4 : ∀ e : ℂ, ‖e‖ = 1 → ‖V e‖ ≤ 1 / 4) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (ribbonTube V) p := by
  have h1 := preservesAt_discMap isDiscCompression_discCompress p
  have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) (turnDisc V) (discMap discCompress p) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [det_fderiv_turnDisc hV]
    exact Complex.normSq_pos.2 (hV0 _ (Complex.norm_exp_ofReal_mul_I _))
  have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (discMap discCompress) p :=
    ((contDiff_discMap isDiscCompression_discCompress).contMDiff _).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (turnDisc V) (discMap discCompress p) :=
    ((contDiff_turnDisc hV).contMDiff _).mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) roundTube
      (turnDisc V (discMap discCompress p)) :=
    (contDiff_roundTube.contMDiff _).mdifferentiableAt (by simp)
  have h12 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) (turnDisc V ∘ discMap discCompress) p :=
    h2.comp h1 d2 d1
  have h3 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) roundTube ((turnDisc V ∘ discMap discCompress) p) :=
    preservesAt_roundTube (norm_turnDisc_lt hV4 p)
  exact h3.comp h12 d3 (d2.comp p d1)

/-- Points of the ribbon tube with the same image have the same disc coordinate, and their angles
agree modulo `2π`. -/
theorem ribbonTube_inj (hV0 : ∀ e : ℂ, ‖e‖ = 1 → V e ≠ 0)
    (hV4 : ∀ e : ℂ, ‖e‖ = 1 → ‖V e‖ ≤ 1 / 4) {s t : ℝ} {w w' : ℂ}
    (h : ribbonTube V (s, w) = ribbonTube V (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := roundTube_inj (norm_turnDisc_lt hV4 _) (norm_turnDisc_lt hV4 _) h
  have h1' : V (Complex.exp (s * Complex.I)) * discCompress w =
      V (Complex.exp (t * Complex.I)) * discCompress w' := h1
  have h2' : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := h2
  rw [h2'] at h1'
  refine ⟨isDiscCompression_discCompress.2.2.2.1
    (mul_left_cancel₀ (hV0 _ (Complex.norm_exp_ofReal_mul_I t)) h1'), ?_⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2'
  refine ⟨k, ?_⟩
  have h3 : ((s - t : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hk
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3

/-! ### The tube in a 3-manifold -/

section Chart

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ℝ × ℂ → M}

/-- An orientation preserving smooth injective map of `ℝ × ℂ` into a 3-manifold carries the
ribbon tube to a tube of a knot, which preserves orientation. -/
theorem exists_tube (hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F) (hFi : Function.Injective F)
    (hFo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o F) (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e) (hV0 : ∀ e : ℂ, ‖e‖ = 1 → V e ≠ 0)
    (hV4 : ∀ e : ℂ, ‖e‖ = 1 → ‖V e‖ ≤ 1 / 4) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K), (∀ p, T 0 p = F (ribbonTube V p)) ∧
      T.PreservesOrientation o := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (F ∘ ribbonTube V) :=
    hF.comp (contDiff_ribbonTube hV).contMDiff
  have ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o (F ∘ ribbonTube V) := fun p =>
    Manifold.Orientation.PreservesAt.comp (hFo _) (preservesAt_ribbonTube hV hV0 hV4 p)
      ((hF _).mdifferentiableAt (by simp))
      (((contDiff_ribbonTube hV).contMDiff _).mdifferentiableAt (by simp))
  refine ⟨_, Manifold3.SurgeryData.coreTube (n := 1) (fun _ => F ∘ ribbonTube V) (fun _ => ?_)
    (fun _ t w => congrArg F (ribbonTube_add_two_pi V t w)) (fun _ x => ?_)
    (fun i j t t' w w' h => ?_), fun _ => rfl, fun _ => ho⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hs
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho x)).1
  · obtain ⟨h1, h2⟩ := ribbonTube_inj hV0 hV4 (hFi h)
    exact ⟨Subsingleton.elim i j, h1, h2⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The framing of the ribbon tube is the number `κ` of turns of `V`: this is the case when the
product of `V(e)` and `e ^ (-κ)` is nowhere a positive real number or zero. -/
theorem hasFraming {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} (hF : Continuous F)
    (hFi : Function.Injective F) (hT : ∀ p, T 0 p = F (ribbonTube V p))
    (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e) (hV4 : ∀ e : ℂ, ‖e‖ = 1 → ‖V e‖ ≤ 1 / 4) {κ : ℤ}
    (hκ : ∀ e : ℂ, ‖e‖ = 1 → -(V e * e ^ (-κ)) ∈ Complex.slitPlane) : T.HasFraming 0 κ := by
  have h0 : (T.twist fun _ => -κ).HasFraming 0 (κ + -κ) := by
    rw [add_neg_cancel]
    refine (Knot.Tube.isZeroFramed_iff_forall_hasFraming_zero _).1 ?_ 0
    -- the cone over the parallel
    set y : ℂ → ℂ := fun z => V (planeDirection z) * planeDirection z ^ (-κ) with hy
    have hy4 : ∀ z : ℂ, z ≠ 0 → ‖y z‖ ≤ 1 / 4 := fun z hz => by
      rw [hy]
      simp only [norm_mul, norm_zpow, norm_planeDirection hz, one_zpow, mul_one]
      exact hV4 _ (norm_planeDirection hz)
    have hdir : ∀ z : ℂ, z ≠ 0 → ContinuousAt planeDirection z := fun z hz => by
      unfold planeDirection
      exact continuousAt_id.div (by fun_prop) (by exact_mod_cast norm_ne_zero_iff.2 hz)
    have hyc : ∀ z : ℂ, z ≠ 0 → ContinuousAt y z := fun z hz => by
      have h1 : planeDirection z ≠ 0 := norm_ne_zero_iff.1 (by
        rw [norm_planeDirection hz]
        exact one_ne_zero)
      exact (ContinuousAt.comp (hV _ (norm_planeDirection hz)).continuousAt (hdir z hz)).mul
        ((hdir z hz).zpow₀ _ (Or.inl h1))
    refine Knot.Tube.isZeroFramed_of_disc _
      (fun _ z => F (-(‖z‖ * (y z).im), ((2 + (y z).re : ℝ) : ℂ) * z)) (fun _ => ?_)
      (fun i t => ?_) fun i z hz => ?_
    · refine (hF.comp_continuousOn ?_)
      intro z _
      refine ContinuousAt.continuousWithinAt ?_
      rcases eq_or_ne z 0 with rfl | hz
      · have h1 : ∀ z : ℂ, ‖-(‖z‖ * (y z).im)‖ ≤ ‖z‖ := fun z => by
          rcases eq_or_ne z 0 with rfl | hz
          · simp
          · rw [norm_neg, norm_mul, norm_norm]
            have := (Complex.abs_im_le_norm (y z)).trans (hy4 z hz)
            rw [Real.norm_eq_abs]
            nlinarith [norm_nonneg z]
        have h2 : ∀ z : ℂ, ‖((2 + (y z).re : ℝ) : ℂ) * z‖ ≤ 3 * ‖z‖ := fun z => by
          rcases eq_or_ne z 0 with rfl | hz
          · simp
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h3 := abs_le.1 ((Complex.abs_re_le_norm (y z)).trans (hy4 z hz))
            refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg z) <;> linarith
        have hn : Filter.Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) :=
          tendsto_norm_zero
        have hn3 : Filter.Tendsto (fun z : ℂ => 3 * ‖z‖) (𝓝 0) (𝓝 0) := by
          simpa using hn.const_mul 3
        have h4 := (squeeze_zero_norm h1 hn).prodMk_nhds (squeeze_zero_norm h2 hn3)
        simpa [ContinuousAt] using h4
      · exact ContinuousAt.prodMk (by
          exact (continuous_norm.continuousAt.mul
            (Complex.continuous_im.continuousAt.comp (hyc z hz))).neg) (by
          exact (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add
            (Complex.continuous_re.continuousAt.comp (hyc z hz)))).mul continuousAt_id)
    · have h1 : planeDirection (Complex.exp (t * Complex.I)) = Complex.exp (t * Complex.I) := by
        rw [planeDirection, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
      have h2 : y (Complex.exp (t * Complex.I)) = V (Complex.exp (t * Complex.I)) *
          Complex.exp ((-κ : ℤ) * (t : ℂ) * Complex.I) := by
        rw [hy]
        simp only [h1]
        rw [mul_assoc, Complex.exp_int_mul]
      rw [Knot.Tube.twist_apply, Subsingleton.elim i 0, hT, ribbonTube_of_norm_le_one V t, mul_one,
        ← h2]
      · rw [Complex.norm_exp_ofReal_mul_I, one_mul]
        rfl
      · have h3 : ((-κ : ℤ) : ℂ) * (t : ℂ) = (((-κ : ℤ) * t : ℝ) : ℂ) := by push_cast; rfl
        rw [h3, mul_one, Complex.norm_exp_ofReal_mul_I]
    · rintro ⟨s, hs⟩
      rw [Subsingleton.elim i 0, ← T.core 0 s, hT, ribbonTube_zero] at hs
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hFi hs)
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      have h3 := congrArg norm h2
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, mul_one] at h3
      have hz0 : z ≠ 0 := fun h => by
        rw [h, norm_zero, mul_zero] at h3
        exact two_ne_zero h3
      have him : (y z).im = 0 := by
        simpa [hz0] using h1
      have hre := abs_le.1 ((Complex.abs_re_le_norm (y z)).trans (hy4 z hz0))
      rw [abs_of_nonneg (by linarith)] at h3
      have hre0 : 0 ≤ (y z).re := by nlinarith [norm_nonneg z]
      have h4 := hκ _ (norm_planeDirection hz0)
      rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im] at h4
      rcases h4 with h4 | h4
      · exact absurd h4 (not_lt.2 (neg_nonpos.2 hre0))
      · exact h4 (neg_eq_zero.2 him)
  exact (T.hasFraming_twist_iff (fun _ => -κ) 0 κ).1 h0

/-! ### The disc -/

/-- The linear coordinates `x ↦ (x₂, 2 (x₀ + i x₁))` which carry the flat unit disc of `ℝ³` to the
horizontal disc of radius `2` of `ℝ × ℂ`. -/
def discCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (2 : Fin 3)).prod ((2 : ℝ) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3)) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3))))

/-- The linear coordinates of a point. -/
theorem discCoord_apply (x : EuclideanSpace ℝ (Fin 3)) :
    discCoord x = (x 2, 2 * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))) := by
  refine Prod.ext rfl ?_
  simp [discCoord, mul_add]

/-- The linear coordinates are bijective. -/
theorem bijective_discCoord : Function.Bijective discCoord := by
  have hinj : Function.Injective discCoord := by
    intro x y h
    rw [discCoord_apply, discCoord_apply] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp at h1 h3 h4
    ext i
    fin_cases i
    · exact h3
    · exact h4
    · exact h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := discCoord.toLinearMap) (by simp)).1 hinj⟩

/-- The horizontal disc of radius `2`. -/
def flatDisc : Set (ℝ × ℂ) := {p | p.1 = 0 ∧ ‖p.2‖ ≤ 2}

/-- The linear coordinates carry the flat unit disc onto the horizontal disc of radius `2`. -/
theorem image_discCoord :
    discCoord '' {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} = flatDisc := by
  have key : ∀ x : EuclideanSpace ℝ (Fin 3),
      discCoord x ∈ flatDisc ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := fun x => by
    rw [discCoord_apply]
    refine and_congr_right fun _ => ?_
    have h := Complex.sq_norm ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))
    rw [Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, add_zero, zero_add] at h
    show ‖2 * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))‖ ≤ 2 ↔ _
    rw [norm_mul, Complex.norm_ofNat]
    constructor <;> intro h1 <;> nlinarith [norm_nonneg ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · intro hp
    obtain ⟨x, rfl⟩ := bijective_discCoord.2 p
    exact ⟨x, (key x).1 hp, rfl⟩

omit [T2Space M] in
/-- The image of the horizontal disc of radius `2` is a smoothly embedded disc with the image of
its boundary circle as boundary. -/
theorem isSeifertSurface_flatDisc (hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F)
    (hFi : Function.Injective F)
    (hFo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o F) {K : Knot.Link (𝓡 3) M 1} (hK : ∀ t, K 0 t = F (0, 2 * Complex.exp (t * Complex.I))) :
    Knot.IsSeifertSurface K (F '' flatDisc) ∧ Surface.IsOfType ↥(F '' flatDisc) 0 1 0 := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (F ∘ discCoord) := hF.comp discCoord.contDiff.contMDiff
  have hd : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (F ∘ discCoord) x) := fun x => by
    have h1 : mfderiv (𝓡 3) (𝓡 3) (F ∘ discCoord) x =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (discCoord x)).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) discCoord x) :=
      mfderiv_comp x ((hF _).mdifferentiableAt (by simp))
        (discCoord.contDiff.contMDiff (n := ∞) x |>.mdifferentiableAt (by simp))
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) discCoord x = discCoord := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rw [h1, h2]
    exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hFo _)).comp bijective_discCoord
  have hf : IsOpenEmbedding (F ∘ discCoord) :=
    .of_continuous_injective_isOpenMap hs.continuous (hFi.comp bijective_discCoord.1)
      (Manifold.isOpenMap_of_bijective_mfderiv (hs.of_le (by simp)) hd)
  have himg : F '' flatDisc = (F ∘ discCoord) ''
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
    rw [image_comp, image_discCoord]
  have hpt : ∀ (i j : Fin 1) (t : ℝ), K i t = (F ∘ discCoord) (Knot.unknot j t) := fun i j t => by
    have h1 : discCoord (Knot.unknot j t) = (0, 2 * Complex.exp (t * Complex.I)) := by
      rw [discCoord_apply, Complex.exp_mul_I, mul_comm _ Complex.I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      rfl
    rw [Subsingleton.elim i 0, hK, Function.comp_apply, h1]
  have hcar : K.carrier = (F ∘ discCoord) '' Knot.unknot.carrier := by
    rw [Knot.Link.carrier, Knot.Link.carrier, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    exact congrArg range (funext fun t => hpt i i t)
  rw [himg]
  have hdisc : Knot.IsSeifertSurface Knot.unknot Knot.planeDisc := by
    rw [Knot.IsSeifertSurface, Knot.carrier_unknot]
    exact ⟨⟨0, Knot.planeDisc_isOfType⟩, fun _ => Knot.isSurfaceAt_planeDisc,
      fun _ => Knot.isSurfaceWithEdgeAt_planeDisc⟩
  exact ⟨Checks.SeifertEmbedding.isSeifertSurface_image hf hs hd hcar hdisc,
    Knot.planeDisc_isOfType.of_homeomorph (hf.isEmbedding.homeomorphImage _)⟩

/-! ### The knot -/

/-- **The core of a ribbon.**  Let `F` be an orientation preserving smooth embedding of `ℝ × ℂ`,
and let the direction `V` of a ribbon turn `κ` times about the horizontal circle of radius `2`.
Then the image of the circle is a knot with a positively oriented tube of framing `κ`, whose
parallel is the edge of the image of the ribbon, and it bounds the image of the flat disc. -/
theorem exists_ribbonKnot (hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F) (hFi : Function.Injective F)
    (hFo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o F) (hV : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ V e) (hV0 : ∀ e : ℂ, ‖e‖ = 1 → V e ≠ 0)
    (hV4 : ∀ e : ℂ, ‖e‖ = 1 → ‖V e‖ ≤ 1 / 4) {κ : ℤ}
    (hκ : ∀ e : ℂ, ‖e‖ = 1 → -(V e * e ^ (-κ)) ∈ Complex.slitPlane) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K),
      (∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
        T 0 (t, (s : ℂ)) = F (roundTube (t, V (Complex.exp (t * Complex.I)) * s))) ∧
      (∀ t, K 0 t = F (0, 2 * Complex.exp (t * Complex.I))) ∧
      T.PreservesOrientation o ∧ T.HasFraming 0 κ ∧
      Knot.IsSeifertSurface K (F '' flatDisc) ∧ Surface.IsOfType ↥(F '' flatDisc) 0 1 0 := by
  obtain ⟨K, T, hT, hTo⟩ := exists_tube hF hFi hFo hV hV0 hV4
  have hK : ∀ t, K 0 t = F (0, 2 * Complex.exp (t * Complex.I)) := fun t => by
    rw [← T.core, hT, ribbonTube_zero]
  refine ⟨K, T, fun t s hs => ?_, hK, hTo, hasFraming hF.continuous hFi hT hV hV4 hκ,
    isSeifertSurface_flatDisc hF hFi hFo hK⟩
  rw [hT, ribbonTube_of_norm_le_one V t]
  rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact hs.2

end Chart

end Published5.SpecialLeaf
