import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A real equation for the positive reals

A map of a rectangle to the punctured plane is positive real exactly where the sine of half its
angle vanishes, and there the differential of its imaginary part is a multiple of that of the
sine.

## Main results

* `Canon.exists_halfAngle_equation`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Canon

/-- A continuous angle of a nowhere zero map of a rectangle. -/
private theorem exists_angle_on_rectangle {F : ℝ × ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hne : ∀ p ∈ Icc a b ×ˢ Icc c d, F p ≠ 0) :
    ∃ L : ℝ × ℝ → ℝ, Continuous L ∧
      ∀ p ∈ Icc a b ×ˢ Icc c d, Complex.exp (L p * Complex.I) = F p / (‖F p‖ : ℂ) := by
  set R : ℝ × ℝ → ℝ × ℝ := fun p => (max a (min b p.1), max c (min d p.2))
  have hR : ∀ p, R p ∈ Icc a b ×ˢ Icc c d := fun p =>
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hRid : ∀ p ∈ Icc a b ×ˢ Icc c d, R p = p := fun p hp => by
    simp [R, min_eq_right hp.1.2, max_eq_right hp.1.1, min_eq_right hp.2.2, max_eq_right hp.2.1]
  have hmem : ∀ p, F (R p) / (‖F (R p)‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 (hne _ (hR p))]
  have hc : Continuous fun p => F (R p) :=
    hF.comp_continuous (by fun_prop) hR
  let G : C(ℝ × ℝ, Circle) := ⟨fun p => ⟨_, hmem p⟩,
    (hc.div (Complex.continuous_ofReal.comp hc.norm) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne _ (hR p)))).subtype_mk _⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, Circle.exp θ₀ = G (0, 0) := ⟨_, Circle.exp_arg (G (0, 0))⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G (0, 0) θ₀ hθ₀
  refine ⟨L, L.continuous, fun p hp => ?_⟩
  have h : (Circle.exp (L p) : ℂ) = G p := congrArg Subtype.val (congrFun hL p)
  rw [Circle.coe_exp] at h
  rw [h]
  show F (R p) / _ = _
  rw [hRid p hp]

/-- A smooth map to the plane, without zeros on a rectangle, has a global smooth real equation for
the points of the rectangle where it is positive real, whose differential there divides that of
the imaginary part. -/
theorem exists_halfAngle_equation {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ U) (hne : ∀ p ∈ Icc a b ×ˢ Icc c d, F p ≠ 0) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ p ∈ Icc a b ×ˢ Icc c d,
      (g p = 0 ↔ F p = (‖F p‖ : ℂ)) ∧
        (g p = 0 → ∃ k : ℝ, fderiv ℝ (fun q => (F q).im) p = k • fderiv ℝ g p) := by
  have hopen : IsOpen (U ∩ F ⁻¹' {0}ᶜ) :=
    hF.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨ι, hι, hιU⟩ := (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open hopen
    (show Icc a b ×ˢ Icc c d ⊆ U ∩ F ⁻¹' {0}ᶜ from fun p hp => ⟨hsub hp, hne p hp⟩)
  set B := Icc (a - ι) (b + ι) ×ˢ Icc (c - ι) (d + ι)
  have hB : B ⊆ U ∩ F ⁻¹' {0}ᶜ := fun p hp => hιU (by
    refine mem_cthickening_of_dist_le p (max a (min b p.1), max c (min d p.2)) ι _
      ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, le_max_left _ _,
        max_le hcd (min_le_left _ _)⟩ ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    rcases max_choice a (min b p.1) with e | e <;> rcases min_choice b p.1 with e' | e' <;>
      rcases max_choice c (min d p.2) with e₁ | e₁ <;> rcases min_choice d p.2 with e₂ | e₂ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [le_max_left a (min b p.1), le_max_right a (min b p.1), min_le_left b p.1,
        min_le_right b p.1, le_max_left c (min d p.2), le_max_right c (min d p.2),
        min_le_left d p.2, min_le_right d p.2])
  obtain ⟨L, hLc, hL⟩ := exists_angle_on_rectangle (F := F) (a := a - ι) (b := b + ι) (c := c - ι)
    (d := d + ι) (by linarith) (by linarith) (hF.continuousOn.mono fun p hp => (hB hp).1)
    fun p hp => (hB hp).2
  set V := Ioo (a - ι) (b + ι) ×ˢ Ioo (c - ι) (d + ι)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hVB : V ⊆ B := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hKV : Icc a b ×ˢ Icc c d ⊆ V :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (Icc_subset_Ioo (by linarith) (by linarith))
  have hLs : ContDiffOn ℝ ∞ L V := by
    have hn : ContDiffOn ℝ ∞ (fun p => F p / (‖F p‖ : ℂ)) V := fun p hp => by
      have hFp := hF.contDiffAt (hU.mem_nhds (hB (hVB hp)).1)
      exact (hFp.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (hFp.norm ℝ (hB (hVB hp)).2)).inv (Complex.ofReal_ne_zero.2
          (norm_ne_zero_iff.2 (hB (hVB hp)).2)))).contDiffWithinAt
    have h := contDiffOn_of_exp_eq (L := fun p => (L p : ℂ) * Complex.I)
      (by fun_prop) hn fun p hp => hL p (hVB hp)
    refine (Complex.imCLM.contDiff.comp_contDiffOn h).congr fun p _ => by simp
  obtain ⟨χ, hχ, hχ1, hχ0⟩ : ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d, ∀ᶠ q in 𝓝 p, χ q = 1) ∧ tsupport χ ⊆ V := by
    obtain ⟨K, hK, hKi, hKV'⟩ := exists_compact_between (isCompact_Icc.prod isCompact_Icc) hV hKV
    obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      (modelWithCornersSelf ℝ (ℝ × ℝ)) (n := (⊤ : ℕ∞))
      (isCompact_Icc.prod isCompact_Icc).isClosed hKi
    exact ⟨χ, χ.contMDiff.contDiff, fun p hp => (eventually_nhdsSet_iff_forall.1 h1) p hp,
      (closure_minimal (fun q hq => by_contra fun h => mem_support.1 hq (h0 q h))
        hK.isClosed).trans hKV'⟩
  refine ⟨fun p => χ p * Real.sin (L p / 2), ?_, fun p hp => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases h : p ∈ V
    · exact hχ.contDiffAt.mul
        (Real.contDiff_sin.contDiffAt.comp p ((hLs.contDiffAt (hV.mem_nhds h)).div_const 2))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => h (hχ0 h')] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  have hne' : (‖F p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p hp))
  have hχp : χ p = 1 := (hχ1 p hp).self_of_nhds
  have hexp : ∀ q ∈ B, F q = (‖F q‖ : ℂ) * Complex.exp (L q * Complex.I) := fun q hq => by
    rw [hL q hq, mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hB hq).2)
  have hiff : Real.sin (L p / 2) = 0 ↔ Complex.exp (L p * Complex.I) = 1 := by
    rw [Real.sin_eq_zero_iff, Complex.exp_eq_one_iff]
    refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
    · rw [show (L p : ℝ) = 2 * (n * Real.pi) by linarith]
      push_cast; ring
    · have := congrArg Complex.im h
      simp at this
      linarith
  refine ⟨?_, fun hg => ?_⟩
  · simp only [hχp, one_mul, hiff]
    conv_rhs => rw [hexp p (hVB (hKV hp))]
    simp only [norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (mul_eq_left₀ hne').symm
  have hFd : DifferentiableAt ℝ F p :=
    (hF.contDiffAt (hU.mem_nhds (hsub hp))).differentiableAt (by simp)
  have hLd : HasFDerivAt L (fderiv ℝ L p) p :=
    ((hLs.contDiffAt (hV.mem_nhds (hKV hp))).differentiableAt (by simp)).hasFDerivAt
  have hnd : HasFDerivAt (fun q => ‖F q‖) (fderiv ℝ (fun q => ‖F q‖) p) p :=
    (((hF.contDiffAt (hU.mem_nhds (hsub hp))).norm ℝ (hne p hp)).differentiableAt
      (by simp)).hasFDerivAt
  have hg' : HasFDerivAt (fun q => χ q * Real.sin (L q / 2))
      ((Real.cos (L p / 2) / 2) • fderiv ℝ L p) p := by
    refine (((Real.hasDerivAt_sin _).comp_hasFDerivAt p (hLd.mul_const (2 : ℝ)⁻¹)).congr_fderiv
      ?_).congr_of_eventuallyEq ?_
    · ext <;> simp [div_eq_mul_inv] <;> ring
    · filter_upwards [hχ1 p hp] with q hq
      simp [hq, div_eq_mul_inv]
  have him : HasFDerivAt (fun q => (F q).im)
      ((‖F p‖ * Real.cos (L p)) • fderiv ℝ L p) p := by
    have hs : Real.sin (L p) = 0 := by
      simp only [hχp, one_mul] at hg
      rw [show L p = 2 * (L p / 2) by ring, Real.sin_two_mul, hg, mul_zero, zero_mul]
    refine ((hnd.mul ((Real.hasDerivAt_sin _).comp_hasFDerivAt p hLd)).congr_fderiv
      ?_).congr_of_eventuallyEq ?_
    · ext <;> simp [hs, mul_assoc]
    · filter_upwards [hV.mem_nhds (hKV hp)] with q hq
      conv_lhs => rw [hexp q (hVB hq)]
      simp [Complex.exp_ofReal_mul_I_im]
  rw [hg'.fderiv, him.fderiv]
  have hcos : Real.cos (L p / 2) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (L p / 2)
    simp only [hχp, one_mul] at hg
    rw [hg, h] at this
    norm_num at this
  exact ⟨‖F p‖ * Real.cos (L p) / (Real.cos (L p / 2) / 2), by
    rw [smul_smul, div_mul_cancel₀ _ (div_ne_zero hcos two_ne_zero)]⟩

end Canon

end
