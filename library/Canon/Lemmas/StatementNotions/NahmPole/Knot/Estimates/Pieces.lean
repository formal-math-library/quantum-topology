/-
Functions of degree -1 whose radial pieces are test functions.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Adjoint
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Pairing

/-!
# Sections

A section is a smooth function of degree `-1` on the half space whose radial pieces are test
functions.  The energies of its pieces are its integrals over the annulus `2 ≤ R ≤ 3` times
constants of the profile.

## Main definitions

* `KapustinWitten.KnotEstimate.System.IsSection`: the notion.

## Main results

* `KapustinWitten.KnotEstimate.System.isSection_sphereExtend`: extensions are sections.
* `KapustinWitten.KnotEstimate.System.IsSection.mass_radialPiece`,
  `KapustinWitten.KnotEstimate.System.IsSection.angularEnergy_radialPiece`: the energies.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The profile of the square of a function. -/
def sqProfile (χ : ℝ → ℝ) : ℝ≥0∞ := profileRatio fun r => ENNReal.ofReal (χ r ^ 2)

/-- A function equal to one on `[2, 3]` has a positive profile. -/
theorem sqProfile_toReal_pos {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (h0 : tsupport χ ⊆ Ioi 0) (h1 : ∀ r ∈ Icc (2 : ℝ) 3, χ r = 1) :
    0 < (sqProfile χ).toReal := by
  obtain ⟨a, b, ha, hab⟩ : ∃ a b : ℝ, 0 < a ∧ tsupport χ ⊆ Icc a b := by
    have hne : (tsupport χ).Nonempty :=
      ⟨2, subset_tsupport _ (by simp [h1 2 ⟨le_rfl, by norm_num⟩])⟩
    exact ⟨_, _, h0 (hc.isCompact.sInf_mem hne), fun r hr =>
      ⟨csInf_le hc.isCompact.bddBelow hr, le_csSup hc.isCompact.bddAbove hr⟩⟩
  obtain ⟨M, hM⟩ := (hχ.pow 2).bounded_above_of_compact_support
    (hc.mono fun r hr h => hr (by simp [h]))
  refine ENNReal.toReal_pos ?_ (ENNReal.div_ne_top
    (profileLength_ne_top (a := a) (b := b) ha M fun r => ?_)
    annulusLength_ne.1)
  · exact (ENNReal.div_pos (profileLength_ne_zero fun r hr => by simp [h1 r hr])
      annulusLength_ne.2).ne'
  · by_cases hr : r ∈ Icc a b
    · rw [indicator_of_mem hr]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM r))
    · simp [indicator_of_notMem hr, image_eq_zero_of_notMem_tsupport fun h => hr (hab h)]

/-- The mass of a function that is on the half space a profile times one of degree `-1`. -/
theorem mass_eq_sqProfile {p f : (Fin 3 → ℝ) → F} {χ : ℝ → ℝ} {K : Set (Fin 3 → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ upperThree) (hp : ContinuousOn p upperThree)
    (hp0 : ∀ x ∉ K, p x = 0) (hχ : Continuous χ) (hf : ContinuousOn f upperThree)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, f (c • x) = c⁻¹ • f x)
    (he : ∀ x ∈ upperThree, p x = χ (radius x) • f x) :
    ENNReal.ofReal (mass p) = sqProfile χ * baseMass f ∧
      mass p = (sqProfile χ).toReal * (baseMass f).toReal := by
  have h : ENNReal.ofReal (mass p) = sqProfile χ * baseMass f := by
    have hm : Measurable fun r => ENNReal.ofReal (χ r ^ 2) :=
      (hχ.pow 2).measurable.ennreal_ofReal
    have hi : Integrable fun x => (radius x)⁻¹ * ‖p x‖ ^ 2 := by
      simpa [real_inner_self_eq_norm_sq] using integrable_weighted_inner hK hKU hp hp hp0
    have hn : ∀ x, 0 ≤ (radius x)⁻¹ * ‖p x‖ ^ 2 := fun x =>
      mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sq_nonneg _)
    rw [sqProfile, ← lintegral_profile hf hhom hm, mass,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ upperThree
    · simp only [density, indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg _), he x hx,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      congr 1
      ring
    · simp [density_eq_zero f x hx, hp0 x fun h => hx (hKU h)]
  refine ⟨h, ?_⟩
  rw [← ENNReal.toReal_mul, ← h, ENNReal.toReal_ofReal (mass_nonneg p)]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- A smooth function of degree `-1`, as is its image under the angular operator, whose radial
pieces are test functions. -/
structure IsSection (f : (Fin 3 → ℝ) → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f upperThree
  hom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, f (c • x) = c⁻¹ • f x
  hom_angular : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, S.angular f (c • x) = c⁻¹ • S.angular f x
  piece : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
    IsTest (radialPiece χ f)

/-- The extensions of test functions are sections. -/
theorem isSection_sphereExtend {φ : (Fin 3 → ℝ) → F} (hφ : IsTest φ) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    S.IsSection (a • sphereExtend s φ) where
  smooth := (contDiffOn_sphereExtend s hφ.1).const_smul a
  hom c hc x _ := by simp [sphereExtend_smul s φ hc x, smul_comm a c⁻¹]
  hom_angular c hc x hx := by
    have hd : ∀ y ∈ upperThree, S.angular (a • sphereExtend s φ) y =
        a • sphereExtend s (S.angular φ) y := fun y hy => by
      rw [S.angular_const_smul (((contDiffOn_sphereExtend s hφ.1).contDiffAt
        (isOpen_upperThree.mem_nhds hy)).differentiableAt (by simp)),
        S.angular_sphere hs hy (hφ.1.differentiable (by simp) _)]
    rw [hd _ (show 0 < (c • x) 2 from mul_pos hc hx), hd x hx, sphereExtend_smul s _ hc x,
      smul_comm]
  piece χ h1 h2 h3 :=
    let h := isTest_radialPiece hs hφ.1 hφ.2.1 hφ.2.2 h1 h2 h3 a
    ⟨h.1, h.2.1, h.2.2.1⟩

variable {S} {f g : (Fin 3 → ℝ) → F}

/-- Sections are differentiable on the half space. -/
theorem IsSection.differentiableAt (hf : S.IsSection f) {x : Fin 3 → ℝ} (hx : x ∈ upperThree) :
    DifferentiableAt ℝ f x :=
  (hf.smooth.contDiffAt (isOpen_upperThree.mem_nhds hx)).differentiableAt (by simp)

/-- So is the difference of two. -/
theorem IsSection.sub (hf : S.IsSection f) (hg : S.IsSection g) : S.IsSection (f - g) where
  smooth := hf.smooth.sub hg.smooth
  hom c hc x hx := by simp [hf.hom c hc x hx, hg.hom c hc x hx, smul_sub]
  hom_angular c hc x hx := by
    have hcx : c • x ∈ upperThree := show 0 < (c • x) 2 from mul_pos hc hx
    have e : ∀ y ∈ upperThree, S.angular (f - g) y = S.angular f y - S.angular g y := fun y hy =>
      S.angular_sub (hf.differentiableAt hy) (hg.differentiableAt hy)
    rw [e _ hcx, e x hx, hf.hom_angular c hc x hx, hg.hom_angular c hc x hx, smul_sub]
  piece χ h1 h2 h3 := by
    have e : radialPiece χ (f - g) = radialPiece χ f + (-1 : ℝ) • radialPiece χ g :=
      funext fun x => by simp [radialPiece, sub_eq_add_neg]
    exact e ▸ (hf.piece χ h1 h2 h3).add_smul (hg.piece χ h1 h2 h3) (-1)

variable {χ : ℝ → ℝ}

/-- The mass of a piece. -/
theorem IsSection.mass_radialPiece (hf : S.IsSection f) (h1 : ContDiff ℝ ∞ χ)
    (h2 : HasCompactSupport χ) (h3 : tsupport χ ⊆ Ioi 0) :
    ENNReal.ofReal (mass (radialPiece χ f)) = sqProfile χ * baseMass f ∧
      mass (radialPiece χ f) = (sqProfile χ).toReal * (baseMass f).toReal :=
  let hp := hf.piece χ h1 h2 h3
  mass_eq_sqProfile hp.2.1 hp.2.2 hp.1.continuous.continuousOn
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) h1.continuous hf.smooth.continuousOn hf.hom
    fun _ _ => rfl

/-- The angular energy of a piece. -/
theorem IsSection.angularEnergy_radialPiece (hf : S.IsSection f) (h1 : ContDiff ℝ ∞ χ)
    (h2 : HasCompactSupport χ) (h3 : tsupport χ ⊆ Ioi 0) :
    ENNReal.ofReal (S.angularEnergy (radialPiece χ f)) = sqProfile χ * baseMass (S.angular f) ∧
      S.angularEnergy (radialPiece χ f) =
        (sqProfile χ).toReal * (baseMass (S.angular f)).toReal :=
  let hp := hf.piece χ h1 h2 h3
  mass_eq_sqProfile hp.2.1 hp.2.2 (S.continuousOn_angular (hp.1.of_le (by simp)).contDiffOn)
    (fun _ hx => S.angular_eq_zero hx) h1.continuous
    (S.continuousOn_angular (hf.smooth.of_le (by simp))) hf.hom_angular
    fun _ hx => S.angular_radialPiece (h1.differentiable (by simp)) hx (hf.differentiableAt hx)

/-- The integrals over the base annulus are finite. -/
theorem IsSection.baseMass_ne_top (hf : S.IsSection f) :
    baseMass f ≠ ⊤ ∧ baseMass (S.angular f) ≠ ⊤ := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff (a := 2) (b := 3) two_pos (by norm_num)
  have h3' : tsupport χ ⊆ Ioi 0 := h3.trans fun r hr => lt_of_lt_of_le (by norm_num) hr.1
  have hκ : sqProfile χ ≠ 0 :=
    (ENNReal.toReal_pos_iff.1 (sqProfile_toReal_pos h1.continuous h2 h3' h4)).1.ne'
  constructor <;> intro h
  · have := (hf.mass_radialPiece h1 h2 h3').1
    rw [h, ENNReal.mul_top hκ] at this
    exact ENNReal.ofReal_ne_top this
  · have := (hf.angularEnergy_radialPiece h1 h2 h3').1
    rw [h, ENNReal.mul_top hκ] at this
    exact ENNReal.ofReal_ne_top this

/-- The generator of dilations on a piece. -/
theorem IsSection.euler_radialPiece (hf : S.IsSection f) (h1 : ContDiff ℝ ∞ χ)
    (h2 : HasCompactSupport χ) (h3 : tsupport χ ⊆ Ioi 0) :
    ContDiff ℝ ∞ (fun r => r * deriv χ r) ∧ HasCompactSupport (fun r => r * deriv χ r) ∧
      tsupport (fun r => r * deriv χ r) ⊆ Ioi 0 ∧
      euler (radialPiece χ f) = radialPiece (fun r => r * deriv χ r) f := by
  have hd : ContDiff ℝ ∞ (fun r => r * deriv χ r) := contDiff_id.mul h1.deriv'
  have hsub : tsupport (fun r => r * deriv χ r) ⊆ tsupport χ := closure_minimal (fun r hr => by
    by_contra h
    exact hr (by simp [(notMem_tsupport_iff_eventuallyEq.1 h).deriv_eq]))
    (isClosed_tsupport χ)
  have hc : HasCompactSupport (fun r => r * deriv χ r) :=
    h2.of_isClosed_subset (isClosed_tsupport _) hsub
  refine ⟨hd, hc, hsub.trans h3, funext fun x => ?_⟩
  by_cases hx : x ∈ upperThree
  · have hR := radius_pos hx
    have hp : HasFDerivAt (fun y => χ (radius y) • f y) _ x :=
      (((h1.differentiable (by simp) (radius x)).hasDerivAt).comp_hasFDerivAt x
        (hasFDerivAt_radius hx)).smul (hf.differentiableAt hx).hasFDerivAt
    have he : fderiv ℝ f x x = (-1 : ℝ) • f x :=
      fderiv_self_of_homogeneous (d := -1) (fun c hc y hy => by
        simp [hf.hom c hc y hy, Real.rpow_neg_one]) hx (hf.differentiableAt hx)
    have hπ : ∑ b, x b / radius x * x b = radius x := by
      rw [Finset.sum_congr rfl fun b _ => (show x b / radius x * x b = x b ^ 2 / radius x by ring),
        ← Finset.sum_div, ← radius_sq, sq, mul_div_assoc, div_self hR.ne', mul_one]
    rw [euler, show fderiv ℝ (radialPiece χ f) x = _ from hp.fderiv]
    simp only [radialPiece, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, he, hπ, neg_one_smul, smul_neg,
      Function.comp_apply]
    rw [mul_comm (radius x)]
    abel
  · have h1' : x ∉ tsupport (radialPiece χ f) := fun h => hx ((hf.piece χ h1 h2 h3).2.2 h)
    have h2' : x ∉ tsupport (radialPiece (fun r => r * deriv χ r) f) := fun h =>
      hx ((hf.piece _ hd hc (hsub.trans h3)).2.2 h)
    rw [euler, fderiv_of_notMem_tsupport ℝ h1', image_eq_zero_of_notMem_tsupport h1',
      image_eq_zero_of_notMem_tsupport h2']
    simp

end KapustinWitten.KnotEstimate.System

end
