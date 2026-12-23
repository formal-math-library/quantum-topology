import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Generation
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Diffeomorphisms of the plane fixing three points

An orientation preserving diffeomorphism of the plane fixing `0` and `±1` is joined to the
identity with `±1` fixed: the Alexander family shrinks it to a linear map of positive
determinant, which a linear path joins to the identity, and a family of similarities restores
`±1`. So relative to the three points its mapping class is a twist word.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.FourPuncturedSphere

/-- A map of the plane preserving an orientation has positive determinant at every fixed point. -/
theorem det_pos_of_preservesOrientation {L : ℂ →ₗ[ℝ] ℂ}
    {p : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))} (h : PreservesOrientation L p p) :
    0 < LinearMap.det L := by
  induction p using Module.Ray.ind with | h f hf =>
  let b := Module.finBasis ℝ ℂ
  rw [preservesOrientation_rayOfNeZero_iff hf hf rfl b] at h
  have e : f (frameMap L rfl b) = f b * LinearMap.det L := by
    conv_lhs => rw [f.eq_smul_basis_det b]
    rw [show frameMap L rfl b = L ∘ b from funext fun i => by simp [frameMap],
      AlternatingMap.smul_apply, b.det_comp, b.det_self, mul_one, smul_eq_mul]
  rw [e] at h
  have : 0 < f b * f b := mul_self_pos.2 (f.map_basis_ne_zero_iff b |>.2 hf)
  nlinarith

/-- A linear map of the plane with positive determinant is `z ↦ exp c · (z + k z̄)`, `‖k‖ < 1`. -/
theorem exists_conj_form {L : ℂ →L[ℝ] ℂ} (hL : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) :
    ∃ c k : ℂ, ‖k‖ < 1 ∧ ∀ z, L z = Complex.exp c * (z + k * conj z) := by
  set a : ℂ := (L 1 - I * L I) / 2 with ha
  set b : ℂ := (L 1 + I * L I) / 2 with hb
  have hz : ∀ z, L z = a * z + b * conj z := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I from Complex.ext (by simp) (by simp)]
    rw [map_add, map_smul, map_smul, ha, hb]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  have hdet : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [LinearMap.toMatrix_apply, hz]
    ring
  have hlt : ‖b‖ < ‖a‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) (by linarith [hdet ▸ hL])
  have hne : a ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg b) hlt)
  refine ⟨Complex.log a, b / a, ?_, fun z => ?_⟩
  · rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]
    exact hlt
  · rw [Complex.exp_log hne, hz]
    field_simp

/-- The linear path `τ ↦ exp (τ c) (z + τ k z̄)` and its inverse, smooth in time and space. -/
theorem exists_linearPath (c k : ℂ) (hk : ‖k‖ < 1) :
    ∃ A B : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => A p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => B p.1 p.2) ∧ (∀ t z, B t (A t z) = z) ∧
      (∀ t w, A t (B t w) = w) ∧ (∀ z, A 0 z = z) ∧
      (∀ z, A 1 z = Complex.exp c * (z + k * conj z)) ∧ ∀ t, A t 0 = 0 := by
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hτk : ∀ t, ‖(τ t : ℂ) * k‖ < 1 := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one t)) hk
  let A : ℝ → ℂ → ℂ := fun t z => Complex.exp (τ t * c) * (z + τ t * k * conj z)
  let B : ℝ → ℂ → ℂ := fun t w =>
    ((Complex.exp (-(τ t * c)) * w) - τ t * k * conj (Complex.exp (-(τ t * c)) * w)) *
      (((1 - ‖(τ t : ℂ) * k‖ ^ 2)⁻¹ : ℝ) : ℂ)
  have hden : ∀ t, (1 - ‖(τ t : ℂ) * k‖ ^ 2 : ℝ) ≠ 0 := fun t => by
    nlinarith [hτk t, norm_nonneg ((τ t : ℂ) * k)]
  have hsq : ∀ t, (((1 : ℝ) - ‖(τ t : ℂ) * k‖ ^ 2 : ℝ) : ℂ) = 1 - τ t * k * conj ((τ t : ℂ) * k) :=
    fun t => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hBA : ∀ t z, B t (A t z) = z := fun t z => by
    have hd : (1 : ℂ) - τ t * k * conj ((τ t : ℂ) * k) ≠ 0 := by
      rw [← hsq]; exact_mod_cast hden t
    simp only [A, B, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
      Complex.ofReal_inv, hsq]
    rw [← div_eq_mul_inv, div_eq_iff hd]
    simp only [map_mul, map_add, Complex.conj_conj]
    ring
  have hAB : ∀ t w, A t (B t w) = w := fun t w => by
    have hd : (1 : ℂ) - τ t * k * conj ((τ t : ℂ) * k) ≠ 0 := by
      rw [← hsq]; exact_mod_cast hden t
    simp only [A, B, Complex.ofReal_inv, hsq]
    rw [show ∀ u v : ℂ, u * v⁻¹ + τ t * k * conj (u * v⁻¹) =
      (u * v⁻¹) + τ t * k * (conj u * (conj v)⁻¹) from fun u v => by rw [map_mul, map_inv₀]]
    have hc : conj ((1 : ℂ) - τ t * k * conj ((τ t : ℂ) * k)) =
        1 - τ t * k * conj ((τ t : ℂ) * k) := by rw [← hsq, Complex.conj_ofReal]
    rw [hc, ← mul_assoc (τ t * k : ℂ), ← add_mul, ← mul_assoc, ← div_eq_mul_inv, div_eq_iff hd]
    simp only [map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.exp_neg,
      map_inv₀]
    have := Complex.exp_ne_zero ((τ t : ℂ) * c)
    field_simp
    ring
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℂ => A p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (τ p.1 : ℂ) :=
      ofRealCLM.contDiff.comp (hτ.comp contDiff_fst)
    exact (((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞))).comp (h1.mul contDiff_const)).mul
      (contDiff_snd.add ((h1.mul contDiff_const).mul (conjCLE.contDiff.comp contDiff_snd)))
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℂ => B p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (τ p.1 : ℂ) :=
      ofRealCLM.contDiff.comp (hτ.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (-(τ p.1 * c)) * p.2 :=
      (((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞))).comp (h1.mul contDiff_const).neg).mul contDiff_snd
    exact (h2.sub ((h1.mul contDiff_const).mul (conjCLE.contDiff.comp h2))).mul
      (ofRealCLM.contDiff.comp ((contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp (h1.mul contDiff_const))).inv fun p => hden p.1))
  refine ⟨A, B, hA, hB, hBA, hAB, fun z => ?_, fun z => ?_, fun t => ?_⟩
  · simp [A, τ, Real.smoothTransition.zero]
  · simp [A, τ, Real.smoothTransition.one]
  · simp [A]

/-- An isotopy of the plane from the identity to a map fixing `±1`, followed by similarities, is
one that fixes `±1` at all times. -/
theorem isSmoothlyIsotopicToId_of_family {g : ℂ → ℂ} {F G : ℝ → ℂ → ℂ}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2) (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2)
    (hGF : ∀ t x, G t (F t x) = x) (hFG : ∀ t x, F t (G t x) = x) (hF0 : ∀ x, F 0 x = x)
    (hF1 : ∀ x, F 1 x = g x) (hm : g (-1) = -1) (hp : g 1 = 1) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints g := by
  have hne : ∀ t, F t 1 - F t (-1) ≠ 0 := fun t he => by
    have := (Function.LeftInverse.injective (hGF t)) (sub_eq_zero.1 he)
    norm_num at this
  have hm1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 (-1) :=
    hF.comp (contDiff_fst.prodMk contDiff_const)
  have hp1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 1 := hF.comp (contDiff_fst.prodMk contDiff_const)
  have hinv : ContDiff ℝ ∞ fun p : ℝ × ℂ => (F p.1 1 - F p.1 (-1))⁻¹ :=
    contDiff_iff_contDiffAt.2 fun p =>
      ((hp1.sub hm1).contDiffAt).inv (hne p.1)
  refine ⟨fun p => -1 + 2 * (F p.1 p.2 - F p.1 (-1)) * (F p.1 1 - F p.1 (-1))⁻¹,
    fun p => G p.1 (F p.1 (-1) + (p.2 + 1) * (F p.1 1 - F p.1 (-1)) / 2), ?_, ?_,
    fun t x => ?_, fun t x => ?_, ?_, fun x => ?_, fun x => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact contDiff_const.add ((contDiff_const.mul (hF.sub hm1)).mul hinv)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact hG.comp (contDiff_fst.prodMk (hm1.add
      (((contDiff_snd.add contDiff_const).mul (hp1.sub hm1)).div_const _)))
  · have := hne t
    show G t _ = x
    rw [show F t (-1) + (-1 + 2 * (F t x - F t (-1)) * (F t 1 - F t (-1))⁻¹ + 1) *
      (F t 1 - F t (-1)) / 2 = F t x by field_simp; ring, hGF]
  · have := hne t
    show -1 + 2 * (F t (G t _) - _) * _ = x
    rw [hFG]
    field_simp
    ring
  · rintro t p (rfl | rfl)
    · simp
    · have := hne t
      show -1 + 2 * (F t 1 - _) * _ = 1
      field_simp
      ring
  · simp [hF0]
    norm_num
    ring
  · simp [hF1, hm, hp]
    norm_num
    ring

/-- An orientation preserving diffeomorphism fixing `0` and `±1` is smoothly isotopic to the
identity with `±1` fixed. -/
theorem isSmoothlyIsotopicToId_restPoints {o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ}
    (f : markedDiffeomorphismGroup o (points : Set ℂ)) (h0 : (f : ℂ ≃ₜ ℂ) 0 = 0)
    (hm : (f : ℂ ≃ₜ ℂ) (-1) = -1) (hp : (f : ℂ ≃ₜ ℂ) 1 = 1) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (f : ℂ ≃ₜ ℂ) := by
  set g : ℂ ≃ₜ ℂ := (f : ℂ ≃ₜ ℂ)
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 f.2.1.1
  have hg' : ContDiff ℝ ∞ g.symm := contMDiff_iff_contDiff.1 f.2.1.2
  have hL : 0 < LinearMap.det (fderiv ℝ g 0 : ℂ →ₗ[ℝ] ℂ) := by
    have h : PreservesOrientation _ (o.orient 0) (o.orient (g 0)) := f.2.2.1 0
    rw [h0] at h
    refine det_pos_of_preservesOrientation (p := o.orient 0) ?_
    rw [← mfderiv_eq_fderiv]
    exact h
  obtain ⟨c, k, hk, hform⟩ := exists_conj_form hL
  obtain ⟨A, B, hA, hB, hBA, hAB, hA0, hA1', hAzero⟩ := exists_linearPath c k hk
  -- the map normalised at the origin and its Alexander family
  have hA1 : ∀ z, A 1 z = fderiv ℝ g 0 z := fun z => by rw [hA1', hform]
  let h : ℂ → ℂ := fun z => B 1 (g z)
  let h' : ℂ → ℂ := fun z => g.symm (A 1 z)
  have hh : ContDiff ℝ ∞ h := hB.comp (contDiff_const.prodMk hg)
  have hh' : ContDiff ℝ ∞ h' := hg'.comp (hA.comp (contDiff_const.prodMk contDiff_id))
  have hl : Function.LeftInverse h' h := fun z => by simp [h, h', hAB]
  have hr : Function.RightInverse h' h := fun z => by simp [h, h', hBA]
  have hBzero : B 1 0 = 0 := by simpa [hAzero] using hBA 1 0
  have hh0 : h 0 = 0 := by simp [h, h0, hBzero]
  have hh'0 : h' 0 = 0 := by
    show g.symm (A 1 0) = 0
    rw [hAzero, Homeomorph.symm_apply_eq, h0]
  have hB1 : fderiv ℝ h 0 = 1 := by
    have hlin : IsLinearMap ℝ fun w => B 1 w :=
      ⟨fun u v => (Function.LeftInverse.injective (hBA 1)) (by
          rw [hAB, hA1, map_add, ← hA1, ← hA1, hAB, hAB]),
        fun r u => (Function.LeftInverse.injective (hBA 1)) (by
          rw [hAB, hA1, map_smul, ← hA1, hAB])⟩
    let BL : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap hlin.mk'
    rw [show h = BL ∘ g from rfl, fderiv_comp 0 BL.differentiableAt (hg.differentiable (by simp) 0),
      BL.fderiv]
    ext1 z
    show B 1 (fderiv ℝ g 0 z) = z
    rw [← hA1, hBA]
  have hB1' : fderiv ℝ h' 0 = 1 := by
    have hc := ((hh'.differentiable (by simp) (h 0)).hasFDerivAt.comp 0
      (hh.differentiable (by simp) 0).hasFDerivAt).fderiv
    rw [show h' ∘ h = id from funext hl, fderiv_id, hh0, hB1] at hc
    exact hc.symm
  -- the isotopy and the similarities
  let F : ℝ → ℂ → ℂ := fun t x => A t (alexanderFamily h t x)
  let G : ℝ → ℂ → ℂ := fun t y => alexanderFamily h' t (B t y)
  have hGF : ∀ t x, G t (F t x) = x := fun t x => by
    simp [F, G, hBA, alexanderFamily_leftInverse hh hh' hh0 hh'0 hB1 hB1' hl]
  have hFG : ∀ t x, F t (G t x) = x := fun t x => by
    simp [F, G, hAB, alexanderFamily_leftInverse hh' hh hh'0 hh0 hB1' hB1 hr]
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2 :=
    hA.comp (contDiff_fst.prodMk (contDiff_alexanderFamily hh))
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 :=
    (contDiff_alexanderFamily hh').comp (contDiff_fst.prodMk hB)
  have hF0 : ∀ x, F 0 x = x := fun x => by
    simp [F, hA0, alexanderFamily_zero hB1]
  have hF1 : ∀ x, F 1 x = g x := fun x => by
    have e := smul_alexanderFamily hh hh0 1 x
    simp only [one_smul] at e
    simp [F, e, h, hAB]
  exact isSmoothlyIsotopicToId_of_family hF hG hGF hFG hF0 hF1 hm hp

/-- Relative to `0` and `±1`, every orientation preserving diffeomorphism of the plane that fixes
the three points has the class of a twist word. -/
theorem exists_mk_eq_twistHom {o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ}
    (f : markedDiffeomorphismGroup o (points : Set ℂ)) (h0 : (f : ℂ ≃ₜ ℂ) 0 = 0)
    (hm : (f : ℂ ≃ₜ ℂ) (-1) = -1) (hp : (f : ℂ ≃ₜ ℂ) 1 = 1) :
    ∃ w : FreeGroup Bool, twistHom o w = MappingClassGroup.mk o _ f :=
  mk_mem_range_twistHom o f (isSmoothlyIsotopicToId_restPoints f h0 hm hp) h0

end Canon.FourPuncturedSphere

end
