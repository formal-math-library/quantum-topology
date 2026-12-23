/-
The dual knot of a twist of an open book.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.RefinedNotions.OpenBookClass.CoreTube
import Canon.Lemmas.RefinedNotions.OpenBookClass.TwistedTube

/-!
# A twist of an open book is a surgery

When the twist of an annulus is removed from an open book, the given manifold is a surgery on the
new one.  The knot is the core of the annulus, a quarter turn before the page of the annulus, and
off the part that the annulus sweeps in half a turn nothing is changed.

## Main results

* `RefinedNotions.OpenBookClass.exists_coreDual`
-/

open Set Function Filter Topology Manifold FurtherProofs.ContactClass Knot Module
open FloerAnalysis (BasedThreeManifold DualTube)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- Off the unit disc the angle of the twist and the argument make a smooth function. -/
theorem exists_twistAngle : ∃ β : ℂ → ℝ, (∀ w, 1 ≤ ‖w‖ → ContDiffAt ℝ ∞ β w) ∧
    ∀ w, ∃ k : ℤ, β w = lag w + Complex.arg w + k * (2 * π) := by
  let f : ℂ → ℝ := fun w => 1 / 2 + (radialShrink 1 (2 * w)).im
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (Complex.imCLM.contDiff.comp
    (contDiff_radialShrink (g := fun _ : ℂ => 1) contDiff_const (contDiff_const.mul contDiff_id)
      fun _ => zero_le_one))
  let β : ℂ → ℝ := fun w => if 0 ≤ w.re then w.arg else (-w).arg - π + lag w
  have hre : ∀ {w : ℂ}, w.re < 0 → β w = (-w).arg - π + 2 * π * Real.smoothTransition (f w) :=
    fun {w} hw => by simp only [β, lag, if_neg hw.not_ge, f]
  have hup : ∀ {w : ℂ}, 0 < w.im → 1 ≤ f w → β w = w.arg := fun {w} hw h1 => by
    rcases lt_or_ge w.re 0 with h | h
    · rw [hre h, Real.smoothTransition.one_of_one_le h1,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
      ring
    · exact if_pos h
  have hdown : ∀ {w : ℂ}, w.im < 0 → f w ≤ 0 → β w = w.arg := fun {w} hw h1 => by
    rcases lt_or_ge w.re 0 with h | h
    · rw [hre h, Real.smoothTransition.zero_of_nonpos h1,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
      ring
    · exact if_pos h
  refine ⟨β, fun w hw => ?_, fun w => ?_⟩
  · rcases lt_trichotomy w.re 0 with h | h | h
    · have h1 : ContDiffAt ℝ ∞
          (fun w : ℂ => (-w).arg - π + 2 * π * Real.smoothTransition (f w)) w :=
        (((contDiffAt_arg (Or.inl (by simpa using h))).comp w contDiff_neg.contDiffAt).sub
          contDiffAt_const).add (contDiffAt_const.mul
            (Real.smoothTransition.contDiff.comp hf).contDiffAt)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with v hv
        using hre hv
    · have h1 : 1 ≤ w.im ^ 2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.one_le_sqrt] at hw
        linarith
      have hs : 0 < √(1 + 1 * Complex.normSq (2 * w)) :=
        Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg (2 * w)])
      have hs' : √(1 + 1 * Complex.normSq (2 * w)) < 4 * |w.im| := by
        rw [Real.sqrt_lt' (by nlinarith [abs_nonneg w.im, sq_abs w.im]), Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.mul_im, h, Complex.re_ofNat, Complex.im_ofNat]
        nlinarith [sq_abs w.im]
      have hfw : f w = 1 / 2 + (√(1 + 1 * Complex.normSq (2 * w)))⁻¹ * (2 * w.im) := by
        simp only [f]
        rw [radialShrink, Complex.smul_im, smul_eq_mul, ← Complex.ofReal_ofNat,
          Complex.im_ofReal_mul]
      rcases lt_or_ge w.im 0 with h2 | h2
      · have h3 : f w < 0 := by
          rw [abs_of_neg h2] at hs'
          rw [hfw, ← sub_neg_eq_add, sub_neg, ← mul_neg, ← div_eq_inv_mul, lt_div_iff₀ hs]
          linarith
        refine (contDiffAt_arg (Or.inr h2.ne)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h2,
          (isOpen_lt hf.continuous continuous_const).mem_nhds h3] with v hv hv'
          using hdown hv (le_of_lt hv')
      · have h2 : 0 < w.im := h2.lt_of_ne fun h0 => by
          rw [← h0] at h1
          norm_num at h1
        have h3 : 1 < f w := by
          rw [abs_of_pos h2] at hs'
          rw [hfw, ← sub_lt_iff_lt_add', ← div_eq_inv_mul, lt_div_iff₀ hs]
          linarith
        refine (contDiffAt_arg (Or.inr h2.ne')).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h2,
          (isOpen_lt continuous_const hf.continuous).mem_nhds h3] with v hv hv'
          using hup hv (le_of_lt hv')
    · refine (contDiffAt_arg (Or.inl h)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with v hv
        using if_pos (le_of_lt hv)
  · by_cases h : 0 ≤ w.re
    · refine ⟨0, ?_⟩
      simp only [β, lag, if_pos h]
      simp
    · simp only [β, if_neg h]
      rcases lt_or_ge w.im 0 with h2 | h2
      · refine ⟨0, ?_⟩
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h2]
        push_cast
        ring
      · refine ⟨-1, ?_⟩
        rw [Complex.arg_neg_eq_arg_sub_pi_iff.2 (h2.lt_or_eq.imp_right fun h3 =>
          ⟨h3.symm, not_le.1 h⟩)]
        push_cast
        ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {ρ : M → ℂ} {A : ℂ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The sweep of an annulus keeps the orientation. -/
theorem preservesAt_sweep (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A) {p : ℝ × ℂ}
    (hp : p.2 ∈ ring) : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (sweep H A) p := by
  obtain ⟨s, z⟩ := p
  have hd : ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweep H A) (t, z) := fun t =>
    hA.isLocalDiffeomorphAt_sweep h.contMDiffAt_angle h.contMDiff h.isPageTurn hp
  -- it is enough to look at the page
  suffices h0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (sweep H A) (0, z) by
    refine h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_univ.prod (isPreconnected_singleton (x := z))) ?_
      ⟨trivial, mem_singleton z⟩ ⟨trivial, mem_singleton z⟩
    rintro ⟨t, w⟩ ⟨-, rfl⟩
    exact hd t
  have he : ∀ w, sweep H A (0, w) = A w := fun w => h.turn_zero (A w)
  have hm := (hd 0).contMDiffAt.mdifferentiableAt (by simp)
  let D := (hd 0).mfderivToContinuousLinearEquiv (by simp)
  have hD : ∀ w : ℂ, (D ((0 : ℝ), w) : EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z w :=
    fun w => by
      have h1 := mfderiv_comp_apply (f := fun w : ℂ => ((0 : ℝ), w)) z hm
        (hasFDerivAt_prodMk_right (0 : ℝ) z).differentiableAt.mdifferentiableAt w
      rw [mfderiv_eq_fderiv (f := fun w : ℂ => ((0 : ℝ), w)),
        (hasFDerivAt_prodMk_right (0 : ℝ) z).fderiv,
        show sweep H A ∘ (fun w : ℂ => ((0 : ℝ), w)) = A from funext he] at h1
      exact h1.symm
  let b' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (sweep H A (0, z))) :=
    (Manifold3.realComplexBasis.map D.toLinearEquiv).reindex (finRotate 3).symm
  have hb' : ∀ i, b' i = D (Manifold3.realComplexBasis (i + 1)) := fun i => by
    simp only [b', Basis.reindex_apply, Equiv.symm_symm, finRotate_apply]
    rfl
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Manifold3.finrank_real_prod_complex
    h3.symm Manifold3.realComplexBasis b'
    Manifold3.stdOrientationRealComplex_eq ?_ ?_
  · let R : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := fun y => mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ y
    have key : ∀ y, y = A z → ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (EuclideanSpace ℝ (Fin 3)), b (finCongr h3 0) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z (1 : ℂ) →
        b (finCongr h3 1) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z Complex.I →
        R y (b (finCongr h3 2)) = -Complex.I → o.toFun y = b.orientation := by
      rintro _ rfl b h0 h1 h2
      refine (hA.orientation_eq z hp.1 hp.2 b h0 h1 ?_).symm
      refine lt_of_lt_of_eq one_pos
        (Eq.trans ?_ (congrArg (fun v => (conj (ρ (A z)) * v).im) h2.symm))
      rw [show ρ (A z) = -1 from (hA.mapsTo hp).1]
      simp
    have hb : ∀ i, (b'.reindex (finCongr h3)) (finCongr h3 i) =
        D (Manifold3.realComplexBasis (i + 1)) :=
      fun i => by rw [Basis.reindex_apply, Equiv.symm_apply_apply, hb']
    refine key _ (he z) _ ((hb 0).trans ?_) ((hb 1).trans ?_) ((congrArg (R _) (hb 2)).trans ?_)
    · rw [zero_add, Manifold3.realComplexBasis_one]
      exact hD 1
    · rw [show (1 : Fin 3) + 1 = 2 from rfl, Manifold3.realComplexBasis_two]
      exact hD Complex.I
    · have h2 := mfderiv_comp_apply (0, z) ((h.contMDiffAt_angle _
        (hA.sweep_notMem h.isPageTurn (p := (0, z)) hp)).mdifferentiableAt (by simp)) hm
        ((1 : ℝ), (0 : ℂ))
      have h4 : ρ ∘ sweep H A =ᶠ[𝓝 (0, z)] fun r => -(Circle.exp r.1 : ℂ) := by
        filter_upwards [(isOpen_ring.preimage continuous_snd).mem_nhds
          (show ((0 : ℝ), z) ∈ Prod.snd ⁻¹' ring from hp)] with r hr
        exact hA.angle_sweep h.isPageTurn hr
      have h5 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ)) Complex.I 0 := by
        simpa [Circle.coe_exp] using
          ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
      have h6 : HasFDerivAt (fun r : ℝ × ℂ => -(Circle.exp r.1 : ℂ)) _ ((0 : ℝ), z) :=
        HasFDerivAt.comp (0, z) (f := Prod.fst) h5.neg.hasFDerivAt hasFDerivAt_fst
      rw [h4.mfderiv_eq, mfderiv_eq_fderiv, h6.fderiv] at h2
      rw [show (2 : Fin 3) + 1 = 0 from rfl, Manifold3.realComplexBasis_zero]
      refine h2.symm.trans ?_
      show (1 : ℝ) • (-Complex.I) = _
      rw [one_smul]
  · have h4 : (fun i => D (Manifold3.realComplexBasis i)) = b' ∘ (finRotate 3).symm :=
      funext fun i => by
        rw [comp_apply, hb']
        fin_cases i <;> rfl
    refine lt_of_lt_of_eq one_pos (Eq.trans ?_ (congrArg b'.det h4.symm))
    rw [AlternatingMap.map_perm, Basis.det_self]
    simp

/-- The tube about the core of an annulus keeps the orientation. -/
theorem preservesOrientation_coreTube (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A)
    {K : Link (𝓡 3) M 1} {S : Tube K}
    (hS : ∀ s w, S 0 (s, w) = sweep H A (nearCore (s, radialShrink 1 (2 * w)))) :
    S.PreservesOrientation o := fun i => by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  refine S.preserves_of_preservesAt 0 (x₀ := (0, 0)) ?_
  let g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, radialShrink 1 (2 * p.2))
  have h1 : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((ContinuousLinearMap.id ℝ ℂ).comp ((2 : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ))) (0, 0) := by
    refine hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := radialShrink 1) _ ?_
      (hasFDerivAt_snd.const_mul 2))
    simpa using hasFDerivAt_radialShrink_zero 1
  have h2 := (contDiff_nearCore.differentiable (by simp) (g (0, 0))).hasFDerivAt.comp (0, 0) h1
  have h3 := nearCore_mem (p := g (0, 0)) (norm_radialShrink_one_lt _)
  have h4 : S 0 = sweep H A ∘ nearCore ∘ g := funext fun p => hS p.1 p.2
  rw [h4]
  refine (preservesAt_sweep h hA h3.2).comp (f := nearCore ∘ g)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    ((hA.isLocalDiffeomorphAt_sweep h.contMDiffAt_angle h.contMDiff h.isPageTurn
      h3.2).contMDiffAt.mdifferentiableAt (by simp)) h2.differentiableAt.mdifferentiableAt
  rw [h2.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one, fderiv_nearCore, g,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]

/-- **A twist of an open book is a surgery** on the core of the annulus, a quarter turn before the
page of the annulus, run backwards and turned once.  On the tube `P` of the core the angle of the
new open book is a function of the real part.  Nothing is changed off the closed tube of `V`. -/
theorem exists_coreDual {X X' : BasedThreeManifold} {L : Link (𝓡 3) X.carrier n} {T : Tube L}
    {ρ : X.carrier → ℂ} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} {L' : Link (𝓡 3) X'.carrier n}
    {T' : Tube L'} {ρ' : X'.carrier → ℂ} {H' : ℝ → X'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier}
    {A : ℂ → X.carrier} {ι : X.carrier → X'.carrier} (h : IsTurnedBook X.orientation T ρ H)
    (hA : IsTwistAnnulus X.orientation L ρ A) (h' : IsTurnedBook X'.orientation T' ρ' H')
    (hU : IsUntwisted X.orientation T ρ H X'.orientation T' ρ' H' A ι)
    (hb : ι X.basepoint = X'.basepoint)
    (hbA : X.basepoint ∉ sweep H A '' (Ioo (-π) 0 ×ˢ ring)) :
    ∃ (K : Link (𝓡 3) X'.carrier 1) (P : Tube K) (E : DualTube X' X (backTurn P)) (V : Tube E.knot),
      (∀ p, V 0 p ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring)) ∧ (∀ p, E.tube 0 p ∈ V.closedTube) ∧
        (∀ q ∉ V.closedTube, E.toBase q = ι q) ∧ P.PreservesOrientation X'.orientation ∧
          (∀ t, K 0 t = H' (-(π / 2)) (ι (A (3 / 2 * Circle.exp t)))) ∧
            ∀ t w, ρ' (P 0 (t, w)) = Complex.I *
              Complex.exp (Complex.I * (radialShrink 1 (2 * radialShrink 1 w)).re) := by
  have hA' := hU.isTwistAnnulus h hA hA
  obtain ⟨K, S, hS⟩ := exists_coreTube h hA
  obtain ⟨K', S', hS'⟩ := exists_coreTube h' hA'
  obtain ⟨β, hβ, hβk⟩ := exists_twistAngle
  have hSA : range (S 0) ⊆ sweep H A '' (Ioo (-π) 0 ×ˢ ring) := by
    rintro _ ⟨⟨s, w⟩, rfl⟩
    rw [hS]
    exact mem_image_of_mem _ (nearCore_mem (norm_radialShrink_one_lt _))
  have hcut : ∀ q ∉ S.closedTube, q ∉ cutRing H A := fun q hq hc => hq <| by
    obtain ⟨p, hp, rfl⟩ := mem_coreTube_of_mem_cutRing hS hc
    exact S.mem_closedTube_iff_one.2 ⟨p, hp.trans (by norm_num), rfl⟩
  -- the solid tori correspond, and differ by a twist off the unit discs
  have hr : ∀ q, ι q ∈ range (S' 0) ↔ q ∈ range (S 0) := fun q => by
    have h1 : ∀ p : ℝ × ℂ, 1 / 2 ≤ 1 / 2 + ‖p.2‖ ∧ ‖p.2‖ ≤ 1 / 2 + ‖p.2‖ := fun p =>
      ⟨by linarith [norm_nonneg p.2], by linarith⟩
    constructor
    · rintro ⟨p, hp⟩
      exact image_subset_range _ _ ((mem_coreTube_iff h hA hU hS hS' h' (h1 p).1 q).1
        ⟨p, (h1 p).2, hp⟩)
    · rintro ⟨p, hp⟩
      exact image_subset_range _ _ ((mem_coreTube_iff h hA hU hS hS' h' (h1 p).1 q).2
        ⟨p, (h1 p).2, hp⟩)
  have hιS : ∀ (s : ℝ) (z : ℂ), 0 < z.re → ι (S 0 (s, Complex.exp z)) =
      S' 0 (s - z.im + β (Complex.exp z), Complex.exp z) := fun s z hz => by
    obtain ⟨k, hk⟩ := hβk (Complex.exp z)
    obtain ⟨m, hm⟩ := exists_arg_exp_eq z
    refine (apply_coreTube h hA hU hS hS' h' fun hc => ?_).trans
      (S'.apply_eq_iff.2 ⟨rfl, rfl, -k - m, ?_⟩)
    · obtain ⟨⟨t, w⟩, hw, he⟩ := mem_coreTube_of_mem_cutRing hS hc
      rw [mem_ofPred_eq, (S.injective he).2.1, Complex.norm_exp] at hw
      linarith [Real.one_lt_exp_iff.2 hz]
    · rw [hk, hm]
      push_cast
      ring
  have hS'o := preservesOrientation_coreTube h' hA' hS'
  obtain ⟨E, V, hV, hE, hEι⟩ := exists_dualTube_of_twist (preservesOrientation_coreTube h hA hS)
    hS'o hU.bijective
    (fun q hq => hU.isLocalDiffeomorphAt q (hcut q hq)) (fun q hq => hU.preservesAt q (hcut q hq))
    hr hβ hιS hb fun hc => hbA (hSA hc)
  refine ⟨K', S'.squeeze (fun _ => 1) fun _ => zero_le_one, E, V, fun p => hSA (hV p), hE, hEι,
    Export.SphereGluing.preservesOrientation_squeeze hS'o _ _, fun t => ?_, fun t w => ?_⟩
  · rw [← S'.core, hS', mul_zero, radialShrink_zero]
    simp [nearCore, sweep, Circle.coe_exp]
  · rw [Tube.squeeze_apply, hS', hA'.angle_sweep h'.isPageTurn
      (nearCore_mem (norm_radialShrink_one_lt _)).2, nearCore, Circle.coe_exp, Complex.ofReal_sub,
      sub_mul, Complex.exp_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.div_I, neg_neg, mul_comm Complex.I, mul_comm Complex.I]

end RefinedNotions.OpenBookClass

end
