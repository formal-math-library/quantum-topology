/-
The Kauffman bracket of the image of the skein algebra of the annulus in a zero-framed tube.
-/
import Canon.Lemmas.Skein.Satellite.TubeChart
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Skein.TwistThreading
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra
import Canon.Lemmas.Skein.TubeBand
import Canon.Lemmas.Skein.FramingPushoff
import Canon.Lemmas.Skein.CableFraming
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.LinkPoly.ChebyshevBasis

/-!
# The bracket of a satellite

Let `A` be an orientation-preserving tube of a knot of `ℝ³` whose core and parallel have linking
number `0`, and `P` a code of a diagram of the knot.  The chart of the tube carries the skein
algebra of the annulus, the polynomials in the core, to the skein module of `ℝ³`, and the bracket
of the image of `S_e` of the core is `μ_e ^ (-w)` times the multi-bracket of `P` coloured by
`S_e`, `w` the writhe of `P`.

## Main results

* `Skein.Satellite.bracket_map_aeval_chebyshevS`: the value on `S_e` of the core.
* `Skein.Satellite.bracket_map_eq_of_multiBracketAt_eq`: two knots with codes of one writhe and
  one multi-bracket in every colour give the same bracket to every element of the skein algebra.
-/

open Set Function Polynomial LaurentPolynomial Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Satellite

open KauffmanSphere

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The vertical band over the core of the annulus in the chart of a tube is the band of the tube. -/
theorem chart_coreBand {A : Knot.Tube K} {T : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hTA : ∀ θ u v : ℝ, T ((Circle.exp θ, u), v) = A 0 (θ, ⟨v, -u⟩)) (q : ℝ × ℝ) :
    T (verticalBand annulusCoreParam (fun _ => 0) 1 q) = A 0 (2 * Real.pi * q.1, (q.2 : ℂ)) := by
  rw [verticalBand_apply, annulusCoreParam, zero_add, one_mul, hTA]
  congr 2
  apply Complex.ext <;> simp

/-- The band of a tube of a knot of `ℝ³` whose core and parallel are not linked has framing `0`. -/
theorem framing_eq_zero_of_linkingIntegral (A : Knot.Tube K)
    (h0 : Knot.linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0)
    (L : FramedLink 𝓘(ℝ, E3) E3)
    (hb : IsBandFamily 𝓘(ℝ, E3) fun (_ : Fin 1) (q : ℝ × ℝ) => A 0 (2 * Real.pi * q.1, (q.2 : ℂ)))
    (hL : (L : Set E3) = bandSet fun (_ : Fin 1) (q : ℝ × ℝ) =>
      A 0 (2 * Real.pi * q.1, (q.2 : ℂ))) :
    L.framing = 0 := by
  have h1 := L.framingIntegral_eq hb hL
  rw [framingIntegral, Fin.sum_univ_one,
    ← hb.gaussLinking_edgeCurve_of_ne 0 (t := 0) (t' := 1) (by simp) (by simp) zero_ne_one] at h1
  have e : ∀ t : ℝ, edgeCurve (fun (_ : Fin 1) (q : ℝ × ℝ) =>
      A 0 (2 * Real.pi * q.1, (q.2 : ℂ))) 0 t =
      fun s => (fun θ => Knot.coords3 (A 0 (θ, (t : ℂ)))) (2 * Real.pi * s) := fun t => rfl
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have h3 := GaussLinking.gaussLinking_comp_mul_left hpi (2 * Real.pi)
    (fun θ => Knot.coords3 (A 0 (θ, ((0 : ℝ) : ℂ))))
    (fun θ => Knot.coords3 (A 0 (θ, ((1 : ℝ) : ℂ))))
  rw [div_self hpi] at h3
  rw [e, e, h3] at h1
  simp only [Knot.linkingIntegral] at h0
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h1
  rw [h0, zero_eq_mul] at h1
  exact_mod_cast h1.resolve_left (by positivity)

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {comp : P.Dart → Fin 1}
  {par : P.Dart → ℝ} {A₀ : ℤ[T;T⁻¹]ˣ}

/-- **The bracket of `S_e` of the core in a zero-framed tube.** -/
theorem bracket_map_aeval_chebyshevS (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit)
    (A : Knot.Tube K)
    (h0 : Knot.linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0)
    (hP : P.IsMarking o D comp par) (ε : P.Component ≃ Fin 1) (hD : D.IsProjectionOf K)
    {T : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T) (hTinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves
      (Manifold.Orientation.euclidean 3) T)
    (hTA : ∀ θ u v : ℝ, T ((Circle.exp θ, u), v) = A 0 (θ, ⟨v, -u⟩)) (e : ℕ) :
    SkeinModule.bracket A₀ (SkeinModule.map (thickenedOrientation annulusOrientation)
        (Manifold.Orientation.euclidean 3) ℤ[T;T⁻¹] A₀ T
        (aeval (curveClass annulusOrientation ℤ[T;T⁻¹] A₀ (range fun a : Circle => (a, (0 : ℝ))))
          (Chebyshev.S ℤ[T;T⁻¹] e))) =
      ((((-1) ^ e * A₀ ^ (e * (e + 2))) ^ (-LinkPoly.KauffmanDescent.selfWrithe P) :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.multiBracketAt A₀ P fun _ => Chebyshev.S ℤ[T;T⁻¹] e := by
  set b : Fin 1 → ℝ × ℝ → E3 := fun _ q => A 0 (2 * Real.pi * q.1, (q.2 : ℂ)) with hbdef
  have hb : IsBandFamily 𝓘(ℝ, E3) b := by
    exact A.isBandFamily (ι := fun _ : Fin 1 => (0 : Fin 1)) fun _ _ _ => Subsingleton.elim _ _
  have hcore : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand annulusCoreParam (fun _ => (0 : ℝ)) 1 :=
    isBandFamily_annulusCore
  rw [← range_annulusCoreParam, ← thread_verticalBand_const annulusOrientation A₀
      contMDiff_annulusCoreParam periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero
      (fun t t' h => annulusCoreParam_eq h) (fun _ => BoundarylessManifold.isInteriorPoint) 0
      one_pos, SkeinModule.map_thread_comp hT hTinj hTo _ hcore]
  simp only [chart_coreBand hTA]
  change SkeinModule.bracket A₀ (threadFamily _ A₀ _ b) = _
  -- the band of the tube against the blackboard band
  set H := horizontalFramed K hD.deriv_horizontal with hH
  obtain ⟨w, hw, hfam⟩ := H.exists_pos_isBandFamily
  have hc := hfam w hw le_rfl
  obtain ⟨k, hk⟩ := exists_zpow_smul_thread_update_chebyshevS (R := ℤ[T;T⁻¹])
    (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin A₀ hc hb 0
    (fun i hi => absurd (Subsingleton.elim i 0) hi) fun s => by
      simp [hbdef, Knot.FramedLink.bandOfWidth_zero_right, hH, A.core]
  -- the exponent is minus the writhe
  have hk' : k = -LinkPoly.KauffmanDescent.selfWrithe P := by
    have hX : Function.update (fun _ : Fin 1 => (X : (ℤ[T;T⁻¹])[X])) 0
        (Chebyshev.S ℤ[T;T⁻¹] ((1 : ℕ) : ℤ)) = fun _ => X := by simp
    have h1 := hk (fun _ => X) 1
    let L : FramedLink 𝓘(ℝ, E3) E3 := ⟨bandSet b, 1, b, hb, rfl⟩
    rw [hX, thread_X _ A₀ hb L rfl, thread_X _ A₀ hc _ (Knot.FramedLink.coe_bandLink _ w hc)] at h1
    have h2 := congrArg (SkeinModule.bracket A₀) h1
    have hdia : ∀ (c : Fin 1 → ℝ × ℝ → E3) (h : IsBandFamily 𝓘(ℝ, E3) c),
        (∀ s, c 0 (s, 0) = K 0 (2 * Real.pi * s)) → P.IsDiagramOf o (coreLink c h) :=
      fun c h hcK => by
        have : coreLink c h = K := Knot.Link.ext fun l t => by
          obtain rfl := Subsingleton.elim l 0
          rw [coreLink_apply, hcK, show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
        rw [this]
        exact ⟨D, ⟨comp, par, hP⟩, hD.isDiagramOf⟩
    have hcodeL : IsCode L P := ⟨1, b, hb, o, rfl, hdia b hb fun s => by simp [hbdef, A.core]⟩
    have hcodeH : IsCode (H.bandLink w hc) P :=
      ⟨1, H.bandOfWidth w, hc, o, Knot.FramedLink.coe_bandLink _ w hc, hdia _ hc fun s => by
        simp [Knot.FramedLink.bandOfWidth_zero_right, hH]⟩
    have hfr : (H.bandLink w hc).framing = LinkPoly.KauffmanDescent.selfWrithe P :=
      H.framing_bandLink_of_horizontal hD (fun i t => ⟨rfl, inner_leftNormal_self _⟩)
        (o := o) ⟨comp, par, hP⟩ hc hw
    rw [map_smul, SkeinModule.bracket_mk, SkeinModule.bracket_mk,
      FramedLink.bracket_eq_of_isCode _ hcodeL, FramedLink.bracket_eq_of_isCode _ hcodeH, hfr,
      framing_eq_zero_of_linkingIntegral A h0 L hb rfl, sub_self, zpow_zero, zero_sub,
      Units.val_one, one_mul, smul_eq_mul] at h2
    have hne : LinkPoly.bracketAt A₀ P ≠ 0 := by
      rw [hA₀]
      exact LinkPoly.bracketAt_T_ne_zero P
    simp only [one_mul, show (1 : ℕ) + 2 = 3 by rfl, pow_one] at h2
    have h3 := Units.val_inj.1 (mul_right_cancel₀ hne h2)
    rw [neg_one_mul, hA₀] at h3
    exact (neg_T_pow_three_zpow_injective h3).symm
  have h4 := hk (fun _ => Chebyshev.S ℤ[T;T⁻¹] e) e
  rw [Function.update_eq_self] at h4
  rw [h4, map_smul, bracket_thread_horizontalFramed A₀ hP (e := ε)
    (fun d => Subsingleton.elim _ _) hD _ hw hc, smul_eq_mul, hk']

/-- **The bracket of the skein algebra in two tubes.**  If the codes `P`, `P'` of two knots have
one writhe and one multi-bracket in every colour, the charts of zero-framed tubes of the knots give
one bracket to every element of the skein algebra of the annulus. -/
theorem bracket_map_eq_of_multiBracketAt_eq (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit)
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P' : PD} {o' : P'.Orientation}
    {D' : PlaneDiagram 1} {comp' : P'.Dart → Fin 1} {par' : P'.Dart → ℝ}
    (A : Knot.Tube K) (B : Knot.Tube K')
    (h0 : Knot.linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0)
    (h0' : Knot.linkingIntegral (fun t => B 0 (t, 0)) (fun t => B 0 (t, 1)) = 0)
    (hP : P.IsMarking o D comp par) (ε : P.Component ≃ Fin 1) (hD : D.IsProjectionOf K)
    (hP' : P'.IsMarking o' D' comp' par') (ε' : P'.Component ≃ Fin 1) (hD' : D'.IsProjectionOf K')
    (hw : LinkPoly.KauffmanDescent.selfWrithe P' = LinkPoly.KauffmanDescent.selfWrithe P)
    (hS : ∀ e : ℕ, LinkPoly.multiBracketAt A₀ P (fun _ => Chebyshev.S ℤ[T;T⁻¹] e) =
      LinkPoly.multiBracketAt A₀ P' fun _ => Chebyshev.S ℤ[T;T⁻¹] e)
    {T T' : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T) (hTinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves
      (Manifold.Orientation.euclidean 3) T)
    (hTA : ∀ θ u v : ℝ, T ((Circle.exp θ, u), v) = A 0 (θ, ⟨v, -u⟩))
    (hT' : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T') (hTinj' : Injective T')
    (hTo' : (thickenedOrientation annulusOrientation).Preserves
      (Manifold.Orientation.euclidean 3) T')
    (hTB : ∀ θ u v : ℝ, T' ((Circle.exp θ, u), v) = B 0 (θ, ⟨v, -u⟩))
    (x : SkeinModule (thickenedOrientation annulusOrientation) ℤ[T;T⁻¹] A₀) :
    SkeinModule.bracket A₀ (SkeinModule.map (thickenedOrientation annulusOrientation)
        (Manifold.Orientation.euclidean 3) ℤ[T;T⁻¹] A₀ T x) =
      SkeinModule.bracket A₀ (SkeinModule.map (thickenedOrientation annulusOrientation)
        (Manifold.Orientation.euclidean 3) ℤ[T;T⁻¹] A₀ T' x) := by
  obtain ⟨p, rfl⟩ := (bijective_aeval_annulus_core ℤ[T;T⁻¹] A₀).2 x
  set α : SkeinAlgebra annulusOrientation ℤ[T;T⁻¹] A₀ :=
    curveClass annulusOrientation ℤ[T;T⁻¹] A₀ (range fun a : Circle => (a, (0 : ℝ))) with hα
  set F := ((SkeinModule.bracket A₀).comp (SkeinModule.map (thickenedOrientation annulusOrientation)
        (Manifold.Orientation.euclidean 3) ℤ[T;T⁻¹] A₀ T) -
      (SkeinModule.bracket A₀).comp (SkeinModule.map (thickenedOrientation annulusOrientation)
        (Manifold.Orientation.euclidean 3) ℤ[T;T⁻¹] A₀ T')).comp
      (aeval (R := ℤ[T;T⁻¹]) α).toLinearMap with hFdef
  have hFS : ∀ e : ℕ, F (Chebyshev.S ℤ[T;T⁻¹] e) = 0 := fun e => by
    rw [hFdef, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      bracket_map_aeval_chebyshevS hA₀ A h0 hP ε hD hT hTinj hTo hTA e,
      bracket_map_aeval_chebyshevS hA₀ B h0' hP' ε' hD' hT' hTinj' hTo' hTB e, hw, hS, sub_self]
  have key : ∀ (n : ℕ) (q : ℤ[T;T⁻¹][X]), q.degree < n → F q = 0 := by
    intro n
    induction n with
    | zero => intro q hq; rw [Polynomial.degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hq), map_zero]
    | succ n ih =>
      intro q hq
      have hlt : (q - q.coeff n • Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)).degree < n := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases hk.eq_or_lt with rfl | hk'
        · have hc : (Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)).coeff n = 1 := by
            have h := (LinkPoly.monic_chebyshevS_map ℤ[T;T⁻¹] n).coeff_natDegree
            rwa [Polynomial.natDegree_eq_of_degree_eq_some
              (LinkPoly.degree_chebyshevS_map ℤ[T;T⁻¹] n)] at h
          rw [hc, mul_one, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq (by exact_mod_cast hk')),
            Polynomial.coeff_eq_zero_of_degree_lt (p := Chebyshev.S ℤ[T;T⁻¹] (n : ℤ))
              (by rw [LinkPoly.degree_chebyshevS_map]; exact_mod_cast hk'), mul_zero, sub_zero]
      have h := ih _ hlt
      rwa [map_sub, map_smul, hFS, smul_zero, sub_zero] at h
  have h := key (p.natDegree + 1) p (lt_of_le_of_lt Polynomial.degree_le_natDegree
    (by exact_mod_cast Nat.lt_succ_self _))
  rw [hFdef, LinearMap.comp_apply, LinearMap.sub_apply] at h
  exact sub_eq_zero.1 h

end Skein.Satellite
