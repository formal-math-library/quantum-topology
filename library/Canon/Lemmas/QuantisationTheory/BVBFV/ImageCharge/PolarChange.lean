/-
Polar forms at a boundary hyperplane in other coordinates.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLeg

/-!
# Polar forms in other coordinates

A form on pairs which near a point of the boundary hyperplane is `ρ ^ (-n)` times a smooth polar
form stays such a form when both points are moved by a change of coordinates which keeps the
half-space and the hyperplane, and a polar form which reads only differences at radius zero keeps
this property.

## Main results

* `QuantisationTheory.BVBFV.exists_polarForm_comp`: the polar form in the new coordinates.
-/

open Set Filter Function
open scoped ContDiff Topology
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- Unit directions into the closed half-space near a point and radius zero, all at once. -/
theorem exists_radius_of_hemisphere {b₀ : SeamVector n}
    {Ω : Set (SeamVector n × ℝ × PointVector n)} (hΩ : IsOpen Ω)
    (hsub : ∀ e : PointVector n, ‖e‖ = 1 → 0 ≤ e 0 → (b₀, (0 : ℝ), e) ∈ Ω) :
    ∃ (W : Set (SeamVector n)) (ε : ℝ), IsOpen W ∧ b₀ ∈ W ∧ 0 < ε ∧
      ∀ b ∈ W, ∀ ρ : ℝ, 0 ≤ ρ → ρ < ε → ∀ e : PointVector n, ‖e‖ = 1 → 0 ≤ e 0 →
        (b, ρ, e) ∈ Ω := by
  set K : Set (PointVector n) := Metric.sphere 0 1 ∩ {e | 0 ≤ e 0}
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_right
    (isClosed_Ici.preimage (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  have hsK : ({(b₀, (0 : ℝ))} : Set (SeamVector n × ℝ)) ×ˢ K ⊆
      (fun p : (SeamVector n × ℝ) × PointVector n => (p.1.1, p.1.2, p.2)) ⁻¹' Ω := by
    rintro ⟨p, e⟩ ⟨rfl, he1, he0⟩
    exact hsub e (by simpa using he1) he0
  obtain ⟨U, V, hU, -, hbU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK
    (hΩ.preimage (by fun_prop)) hsK
  obtain ⟨W, I, hW, hI, hbW, h0I, hWI⟩ := isOpen_prod_iff.1 hU b₀ 0 (hbU rfl)
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI 0 h0I
  refine ⟨W, ε, hW, hbW, hε, fun b hb ρ hρ hρε e he1 he0 =>
    hUV (show ((b, ρ), e) ∈ U ×ˢ V from ⟨hWI ⟨hb, hεI ?_⟩, hKV ⟨by simpa using he1, he0⟩⟩)⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ]

/-- A map which keeps the hyperplane keeps its vectors. -/
theorem fderiv_apply_zero {Φ : PointVector n → PointVector n} {O : Set (PointVector n)}
    (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O) (hΦ0 : ∀ z ∈ O, z 0 = 0 → Φ z 0 = 0)
    {z : PointVector n} (hz : z ∈ O) (hz0 : z 0 = 0) {v : PointVector n} (hv : v 0 = 0) :
    fderiv ℝ Φ z v 0 = 0 := by
  have hl : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h := (((hΦ.contDiffAt (hO.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
  have hp := (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) h
  refine hp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [(hO.preimage (by fun_prop : Continuous fun s : ℝ => z + s • v)).mem_nhds
    (by simpa using hz)] with s hs
  simpa using hΦ0 _ hs (by simp [hz0, hv])

/-- **The polar form in other coordinates.** -/
theorem exists_polarForm_comp {T : Set (PointVector n)}
    {K : PointVector n × PointVector n →
      (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {S : Set (PolarArgument n (SeamVector n))}
    (hS : ∀ q ∈ polarFamilyDomain n univ, seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2) ∈ T →
      seamInclusion q.1 ∈ T → q ∈ S)
    (hA : ContDiffOn ℝ ∞ A S)
    (heq : ∀ q ∈ S, 0 < q.2.1 →
      (K (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2), seamInclusion q.1)
        ).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap seamInclusion) =
        (q.2.1 ^ n)⁻¹ • A q)
    {Φ : PointVector n → PointVector n} {O : Set (PointVector n)} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O) {b₀ : SeamVector n} (hb₀ : seamInclusion b₀ ∈ O)
    (hΦi : Injective (fderiv ℝ Φ (seamInclusion b₀)))
    (hΦT : ∀ z ∈ O, 0 ≤ z 0 → Φ z ∈ T ∧ 0 ≤ Φ z 0) (hΦ0 : ∀ z ∈ O, z 0 = 0 → Φ z 0 = 0) :
    ∃ (W : Set (SeamVector n)) (ε : ℝ)
      (A' : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ),
      IsOpen W ∧ b₀ ∈ W ∧ 0 < ε ∧
      ContDiffOn ℝ ∞ A' {q | q ∈ polarFamilyDomain n W ∧ q.2.1 < ε} ∧
      (∀ q ∈ polarFamilyDomain n W, q.2.1 < ε →
        seamInclusion q.1 ∈ O ∧ seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2) ∈ O) ∧
      (∀ q ∈ polarFamilyDomain n W, q.2.1 < ε → 0 < q.2.1 →
        ((K (Φ (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2)), Φ (seamInclusion q.1))
          ).compContinuousLinearMap
            ((fderiv ℝ Φ (seamInclusion q.1 + q.2.1 • (‖q.2.2‖⁻¹ • q.2.2))).prodMap
              ((fderiv ℝ Φ (seamInclusion q.1)).comp seamInclusion))) =
          (q.2.1 ^ n)⁻¹ • A' q) ∧
      ((∀ q ∈ S, q.2.1 = 0 → ∀ w, A q w = A q fun i => ((w i).1 - seamInclusion (w i).2, 0)) →
        ∀ q ∈ polarFamilyDomain n W, q.2.1 < ε → q.2.1 = 0 →
          ∀ w, A' q w = A' q fun i => ((w i).1 - seamInclusion (w i).2, 0)) := by
  obtain ⟨H, V, hH, hV, hbV, hHeq, hH0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : PointVector n × PointVector n => Φ p.2) (a := seamInclusion b₀)
    (eventually_of_mem ((hO.preimage continuous_snd).mem_nhds hb₀) fun p hp =>
      (hΦ.contDiffAt (hO.mem_nhds hp)).comp p contDiffAt_snd)
  let X := SeamVector n × ℝ × PointVector n
  let D : X → PointVector n := fun p => H (seamInclusion p.1, p.2.1, p.2.2)
  have hD : ContDiff ℝ ∞ D := hH.comp
    ((seamInclusion.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  let P : X → PointVector n := fun p => seamInclusion p.1 + p.2.1 • p.2.2
  have hP : ContDiff ℝ ∞ P := (seamInclusion.contDiff.comp contDiff_fst).add
    ((contDiff_fst.comp contDiff_snd).smul (contDiff_snd.comp contDiff_snd))
  have hι : ContDiff ℝ ∞ fun p : X => seamInclusion p.1 := seamInclusion.contDiff.comp contDiff_fst
  obtain ⟨W, ε, hW, hbW, hε, hgood⟩ := exists_radius_of_hemisphere (b₀ := b₀)
    (Ω := {p : X | (seamInclusion p.1 ∈ O ∧ P p ∈ O) ∧
      ((seamInclusion p.1, seamInclusion p.1) ∈ V ∧ (seamInclusion p.1, P p) ∈ V) ∧ D p ≠ 0})
    (((hO.preimage hι.continuous).inter (hO.preimage hP.continuous)).inter
      (((hV.preimage (hι.continuous.prodMk hι.continuous)).inter
        (hV.preimage (hι.continuous.prodMk hP.continuous))).inter
        (isOpen_ne.preimage hD.continuous)))
    fun e he _ => by
      refine ⟨⟨hb₀, ?_⟩, ⟨hbV, ?_⟩, ?_⟩
      · simpa [P] using hb₀
      · simpa [P] using hbV
      · show H (seamInclusion b₀, 0, e) ≠ 0
        rw [hH0 _ e hbV]
        refine (map_ne_zero_iff _ hΦi).2 fun h => ?_
        simp [h] at he
  let pol : PolarArgument n (SeamVector n) → X := fun q => (q.1, q.2.1, ‖q.2.2‖⁻¹ • q.2.2)
  set dom := {q : PolarArgument n (SeamVector n) | q ∈ polarFamilyDomain n W ∧ q.2.1 < ε}
  have hdom : ∀ q ∈ dom, (seamInclusion q.1 ∈ O ∧ P (pol q) ∈ O) ∧
      ((seamInclusion q.1, seamInclusion q.1) ∈ V ∧ (seamInclusion q.1, P (pol q)) ∈ V) ∧
      D (pol q) ≠ 0 ∧ q.2.1 • D (pol q) = Φ (P (pol q)) - Φ (seamInclusion q.1) := fun q hq => by
    obtain ⟨⟨hqW, hρ, hθ, hθ0⟩, hρε⟩ := hq
    obtain ⟨h1, h2, h3⟩ := hgood q.1 hqW q.2.1 hρ hρε (‖q.2.2‖⁻¹ • q.2.2)
      (norm_smul_inv_norm hθ) (by simpa using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hθ0)
    exact ⟨h1, h2, h3, hHeq _ _ _ h2.1 h2.2⟩
  have hpol : ContDiffOn ℝ ∞ pol dom :=
    contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((((contDiff_snd.comp contDiff_snd).contDiffOn.norm ℝ fun q hq => hq.1.2.2.1).inv
        fun q hq => norm_ne_zero_iff.2 hq.1.2.2.1).smul
          (contDiff_snd.comp contDiff_snd).contDiffOn))
  -- the polar coordinates of the moved pair
  let moved : PolarArgument n (SeamVector n) → PolarArgument n (SeamVector n) := fun q =>
    (horizontal (Φ (seamInclusion q.1)), q.2.1 * ‖D (pol q)‖, D (pol q))
  have hboundary : ∀ q ∈ dom, seamInclusion (horizontal (Φ (seamInclusion q.1))) =
      Φ (seamInclusion q.1) := fun q hq =>
    seamInclusion_horizontal (hΦ0 _ (hdom q hq).1.1 (seamInclusion_zero _))
  have hpoint : ∀ q ∈ dom, seamInclusion (moved q).1 +
      (moved q).2.1 • (‖(moved q).2.2‖⁻¹ • (moved q).2.2) = Φ (P (pol q)) := fun q hq => by
    simp only [moved]
    rw [hboundary q hq, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hdom q hq).2.2.1), mul_one, (hdom q hq).2.2.2,
      add_sub_cancel]
  have hheight : ∀ q ∈ dom, 0 ≤ (‖q.2.2‖⁻¹ • q.2.2) 0 := fun q hq => by
    simpa using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hq.1.2.2.2
  have hD0 : ∀ q ∈ dom, 0 ≤ D (pol q) 0 := fun q hq => by
    rcases (show 0 ≤ q.2.1 from hq.1.2.1).eq_or_lt with h0 | h0
    · -- at radius zero it is a limit of such vectors
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ D (q.1, s, ‖q.2.2‖⁻¹ • q.2.2) 0 := by
        filter_upwards [Ioo_mem_nhdsGT hε] with s hs
        obtain ⟨h1, h2, -⟩ := hgood q.1 hq.1.1 s hs.1.le hs.2 (‖q.2.2‖⁻¹ • q.2.2)
          (norm_smul_inv_norm hq.1.2.2.1) (hheight q hq)
        have h3 := congrArg (fun v : PointVector n => v 0) (hHeq _ _ _ h2.1 h2.2)
        have h4 := (hΦT _ h1.2 (by simpa [P] using mul_nonneg hs.1.le (hheight q hq))).2
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
          hΦ0 _ h1.1 (seamInclusion_zero _), sub_zero] at h3
        exact nonneg_of_mul_nonneg_right (h3.symm ▸ h4) hs.1
      refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_ hev
      have hc : Continuous fun s : ℝ => D (q.1, s, ‖q.2.2‖⁻¹ • q.2.2) 0 :=
        ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.comp (hD.continuous.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
      simpa [pol, ← h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · have h3 := congrArg (fun v : PointVector n => v 0) (hdom q hq).2.2.2
      have h4 := (hΦT _ (hdom q hq).1.2 (by simpa [P, pol] using mul_nonneg h0.le (hheight q hq))).2
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
        hΦ0 _ (hdom q hq).1.1 (seamInclusion_zero _), sub_zero] at h3
      exact nonneg_of_mul_nonneg_right (h3.symm ▸ h4) h0
  have hmoved : MapsTo moved dom S := fun q hq => by
    refine hS _ ⟨mem_univ _, mul_nonneg hq.1.2.1 (norm_nonneg _), (hdom q hq).2.2.1, hD0 q hq⟩ ?_ ?_
    · rw [hpoint q hq]
      exact (hΦT _ (hdom q hq).1.2 (by
        simpa [P, pol] using mul_nonneg hq.1.2.1 (hheight q hq))).1
    · rw [show (moved q).1 = horizontal (Φ (seamInclusion q.1)) from rfl, hboundary q hq]
      exact (hΦT _ (hdom q hq).1.1 (le_of_eq (seamInclusion_zero _).symm)).1
  let vel : PolarArgument n (SeamVector n) →
      PointVector n × SeamVector n →L[ℝ] PointVector n × SeamVector n := fun q =>
    (fderiv ℝ Φ (P (pol q))).prodMap
      (horizontal.comp ((fderiv ℝ Φ (seamInclusion q.1)).comp seamInclusion))
  refine ⟨W, ε, fun q => (‖D (pol q)‖ ^ n)⁻¹ • (A (moved q)).compContinuousLinearMap (vel q),
    hW, hbW, hε, ?_, fun q hq hε' => (hdom q ⟨hq, hε'⟩).1, fun q hq hε' hpos => ?_,
    fun hdiff q hq hε' h0 w => ?_⟩
  · have hDd : ContDiffOn ℝ ∞ (fun q => D (pol q)) dom := hD.comp_contDiffOn hpol
    have hn : ContDiffOn ℝ ∞ (fun q => ‖D (pol q)‖) dom :=
      hDd.norm ℝ fun q hq => (hdom q hq).2.2.1
    have hΦι : ContDiffOn ℝ ∞ (fun q : PolarArgument n (SeamVector n) => Φ (seamInclusion q.1))
        dom := hΦ.comp (seamInclusion.contDiff.comp contDiff_fst).contDiffOn
      fun q hq => (hdom q hq).1.1
    have hd1 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ Φ (P (pol q))) dom :=
      (hΦ.fderiv_of_isOpen hO le_rfl).comp (hP.comp_contDiffOn hpol) fun q hq => (hdom q hq).1.2
    have hd2 : ContDiffOn ℝ ∞
        (fun q : PolarArgument n (SeamVector n) => fderiv ℝ Φ (seamInclusion q.1)) dom :=
      (hΦ.fderiv_of_isOpen hO le_rfl).comp (seamInclusion.contDiff.comp contDiff_fst).contDiffOn
        fun q hq => (hdom q hq).1.1
    have hvel : ContDiffOn ℝ ∞ vel dom := contDiffOn_clm_apply.2 fun w =>
      (hd1.clm_apply contDiffOn_const).prodMk
        (horizontal.contDiff.comp_contDiffOn (hd2.clm_apply contDiffOn_const))
    exact ((hn.pow n).inv fun q hq => pow_ne_zero n (norm_ne_zero_iff.2 (hdom q hq).2.2.1)).smul
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hA.comp ((horizontal.contDiff.comp_contDiffOn hΦι).prodMk
          (((contDiff_fst.comp contDiff_snd).contDiffOn.mul hn).prodMk hDd)) hmoved).prodMk hvel))
  · have hq' : q ∈ dom := ⟨hq, hε'⟩
    have hne := norm_ne_zero_iff.2 (hdom q hq').2.2.1
    have hpos' : 0 < (moved q).2.1 := mul_pos hpos (by positivity)
    have h := heq _ (hmoved hq') hpos'
    rw [hpoint q hq', show (moved q).1 = horizontal (Φ (seamInclusion q.1)) from rfl,
      hboundary q hq'] at h
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h2 := DFunLike.congr_fun h (vel q ∘ v)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, moved, mul_pow] at h2 ⊢
    rw [mul_inv] at h2
    rw [← mul_assoc, ← h2]
    refine congrArg (K _) (funext fun i => Prod.ext rfl ?_)
    show fderiv ℝ Φ (seamInclusion q.1) (seamInclusion (v i).2) =
      seamInclusion (horizontal (fderiv ℝ Φ (seamInclusion q.1) (seamInclusion (v i).2)))
    exact (seamInclusion_horizontal (fderiv_apply_zero hO hΦ hΦ0 (hdom q hq').1.1
      (seamInclusion_zero _) (seamInclusion_zero _))).symm
  · have hq' : q ∈ dom := ⟨hq, hε'⟩
    have hP : P (pol q) = seamInclusion q.1 := by simp [P, pol, h0]
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ ?_
    rw [hdiff _ (hmoved hq') (by simp [moved, h0]) (vel q ∘ w),
      hdiff _ (hmoved hq') (by simp [moved, h0]) (vel q ∘ fun i => _)]
    refine congrArg (A (moved q)) (funext fun i => Prod.ext ?_ rfl)
    simp only [comp_apply, vel, ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd, hP,
      ContinuousLinearMap.comp_apply, map_zero, sub_zero, map_sub]
    rw [seamInclusion_horizontal (fderiv_apply_zero hO hΦ hΦ0 (hdom q hq').1.1
      (seamInclusion_zero _) (seamInclusion_zero _))]

end QuantisationTheory.BVBFV

end
