/-
The radial flow on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscBound

/-!
# The radial flow on normal discs

Along the radial vector field the points of a normal disc flow to its centre, and their way is
bounded by the distance. So the normal discs are compact.

## Main results

* `SeibergWitten.VortexSurface.abs_fst_sub_foot_le`: the way to the centre.
* `SeibergWitten.VortexSurface.isCompact_disc`: the union of the discs over a compact set.
-/

open AngularForm Manifold Module MonopoleFloer FurtherProofs.InstantonKnot Set Filter
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- If `r' = -r` and `|τ'| ≤ C r`, then `τ` moves by at most `C` times the decrease of `r`. -/
private theorem eventually_lt_and_le {r τ : ℝ → ℝ} {C : ℝ} (h0 : 0 < r 0)
    (hr : ∀ᶠ s in 𝓝 0, HasDerivAt r (-r s) s)
    (hτ : ∀ᶠ s in 𝓝 0, ∃ τ', HasDerivAt τ τ' s ∧ |τ'| ≤ C * r s) :
    ∀ᶠ s in 𝓝[>] 0, r s < r 0 ∧ |τ s - τ 0| ≤ C * (r 0 - r s) := by
  have hp : ∀ᶠ s in 𝓝 0, 0 < r s := hr.self_of_nhds.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hr.and (hτ.and hp))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  have h1 (x : ℝ) (hx : x ∈ Icc 0 s) : dist x 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hs.2
  have h2 : ContinuousOn r (Icc 0 s) := fun x hx => (h (h1 x hx)).1.continuousAt.continuousWithinAt
  have h3 : ContinuousOn τ (Icc 0 s) := fun x hx => by
    obtain ⟨τ', h4, -⟩ := (h (h1 x hx)).2.1
    exact h4.continuousAt.continuousWithinAt
  have h0s : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.1.le⟩
  have hss : s ∈ Icc 0 s := ⟨hs.1.le, le_rfl⟩
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc 0 s) h2 (fun x hx => ?_) h0s hss hs.1, ?_⟩
  · have hx' := h (h1 x (interior_subset hx))
    rw [hx'.1.deriv]
    exact neg_neg_of_pos hx'.2.2
  · have h5 (a : ℝ) (ha : |a| = 1) : a * (τ s - τ 0) ≤ C * (r 0 - r s) := by
      have h6 : AntitoneOn (fun x => C * r x + a * τ x) (Icc 0 s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
          ((h2.const_mul C).add (h3.const_mul a)) (fun x hx => ?_) fun x hx => ?_
        · obtain ⟨h7, ⟨τ', h8, h9⟩, -⟩ := h (h1 x (interior_subset hx))
          exact ((h7.const_mul C).add (h8.const_mul a)).differentiableAt.differentiableWithinAt
        · obtain ⟨h7, ⟨τ', h8, h9⟩, -⟩ := h (h1 x (interior_subset hx))
          have h11 : deriv (fun x => C * r x + a * τ x) x = C * -r x + a * τ' :=
            ((h7.const_mul C).add (h8.const_mul a)).deriv
          rw [h11]
          have h10 : a * τ' ≤ |τ'| := (le_abs_self _).trans_eq (by rw [abs_mul, ha, one_mul])
          linarith
      have h7 := h6 h0s hss hs.1.le
      simp only at h7
      linarith
    exact abs_le.2 ⟨by linarith [h5 (-1) (by simp)], by linarith [h5 1 (by simp)]⟩

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The derivative of a function along an integral curve. -/
private theorem hasDerivAt_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : (p : M) → TangentSpace I p} {γ : ℝ → M} {w : M → V} {t : ℝ}
    (hw : MDifferentiableAt I 𝓘(ℝ, V) w (γ t))
    (ht : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) :
    HasDerivAt (fun s => w (γ s)) (mvfderiv I w (γ t) (X (γ t))) t := by
  have h : HasFDerivAt (w ∘ γ) ((mvfderiv I w (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hw.hasMFDerivAt.comp t ht)
  have h1 := h.hasDerivAt
  have h2 : HasDerivAt (w ∘ γ) (mvfderiv I w (γ t) (X (γ t))) t := by simpa using h1
  exact h2

/-- A short curve along `-X`, where `X` is a field with `X |σ| = |σ|` and `X τ = O(|σ|)` that is
tangent to the fibres of `F`. -/
theorem exists_mem_nhds_of_radial {X : (p : M) → TangentSpace I p} {p : M}
    (hX : ContMDiffAt I I.tangent 1 (fun p => (⟨p, X p⟩ : TangentBundle I M)) p) {σ : M → W}
    {τ : M → ℝ} {F : M → M} {C : ℝ} (h0 : σ p ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, W) σ q ∧ MDifferentiableAt I 𝓘(ℝ) τ q ∧
      MDifferentiableAt I I F q ∧ mfderiv I I F q (X q) = 0 ∧
        ⟪σ q, mvfderiv I σ q (X q)⟫ = -‖σ q‖ ^ 2 ∧ |mvfderiv I τ q (X q)| ≤ C * ‖σ q‖) :
    ∃ᶠ q in 𝓝 p, F q = F p ∧ ‖σ q‖ < ‖σ p‖ ∧ |τ q - τ p| ≤ C * (‖σ p‖ - ‖σ q‖) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0) hX
  have hc : ContinuousAt γ 0 := hγ.self_of_nhds.continuousAt
  have h1 := hγ.and (hc.eventually h)
  have h2 : ∀ᶠ s in 𝓝 0, HasDerivAt (fun s => ‖σ (γ s)‖) (-‖σ (γ s)‖) s := by
    have hn : ∀ᶠ s in 𝓝 0, σ (γ s) ≠ 0 :=
      (h.self_of_nhds.1.continuousAt.comp hc).eventually_ne h0
    filter_upwards [h1, hn] with s hs hs0
    have h5 := ((hasDerivAt_comp hs.2.1 hs.1).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hs0)))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h5
    refine h5.congr_deriv ?_
    rw [hs.2.2.2.2.2.1]
    have h6 := norm_ne_zero_iff.2 hs0
    field_simp
  have h3 : ∀ᶠ s in 𝓝 0, ∃ τ', HasDerivAt (fun s => τ (γ s)) τ' s ∧ |τ'| ≤ C * ‖σ (γ s)‖ := by
    filter_upwards [h1] with s hs
    exact ⟨_, hasDerivAt_comp hs.2.2.1 hs.1, hs.2.2.2.2.2.2⟩
  have h4 : F ∘ γ =ᶠ[𝓝 0] fun _ => F (γ 0) := by
    refine isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (I := I)
      (v := fun _ => 0) ?_ ?_ ?_ rfl
    · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)) _
    · filter_upwards [h1] with s hs
      refine (hs.2.2.2.1.hasMFDerivAt.comp s hs.1).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun (a : ℝ) => ?_
      have h6 := (mfderiv I I F (γ s)).map_smul a (X (γ s))
      rw [hs.2.2.2.2.1] at h6
      exact h6
    · refine Eventually.of_forall fun s => (hasMFDerivAt_const (F (γ 0)) s).congr_mfderiv ?_
      exact ContinuousLinearMap.ext fun (a : ℝ) =>
        (smul_zero (A := TangentSpace I (F (γ 0))) a).symm
  have h5 := (eventually_lt_and_le (r := fun s => ‖σ (γ s)‖) (τ := fun s => τ (γ s))
    (norm_pos_iff.2 h0) h2 h3).and (h4.filter_mono nhdsWithin_le_nhds)
  refine (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently
    (h5.frequently.mono fun s hs => ⟨hs.2, hs.1⟩)

end Manifold

/-- The projection is orthogonal. -/
theorem inner_alphaMap (v n : Fin 3 → ℝ) (a b : ℍ[ℝ]) :
    ⟪alphaMap v n a, b⟫ = ⟪a, alphaMap v n b⟫ := by
  have h1 : ⟪imQ v * a * imQ n, b⟫ = ⟪a, imQ v * b * imQ n⟫ := by
    rw [inner_mul_imQ]
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [alphaMap_apply, alphaMap_apply, alphaPart, alphaPart, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, h1]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Smooth components give smooth vector fields. -/
theorem contMDiffAt_tangentVector (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {X : ℝ × Y → ℍ[ℝ]} {p : ℝ × Y} (hX : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ X p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞ (fun p : ℝ × Y =>
      (⟨p, tangentVector e p (X p)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y))) p := by
  have h1 (k : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p => ⟪unit k, X p⟫) p :=
    (innerSL ℝ (unit k)).contDiff.contMDiff.contMDiffAt.comp p hX
  simp only [tangentVector_eq_sum]
  refine ContMDiffAt.sum_section fun k _ => (h1 k).smul_section
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_product he) k p)


variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)
include hσ hσm hn1 hv1 hd hC

/-- The radial field is tangent to the discs, and along it the derivative of `|σ|` is `|σ|`. -/
theorem apply_discField {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d) (hf : foot p ∈ regularSet e σ) :
    R p.1 p.2 (discField he u v σ R p) = 0 ∧
      ⟪σ p.1 p.2, pathDeriv e σ p.1 p.2 (discField he u v σ R p)⟫ = ‖σ p.1 p.2‖ ^ 2 := by
  have h1 := discMap_discField hσ hd hp (hC p hp) hn1 hv1 hσm hf
  rw [discMap_apply] at h1
  have h3 : alphaPart (v p.1 p.2) (direction he u p.2)
    (pathDeriv e σ p.1 p.2 (discField he u v σ R p)) = σ p.1 p.2 := congrArg WithLp.snd h1
  refine ⟨congrArg WithLp.fst h1, ?_⟩
  have h5 : alphaMap (v p.1 p.2) (direction he u p.2) (σ p.1 p.2) = σ p.1 p.2 :=
    (isProj_alphaMap (hv1 p.1 p.2) (hn1 p.2)).map_id _ (hσm p.1 p.2)
  conv_lhs => rw [← h5]
  rw [inner_alphaMap, alphaMap_apply, h3, real_inner_self_eq_norm_sq]

include hn hv hC0

/-- A point of a normal disc that is nearer to its centre. -/
theorem frequently_foot_eq {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d) (hf : foot p ∈ regularSet e σ)
    (h0 : σ p.1 p.2 ≠ 0) : ∃ᶠ q in 𝓝 p, foot q = foot p ∧ ‖σ q.1 q.2‖ < ‖σ p.1 p.2‖ ∧
      |q.1 - p.1| ≤ C * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖) := by
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  have hX := (contMDiffAt_discField hσ hn hv hd hp (hC p hp)).neg
  refine exists_mem_nhds_of_radial (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (σ := fun p : ℝ × Y => σ p.1 p.2)
    (τ := Prod.fst) (F := foot) ((contMDiffAt_tangentVector he hX).of_le (by simp)) h0 ?_
  filter_upwards [hU.mem_nhds hp, (hd.contMDiffOn.continuousOn.continuousAt (hU.mem_nhds hp)
    ).eventually_mem ((isOpen_regularSet (he := he) hσ).mem_nhds hf)] with q hq hq'
  obtain ⟨h2, h3⟩ := apply_discField hσ hσm hn1 hv1 hd hC hq hq'
  refine ⟨hσ.mdifferentiable (by simp) q, mdifferentiableAt_fst,
    (hd.contMDiffOn.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp), ?_, ?_, ?_⟩
  · rw [hd.mfderiv_apply q hq]
    show tangentVector e (foot q) (R q.1 q.2 (-discField he u v σ R q)) = 0
    rw [map_neg, h2, neg_zero]
    refine Prod.ext rfl ?_
    show (0 : ℝ) • e 0 (foot q).2 + (0 : ℝ) • e 1 (foot q).2 + (0 : ℝ) • e 2 (foot q).2 = 0
    simp
  · have h4 : pathDeriv e σ q.1 q.2 (-discField he u v σ R q) =
        mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => σ p.1 p.2) q
          (tangentVector e q (-discField he u v σ R q)) :=
      pathDeriv_eq_mfderiv_apply (hσ.mdifferentiable (by simp) q) _
    refine (congrArg (fun w => ⟪σ q.1 q.2, w⟫) h4.symm).trans ?_
    rw [← derivMap_apply, map_neg, inner_neg_right, derivMap_apply, h3]
  · have h4 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.fst : ℝ × Y → ℝ) q
        (tangentVector e q (-discField he u v σ R q)) = (-discField he u v σ R q).re := by
      unfold mvfderiv
      rw [mfderiv_fst]
      rfl
    refine (congrArg abs h4).trans_le ?_
    rw [← (inner_unit_left _).1, ← unitBasis_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [unitBasis.norm_eq_one, one_mul, norm_neg]
    exact norm_discField_le (hC q hq) hC0

/-- **The way to the centre** of a normal disc is bounded by the distance. -/
theorem abs_fst_sub_foot_le [T2Space Y] [CompactSpace Y] {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
    (hf : foot p ∈ regularSet e σ) : |p.1 - (foot p).1| ≤ C * ‖σ p.1 p.2‖ := by
  have hc : Continuous fun q : ℝ × Y => ‖σ q.1 q.2‖ := hσ.continuous.norm
  let T : Set (ℝ × Y) := {q | ‖σ q.1 q.2‖ ≤ ‖σ p.1 p.2‖}
  have hT : IsClosed T := isClosed_le hc continuous_const
  have hTd (q : ℝ × Y) (hq : q ∈ T) : ‖σ q.1 q.2‖ < d := lt_of_le_of_lt hq hp
  let S : Set (ℝ × Y) := (T ∩ foot ⁻¹' {foot p}) ∩
    {q | |q.1 - p.1| ≤ C * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖)}
  have hS : IsClosed S := by
    refine IsClosed.inter ((hd.contMDiffOn.continuousOn.mono hTd).preimage_isClosed_of_isClosed hT
      isClosed_singleton) (isClosed_le ?_ ?_)
    · exact (continuous_fst.sub continuous_const).abs
    · exact continuous_const.mul (continuous_const.sub hc)
  have hle (q : ℝ × Y) : C * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖) ≤ C * ‖σ p.1 p.2‖ :=
    mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (σ q.1 q.2)]) hC0
  have hSc : IsCompact S := by
    refine (isCompact_Icc (a := p.1 - C * ‖σ p.1 p.2‖) (b := p.1 + C * ‖σ p.1 p.2‖)).prod
      (isCompact_univ (X := Y)) |>.of_isClosed_subset hS fun q hq => ⟨?_, mem_univ _⟩
    have h1 := abs_le.1 ((show |q.1 - p.1| ≤ _ from hq.2).trans (hle q))
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨q, hq, hm⟩ := hSc.exists_isMinOn
    ⟨p, ⟨le_refl ‖σ p.1 p.2‖, rfl⟩, by simp⟩ hc.continuousOn
  have hq1 : foot q = foot p := hq.1.2
  have hq2 : |q.1 - p.1| ≤ C * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖) := hq.2
  have h0 : σ q.1 q.2 = 0 := by
    by_contra h0
    obtain ⟨x, hx1, hx2, hx3⟩ := (frequently_foot_eq hσ hσm hn hn1 hv hv1 hd hC0 hC (hTd q hq.1.1)
      (hq1 ▸ hf) h0).exists
    refine (hm ⟨⟨hx2.le.trans hq.1.1, hx1.trans hq1⟩, ?_⟩ : ‖σ q.1 q.2‖ ≤ ‖σ x.1 x.2‖).not_gt hx2
    show |x.1 - p.1| ≤ C * (‖σ p.1 p.2‖ - ‖σ x.1 x.2‖)
    calc |x.1 - p.1| = |(x.1 - q.1) + (q.1 - p.1)| := by congr 1; ring
      _ ≤ C * (‖σ q.1 q.2‖ - ‖σ x.1 x.2‖) + C * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖) :=
        (abs_add_le _ _).trans (add_le_add hx3 hq2)
      _ = _ := by ring
  rw [hd.eq_self q h0] at hq1
  rw [← hq1, abs_sub_comm]
  exact hq2.trans (hle q)

/-- **Normal discs are compact**, and so are their unions over compact sets. -/
theorem isCompact_disc [T2Space Y] [CompactSpace Y] {K : Set (ℝ × Y)} (hK : IsCompact K)
    (hKr : K ⊆ regularSet e σ) {r : ℝ} (hr : r < d) :
    IsCompact {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ r ∧ foot p ∈ K} := by
  have hc : Continuous fun q : ℝ × Y => ‖σ q.1 q.2‖ := hσ.continuous.norm
  have hT : IsClosed {q : ℝ × Y | ‖σ q.1 q.2‖ ≤ r} := isClosed_le hc continuous_const
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (continuous_fst (X := ℝ) (Y := Y)).continuousOn
  refine (isCompact_Icc (a := -(D + C * d)) (b := D + C * d)).prod
    (isCompact_univ (X := Y)) |>.of_isClosed_subset ((hd.contMDiffOn.continuousOn.mono fun q hq =>
      lt_of_le_of_lt hq hr).preimage_isClosed_of_isClosed hT hK.isClosed) fun q hq =>
        ⟨abs_le.1 ?_, mem_univ _⟩
  have hq1 : ‖σ q.1 q.2‖ < d := lt_of_le_of_lt hq.1 hr
  calc |q.1| = |(q.1 - (foot q).1) + (foot q).1| := by congr 1; ring
    _ ≤ C * ‖σ q.1 q.2‖ + D := (abs_add_le _ _).trans (add_le_add
      (abs_fst_sub_foot_le hσ hσm hn hn1 hv hv1 hd hC0 hC hq1 (hKr hq.2)) (hD _ hq.2))
    _ ≤ D + C * d := by linarith [mul_le_mul_of_nonneg_left hq1.le hC0]

end SeibergWitten.VortexSurface
