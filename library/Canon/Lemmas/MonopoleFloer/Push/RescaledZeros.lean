/-
Monopoles near a non-degenerate critical point on the boundary, on the scale of their spinors.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Push.BoundaryKernel
import Canon.Lemmas.MonopoleFloer.Push.PairLimits
import Canon.Lemmas.MonopoleFloer.Push.RescaledEquation
import Canon.Lemmas.MonopoleFloer.Reducible.GenericIrreducible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue

/-!
# Rescaled monopoles

Let `(a, 0, φ)` be a non-degenerate critical point on the boundary of the blow-up, and let the
profile `k` have minus its eigenvalue as the value at `s`, where its derivative is not zero.  For
every small scale `t` there is exactly one pair `y` in a global gauge near `(0, √s φ)` such that
`(a, 0) + t y` is a zero of the gradient with the radial term of `k` on the scale `t`.

## Main definition and result

* `MonopoleFloer.IsRescaledZero`: these pairs, in the global gauge of a spinor.
* `MonopoleFloer.exists_isRescaledZero`: they exist, are regular and unique.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The pair `(a, 0) + t y` is a zero of the gradient with a radial term of the profile `k` on the
scale `t`, and `y` is in the global gauge of `χ`. -/
structure IsRescaledZero (χ : Y → ℍ[ℝ]) (k : ℝ → ℝ) (a : Y → Fin 3 → ℝ) (t : ℝ) (y : Field Y) :
    Prop where
  smooth : IsSmoothField y
  fixed : fixingAdjoint he u χ y = 0
  equation : t⁻¹ • gradient he u q ((a, 0) + t • y) +
    (0, k (∫ z, ‖y.2 z‖ ^ 2 ∂frameVolume e) • y.2) = 0

variable {he u q} [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {a : Y → Fin 3 → ℝ} {φ χ : Y → ℍ[ℝ]}

include hu hu0

omit [T2Space Y] in
/-- The gauge fixing is nowhere orthogonal to the gauge orbit. -/
theorem eq_zero_of_fieldInner_fixingDirection {x : Field Y}
    (h0 : ∫ z, ⟪χ z, x.2 z⟫ ∂frameVolume e ≠ 0) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ f' : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' →
      fieldInner e (fixingDirection he u χ f) (orbitDirection he u x f') = 0) : f = 0 := by
  have hn := contMDiff_direction he u hu hu0
  set m := ∫ z, f z ∂frameVolume e
  have hm : m = 0 := by
    have h1 := h (fun _ => 1) contMDiff_const
    have h2 : fieldInner e (fixingDirection he u χ f) (orbitDirection he u x fun _ => 1) =
        m * ∫ z, ⟪χ z, x.2 z⟫ ∂frameVolume e := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have h3 : spinorSMul (direction he u z) Complex.I 0 = 0 := by simp [spinorSMul]
      simp [orbitDirection, fixingDirection, FrameHodge.frameDeriv_constant, h3,
        real_inner_smul_left,
        inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 _)) Complex.norm_I, m]
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_right h0
  have h1 : fixingDirection he u χ f = orbitDirection he u 0 f := by
    rw [fixingDirection, show ∫ z, f z ∂frameVolume e = 0 from hm, zero_smul, add_zero]
  refine eq_zero_of_fixingDirection (he := he) hu0 h0 hf (h1.trans (eq_zero_of_fieldInner_self he
    (isSmoothField_orbitDirection hf hn ⟨contMDiff_const, contMDiff_const⟩) (.trans
      (integral_congr_ae (ae_of_all _ fun z => ?_)) ((congrArg (fun v => fieldInner e v _)
        h1).symm.trans (h f hf)))))
  simp [orbitDirection, spinorSMul]

/-- The gradient is orthogonal to the gauge orbit, so the gauge fixing adds nothing to it. -/
theorem eq_zero_of_rescaled (hq : IsTame he u q) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    {t : ℝ} (ht : t ≠ 0) {y : Field Y} (hy : IsSmoothField y)
    (h0 : ∫ z, ⟪χ z, y.2 z⟫ ∂frameVolume e ≠ 0) {c : ℝ} {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : t⁻¹ • gradient he u q ((a, 0) + t • y) + fixingDirection he u χ f + (0, c • y.2) = 0) :
    f = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) + t • y) := isSmoothField_add_smul ⟨ha, contMDiff_const⟩ hy t
  set x := (a, 0) + t • y with hxy
  have hx2 : x.2 = t • y.2 := zero_add _
  have h1 : fixingDirection he u χ f =
      -(t⁻¹ • gradient he u q x + (c * t⁻¹) • spinorPart x) := by
    have h2 : (c * t⁻¹) • spinorPart x = (0, c • y.2) := by
      rw [spinorPart, hx2, Prod.smul_mk, smul_zero, smul_smul, mul_assoc, inv_mul_cancel₀ ht,
        mul_one]
    rw [h2, eq_neg_iff_add_eq_zero, ← h]
    abel
  have hg : IsSmoothField (gradient he u q x) :=
    isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) hx
  refine eq_zero_of_fieldInner_fixingDirection (he := he) (χ := χ) (x := x) hu hu0 ?_ hf
    fun f' hf' => ?_
  · simpa [hx2, real_inner_smul_right, integral_const_mul, ht] using h0
  · rw [h1, ← neg_one_smul ℝ, fieldInner_smul_left, fieldInner_add_left he
      (isSmoothField_smul hg _) (isSmoothField_smul (isSmoothField_apply isSmoothMap_spinorPart hx)
        _) (isSmoothField_orbitDirection hf' hn hx), fieldInner_smul_left, fieldInner_smul_left,
      fieldInner_gradient_orbitDirection hf' hu hu0 hq hx, fieldInner_spinorPart_orbitDirection]
    simp

omit [ConnectedSpace Y] in
/-- The connection of a critical point on the boundary is a reducible zero of the gradient. -/
theorem IsCriticalPoint.gradient_reducible (hq : IsTame he u q)
    (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) : gradient he u q (a, 0) = 0 := by
  have h1 : BlownUp.blowDown ⟨a, 0, φ⟩ = (a, 0) := Prod.ext rfl (zero_smul ℝ φ)
  exact h1 ▸ (isStationary_blowDown hu hu0 hq hc).gradient_eq_zero

section Scale

omit [ConnectedSpace Y] [T2Space Y] hu hu0

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}
  (hj : IsJetScale hT) {y : Field Y} (hy : IsSmoothField y) (m : ℕ)
include hj

/-- The pairs of sections that converge in some order converge in this Sobolev norm. -/
theorem tendsto_fieldNorm_of_embed {α : Type*} {l : Filter α}
    {z : α → FrameFields e.isFrame SpinorPair}
    (hz : Tendsto (fun t => hT.embed m (z t)) l (𝓝 (hT.embed m (pairSection e hy)))) :
    Tendsto (fun t => fieldNorm e.toFun m ((extendedSection.symm ⇑(z t)).2 - y)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_fieldNorm_symm_le e.isFrame m
  obtain ⟨C', hC'⟩ := hj.exists_jetNorm_le m
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hz).const_mul (|C| * C')
  refine squeeze_zero (fun t => Real.sqrt_nonneg _) (fun t => ?_) (by simpa using h1)
  have h2 : (extendedSection.symm ⇑(z t)).2 - y =
      (extendedSection.symm ⇑(z t - pairSection e hy)).2 := by
    rw [FrameFields.coe_sub, map_sub, symm_pairSection, Prod.snd_sub]
  rw [h2, ← map_sub, mul_assoc]
  exact (hC _ (z t - pairSection e hy).contMDiff).trans (mul_le_mul (le_abs_self C) (hC' _)
    (FarTopology.InstantonClosed.jetNorm_nonneg _ _) (abs_nonneg C))

/-- The Sobolev norms bound the distance of the sections of two pairs in every order. -/
theorem exists_norm_embed_pairSection_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ y' (hy' : IsSmoothField y'),
    ‖hT.embed m (pairSection e hy') - hT.embed m (pairSection e hy)‖ ≤
      C * fieldNorm e.toFun m (y' - y) := by
  obtain ⟨C, hC⟩ := hj.exists_norm_embed_le m
  obtain ⟨C', hC'⟩ := exists_jetNorm_extendedSection_le e.isFrame m
  refine ⟨|C| * |C'|, by positivity, fun y' hy' => ?_⟩
  have h1 := isSmoothField_sub hy' hy
  have h2 : pairSection e hy' - pairSection e hy = pairSection e h1 := FrameFields.ext' (by
    rw [FrameFields.coe_sub]
    refine (extendedSection.map_sub _ _).symm.trans ?_
    rw [Prod.mk_sub_mk, sub_zero]
    rfl)
  rw [← map_sub, h2, mul_assoc]
  exact (hC _).trans (mul_le_mul (le_abs_self C) ((hC' _ h1).trans (mul_le_mul_of_nonneg_right
    (le_abs_self C') (Real.sqrt_nonneg _))) (FarTopology.InstantonClosed.jetNorm_nonneg _ _)
      (abs_nonneg C))

end Scale

section Sections

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {k : ℝ → ℝ} {s : ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
  (hq : IsTame e.isFrame u q) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
  (hc : IsNondegenerate e.isFrame u q ⟨a, 0, φ⟩) (hs : 0 < s)
  (hks : k s = -rate e.isFrame u q ⟨a, 0, φ⟩) (ha : IsSmoothField ((a, 0) : Field Y))
  (hφs : IsSmoothField ((0, √s • φ) : Field Y))

include hu hu0 hc hs hks

omit [ConnectedSpace Y] in
/-- The equation holds at the scale zero. -/
private theorem add_rescaledMap_eq_zero : freeOperator hn (pairSection e hφs) +
    rescaledMap hn hq.isSmoothMap hφ k (pairSection e ha) 0 (pairSection e hφs) = 0 := by
  have hφ1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e.toFun = 1 := hc.1.1.2.2
  have h1 : fixedHessian e.isFrame u φ q (a, 0) (0, 0, √s • φ) =
      (0, 0, rate e.isFrame u q ⟨a, 0, φ⟩ • √s • φ) := by
    refine Prod.ext (funext fun y => ?_) ?_
    · simp [fixedHessian, fixingAdjoint, orbitAdjoint_zero, FrameHodge.frameDeriv_constant,
        real_inner_smul_right, real_inner_comm (φ _), inner_spinorSMul_I]
    · show fieldDerivative (gradient e.isFrame u q) ![(0, √s • φ)] (a, 0) +
        fixingDirection e.isFrame u φ 0 = _
      rw [fieldDerivative_reducible_spinor hu hu0 hq ha.1 hφs.2, fixingDirection_zero, add_zero,
        reducibleDirac_smul hu hu0 hq ha.1 hφ, hc.1.reducibleDirac_eq, smul_comm]
  have h2 : ‖spinorProjection e (pairSection e hφs)‖ ^ 2 = s := by
    rw [← real_inner_self_eq_norm_sq, inner_spinorProjection, symm_pairSection]
    simp [norm_smul, mul_pow, integral_const_mul, hφ1, Real.sq_sqrt hs.le]
  refine FrameFields.ext' ?_
  rw [rescaledMap, if_pos rfl, ← add_assoc, FrameFields.coe_add, coe_add_fixedTerm,
    symm_pairSection, symm_pairSection, h1, h2, hks, neg_neg, FrameFields.coe_smul,
    coe_spinorProjection, symm_pairSection, ← map_smul]
  simp

/-- The derivative at the scale zero is injective. -/
private theorem eq_zero_of_add_rescaledTerm (hks' : deriv k s ≠ 0)
    {v : FrameFields e.isFrame SpinorPair} (hv : freeOperator hn v +
      rescaledTerm hn hq.isSmoothMap hφ k (pairSection e ha) 0 (pairSection e hφs) v = 0) :
    v = 0 := by
  have hφ1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e.toFun = 1 := hc.1.1.2.2
  have hsφ : ∫ y, ‖(√s • φ) y‖ ^ 2 ∂frameVolume e.toFun = s := by
    simp [norm_smul, mul_pow, integral_const_mul, hφ1, Real.sq_sqrt hs.le]
  have h1 := congrArg DFunLike.coe hv
  have hv' := isSmoothExtended_symm v.contMDiff
  rw [coe_add_rescaledTerm, symm_pairSection, symm_pairSection, zero_smul, add_zero] at h1
  have h2 := (map_eq_zero_iff _ extendedSection.injective).1 (neg_eq_zero.1 h1)
  have h3 : radialDerivative e.toFun k (√s • φ) (extendedSection.symm ⇑v).2.2 =
      -rate e.isFrame u q ⟨a, 0, φ⟩ • (extendedSection.symm ⇑v).2.2 + (2 * s * deriv k s *
        ∫ y, ⟪φ y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume e.toFun) • φ := by
    rw [radialDerivative, hsφ, hks]
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, smul_smul]
    congr 2
    linear_combination (2 * deriv k s * ∫ y, ⟪φ y, (extendedSection.symm ⇑v).2.2 y⟫
      ∂frameVolume e.toFun) * Real.mul_self_sqrt hs.le
  obtain ⟨h4, h5, h6⟩ := hc.eq_zero_of_fixed hu hu0 hq (κ := 2 * s * deriv k s) (by positivity)
    hv'.1 hv'.2.1 hv'.2.2 (congrArg Prod.fst h2) (by
      rw [← h3]
      exact congrArg Prod.snd h2)
  exact FrameFields.ext' ((map_eq_zero_iff _ extendedSection.symm.injective).1
    (Prod.ext h4 (Prod.ext h5 h6)))

end Sections

/-- **Rescaled monopoles** near a non-degenerate critical point on the boundary. -/
theorem exists_isRescaledZero (hq : IsTame he u q) (hc : IsNondegenerate he u q ⟨a, 0, φ⟩)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {s : ℝ} (hs : 0 < s) (hks : k s = -rate he u q ⟨a, 0, φ⟩)
    (hks' : deriv k s ≠ 0) : ∃ y : ℝ → Field Y, (∀ t, IsSmoothField (y t)) ∧
      (∀ m, Tendsto (fun t => fieldNorm e m (y t - (0, √s • φ))) (𝓝 0) (𝓝 0)) ∧
      (∀ᶠ t in 𝓝[≠] 0, IsRescaledZero he u q φ k a t (y t) ∧ ∀ h, IsSmoothField h →
        fixingAdjoint he u φ h = 0 → fieldDerivative (gradient he u q) ![h] ((a, 0) + t • y t) +
          (0, radialDerivative e k (y t).2 h.2) = 0 → h = 0) ∧
      ∃ ε > 0, ∀ t, t ≠ 0 → |t| < ε → ∀ y', IsRescaledZero he u q φ k a t y' →
        fieldNorm e 2 (y' - (0, √s • φ)) < ε → y' = y t := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.1.2
  have ha : IsSmoothField ((a, 0) : Field Y) := ⟨hc.1.1.1.1, contMDiff_const⟩
  have hφs : IsSmoothField ((0, √s • φ) : Field Y) :=
    ⟨contMDiff_const, (√s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ⟩
  have hT : SolvableOperator (freeOperator (he := e.isFrame) hn) :=
    solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨z, hz, hz0, hz1⟩ := (isSmoothFamilyTerm_rescaledMap hn hφ k hu hu0 hq hT hk
    (pairSection e ha)).exists_zeros (hasSmoothCore_freeOperator hu hu0 hn hT)
      (add_rescaledMap_eq_zero hu hu0 hn hq hφ hc hs hks ha hφs)
      (hasDerivAt_rescaledMap hn hq.isSmoothMap hφ k hj hk 2 (pairSection e ha) 0 _)
      (fun v => eq_zero_of_add_rescaledTerm hu hu0 hn hq hφ hc hs hks ha hφs hks')
  have hy (t : ℝ) := isSmoothExtended_symm (z t).contMDiff
  have hlim (m : ℕ) := tendsto_fieldNorm_of_embed hj hφs m (hz m)
  have hpair : ∀ᶠ t in 𝓝 0,
      ∫ y, ⟪φ y, (extendedSection.symm ⇑(z t)).2.2 y⟫ ∂frameVolume e.toFun ≠ 0 := by
    have hφ1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e.toFun = 1 := hc.1.1.2.2
    have h1 := tendsto_integral_inner e.isFrame (fun t => (hy t).2) hφs (hlim 0) hφ
    refine h1.eventually_ne ?_
    simp [real_inner_smul_right, integral_const_mul, hφ1, (Real.sqrt_pos.2 hs).ne']
  have hg := hc.1.gradient_reducible hu hu0 hq
  refine ⟨fun t => (extendedSection.symm ⇑(z t)).2, fun t => (hy t).2, hlim, ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hz0, nhdsWithin_le_nhds hpair, self_mem_nhdsWithin]
      with t ⟨ht0, ht1⟩ htp ht
    refine ⟨?_, fun h hh hh0 hh1 => ?_⟩
    · have h1 := congrArg DFunLike.coe ht0
      rw [coe_add_rescaledMap _ _ _ _ ht, symm_pairSection, hg, sub_zero] at h1
      have h2 := (map_eq_zero_iff _ extendedSection.injective).1 (neg_eq_zero.1 h1)
      have h3 := congrArg Prod.snd h2
      have h4 := eq_zero_of_rescaled hu hu0 hq ha.1 ht (hy t).2 htp (hy t).1 h3
      simp only [h4, fixingDirection_zero, add_zero] at h3
      exact ⟨(hy t).2, congrArg Prod.fst h2, h3⟩
    · have h1 := ht1 (pairSection e hh) _
        (hasDerivAt_rescaledMap hn hq.isSmoothMap hφ k hj hk 2 _ t (z t) _) (FrameFields.ext' (by
          rw [coe_add_rescaledTerm, symm_pairSection, symm_pairSection, fixingDirection_zero,
            add_zero, hh0, hh1]
          simp))
      have h2 := symm_pairSection (e := e) hh
      rw [h1] at h2
      exact (congrArg Prod.snd h2).symm.trans (congrArg Prod.snd extendedSection.symm.map_zero)
  · obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hz1
    obtain ⟨C, hC0, hC⟩ := exists_norm_embed_pairSection_sub_le hj hφs 2
    refine ⟨min ε (ε / (C + 1)), lt_min hε (by positivity), fun t ht htε y' hy' hyε => ?_⟩
    have h3 : ‖hT.embed 2 (pairSection e hy'.smooth) - hT.embed 2 (pairSection e hφs)‖ < ε := by
      have h4 := (lt_div_iff₀ (by positivity)).1 (hyε.trans_le (min_le_right _ _))
      have h5 : 0 ≤ fieldNorm e.toFun 2 (y' - (0, √s • φ)) := Real.sqrt_nonneg _
      linarith [hC y' hy'.smooth]
    have h4 := h1 (y := (t, hT.embed 2 (pairSection e hy'.smooth))) (by
      rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
      exact max_lt (htε.trans_le (min_le_left _ _)) h3) _ rfl (FrameFields.ext' (by
        rw [coe_add_rescaledMap _ _ _ _ ht, symm_pairSection, symm_pairSection, hg, sub_zero,
          fixingDirection_zero, add_zero, hy'.fixed, hy'.equation]
        simp))
    have h5 := symm_pairSection (e := e) hy'.smooth
    rw [h4] at h5
    exact (congrArg Prod.snd h5).symm

end MonopoleFloer
