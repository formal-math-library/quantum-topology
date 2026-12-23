/-
Lines of triples near a reducible rest point.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearRest
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow
import Canon.Lemmas.MonopoleFloer.Limits.SmallTerms
import Canon.Lemmas.MonopoleFloer.Reducible.FixedEquation
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure
import Canon.Lemmas.SeibergWitten.Cylinder.LinearCurl
import Canon.Lemmas.SpectralFlow.RegularScale.Semilinear.Basic

/-!
# Lines near a reducible rest point

Where all critical points are nondegenerate, the linear part of the vector field at a reducible rest
point is symmetric, and its kernel consists of constants.  So a line near the rest point comes
exponentially near to it in order zero, up to the terms that the perturbation adds.  In the second
order the line is bounded by its norms in order zero near each time.

## Main results

* `SemilinearFlow.exists_norm_le_of_orthogonal`: lines orthogonal to the kernel.
* `MonopoleFloer.exists_norm_le_exp_near`: **lines near a reducible rest point**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice contMDiff_timeDeriv meanNorm_le_mul)
open FarTopology.InstantonClosed.Cylinder (IsSolution cut cut_apply exists_eigenBasis inner_cut
  inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (contMDiff_direction direction spinorSMul)
open SemilinearFlow (IsFormalAdjoint)
open FurtherProofs.MonopoleKnot

noncomputable section

/-- **Lines near a rest point** which are orthogonal to the kernel of the operator. -/
theorem SemilinearFlow.exists_norm_le_of_orthogonal {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) :
    ∃ C : ℝ, ∃ μ > 0, ∃ η > 0, ∀ f v : ℝ → H, Continuous f → Continuous v → IsSolution b lam f v →
      ∀ s t V σ : ℝ, 0 ≤ σ → (∀ τ ∈ Icc s t, ‖v τ‖ ≤ V ∧ ‖f τ‖ ≤ η * ‖v τ‖ + σ ∧
        ∀ k, lam k = 0 → ⟪b k, v τ⟫ = 0) → ∀ τ ∈ Icc s t,
        ‖v τ‖ ≤ C * (V * (Real.exp (-μ * (τ - s)) + Real.exp (-μ * (t - τ))) + σ) := by
  classical
  obtain ⟨F₁, hF₁⟩ := hfin 1
  -- the operator is made invertible on its kernel
  let G : Finset ℝ := insert 1 ({k ∈ F₁ | lam k ≠ 0}.image fun k => |lam k|)
  have hG : G.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨c, hc, hcl⟩ : ∃ c > 0, ∀ k, lam k ≠ 0 → c ≤ |lam k| := by
    refine ⟨G.min' hG, (G.lt_min'_iff hG).2 fun r hr => ?_, fun k hk => ?_⟩
    · obtain rfl | hr := Finset.mem_insert.1 hr
      · exact one_pos
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr
        exact abs_pos.2 (Finset.mem_filter.1 hk).2
    · by_cases h : k ∈ F₁
      · exact G.min'_le _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h, hk⟩)))
      · exact (G.min'_le 1 (Finset.mem_insert_self _ _)).trans (hF₁ k h)
  let F : Finset ι := {k ∈ F₁ | lam k = 0}
  have hF (k : ι) : k ∈ F ↔ lam k = 0 := by
    refine Finset.mem_filter.trans (and_iff_right_of_imp fun h0 => by_contra fun h => ?_)
    have h1 := hF₁ k h
    rw [h0, abs_zero] at h1
    exact one_pos.not_ge h1
  obtain ⟨C, η, hη, h⟩ := exists_norm_le_exp_add_exp (b := b)
    (lam := fun k => lam k + if k ∈ F then c else 0) hc fun k => by
      by_cases h : lam k = 0
      · rw [if_pos ((hF k).2 h), h, zero_add, abs_of_pos hc]
      · rw [if_neg (mt (hF k).1 h), add_zero]
        exact hcl k h
  refine ⟨C, c / 2, half_pos hc, η, hη, fun f v hf hv hs s t V σ hσ hst => h
    (fun t => f t + c • cut b F (v t)) v (by fun_prop) hv (fun k t => (hs k t).congr_deriv ?_)
      s t V σ hσ fun τ hτ => ⟨(hst τ hτ).1, ?_⟩⟩
  · rw [inner_add_right, real_inner_smul_right, inner_cut]
    by_cases hk : k ∈ F
    · simp only [if_pos hk]
      ring
    · simp only [if_neg hk]
      ring
  · have h1 : cut b F (v τ) = 0 := by
      rw [cut_apply]
      exact Finset.sum_eq_zero fun k hk => by rw [(hst τ hτ).2.2 k ((hF k).1 hk), zero_smul]
    rw [h1, smul_zero, add_zero]
    exact (hst τ hτ).2.1

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q)

omit [T2Space Y] [ConnectedSpace Y] in
/-- The projection to the pairs does not increase the norm. -/
theorem norm_pairProjection_le (v : FrameFields e.isFrame SpinorPair) :
    ‖pairProjection e v‖ ≤ ‖v‖ := by
  have h1 : pairProjection e (pairProjection e v) = pairProjection e v := FrameFields.ext' (by
    rw [coe_pairProjection, coe_pairProjection, LinearEquiv.symm_apply_apply])
  have h2 := isSymmetric_pairProjection v (pairProjection e v)
  rw [h1, real_inner_self_eq_norm_sq] at h2
  have h3 := real_inner_le_norm v (pairProjection e v)
  obtain h4 | h4 := (norm_nonneg (pairProjection e v)).eq_or_lt
  · rw [← h4]
    exact norm_nonneg v
  · exact le_of_mul_le_mul_right (by nlinarith) h4

include hu hu0

/-- The derivative of the gradient is continuous in order zero, where the pairs are near in the
second order. -/
private theorem exists_norm_pairTerm_sub_le (x : FrameFields e.isFrame SpinorPair) {η : ℝ}
    (hη : 0 < η) : ∃ ρ > 0, ∀ z v : FrameFields e.isFrame SpinorPair,
      ‖hT.embed 2 z - hT.embed 2 x‖ < ρ → ‖pairTerm hn hq.isSmoothMap z v -
        pairTerm hn hq.isSmoothMap x v‖ ≤ η * ‖v‖ := by
  have hK := isSmoothTerm_pairTerm hu hu0 hn hq hT
  obtain ⟨Λ, hΛ, hΛv⟩ := hK.exists_lift 2 le_rfl
  have hA := IsFormalAdjoint.of_embed hT hΛ.continuous hΛ.continuous hΛv hΛv
    fun x v k => hK.isSymmetric x v k
  obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1
    (hΛ.continuous.continuousAt (x := hT.embed 2 x)) η hη
  refine ⟨ρ, hρ, fun z v hz => ?_⟩
  have h1 := IsFormalAdjoint.norm_apply_le (hT.injective_inclusion_pow 2)
    ((hA (hT.embed 2 z)).sub (hA (hT.embed 2 x))) (hT.embed 2 v)
  rw [sub_apply, hΛv, hΛv, ← map_sub, inclusion_pow_embed_self, inclusion_pow_embed_self,
    Completion.norm_coe, Completion.norm_coe] at h1
  have h2 := h ((dist_eq_norm (hT.embed 2 z) (hT.embed 2 x)).trans_lt hz)
  rw [dist_eq_norm] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))

/-- **The gradient is differentiable in order zero**, where the pairs are near in the second
order. -/
theorem exists_norm_gradientSection_sub_le (x : FrameFields e.isFrame SpinorPair) {η : ℝ}
    (hη : 0 < η) : ∃ ρ > 0, ∀ w : FrameFields e.isFrame SpinorPair,
      ‖hT.embed 2 w - hT.embed 2 x‖ < ρ → ‖gradientSection hn hq.isSmoothMap w -
        gradientSection hn hq.isSmoothMap x - (pairProjection e * sliceOperator hn hq.isSmoothMap
          (isSmoothExtended_symm x.contMDiff).2 * pairProjection e) (w - x)‖ ≤ η * ‖w - x‖ := by
  obtain ⟨ρ, hρ, h⟩ := exists_norm_pairTerm_sub_le hu hu0 hq (hn := hn) (hT := hT) x hη
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  set y := w - x
  let D (z : FrameFields e.isFrame SpinorPair) := pairProjection e * sliceOperator hn hq.isSmoothMap
    (isSmoothExtended_symm z.contMDiff).2 * pairProjection e
  have h1 (s : ℝ) : HasDerivAt
      (fun t : ℝ => hT.embed 0 (gradientSection hn hq.isSmoothMap (x + t • y) - t • D x y))
      (hT.embed 0 (D (x + s • y) y - D x y)) s := by
    have h2 := hasDerivAt_gradientSection hn hq.isSmoothMap
      (isJetScale_freeOperator hu hu0 hn hT) 0 (x + s • y) y
    rw [← sub_self s] at h2
    have h3 := h2.comp_sub_const s s
    have h4 := h3.sub ((hasDerivAt_id s).smul_const (hT.embed 0 (D x y)))
    rw [one_smul] at h4
    refine (h4.congr_deriv (map_sub _ _ _).symm).congr_of_eventuallyEq (.of_forall fun t => ?_)
    have h5 : x + s • y + (t - s) • y = x + t • y := by module
    simp only [Pi.sub_apply, h5, map_sub, map_smul, id_eq]
  have h2 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖hT.embed 0 (D (x + s • y) y - D x y)‖ ≤ η * ‖y‖ := by
    have h3 : D (x + s • y) y - D x y = pairProjection e
        (pairTerm hn hq.isSmoothMap (x + s • y) (pairProjection e y) -
          pairTerm hn hq.isSmoothMap x (pairProjection e y)) := by
      simp [D, pairTerm]
    have h4 : ‖hT.embed 2 (x + s • y) - hT.embed 2 x‖ < ρ := by
      rw [← map_sub, add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hs.1, map_sub]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans_lt hw
    rw [hT.embed_zero, Completion.norm_coe, h3]
    exact (norm_pairProjection_le _).trans ((h _ _ h4).trans
      (mul_le_mul_of_nonneg_left (norm_pairProjection_le y) hη.le))
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (h1 s).hasDerivWithinAt) h2
  rw [← map_sub, hT.embed_zero, Completion.norm_coe] at h3
  refine le_trans (le_of_eq (congrArg norm ?_)) h3
  have h4 : x + (1 : ℝ) • y = w := by simp [y]
  rw [h4]
  simp [D]
  abel

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The derivative of the gradient with respect to the gauge directions. -/
private theorem pairField_sub_pairHessian {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (h0 : pairField e.isFrame u q (0, a, 0) = 0) {w : Extended Y} (hw : IsSmoothExtended w)
    (hm : ∫ y, w.1 y ∂frameVolume e.toFun = 0) :
    pairField e.isFrame u q w - pairHessian e.isFrame u q (a, 0) (w - (0, a, 0)) =
      (0, gradient e.isFrame u q w.2 - gradient e.isFrame u q (a, 0) -
        fieldDerivative (gradient e.isFrame u q) ![w.2 - (a, 0)] (a, 0)) +
          (0, 0, fun y => w.1 y • spinorSMul (direction e.isFrame u y) Complex.I (w.2.2 y)) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hx : IsSmoothField (a, (0 : Y → ℍ[ℝ])) := ⟨ha, contMDiff_const⟩
  have h00 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 (y : Y) : orbitAdjoint e.isFrame u 0 (a, 0) y = 0 := by
    simpa [pairField] using congrFun (congrArg Prod.fst h0) y
  have h2 : gradient e.isFrame u q (a, 0) = 0 := by
    have h3 := congrArg Prod.snd h0
    rwa [pairField, orbitDirection_zero, add_zero] at h3
  have h3 : w.2 - (a, 0) + (a, 0) = w.2 := sub_add_cancel _ _
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · have h4 := orbitAdjoint_add hn h00 (isSmoothField_sub hw.2 hx) hx y
    rw [h3, h1, add_zero] at h4
    have h5 : orbitAdjoint e.isFrame u (a, 0) (w.2 - (a, 0)) y =
        orbitAdjoint e.isFrame u 0 (w.2 - (a, 0)) y := by simp [orbitAdjoint]
    simp [pairField, pairHessian, hm, h4, h5]
  · simp [pairField, pairHessian, h2, orbitDirection]
  · simp [pairField, pairHessian, h2, orbitDirection, spinorSMul]
    abel

/-- **The vector field near a reducible rest point** is near to its linear part, in order zero. -/
theorem exists_norm_pairField_sub_le {a : Y → Fin 3 → ℝ}
    (h0 : pairField e.isFrame u q (0, a, 0) = 0) {x : FrameFields e.isFrame SpinorPair}
    (hx : ⇑x = extendedSection (0, a, 0)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ w f : FrameFields e.isFrame SpinorPair, ‖hT.embed 2 w - hT.embed 2 x‖ ≤ ρ →
      ∫ y, (extendedSection.symm ⇑w).1 y ∂frameVolume e.toFun = 0 →
      ⇑f = extendedSection (pairField e.isFrame u q (extendedSection.symm ⇑w)) →
      ‖f - sliceOperator hn hq.isSmoothMap (isSmoothExtended_symm x.contMDiff).2 (w - x)‖ ≤
        η * ‖w - x‖ := by
  obtain ⟨ρ, hρ, h1⟩ := exists_norm_gradientSection_sub_le hu hu0 hq (hn := hn) (hT := hT) x
    (half_pos hη)
  obtain ⟨C₁, hC₁, h2⟩ := FarTopology.InstantonClosed.exists_norm_le_jetNorm (V := SpinorPair)
    e.isFrame finrank_euclideanSpace_fin
  obtain ⟨C₂, h3⟩ := (isJetScale_freeOperator hu hu0 hn hT).exists_jetNorm_le 2
  set C := C₁ * |C₂| + 1
  have hC : 0 < C := by positivity
  refine ⟨min (ρ / 2) (η / 2 / C), lt_min (half_pos hρ) (by positivity), fun w f hw hm hf => ?_⟩
  have hz : (extendedSection.symm ⇑x).2 = (a, 0) := by rw [hx, LinearEquiv.symm_apply_apply]
  have hs : extendedSection.symm ⇑(w - x) = extendedSection.symm ⇑w - (0, a, 0) := by
    rw [FrameFields.coe_sub, map_sub, hx, LinearEquiv.symm_apply_apply]
  have hws := isSmoothExtended_symm w.contMDiff
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := by
    have h4 := (isSmoothExtended_symm x.contMDiff).2
    rw [hz] at h4
    exact h4.1
  let g : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, 0, fun y => (extendedSection.symm ⇑w).1 y • spinorSMul (direction e.isFrame u y)
      Complex.I ((extendedSection.symm ⇑w).2.2 y))) ⟨contMDiff_const, contMDiff_const,
        hws.1.smul (contMDiff_spinorSMul hn contMDiff_const hws.2.2)⟩)
  have h4 : f - sliceOperator hn hq.isSmoothMap (isSmoothExtended_symm x.contMDiff).2 (w - x) =
      gradientSection hn hq.isSmoothMap w - gradientSection hn hq.isSmoothMap x -
        (pairProjection e * sliceOperator hn hq.isSmoothMap (isSmoothExtended_symm x.contMDiff).2 *
          pairProjection e) (w - x) + g := by
    have h5 : ⇑(gradientSection hn hq.isSmoothMap w) =
        extendedSection (0, gradient e.isFrame u q (extendedSection.symm ⇑w).2) := rfl
    have h6 : ⇑(gradientSection hn hq.isSmoothMap x) =
        extendedSection (0, gradient e.isFrame u q (extendedSection.symm ⇑x).2) := rfl
    have h7 : ⇑g = extendedSection (0, 0, fun y => (extendedSection.symm ⇑w).1 y •
      spinorSMul (direction e.isFrame u y) Complex.I ((extendedSection.symm ⇑w).2.2 y)) := rfl
    refine FrameFields.ext' ?_
    rw [FrameFields.coe_sub, FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_sub,
      coe_pairProjection_mul_sliceOperator, coe_sliceOperator, hf, h5, h6, h7, hs, hz, ← map_sub,
      ← map_sub, ← map_sub, ← map_add, pairField_sub_pairHessian hu hu0 ha h0 hws hm]
    refine congrArg (fun z => extendedSection (z + _)) (Prod.ext ?_ rfl)
    exact (by simp : (0 : Y → ℝ) = 0 - 0 - 0)
  have h5 : ‖g‖ ≤ η / 2 * ‖w - x‖ := by
    have h6 (y : Y) : (extendedSection.symm ⇑w).1 y ^ 2 + ‖(extendedSection.symm ⇑w).2.2 y‖ ^ 2 ≤
        ‖(w - x) y‖ ^ 2 := by
      rw [← extendedSection.apply_symm_apply ⇑(w - x), hs, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_extendedSection]
      have h7 : 0 ≤ ∑ k, ((extendedSection.symm ⇑w).2.1 - a) y k *
          ((extendedSection.symm ⇑w).2.1 - a) y k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
      linarith
    have h7 (y : Y) : ‖(w - x) y‖ ≤ η / 2 := by
      have h8 : ‖hT.embed 2 (w - x)‖ ≤ η / 2 / C := by
        rw [map_sub]
        exact hw.trans (min_le_right _ _)
      calc ‖(w - x) y‖ ≤ C₁ * (|C₂| * ‖hT.embed 2 (w - x)‖) :=
            (h2 _ (w - x).contMDiff y).trans (mul_le_mul_of_nonneg_left ((h3 (w - x)).trans
              (mul_le_mul_of_nonneg_right (le_abs_self C₂) (norm_nonneg _))) hC₁)
        _ ≤ C * (η / 2 / C) := by
            rw [← mul_assoc]
            exact mul_le_mul (by simp [C]) h8 (norm_nonneg _) hC.le
        _ = η / 2 := mul_div_cancel₀ _ hC.ne'
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    refine meanNorm_le_mul e.isFrame (w - x).contMDiff.continuous (half_pos hη).le fun y => ?_
    refine (norm_extendedSection_spinor _ y).trans_le ?_
    rw [norm_smul, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I]
    exact mul_le_mul ((abs_le_of_sq_le_sq (by nlinarith [h6 y]) (norm_nonneg _)).trans (h7 y))
      (le_of_sq_le_sq (by nlinarith [h6 y]) (norm_nonneg _)) (norm_nonneg _) (half_pos hη).le
  rw [h4]
  refine (norm_add_le _ _).trans ((add_le_add (h1 w ((hw.trans (min_le_left _ _)).trans_lt
    (half_lt_self hρ))) h5).trans_eq ?_)
  ring

include hq

/-- The vector field on triples, as sections, and what it adds to the free operator. -/
theorem exists_pairSection : ∃ N : Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair), ContDiff ℝ ∞ N ∧
      ∀ v : FrameFields e.isFrame SpinorPair, ∃ f : FrameFields e.isFrame SpinorPair,
        ⇑f = extendedSection (pairField e.isFrame u q (extendedSection.symm ⇑v)) ∧
          N (hT.embed 2 v) = hT.embed 2 (f + freeOperator hn v) := by
  let Q : TameFamily e.isFrame u ℝ :=
    { map := 0
      isTame := fun _ => by
        have h : exactPerturbation e.isFrame 0 = 0 := funext fun _ => Prod.ext (funext fun y =>
          funext fun k => SeibergWitten.Cylinder.frameCurl_zero_form k y) rfl
        exact h.subst (motive := IsTame e.isFrame u) (isTame_exactPerturbation contMDiff_const)
      exists_pathNormNat_le := fun k z _ => ⟨0, fun ε => by
        rw [zero_mul]
        exact (pathNormNat_zero_right k).le⟩ }
  obtain ⟨N, hN⟩ := exists_isPairFlow hu hu0 (hT := hT) hq Q
  refine ⟨N 0 0, (hN.contDiff 0).comp (contDiff_prodMk_right 0), fun v => ?_⟩
  obtain ⟨f, hf, hNf⟩ := hN.exists_value 0 v
  exact ⟨f, by rwa [map_zero, add_zero] at hf, hNf 0⟩

omit hq [ConnectedSpace Y] in
/-- The velocity of a smooth line, in every order. -/
private theorem exists_velocity {F : ℝ → Extended Y → Extended Y} {I : Set ℝ}
    {w : ℝ → FrameFields e.isFrame SpinorPair} (h : IsSmoothLine F I w) :
    ∃ d : ℝ → FrameFields e.isFrame SpinorPair, (∀ n, Continuous fun t => hT.embed n (d t)) ∧
      (∀ n t, HasDerivAt (fun s => hT.embed n (w s)) (hT.embed n (d t)) t) ∧
      ∀ t ∈ I, ⇑(d t) = -extendedSection (F t (extendedSection.symm ⇑(w t))) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have h1 : FarTopology.InstantonClosed.IsSmoothFamily fun t y => deriv (fun s => w s y) t :=
    contMDiff_timeDeriv h.isSmoothFamily
  refine ⟨fun t => .mk e.isFrame _ (contMDiff_slice h1 t), fun n => hj.continuous_embed h1 n,
    fun n t => hj.hasDerivAt_embed h.isSmoothFamily (fun y => ?_) n,
    fun t ht => funext fun y => (h.hasDerivAt t y ht).deriv⟩
  have h2 : ContDiff ℝ ∞ fun s => w s y :=
    (h.isSmoothFamily.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  exact (h2.differentiable (by simp) t).hasDerivAt

/-- At a Morse point without spinor the kernel of the linear part is orthogonal to the triples with
functions of mean zero. -/
private theorem inner_eq_zero_of_sliceOperator_eq_zero {x z y : FrameFields e.isFrame SpinorPair}
    (hM : IsMorseAt e.isFrame u q (extendedSection.symm ⇑x).2)
    (hz : sliceOperator hn hq.isSmoothMap (isSmoothExtended_symm x.contMDiff).2 z = 0)
    (hy : ∫ p, (extendedSection.symm ⇑y).1 p ∂frameVolume e.toFun = 0) : ⟪z, y⟫ = 0 := by
  have hs := isSmoothExtended_symm z.contMDiff
  obtain ⟨h1, h2, h3⟩ := (hM.pairHessian_eq_zero_iff hu hu0 hq hs).1
    ((map_eq_zero_iff _ extendedSection.injective).1 (congrArg DFunLike.coe hz))
  obtain ⟨r, hr⟩ := exists_eq_const e.isFrame hs.1 (congrArg Prod.fst h1)
  rw [inner_eq_integral_add (extendedSection.apply_symm_apply ⇑z).symm, hM.eq_zero _ hs.2 h2 h3, hr,
    integral_const_mul, hy, mul_zero, zero_add]
  simp [fieldInner]

section Estimates

variable {a : Y → Fin 3 → ℝ} (h0 : pairField e.isFrame u q (0, a, 0) = 0)
  {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, a, 0))
include h0 hx

/-- **Lines near a reducible rest point** come exponentially near to it in order zero. -/
theorem exists_norm_sub_le_exp (hM : IsMorseAt e.isFrame u q (extendedSection.symm ⇑x).2) :
    ∃ C ≥ 0, ∃ μ > 0, ∃ ρ > 0, ∀ (p : ℝ → Field Y → Field Y)
      (w : ℝ → FrameFields e.isFrame SpinorPair) (s t σ : ℝ), 0 ≤ σ →
      IsSmoothLine (fun t => pairField e.isFrame u (p t)) (Icc s t) w → (∀ τ ∈ Icc s t,
        ∫ y, (extendedSection.symm ⇑(w τ)).1 y ∂frameVolume e.toFun = 0 ∧
        ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤ ρ ∧ ∀ z : FrameFields e.isFrame SpinorPair,
          ⇑z = extendedSection (0, p τ (extendedSection.symm ⇑(w τ)).2 -
            q (extendedSection.symm ⇑(w τ)).2) → ‖z‖ ≤ σ) →
      ∀ τ ∈ Icc s t,
        ‖w τ - x‖ ≤ C * (Real.exp (-μ * (τ - s)) + Real.exp (-μ * (t - τ)) + σ) := by
  set S := sliceOperator hn hq.isSmoothMap (isSmoothExtended_symm x.contMDiff).2 with hSx
  have hS : SolvableOperator S := solvableOperator_sliceOperator hq.isSmoothMap _ hq hu hu0 hn
  obtain ⟨ι, b, v₀, lam, hb, hlam, hfin⟩ := exists_eigenBasis hS.toRegularOperator
  obtain ⟨C, μ, hμ, η, hη, h⟩ := SemilinearFlow.exists_norm_le_of_orthogonal (b := b) hfin
  obtain ⟨ρ, hρ, hR⟩ := exists_norm_pairField_sub_le hu hu0 hq (hn := hn) (hT := hT) h0 hx hη
  obtain ⟨N, -, hN⟩ := exists_pairSection hu hu0 hq (hT := hT)
  obtain ⟨Λ, hΛ, hΛv⟩ := (isSmoothTerm_pairTerm hu hu0 hn hq hT).exists_lift 2 le_rfl
  have hi (v : FrameFields e.isFrame SpinorPair) : ‖v‖ ≤ ‖hT.inclusion ^ 2‖ * ‖hT.embed 2 v‖ := by
    have h1 := (hT.inclusion ^ 2).le_opNorm (hT.embed 2 v)
    rwa [inclusion_pow_embed_self, Completion.norm_coe] at h1
  set V := ‖hT.inclusion ^ 2‖ * ρ
  have hV : 0 ≤ V := by positivity
  refine ⟨|C| * (V + 1), by positivity, μ, hμ, ρ, hρ, fun p w s t σ hσ hw hst τ hτ => ?_⟩
  obtain ⟨d, hdc, hd, hdI⟩ := exists_velocity hu hu0 (hn := hn) (hT := hT) hw
  have hwc (n : ℕ) : Continuous fun τ => hT.embed n (w τ - x) := by
    simp only [map_sub]
    exact (continuous_iff_continuousAt.2 fun τ => (hd n τ).continuousAt).sub continuous_const
  have hSc : Continuous fun τ => hT.embed 0 (S (w τ - x)) := by
    have h1 (y : FrameFields e.isFrame SpinorPair) : hT.embed 0 (S y) = (hT.inclusion ^ 2)
        (Λ (hT.embed 2 x) (hT.embed 2 y)) - (hT.embed 1 y + hT.shiftConst • hT.embed 0 y) := by
      rw [hΛv, inclusion_pow_embed_self, hT.embed_succ_eq 0, sub_add_cancel, ← hT.embed_zero,
        ← map_sub]
      simp [pairTerm, hSx]
    simp only [h1]
    exact ((hT.inclusion ^ 2).continuous.comp ((Λ (hT.embed 2 x)).continuous.comp (hwc 2))).sub
      ((hwc 1).add ((continuous_const_smul hT.shiftConst).comp (hwc 0)))
  have h1 := h (fun τ => hT.embed 0 (d τ) + hT.embed 0 (S (w τ - x)))
    (fun τ => hT.embed 0 (w τ - x)) ((hdc 0).add hSc) (hwc 0) (fun k τ => ?_) s t V σ hσ
      (fun τ hτ => ⟨?_, ?_, fun k hk => ?_⟩) τ hτ
  · rw [hT.embed_zero, Completion.norm_coe] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    refine (h2.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))).trans_eq
      (mul_assoc |C| (V + 1) _).symm
    nlinarith [Real.exp_nonneg (-μ * (τ - s)), Real.exp_nonneg (-μ * (t - τ))]
  · have h2 := (hasDerivAt_const τ (b k)).inner ℝ ((hd 0 τ).sub_const (hT.embed 0 x))
    simp only [← map_sub, inner_zero_left, add_zero] at h2
    refine h2.congr_deriv ?_
    beta_reduce
    rw [inner_add_right, hT.embed_zero (S _), hT.embed_zero (w τ - x), ← hb, Completion.inner_coe,
      Completion.inner_coe, ← hS.isSymmetric, hlam, real_inner_smul_left, add_sub_cancel_right]
  · rw [hT.embed_zero, Completion.norm_coe]
    refine (hi _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (hT.inclusion ^ 2)))
    rw [map_sub]
    exact (hst τ hτ).2.1
  · obtain ⟨f, hf, -⟩ := hN (w τ)
    have h2 := hR (w τ) f (hst τ hτ).2.1 (hst τ hτ).1 hf
    have h3 := (hst τ hτ).2.2 (0 - d τ - f) (by
      rw [FrameFields.coe_sub, FrameFields.coe_sub, FrameFields.coe_zero, zero_sub, hdI τ hτ, hf,
        neg_neg, ← map_sub]
      refine congrArg _ (Prod.ext (funext fun y => ?_) ?_)
      · simp [pairField]
      · simp only [pairField, Prod.snd_sub]
        rw [gradient_eq_add e.isFrame u (p τ), gradient_eq_add e.isFrame u q]
        abel)
    have h4 : d τ + S (w τ - x) = -(f - S (w τ - x)) - (0 - d τ - f) := by abel
    rw [← map_add, hT.embed_zero, Completion.norm_coe, hT.embed_zero, Completion.norm_coe, h4]
    refine (norm_sub_le _ _).trans (add_le_add ?_ h3)
    rwa [norm_neg]
  · rw [hT.embed_zero, ← hb, Completion.inner_coe]
    refine inner_eq_zero_of_sliceOperator_eq_zero hu hu0 (hn := hn) hq hM ?_ ?_
    · exact (hlam k).trans (by rw [hk, zero_smul])
    · rw [FrameFields.coe_sub, map_sub, hx, LinearEquiv.symm_apply_apply]
      simpa using (hst τ hτ).1

/-- Near a reducible rest point a line is bounded in the second order by its norms in order zero. -/
theorem exists_norm_embed_sub_le : ∃ C ≥ 0, ∃ ρ > 0, ∀ (p : ℝ → Field Y → Field Y)
      (w : ℝ → FrameFields e.isFrame SpinorPair) (τ σ A : ℝ), 0 ≤ σ →
      IsSmoothLine (fun t => pairField e.isFrame u (p t)) (Icc (τ - 1) (τ + 1)) w →
      (∀ t ∈ Icc (τ - 1) (τ + 1), ‖w t - x‖ ≤ A ∧ ‖hT.embed 2 (w t) - hT.embed 2 x‖ ≤ ρ ∧
        ∀ z : FrameFields e.isFrame SpinorPair,
          ⇑z = extendedSection (0, p t (extendedSection.symm ⇑(w t)).2 -
            q (extendedSection.symm ⇑(w t)).2) → ‖hT.embed 2 z‖ ≤ σ) →
      ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤ C * (A + σ) := by
  obtain ⟨N, hN, hNv⟩ := exists_pairSection hu hu0 hq (hT := hT)
  obtain ⟨K, U, hU, hK⟩ := (hN.of_le (m := 1) (by simp)).contDiffAt.exists_lipschitzOnWith
    (x := hT.embed 2 x)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ι, b, v₀, lam, hb, hlam, hfin⟩ := exists_eigenBasis hT.toRegularOperator
  obtain ⟨m, c, hc, hm, hcm⟩ := SemilinearFlow.exists_inner_inclusion_basis (hT := hT) (b := b)
    (lam := fun k => -lam k) fun k => ⟨v₀ k, (hb k).symm, by rw [hlam, neg_neg]⟩
  obtain ⟨C, h⟩ := SemilinearFlow.exists_norm_le_of_diagonal (b := b) (lam := fun k => -lam k)
    (R := hT.inclusion ^ 2) (ρ := fun k => m k ^ 2) (c := c ^ 2) (m := 2) (fun k x => by
      rw [pow_two, mul_apply_eq_comp, hm, hm]
      ring) (by positivity) (fun k => by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ hc.le (hcm k) 2) K one_pos
  refine ⟨|C|, abs_nonneg C, ρ / 2, half_pos hρ, fun p w τ σ A hσ hw hτ => ?_⟩
  obtain ⟨d, hdc, hd, hdI⟩ := exists_velocity hu hu0 (hn := hn) (hT := hT) hw
  have hwc (n : ℕ) : Continuous fun τ => hT.embed n (w τ - x) := by
    simp only [map_sub]
    exact (continuous_iff_continuousAt.2 fun τ => (hd n τ).continuousAt).sub continuous_const
  have hTc : Continuous fun τ => hT.embed 2 (freeOperator hn (w τ - x)) := by
    have h1 (y : FrameFields e.isFrame SpinorPair) : hT.embed 2 (freeOperator hn y) =
        hT.embed 3 y + hT.shiftConst • hT.embed 2 y := by rw [hT.embed_succ_eq 2, sub_add_cancel]
    simp only [h1]
    exact (hwc 3).add ((continuous_const_smul hT.shiftConst).comp (hwc 2))
  have hI {t : ℝ} (ht : |t - τ| ≤ 1) : t ∈ Icc (τ - 1) (τ + 1) :=
    ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  have h1 := h (fun t => hT.embed 2 (d t) - hT.embed 2 (freeOperator hn (w t - x)))
    (fun t => hT.embed 2 (w t - x)) ((hdc 2).sub hTc) (hwc 2) (fun k t => ?_) τ A σ hσ
      (fun t ht => ?_) fun t ht => ?_
  · rw [map_sub] at h1
    have hA : 0 ≤ A := (norm_nonneg _).trans (hτ τ ⟨by linarith, by linarith⟩).1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · have h2 := (hasDerivAt_const t (b k)).inner ℝ ((hd 2 t).sub_const (hT.embed 2 x))
    simp only [← map_sub, inner_zero_left, add_zero] at h2
    refine h2.congr_deriv ?_
    have h3 (y : FrameFields e.isFrame SpinorPair) :
        ⟪b k, hT.embed 2 (freeOperator hn y)⟫ = lam k * ⟪b k, hT.embed 2 y⟫ := by
      rw [hT.embed_apply, hT.embed_apply, ← hT.apply_shiftEquiv_pow, ← hb, Completion.inner_coe,
        Completion.inner_coe, ← hT.isSymmetric, hlam, real_inner_smul_left]
    rw [inner_sub_right, h3]
    ring
  · have ht := hI ht
    obtain ⟨f, hf, hNf⟩ := hNv (w t)
    obtain ⟨f₀, hf₀, hNf₀⟩ := hNv x
    have h2 : f₀ = 0 := FrameFields.ext' (by
      rw [hf₀, hx, LinearEquiv.symm_apply_apply, h0, map_zero]
      rfl)
    have h3 := (hτ t ht).2.2 (0 - d t - f) (by
      rw [FrameFields.coe_sub, FrameFields.coe_sub, FrameFields.coe_zero, zero_sub, hdI t ht, hf,
        neg_neg, ← map_sub]
      refine congrArg _ (Prod.ext (funext fun y => ?_) ?_)
      · simp [pairField]
      · simp only [pairField, Prod.snd_sub]
        rw [gradient_eq_add e.isFrame u (p t), gradient_eq_add e.isFrame u q]
        abel)
    have h4 : hT.embed 2 (d t) - hT.embed 2 (freeOperator hn (w t - x)) =
        -(N (hT.embed 2 (w t)) - N (hT.embed 2 x)) - hT.embed 2 (0 - d t - f) := by
      rw [hNf, hNf₀, h2]
      simp only [map_sub, map_add, map_zero, zero_add]
      abel
    rw [h4]
    refine (norm_sub_le _ _).trans (add_le_add ?_ h3)
    rw [norm_neg, map_sub]
    refine hK.norm_sub_le (hρU ?_) (hρU (Metric.mem_ball_self hρ))
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hτ t ht).2.1.trans_lt (half_lt_self hρ)
  · rw [inclusion_pow_embed_self, Completion.norm_coe]
    exact (hτ t (hI ht)).1

end Estimates

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : ℝ)

/-- **Lines near a reducible rest point** come exponentially near to it. -/
theorem exists_norm_le_exp_near
    (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
    {a : Y → Fin 3 → ℝ} (h0 : pairField e.isFrame u q (0, a, 0) = 0)
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, a, 0)) :
    ∃ C, ∃ μ > 0, ∃ ρ > 0,
    ∀ K : Set (Completion (FrameFields e.isFrame SpinorPair)), IsCompact K →
    ∀ (Q : TameFamily e.isFrame u E) (k : ℝ → ℝ) (ε : ℕ → E) (δ : ℕ → ℝ)
      (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' → ∀ σ > 0, ∃ r > 0,
      ∀ᶠ n in atTop, ∀ w s t, IsFiniteLine u (fun _ => q' n) A (Icc s t) w →
        (∀ τ ∈ Icc s t, ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤ ρ ∧
          ∃ y ∈ K, ‖hT.embed 2 (w τ) - y‖ ≤ r) →
        ∀ τ ∈ Icc s t, ‖hT.embed 2 (w τ) - hT.embed 2 x‖ ≤
          C * (Real.exp (-μ * (τ - s)) + Real.exp (-μ * (t - τ))) + σ := by
  have hM : IsMorseAt e.isFrame u q (extendedSection.symm ⇑x).2 := by
    refine (isMorse_of_isNondegenerate hu hu0 hq hc).isMorseAt _ (mem_univ _)
      ⟨(isSmoothExtended_symm x.contMDiff).2, ?_⟩
    have h1 := congrArg Prod.snd h0
    rwa [pairField, orbitDirection_zero, add_zero, ← congrArg Prod.snd
      (extendedSection.symm_apply_apply ((0 : Y → ℝ), a, (0 : Y → ℍ[ℝ]))), ← hx] at h1
  obtain ⟨C₀, hC₀, μ, hμ, ρ₀, hρ₀, h₀⟩ :=
    exists_norm_sub_le_exp hu hu0 hq (hn := hn) (hT := hT) h0 hx hM
  obtain ⟨C₁, hC₁, ρ₁, hρ₁, h₁⟩ := exists_norm_embed_sub_le hu hu0 hq (hn := hn) (hT := hT) h0 hx
  set ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  set B := ‖hT.inclusion ^ 2‖
  refine ⟨(ρ + C₁ * C₀) * Real.exp μ, μ, hμ, ρ, hρ, fun K hK Q k ε δ q' h σ hσ => ?_⟩
  set σ' := σ / (C₁ * (C₀ * B + 1) + 1)
  have hσ' : 0 < σ' := by positivity
  have hσC : C₁ * (C₀ * B + 1) * σ' ≤ σ := by
    have h2 : (C₁ * (C₀ * B + 1) + 1) * σ' = σ := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨r, hr, hev⟩ := h.exists_norm_le hu hu0 hq (hn := hn) (hT := hT) hK hσ'
  refine ⟨r, hr, hev.mono fun n hz w s t hw hst τ hτ => ?_⟩
  set E₁ := Real.exp (-μ * (τ - s))
  set E₂ := Real.exp (-μ * (t - τ))
  have hE₁ : 0 ≤ E₁ := Real.exp_nonneg _
  have hE₂ : 0 ≤ E₂ := Real.exp_nonneg _
  have hexp {y z : ℝ} (h : z ≤ y + 1) : Real.exp (-μ * y) ≤ Real.exp μ * Real.exp (-μ * z) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hone {y : ℝ} (hy : y ≤ 1) : 1 ≤ Real.exp μ * Real.exp (-μ * y) := by
    simpa using hexp (y := 0) (z := y) (by linarith)
  have hCC : 0 ≤ C₁ * C₀ * Real.exp μ * (E₁ + E₂) := by positivity
  have hρe : 0 ≤ ρ * Real.exp μ := by positivity
  obtain h2 | h2 := lt_or_ge τ (s + 1)
  · have h3 := mul_le_mul_of_nonneg_left (hone (y := τ - s) (by linarith)) hρ.le
    nlinarith [(hst τ hτ).1, mul_nonneg hρe hE₂]
  obtain h3 | h3 := lt_or_ge t (τ + 1)
  · have h4 := mul_le_mul_of_nonneg_left (hone (y := t - τ) (by linarith)) hρ.le
    nlinarith [(hst τ hτ).1, mul_nonneg hρe hE₁]
  have hsub : Icc (τ - 1) (τ + 1) ⊆ Icc s t := Icc_subset_Icc (by linarith) h3
  have h4 := h₀ (fun _ => q' n) w s t (B * σ') (by positivity) hw.toIsSmoothLine fun τ hτ =>
    ⟨hw.integral_eq_zero τ hτ, (hst τ hτ).1.trans (min_le_left _ _), fun z hzz => by
      have h5 := (hT.inclusion ^ 2).le_opNorm (hT.embed 2 z)
      rw [inclusion_pow_embed_self, Completion.norm_coe] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left (hz _ _ (hst τ hτ).2 hzz) (norm_nonneg _))⟩
  have h5 := h₁ (fun _ => q' n) w τ σ' (C₀ * (Real.exp μ * (E₁ + E₂) + B * σ')) hσ'.le
    ⟨hw.isSmoothFamily, fun t y ht => hw.hasDerivAt t y (hsub ht)⟩ fun t ht =>
      ⟨(h4 t (hsub ht)).trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hC₀),
        (hst t (hsub ht)).1.trans (min_le_right _ _), fun z hzz => hz _ _ (hst t (hsub ht)).2 hzz⟩
  · nlinarith [mul_nonneg hρe (add_nonneg hE₁ hE₂)]
  · rw [mul_add]
    exact add_le_add (hexp (by linarith [ht.1])) (hexp (by linarith [ht.2]))

end MonopoleFloer
