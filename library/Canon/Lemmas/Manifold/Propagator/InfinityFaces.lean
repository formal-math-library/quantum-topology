/-
Boundary values of the solid angle of a direction map where both points tend to infinity.
-/
import Canon.Lemmas.Manifold.Propagator.Faces

/-!
# Boundary values where both points tend to infinity

The two directions at infinity have no zeros, and a form decomposed as the solid angle of a
direction map plus a form with zero pull-backs to the lines at infinity and the diagonal has them
as boundary values.

## Main results

* `Manifold.IsDirectionDecomposition.hasInfinityValue`, `.hasFasterInfinityValue`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}

/-- The direction from a point toward another at infinity is not zero. -/
theorem infinityDirection_ne_zero {t : ℝ} {a δ : E₃} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (h : a + t • δ ≠ 0) : infinityDirection t a δ ≠ 0 := by
  intro h0
  rw [infinityDirection, sub_eq_zero] at h0
  set k : ℝ := 2 * ⟪a, δ⟫ + t * ‖δ‖ ^ 2 with hk
  have hn : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  set ν := k / ‖a‖ ^ 2 with hν
  have hδa : δ = ν • a := by
    rw [hν, div_eq_inv_mul, ← smul_smul, ← h0, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hν0 : ν ≠ 0 := fun h' => hδ (by rw [hδa, h', zero_smul])
  have hk' : k = ν * ‖a‖ ^ 2 := by rw [hν, div_mul_cancel₀ _ hn]
  have e1 : ⟪a, δ⟫ = ν * ‖a‖ ^ 2 := by
    rw [hδa, inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 : ‖δ‖ ^ 2 = ν ^ 2 * ‖a‖ ^ 2 := by
    rw [hδa, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e3 : ν * (1 + t * ν) * ‖a‖ ^ 2 = 0 := by
    have := hk.symm.trans hk'
    rw [e1, e2] at this
    linarith
  have e4 : 1 + t * ν = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right hn)).resolve_left hν0
  exact h (by rw [hδa, smul_smul, show t * ν = -1 by linarith, neg_one_smul, add_neg_cancel])

/-- The direction where the first point tends to infinity faster is not zero. -/
theorem fasterInfinityDirection_ne_zero {t : ℝ} {α b : E₃} (hα : α ≠ 0) (hb : b ≠ 0)
    (h : t • α ≠ b) : fasterInfinityDirection t α b ≠ 0 := by
  intro h0
  rw [fasterInfinityDirection, sub_eq_zero] at h0
  have hnb : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_smul] at h0
    exact smul_ne_zero hnb hα h0.symm
  have hk : t * ‖α‖ ^ 2 ≠ 0 := mul_ne_zero ht (pow_ne_zero 2 (norm_ne_zero_iff.2 hα))
  set ν := ‖b‖ ^ 2 / (t * ‖α‖ ^ 2) with hν
  have hbα : b = ν • α := by
    rw [hν, div_eq_inv_mul, ← smul_smul, ← h0, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hν0 : ν ≠ 0 := fun h' => hb (by rw [hbα, h', zero_smul])
  have e1 : ‖b‖ ^ 2 = ν ^ 2 * ‖α‖ ^ 2 := by
    rw [hbα, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e2 : ‖b‖ ^ 2 = ν * (t * ‖α‖ ^ 2) := by rw [hν, div_mul_cancel₀ _ hk]
  have e3 : ν * (ν - t) * ‖α‖ ^ 2 = 0 := by linarith
  have e4 : ν - t = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hα)))).resolve_left hν0
  exact h (by rw [← sub_eq_zero.1 e4, ← hbα])

/-- The differential of the inversion in the unit sphere. -/
theorem fderiv_unitInversion {w : E₃} (hw : w ≠ 0) (u : E₃) :
    fderiv ℝ (EuclideanGeometry.inversion (0 : E₃) 1) w u =
      (‖w‖ ^ 2)⁻¹ • u - (2 * ⟪w, u⟫ / (‖w‖ ^ 2) ^ 2) • w := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have hi : EuclideanGeometry.inversion (0 : E₃) 1 = fun x => (‖x‖ ^ 2)⁻¹ • x := by
    funext x
    simp [EuclideanGeometry.inversion_def]
  have hd : HasFDerivAt (fun x : E₃ => (‖x‖ ^ 2)⁻¹ • x) _ w :=
    ((hasDerivAt_inv hn).comp_hasFDerivAt w (hasFDerivAt_id w).norm_sq).fun_smul (hasFDerivAt_id w)
  rw [hi, hd.fderiv]
  simp [div_eq_inv_mul, sub_eq_add_neg]

namespace IsDirectionDecomposition

/-- **Both points at infinity.** -/
theorem hasInfinityValue [T2Space M] (hd : IsDirectionDecomposition e r τ η G β N)
    (h : IsStandardAtInfinity o e r τ) : HasInfinityValue η e r := by
  have hr := h.2.1
  set m₁ : ℝ × ℝ × E₃ × E₃ → E₃ := fun q => q.1 • q.2.2.1 with hm₁
  set m₂ : ℝ × ℝ × E₃ × E₃ → E₃ := fun q => q.1 • (q.2.2.1 + q.2.1 • q.2.2.2) with hm₂
  set Q : ℝ × ℝ × E₃ × E₃ → M × M := fun q => (e (m₁ q), e (m₂ q))
  have hc₁ : ContDiff ℝ ∞ m₁ := contDiff_fst.smul contDiff_snd.snd.fst
  have hca : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.2.2.1 + q.2.1 • q.2.2.2 :=
    contDiff_snd.snd.fst.add (contDiff_snd.fst.smul contDiff_snd.snd.snd)
  have hc₂ : ContDiff ℝ ∞ m₂ := contDiff_fst.smul hca
  set O : Set (ℝ × ℝ × E₃ × E₃) := {q | ((q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0) ∧
    q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0) ∧ ‖m₁ q‖ < r ∧ ‖m₂ q‖ < r}
  have hO : IsOpen O := (((isOpen_compl_singleton.preimage continuous_snd.snd.fst).inter
    (isOpen_compl_singleton.preimage continuous_snd.snd.snd)).inter
      (isOpen_compl_singleton.preimage hca.continuous)).inter
    ((isOpen_lt hc₁.continuous.norm continuous_const).inter
      (isOpen_lt hc₂.continuous.norm continuous_const))
  refine hd.hasBoundaryValue ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro q ⟨h0, h0', h1, h2, h3, h4, h5⟩
    have hlim : Tendsto (fun s : ℝ => q + s • ((1, 1, 0) : ℝ × ℝ × E₃ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((1, 1, 0) : ℝ × ℝ × E₃ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (hO.mem_nhds ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩), self_mem_nhdsWithin]
      with s hs hs0
    have hs' : (0 : ℝ) < s := hs0
    set x := q + s • ((1, 1, 0) : ℝ × ℝ × E₃ × E₃) with hx
    have p₁ : 0 < x.1 := by rw [hx]; simp; linarith
    have p₂ : 0 < x.2.1 := by rw [hx]; simp; linarith
    exact ⟨⟨p₁.le, p₂.le, hs.1.1.1, hs.1.1.2, hs.1.2, hs.2.1, hs.2.2⟩,
      Fin.forall_fin_two.2 ⟨p₁, p₂⟩⟩
  · intro q hq
    exact Fin.forall_fin_two.2 ⟨hq.1, hq.2.1⟩
  · rintro q ⟨h0, h0', h1, h2, h3, h4, h5⟩
    exact (hO.eventually_mem ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩).mono fun x hx =>
      ((h.1.contMDiffAt (h.mem_ball hx.2.1)).comp x hc₁.contMDiff.contMDiffAt).prodMk
        ((h.1.contMDiffAt (h.mem_ball hx.2.2)).comp x hc₂.contMDiff.contMDiffAt)
  · rintro q ⟨-, -, h1, h2, h3, h4, h5⟩ hpos
    have hs : q.1 ≠ 0 := (hpos 0).ne'
    have ht : q.2.1 ≠ 0 := (hpos 1).ne'
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · have := h.1.2.1 (h.mem_ball h4) (h.mem_ball h5) he
      rw [smul_add] at this
      exact smul_ne_zero hs (smul_ne_zero ht h2) (left_eq_add.1 this)
    · exact smul_ne_zero hs h1 (h.1.2.1 (h.mem_ball h4) (mem_ball_self one_pos) he)
    · exact smul_ne_zero hs h3 (h.1.2.1 (h.mem_ball h5) (mem_ball_self one_pos) he)
  · intro q hq
    refine Fin.forall_fin_two.2 ⟨fun hi => Or.inr (Or.inl (congrArg e ?_)),
      fun hi => Or.inl (congrArg e ?_)⟩
    · show q.1 • q.2.2.1 = 0
      rw [show q.1 = 0 from hi, zero_smul]
    · show q.1 • q.2.2.1 = q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)
      rw [show q.2.1 = 0 from hi, zero_smul, add_zero]
  · rintro q ⟨hq0, hqt, h1, h2, h3, h4, h5⟩ i hi
    have hG₀ : ContDiff ℝ ∞ fun x : ℝ × ℝ × E₃ × E₃ =>
        infinityDirection x.2.1 x.2.2.1 x.2.2.2 := by
      unfold infinityDirection
      exact (((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst).smul contDiff_snd.snd.snd).sub
        (((contDiff_const.mul (contDiff_snd.snd.fst.inner ℝ contDiff_snd.snd.snd)).add
          (contDiff_snd.fst.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.snd))).smul
            contDiff_snd.snd.fst)
    have hne := infinityDirection_ne_zero (t := q.2.1) h1 h2 h3
    by_cases hs : q.1 = 0
    · have hsmall : ∀ᶠ x in 𝓝 q, ‖m₁ x‖ < r / 16 ∧ ‖m₂ x‖ < r / 16 := by
        refine (hc₁.continuous.norm.continuousAt.eventually (gt_mem_nhds ?_)).and
          (hc₂.continuous.norm.continuousAt.eventually (gt_mem_nhds ?_)) <;>
        · simp [hm₁, hm₂, hs]
          linarith
      obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1
        (hsmall.and (hO.eventually_mem ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩))
      refine ⟨U, _, fun x => x.2.1 / (x.1 * (‖x.2.2.1‖ ^ 2 * ‖x.2.2.1 + x.2.1 • x.2.2.2‖ ^ 2)),
        hUo, hqU, hG₀.contDiffOn, hne, fun x hx _ hpos => ?_,
        hG₀.differentiable (by simp) q, fun j _ => ⟨rfl, Eventually.of_forall fun x _ => rfl⟩⟩
      obtain ⟨-, ⟨⟨hxa, -⟩, hxb⟩, -⟩ := hU x hx
      have hx0 : 0 < x.1 := hpos 0
      have hxt : 0 < x.2.1 := hpos 1
      have hna : 0 < ‖x.2.2.1‖ := norm_pos_iff.2 hxa
      have hnb : 0 < ‖x.2.2.1 + x.2.1 • x.2.2.2‖ := norm_pos_iff.2 hxb
      refine ⟨by positivity, ?_, ?_⟩
      · have hnum : DifferentiableAt ℝ (fun y : ℝ × ℝ × E₃ × E₃ => y.2.1) x :=
          differentiableAt_snd.fst
        simp only [div_eq_mul_inv]
        exact hnum.mul (((contDiff_fst.mul
          (((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst).mul
            ((contDiff_norm_sq ℝ).comp hca))).differentiable (n := ∞) (by simp) x).inv
              (ne_of_gt (mul_pos hx0 (mul_pos (pow_pos hna 2) (pow_pos hnb 2)))))
      filter_upwards [hUo.mem_nhds hx, continuous_fst.continuousAt.eventually_ne hx0.ne'] with
        y hy hy0
      obtain ⟨⟨hy1, hy2⟩, ⟨⟨hya, -⟩, hyb⟩, -⟩ := hU y hy
      show G (e (m₁ y), e (m₂ y)) = _
      rw [hd.apply_eq _ _ (Or.inl (mem_image_of_mem e (mem_ball_zero_iff.2 hy1))),
        h.invertedEndField_apply (by linarith), h.invertedEndField_apply (by linarith),
        EuclideanGeometry.inversion_def, infinityDirection]
      simp only [hm₁, hm₂, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
        norm_smul, Real.norm_eq_abs, smul_smul, mul_pow, div_pow, one_pow, sq_abs]
      have hna' : ‖y.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hya
      have hnb' : ‖y.2.2.1 + y.2.1 • y.2.2.2‖ ≠ 0 := norm_ne_zero_iff.2 hyb
      have key : ‖y.2.2.1 + y.2.1 • y.2.2.2‖ ^ 2 = ‖y.2.2.1‖ ^ 2 +
          2 * (y.2.1 * ⟪y.2.2.1, y.2.2.2⟫) + y.2.1 ^ 2 * ‖y.2.2.2‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      match_scalars <;> field_simp
      all_goals linear_combination -key
    · have ht : q.2.1 = 0 := by fin_cases i; exacts [absurd hi hs, hi]
      have hz0 : m₁ q ≠ 0 := smul_ne_zero hs h1
      obtain ⟨H, V, hH, hVo, hqV, hHeq, hH0⟩ := hd.exists_directionQuotient (ψ := e)
        ((eventually_of_mem (isOpen_ball.mem_nhds (h.mem_ball h4)) fun z hz =>
          h.1.contMDiffAt hz)) (fun he => hz0 (h.1.2.1 (h.mem_ball h4) (mem_ball_self one_pos) he))
      have h12 : ∀ x : ℝ × ℝ × E₃ × E₃, m₂ x = m₁ x + x.2.1 • x.1 • x.2.2.2 := fun x => by
        simp only [hm₁, hm₂, smul_add]
        rw [smul_comm]
      obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1
        ((((hVo.preimage hc₁.continuous).eventually_mem hqV).and
          ((hVo.preimage hc₂.continuous).eventually_mem (show m₂ q ∈ V by
            rwa [h12, ht, zero_smul, add_zero]))).and
          ((hO.eventually_mem ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩).and
            (continuous_fst.continuousAt.eventually_ne hs)))
      have hD0 : ∀ x ∈ U, x.2.1 = 0 →
          (x.1 * ‖x.2.2.1‖ ^ 4) • H (m₁ x, x.2.1, x.1 • x.2.2.2) =
            infinityDirection x.2.1 x.2.2.1 x.2.2.2 := by
        intro x hx hxt
        obtain ⟨⟨hxV, -⟩, ⟨⟨⟨hxa, -⟩, -⟩, hxr, -⟩, hxs⟩ := hU x hx
        have hw : m₁ x ≠ 0 := smul_ne_zero hxs hxa
        rw [hxt, hH0 _ _ hxV]
        have hi : fderiv ℝ (EuclideanGeometry.inversion (0 : E₃) 1)
            (EuclideanGeometry.inversion 0 1 (m₁ x))
            (fderiv ℝ (EuclideanGeometry.inversion (0 : E₃) 1) (m₁ x) (x.1 • x.2.2.2)) =
              x.1 • x.2.2.2 := by
          set inv := EuclideanGeometry.inversion (0 : E₃) 1
          have hd1 : ∀ w : E₃, w ≠ 0 → DifferentiableAt ℝ inv w := fun w hw =>
            (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hw :
              ContDiffAt ℝ ∞ inv w).differentiableAt (by simp)
          have hiw : inv (m₁ x) ≠ 0 := fun h0 => hw (EuclideanGeometry.inversion_injective
            (0 : E₃) one_ne_zero (h0.trans (EuclideanGeometry.inversion_self 0 1).symm))
          have hh : inv ∘ inv = id :=
            funext fun y => EuclideanGeometry.inversion_inversion 0 one_ne_zero y
          have := fderiv_comp (m₁ x) (hd1 _ hiw) (hd1 _ hw)
          rw [hh, fderiv_id] at this
          exact (congrArg (fun L : E₃ →L[ℝ] E₃ => L (x.1 • x.2.2.2)) this).symm
        have hτ := h.2.2.2.2.2 (m₁ x) hw hxr
          (fderiv ℝ (EuclideanGeometry.inversion (0 : E₃) 1) (m₁ x) (x.1 • x.2.2.2))
        rw [hi] at hτ
        rw [← hτ, LinearEquiv.symm_apply_apply, fderiv_unitInversion hw, infinityDirection]
        have hxn : ‖x.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hxa
        simp only [hm₁, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
        match_scalars <;> field_simp
        ring
      have hcd : ContDiff ℝ ∞ fun x : ℝ × ℝ × E₃ × E₃ => x.1 * ‖x.2.2.1‖ ^ 4 := by
        have : (fun x : ℝ × ℝ × E₃ × E₃ => x.1 * ‖x.2.2.1‖ ^ 4) =
            fun x => x.1 * (‖x.2.2.1‖ ^ 2) ^ 2 := funext fun x => by ring
        rw [this]
        exact contDiff_fst.mul (((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst).pow 2)
      refine ⟨U, fun x => (x.1 * ‖x.2.2.1‖ ^ 4) • H (m₁ x, x.2.1, x.1 • x.2.2.2),
        fun x => x.2.1 / (x.1 * ‖x.2.2.1‖ ^ 4), hUo, hqU, ?_, ?_, fun x hx _ hpos => ?_,
        hG₀.differentiable (by simp) q, fun j _ => ⟨hD0 q hqU ht, ?_⟩⟩
      · exact (hcd.smul (hH.comp (hc₁.prodMk (contDiff_snd.fst.prodMk
          (contDiff_fst.smul contDiff_snd.snd.snd))))).contDiffOn
      · exact (hD0 q hqU ht).trans_ne hne
      · obtain ⟨-, ⟨⟨⟨hxa, -⟩, -⟩, -, -⟩, -⟩ := hU x hx
        have hx0 : 0 < x.1 := hpos 0
        have hxt : 0 < x.2.1 := hpos 1
        have hna : 0 < ‖x.2.2.1‖ := norm_pos_iff.2 hxa
        refine ⟨by positivity, ?_, ?_⟩
        · have hnum : DifferentiableAt ℝ (fun y : ℝ × ℝ × E₃ × E₃ => y.2.1) x :=
            differentiableAt_snd.fst
          simp only [div_eq_mul_inv]
          exact hnum.mul ((hcd.differentiable (by simp) x).inv
            (ne_of_gt (mul_pos hx0 (pow_pos hna 4))))
        filter_upwards [hUo.mem_nhds hx] with y hy
        obtain ⟨⟨hy1, hy2⟩, ⟨⟨⟨hya, -⟩, -⟩, -⟩, hys⟩ := hU y hy
        have hya' : ‖y.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hya
        show G (e (m₁ y), e (m₂ y)) = _
        rw [smul_smul, div_mul_cancel₀ _ (mul_ne_zero hys (pow_ne_zero 4 hya'))]
        have := hHeq (m₁ y) y.2.1 (y.1 • y.2.2.2) hy1
          ((h12 y) ▸ hy2)
        rwa [← h12] at this
      · rename_i hj
        fin_cases j
        · exact absurd hj hs
        · filter_upwards [hUo.mem_nhds hqU] with x hx hx0 using hD0 x hx hx0
  · rintro q ⟨-, -, h1, h2, h3, h4, h5⟩ i hi a b ha hb
    have hQd : ∀ v : ℝ × ℝ × E₃ × E₃,
        (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ × E₃ × E₃) I₂ Q q v) =
          ((show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) e (m₁ q) (fderiv ℝ m₁ q v)),
            (show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) e (m₂ q) (fderiv ℝ m₂ q v))) := fun v =>
      mfderiv_pair_apply (m₁ := m₁) (m₂ := m₂)
        ((h.1.contMDiffAt (h.mem_ball h4)).mdifferentiableAt (by simp))
        ((h.1.contMDiffAt (h.mem_ball h5)).mdifferentiableAt (by simp))
        (hc₁.differentiable (by simp) q) (hc₂.differentiable (by simp) q) v
    have d₁ : ∀ v : ℝ × ℝ × E₃ × E₃, fderiv ℝ m₁ q v = q.1 • v.2.2.1 + v.1 • q.2.2.1 := fun v => by
      rw [hm₁, ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fun_smul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.fst).fderiv]
      simp
    have d₂ : ∀ v : ℝ × ℝ × E₃ × E₃, fderiv ℝ m₂ q v = q.1 • (v.2.2.1 + (q.2.1 • v.2.2.2 +
        v.2.1 • q.2.2.2)) + v.1 • (q.2.2.1 + q.2.1 • q.2.2.2) := fun v => by
      rw [hm₂, ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fun_smul
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.fst.fun_add
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst.fun_smul
            (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.snd))).fderiv]
      simp
    fin_cases i
    · have hq : q.1 = 0 := hi
      have z₁ : m₁ q = 0 := by simp [hm₁, hq]
      show β (e (m₁ q), e (m₂ q)) _ = 0
      rw [z₁]
      refine hd.apply_left _ _ fun j => ?_
      have key : ∀ v : ℝ × ℝ × E₃ × E₃, v.1 = 0 →
          (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ × E₃ × E₃) I₂ Q q v).1 = 0 := fun v hv => by
        rw [hQd, d₁]
        simp [hq, hv]
        exact map_zero _
      fin_cases j
      · exact key a ha
      · exact key b hb
    · have ht : q.2.1 = 0 := hi
      have z₂ : m₂ q = m₁ q := by simp [hm₁, hm₂, ht]
      show β (e (m₁ q), e (m₂ q)) _ = 0
      rw [z₂]
      refine hd.apply_diag _ _ fun j => ?_
      have key : ∀ v : ℝ × ℝ × E₃ × E₃, v.2.1 = 0 →
          (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ × E₃ × E₃) I₂ Q q v).1 =
            (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ × E₃ × E₃) I₂ Q q v).2 := fun v hv => by
        rw [hQd, d₁, d₂, z₂]
        simp [ht, hv]
        rfl
      fin_cases j
      · exact key a ha
      · exact key b hb

/-- **Both points at infinity, the first faster.** -/
theorem hasFasterInfinityValue [T2Space M] (hd : IsDirectionDecomposition e r τ η G β N)
    (h : IsStandardAtInfinity o e r τ) : HasFasterInfinityValue η e r := by
  have hr := h.2.1
  set m₁ : ℝ × ℝ × E₃ × E₃ → E₃ := fun q => (q.1 * q.2.1) • q.2.2.1 with hm₁
  set m₂ : ℝ × ℝ × E₃ × E₃ → E₃ := fun q => q.1 • q.2.2.2 with hm₂
  set Q : ℝ × ℝ × E₃ × E₃ → M × M := fun q => (e (m₁ q), e (m₂ q))
  have hc₁ : ContDiff ℝ ∞ m₁ := (contDiff_fst.mul contDiff_snd.fst).smul contDiff_snd.snd.fst
  have hc₂ : ContDiff ℝ ∞ m₂ := contDiff_fst.smul contDiff_snd.snd.snd
  set O : Set (ℝ × ℝ × E₃ × E₃) := {q | ((q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0) ∧
    q.2.1 • q.2.2.1 ≠ q.2.2.2) ∧ ‖m₁ q‖ < r ∧ ‖m₂ q‖ < r}
  have hO : IsOpen O := (((isOpen_compl_singleton.preimage continuous_snd.snd.fst).inter
    (isOpen_compl_singleton.preimage continuous_snd.snd.snd)).inter
      (isOpen_ne_fun (continuous_snd.fst.smul continuous_snd.snd.fst) continuous_snd.snd.snd)).inter
    ((isOpen_lt hc₁.continuous.norm continuous_const).inter
      (isOpen_lt hc₂.continuous.norm continuous_const))
  refine hd.hasBoundaryValue ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro q ⟨h0, h0', h1, h2, h3, h4, h5⟩
    have hlim : Tendsto (fun s : ℝ => q + s • ((1, 1, 0) : ℝ × ℝ × E₃ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((1, 1, 0) : ℝ × ℝ × E₃ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (hO.mem_nhds ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩), self_mem_nhdsWithin]
      with s hs hs0
    have hs' : (0 : ℝ) < s := hs0
    set x := q + s • ((1, 1, 0) : ℝ × ℝ × E₃ × E₃) with hx
    have p₁ : 0 < x.1 := by rw [hx]; simp; linarith
    have p₂ : 0 < x.2.1 := by rw [hx]; simp; linarith
    exact ⟨⟨p₁.le, p₂.le, hs.1.1.1, hs.1.1.2, hs.1.2, hs.2.1, hs.2.2⟩,
      Fin.forall_fin_two.2 ⟨p₁, p₂⟩⟩
  · intro q hq
    exact Fin.forall_fin_two.2 ⟨hq.1, hq.2.1⟩
  · rintro q ⟨h0, h0', h1, h2, h3, h4, h5⟩
    exact (hO.eventually_mem ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩).mono fun x hx =>
      ((h.1.contMDiffAt (h.mem_ball hx.2.1)).comp x hc₁.contMDiff.contMDiffAt).prodMk
        ((h.1.contMDiffAt (h.mem_ball hx.2.2)).comp x hc₂.contMDiff.contMDiffAt)
  · rintro q ⟨-, -, h1, h2, h3, h4, h5⟩ hpos
    have hs : q.1 ≠ 0 := (hpos 0).ne'
    have ht : q.2.1 ≠ 0 := (hpos 1).ne'
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · have := h.1.2.1 (h.mem_ball h4) (h.mem_ball h5) he
      rw [← smul_smul] at this
      exact h3 (smul_right_injective E₃ hs this)
    · exact smul_ne_zero (mul_ne_zero hs ht) h1
        (h.1.2.1 (h.mem_ball h4) (mem_ball_self one_pos) he)
    · exact smul_ne_zero hs h2 (h.1.2.1 (h.mem_ball h5) (mem_ball_self one_pos) he)
  · intro q hq i hi
    refine Or.inr (Or.inl (congrArg e ?_))
    show (q.1 * q.2.1) • q.2.2.1 = 0
    fin_cases i
    · rw [show q.1 = 0 from hi, zero_mul, zero_smul]
    · rw [show q.2.1 = 0 from hi, mul_zero, zero_smul]
  · rintro q ⟨hq0, hqt, h1, h2, h3, h4, h5⟩ i hi
    have hG₀ : ContDiff ℝ ∞ fun x : ℝ × ℝ × E₃ × E₃ =>
        fasterInfinityDirection x.2.1 x.2.2.1 x.2.2.2 := by
      unfold fasterInfinityDirection
      exact ((contDiff_snd.fst.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst)).smul
        contDiff_snd.snd.snd).sub (((contDiff_norm_sq ℝ).comp contDiff_snd.snd.snd).smul
          contDiff_snd.snd.fst)
    have hne := fasterInfinityDirection_ne_zero (t := q.2.1) h1 h2 h3
    have hzero : q.1 * q.2.1 = 0 := by
      fin_cases i
      · rw [show q.1 = 0 from hi, zero_mul]
      · rw [show q.2.1 = 0 from hi, mul_zero]
    have hsmall₁ : ∀ᶠ x in 𝓝 q, ‖m₁ x‖ < r / 16 := by
      refine hc₁.continuous.norm.continuousAt.eventually (gt_mem_nhds ?_)
      simp [hm₁, hzero]
      linarith
    have hcden : ContDiff ℝ ∞ fun x : ℝ × ℝ × E₃ × E₃ =>
        x.1 * x.2.1 * (‖x.2.2.1‖ ^ 2 * ‖x.2.2.2‖ ^ 2) :=
      (contDiff_fst.mul contDiff_snd.fst).mul (((contDiff_norm_sq ℝ).comp
        contDiff_snd.snd.fst).mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.snd))
    by_cases hs : q.1 = 0
    · have hsmall₂ : ∀ᶠ x in 𝓝 q, ‖m₂ x‖ < r / 16 := by
        refine hc₂.continuous.norm.continuousAt.eventually (gt_mem_nhds ?_)
        simp [hm₂, hs]
        linarith
      obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1
        ((hsmall₁.and hsmall₂).and (hO.eventually_mem ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩))
      refine ⟨U, _, fun x => (x.1 * x.2.1 * (‖x.2.2.1‖ ^ 2 * ‖x.2.2.2‖ ^ 2))⁻¹, hUo, hqU,
        hG₀.contDiffOn, hne, fun x hx _ hpos => ?_, hG₀.differentiable (by simp) q,
        fun j _ => ⟨rfl, Eventually.of_forall fun x _ => rfl⟩⟩
      obtain ⟨-, ⟨⟨hxa, hxb⟩, -⟩, -⟩ := hU x hx
      have hx0 : 0 < x.1 := hpos 0
      have hxt : 0 < x.2.1 := hpos 1
      have hna : 0 < ‖x.2.2.1‖ := norm_pos_iff.2 hxa
      have hnb : 0 < ‖x.2.2.2‖ := norm_pos_iff.2 hxb
      refine ⟨by positivity, (hcden.differentiable (by simp) x).inv (by positivity), ?_⟩
      filter_upwards [hUo.mem_nhds hx, continuous_fst.continuousAt.eventually_ne hx0.ne',
        continuous_snd.fst.continuousAt.eventually_ne hxt.ne'] with y hy hy0 hyt
      obtain ⟨⟨hy1, hy2⟩, ⟨⟨hya, hyb⟩, -⟩, -⟩ := hU y hy
      show G (e (m₁ y), e (m₂ y)) = _
      rw [hd.apply_eq _ _ (Or.inl (mem_image_of_mem e (mem_ball_zero_iff.2 hy1))),
        h.invertedEndField_apply (by linarith), h.invertedEndField_apply (by linarith),
        EuclideanGeometry.inversion_def, fasterInfinityDirection]
      simp only [hm₁, hm₂, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
        norm_smul, Real.norm_eq_abs, smul_smul, mul_pow, div_pow, one_pow, sq_abs]
      have hna' : ‖y.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hya
      have hnb' : ‖y.2.2.2‖ ≠ 0 := norm_ne_zero_iff.2 hyb
      match_scalars <;> field_simp
    · have ht : q.2.1 = 0 := (mul_eq_zero.1 hzero).resolve_left hs
      have hy₀ : e (m₂ q) ≠ e 0 := fun he =>
        smul_ne_zero hs h2 (h.1.2.1 (h.mem_ball h5) (mem_ball_self one_pos) he)
      have hQ₂ : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × E₃ × E₃) (𝓡 3) ∞ (fun y => e (m₂ y)) x :=
        fun x hx => (h.1.contMDiffAt (h.mem_ball hx.2.2)).comp x hc₂.contMDiff.contMDiffAt
      have hqO : q ∈ O := ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1
        ((hsmall₁.and ((hQ₂ q hqO).continuousAt.eventually_ne hy₀)).and (hO.eventually_mem hqO))
      refine ⟨U, fun x => (x.1 * x.2.1 * (‖x.2.2.1‖ ^ 2 * ‖x.2.2.2‖ ^ 2)) •
          invertedEndField e r (e (m₂ x)) - ‖x.2.2.2‖ ^ 2 • x.2.2.1,
        fun x => (x.1 * x.2.1 * (‖x.2.2.1‖ ^ 2 * ‖x.2.2.2‖ ^ 2))⁻¹, hUo, hqU,
        fun x hx => ?_, ?_, fun x hx _ hpos => ?_, hG₀.differentiable (by simp) q,
        fun j hj => ⟨?_, ?_⟩⟩
      · obtain ⟨⟨-, hx2⟩, hxO⟩ := hU x hx
        exact ((hcden.contDiffAt.smul (contMDiffAt_iff_contDiffAt.1
          ((h.contMDiffAt_invertedEndField hx2).comp x (hQ₂ x hxO)))).sub
          (((contDiff_norm_sq ℝ).comp contDiff_snd.snd.snd).smul
            contDiff_snd.snd.fst).contDiffAt).contDiffWithinAt
      · simp [ht, h1, h2]
      · obtain ⟨-, ⟨⟨hxa, hxb⟩, -⟩, -⟩ := hU x hx
        have hx0 : 0 < x.1 := hpos 0
        have hxt : 0 < x.2.1 := hpos 1
        have hna : 0 < ‖x.2.2.1‖ := norm_pos_iff.2 hxa
        have hnb : 0 < ‖x.2.2.2‖ := norm_pos_iff.2 hxb
        refine ⟨by positivity, (hcden.differentiable (by simp) x).inv (by positivity), ?_⟩
        filter_upwards [hUo.mem_nhds hx, continuous_fst.continuousAt.eventually_ne hx0.ne',
          continuous_snd.fst.continuousAt.eventually_ne hxt.ne'] with y hy hy0 hyt
        obtain ⟨⟨hy1, -⟩, ⟨⟨hya, hyb⟩, -⟩, -⟩ := hU y hy
        show G (e (m₁ y), e (m₂ y)) = _
        rw [hd.apply_eq _ _ (Or.inl (mem_image_of_mem e (mem_ball_zero_iff.2 hy1))),
          h.invertedEndField_apply (w := m₁ y) (by linarith), EuclideanGeometry.inversion_def]
        simp only [hm₁, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
          norm_smul, Real.norm_eq_abs, smul_smul, mul_pow, div_pow, one_pow, sq_abs]
        have hna' : ‖y.2.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hya
        have hnb' : ‖y.2.2.2‖ ≠ 0 := norm_ne_zero_iff.2 hyb
        match_scalars <;> field_simp
      · simp [fasterInfinityDirection, ht]
      · fin_cases j
        · exact absurd hj hs
        · refine Eventually.of_forall fun x hx => ?_
          have hx0 : x.2.1 = 0 := hx
          simp [fasterInfinityDirection, hx0]
  · rintro q ⟨-, -, h1, h2, h3, h4, h5⟩ i hi a b ha hb
    have hQd : ∀ v : ℝ × ℝ × E₃ × E₃,
        (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ × E₃ × E₃) I₂ Q q v) =
          ((show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) e (m₁ q) (fderiv ℝ m₁ q v)),
            (show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) e (m₂ q) (fderiv ℝ m₂ q v))) := fun v =>
      mfderiv_pair_apply (m₁ := m₁) (m₂ := m₂)
        ((h.1.contMDiffAt (h.mem_ball h4)).mdifferentiableAt (by simp))
        ((h.1.contMDiffAt (h.mem_ball h5)).mdifferentiableAt (by simp))
        (hc₁.differentiable (by simp) q) (hc₂.differentiable (by simp) q) v
    have d₁ : ∀ v : ℝ × ℝ × E₃ × E₃, fderiv ℝ m₁ q v =
        (q.1 * q.2.1) • v.2.2.1 + (q.1 * v.2.1 + q.2.1 * v.1) • q.2.2.1 := fun v => by
      rw [hm₁, (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fun_mul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst).fun_smul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.fst).fderiv]
      simp
    have hz : q.1 * q.2.1 = 0 ∧
        ∀ v : ℝ × ℝ × E₃ × E₃, twoDepths (E₃ × E₃) i v = 0 → fderiv ℝ m₁ q v = 0 := by
      fin_cases i
      · have hq : q.1 = 0 := hi
        refine ⟨by rw [hq, zero_mul], fun v hv => ?_⟩
        have hv' : v.1 = 0 := hv
        simp [d₁, hq, hv']
      · have ht : q.2.1 = 0 := hi
        refine ⟨by rw [ht, mul_zero], fun v hv => ?_⟩
        have hv' : v.2.1 = 0 := hv
        simp [d₁, ht, hv']
    have z₁ : m₁ q = 0 := by simp [hm₁, hz.1]
    show β (e (m₁ q), e (m₂ q)) _ = 0
    rw [z₁]
    refine hd.apply_left _ _ fun j => ?_
    have key : ∀ v : ℝ × ℝ × E₃ × E₃, twoDepths (E₃ × E₃) i v = 0 →
        (show E₃ × E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ × E₃ × E₃) I₂ Q q v).1 = 0 := fun v hv => by
      rw [hQd, hz.2 v hv]
      exact map_zero _
    fin_cases j
    · exact key a ha
    · exact key b hb

end IsDirectionDecomposition

end Manifold

end
