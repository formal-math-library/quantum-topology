/-
Flat coordinates along the ray of a handle of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExists
import Canon.Lemmas.SeibergWitten.VortexEnd.CubicChart

/-!
# Flat coordinates along the ray of a handle

A handle is flat along a ray that begins at its zero. If an exact field is a handle near one of its
zeros, up to a scale and a sign, then this ray has flat coordinates as the approximate solutions
along surfaces need them.

## Main definitions

* `SeibergWitten.HeegaardPlug.rayBox`: the domain of the coordinates.
* `SeibergWitten.HeegaardPlug.IsRayChart`: the coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.exists_flatChart`: they exist.
* `SeibergWitten.HeegaardPlug.IsRayChart.isCubic`: the zero is of third order along the ray.
-/

open Complex Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The points at the distance less than `δ` from the axis, between `r` and `r'`, if the axis runs
in the direction `σ` and lengths are multiplied by `μ`. -/
def rayBox (σ μ r r' δ : ℝ) : Set (ℝ × ℂ) := {p | σ * p.1 ∈ Ioo (μ * r) (μ * r') ∧ ‖p.2‖ < μ * δ}

/-- These are the flat coordinates along a ray that runs in the direction `σ` from a zero with the
coordinates `φ`, up to the length `l`. Lengths are multiplied by `μ`, and `k` is the speed along the
ray. -/
structure IsRayChart {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {F : M → Fin 3 → ℝ} (Z : VortexEnd.FlatChart he u F)
    (φ : EuclideanSpace ℝ (Fin 3) → M) (k : ℝ → ℝ) (σ μ l δ : ℝ) : Prop where
  rate_eq : Z.rate = (-(σ / (2 * μ)) : ℝ) * I
  length_eq (t : ℝ) : Z.length t = k (σ * t / μ)
  toFun_eq (p : ℝ × ℂ) :
    Z.toFun p = φ (spacePoint ((σ * p.1 + p.2.re * I) / μ, σ * p.2.im / μ))
  region_eq : Z.region = rayBox σ μ (-1 / 4) l δ

/-- Boxes are open. -/
private theorem isOpen_rayBox (σ μ r r' ε : ℝ) : IsOpen (rayBox σ μ r r' ε) :=
  (isOpen_Ioo.preimage (f := fun p : ℝ × ℂ => σ * p.1) (by fun_prop)).inter
    (isOpen_lt (f := fun p : ℝ × ℂ => ‖p.2‖) (by fun_prop) continuous_const)

/-- **The zero is of third order** along the ray. -/
theorem IsRayChart.isCubic {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {F : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u F}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ μ l δ : ℝ} (h : IsRayChart Z φ k σ μ l δ)
    (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hl : 0 < l) (hδ : 0 < δ)
    (hk : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 (0 : ℝ), k t = c * t ^ 3) : Z.IsCubic := by
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn (t : ℝ) : |t| = |σ * t| := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨c₀, hc₀, h1⟩ := hk
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨R, hR, h3⟩ := Metric.isOpen_iff.1 (isOpen_rayBox σ μ (-1 / 4) l δ) 0
    ⟨by rw [Prod.fst_zero, mul_zero]; constructor <;> nlinarith, by
      rw [Prod.snd_zero, norm_zero]; positivity⟩
  refine ⟨σ, μ⁻¹, c₀ / μ ^ 2, min R (μ * ε), hσ, inv_pos.2 hμ, by positivity,
    lt_min hR (by positivity), (ball_subset_ball (min_le_left _ _)).trans (h.region_eq ▸ h3), ?_,
    fun t ht => ?_⟩
  · have h0 : (μ : ℂ) ≠ 0 := by simpa using hμ.ne'
    rw [h.rate_eq]
    push_cast
    field_simp
    linear_combination (-σ : ℂ) * I_sq
  · have h4 : k (σ * t / μ) = c₀ * (σ * t / μ) ^ 3 := by
      refine h2 (y := σ * t / μ) ?_
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, ← hσn, abs_of_pos hμ, div_lt_iff₀' hμ]
      exact ht.trans_le (min_le_right _ _)
    rw [h.length_eq, h4]
    field_simp
    linear_combination (σ * t ^ 3) * hσ1

/-- **The points of the ray** in these coordinates. -/
theorem IsRayChart.exists_toFun_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {F : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u F}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ μ l δ : ℝ} (h : IsRayChart Z φ k σ μ l δ)
    (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hδ : 0 < δ) {r : ℝ} (hr : r ∈ Ico 0 l) :
    ∃ t, (t, 0) ∈ Z.region ∧ Z.length t = k r ∧ Z.toFun (t, 0) = φ (spacePoint (r, 0)) := by
  have h1 : σ * (σ * (μ * r)) = μ * r := by rcases hσ with rfl | rfl <;> ring
  refine ⟨σ * (μ * r), ?_, ?_, ?_⟩
  · rw [h.region_eq]
    refine ⟨?_, by simpa using mul_pos hμ hδ⟩
    rw [h1]
    exact ⟨mul_lt_mul_of_pos_left (by linarith [hr.1]) hμ, mul_lt_mul_of_pos_left hr.2 hμ⟩
  · rw [h.length_eq, h1, mul_div_cancel_left₀ _ hμ.ne']
  · have h2 : ((σ : ℂ) * (σ * (μ * r) : ℝ)) / μ = r := by
      rw [← ofReal_mul, h1, ← ofReal_div, mul_div_cancel_left₀ _ hμ.ne']
    rw [h.toFun_eq]
    simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero, mul_zero, zero_div]
    rw [h2]

/-- **Flat coordinates along the ray of a handle.** -/
theorem ExactField.IsScaled.exists_flatChart {N : ExactField o} {w d : ℝ} {H : Handle w d}
    {σ μ B l : ℝ} {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (h : N.IsScaled H.toExactField σ μ B φ) (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ)
    (hl : 1 ≤ l) (hlB : l + 1 ≤ B) (hH : ∀ t ≤ l, H.rate t = 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4)
    (hray : H.toExactField.IsFlatRay 1 1 l (2 * δ) H.speed H.rate spacePoint)
    {u : (y : M) → TangentSpace (𝓡 3) y} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hu : ∀ y ∈ φ.target, direction N.isFrame u y = n) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hnx : imQ ![σ, 0, 0] * x = -(x * imQ n)) :
    ∃ Z : VortexEnd.FlatChart N.isFrame u N.field, Z.line = ![σ, 0, 0] ∧ Z.spinor = x ∧
      ‖Z.rate‖ = (2 * μ)⁻¹ ∧ Z.source = rayBox σ μ (-1 / 2) l (2 * δ) ∧
        IsRayChart Z φ H.speed σ μ (l - 1 / 4) δ := by
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn (t : ℝ) : |t| = |σ * t| := by rcases hσ with rfl | rfl <;> simp
  have hm : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by simp [Fin.sum_univ_three, dotProduct]
  have hv : (![σ, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![σ, 0, 0] = 1 := by
    simp [Fin.sum_univ_three, dotProduct, hσ1]
  have hvm : (![σ, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0] = ![0, 0, σ] := by
    ext k
    fin_cases k <;> simp [crossProduct]
  -- the coordinates on the space of the handle
  let A : (ℝ × ℂ) →L[ℝ] ℂ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun p => ((σ * p.1 + p.2.re * I) / μ, σ * p.2.im / μ)
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_ <;> simp <;> ring
      map_smul' := fun r q => by
        refine Prod.ext ?_ ?_ <;> simp <;> ring }
  have hA (p : ℝ × ℂ) : (A p).1.re = σ * p.1 / μ ∧ (A p).1.im = p.2.re / μ ∧
      (A p).2 = σ * p.2.im / μ := by simp [A]
  have hAn (p : ℝ × ℂ) : ‖spacePoint (A p)‖ ^ 2 = (σ * p.1 / μ) ^ 2 + (‖p.2‖ / μ) ^ 2 := by
    obtain ⟨h1, h2, h3⟩ := hA p
    rw [norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply, h1, h2, h3, div_pow ‖p.2‖,
      ← normSq_eq_norm_sq, normSq_apply]
    field_simp
    linear_combination (p.2.im ^ 2) * hσ1
  let D : Set (ℝ × ℂ) := rayBox σ μ (-1 / 2) l (2 * δ)
  have hD {p : ℝ × ℂ} (hp : p ∈ D) : σ * p.1 / μ ∈ Ioo (-1 / 2) l ∧ ‖p.2‖ / μ < 2 * δ :=
    ⟨⟨(lt_div_iff₀' hμ).2 hp.1.1, (div_lt_iff₀' hμ).2 hp.1.2⟩, (div_lt_iff₀' hμ).2 hp.2⟩
  have hs {p : ℝ × ℂ} (hp : p ∈ D) :
      A p ∈ rayDomain l (2 * δ) ∧ spacePoint (A p) ∈ ball 0 B := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hD hp
    obtain ⟨h4, h5, h6⟩ := hA p
    have h7 : 0 ≤ ‖p.2‖ / μ := by positivity
    refine ⟨?_, mem_ball_zero_iff.2 ((abs_lt_of_sq_lt_sq' ?_ (by linarith)).2)⟩
    · obtain h0 | h0 := le_or_gt (σ * p.1 / μ) 0
      · left
        rw [mem_ofPred_eq, ← norm_spacePoint_sq, hAn]
        nlinarith
      · refine Or.inr ⟨h4 ▸ ⟨h0, h2⟩, ?_, ?_⟩
        · rw [h5, abs_div, abs_of_pos hμ]
          exact (div_le_div_of_nonneg_right (abs_re_le_norm _) hμ.le).trans_lt h3
        · rw [h6, abs_div, abs_of_pos hμ, ← hσn]
          exact (div_le_div_of_nonneg_right (abs_im_le_norm _) hμ.le).trans_lt h3
    · rw [hAn]
      nlinarith
  have hφ {p : ℝ × ℂ} (hp : p ∈ D) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (spacePoint (A p)) :=
    h.isSmoothChart.contMDiffOn.contMDiffAt
      (φ.open_source.mem_nhds (h.source_eq ▸ (hs hp).2))
  have hbox := isOpen_rayBox σ μ
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => spacePoint (A p) :=
    (isBoundedLinearMap_spacePoint.contDiff.comp A.contDiff).contMDiff
  have hG' (p : ℝ × ℂ) : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => spacePoint (A p)) p
      (isBoundedLinearMap_spacePoint.toContinuousLinearMap.comp A) :=
    (isBoundedLinearMap_spacePoint.toContinuousLinearMap.comp A).hasMFDerivAt
  let f (p : ℝ × ℂ) : M := φ (spacePoint (A p))
  have hf : IsFlatRegion N.frame ![σ, 0, 0] ![0, 1, 0] D f := by
    refine ⟨hbox _ _ _, fun p hp => ?_, hv, hm, by simp, fun p hp q => ?_⟩
    · exact ((hφ hp).comp p hG.contMDiffAt).contMDiffWithinAt
    · have h1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p q =
          mfderiv (𝓡 3) (𝓡 3) φ (spacePoint (A p)) (spacePoint (A q)) :=
        congrArg (fun L : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L q)
          (((hφ hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp p (hG' p)).mfderiv
      have h2 : spacePoint (A q) =
          H.vector ![(A q).1.re, (A q).1.im, (A q).2] (spacePoint (A p)) := by
        have h2 := hray.mfderiv_apply _ (hs hp).1 (A q)
        rw [mfderiv_eq_fderiv, isBoundedLinearMap_spacePoint.fderiv] at h2
        simp only [one_mul] at h2
        exact h2
      rw [h1, h2, ExactField.vector, map_sum, hvm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, h.mfderiv_frame _ (hs hp).2, smul_smul]
      congr 1
      obtain ⟨h3, h4, h5⟩ := hA q
      fin_cases k <;> simp [h3, h4, h5] <;> field_simp
  let c (t : ℝ) : ℝ := H.speed (σ * t / μ)
  have hc (t : ℝ) : deriv c t = σ / μ * deriv H.speed (σ * t / μ) := by
    have h1 : c = fun t => H.speed (σ / μ * t) := by
      ext t
      rw [div_mul_eq_mul_div]
    rw [h1, deriv_comp_mul_left, smul_eq_mul, div_mul_eq_mul_div σ μ t]
  let r : ℂ := ⟨0, -(σ / (2 * μ))⟩
  have hr' : r = (-(σ / (2 * μ)) : ℝ) * I := by
    refine Complex.ext ?_ ?_
    · rw [re_ofReal_mul, I_re, mul_zero]
    · rw [im_ofReal_mul, I_im, mul_one]
  have hr : ‖r‖ = (2 * μ)⁻¹ := by
    rw [hr', norm_mul, norm_I, mul_one, norm_real, norm_neg, norm_div, Real.norm_eq_abs, hσn, hσ1,
      abs_one, Real.norm_of_nonneg (by positivity), one_div]
  have hr0 : r ≠ 0 := by
    rw [← norm_pos_iff, hr]
    positivity
  have hF (p : ℝ × ℂ) (hp : p ∈ D) : N.field (f p) = c p.1 • ![σ, 0, 0] +
      (2 * I * acrossField c r p).re • ![0, 1, 0] +
        (2 * I * acrossField c r p).im • (![σ, 0, 0] ⨯₃ ![0, 1, 0]) := by
    obtain ⟨h3, h4, h5⟩ := hA p
    refine (h.field_apply _ (hs hp).2).trans ?_
    rw [hray.field_apply _ (hs hp).1, hH _ (h3 ▸ (hD hp).1.2.le), hvm, h3, h4, h5]
    ext k
    fin_cases k
    · simp [c, mul_comm]
    · simp [acrossField, hc, r]
      ring
    · simp [acrossField, hc, r]
      ring
  have hK {r r' ε : ℝ} : IsCompact {p : ℝ × ℂ | σ * p.1 ∈ Icc r r' ∧ ‖p.2‖ ≤ ε} := by
    have h1 : IsClosed {p : ℝ × ℂ | σ * p.1 ∈ Icc r r' ∧ ‖p.2‖ ≤ ε} :=
      (isClosed_Icc.preimage (f := fun p : ℝ × ℂ => σ * p.1) (by fun_prop)).inter
        (isClosed_le (f := fun p : ℝ × ℂ => ‖p.2‖) (by fun_prop) continuous_const)
    refine isCompact_of_isClosed_isBounded h1 (isBounded_closedBall.subset
      fun p hp => (mem_closedBall_zero_iff (r := max (max |r| |r'|) ε)).2 ?_)
    rw [Prod.norm_def, Real.norm_eq_abs, hσn]
    exact max_le_max (abs_le_max_abs_abs hp.1.1 hp.1.2) hp.2
  have hsub : closure (rayBox σ μ (-1 / 4) (l - 1 / 4) δ) ⊆
      {p : ℝ × ℂ | σ * p.1 ∈ Icc (μ * (-1 / 4)) (μ * (l - 1 / 4)) ∧ ‖p.2‖ ≤ μ * δ} :=
    closure_minimal (fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.le⟩) hK.isClosed
  refine ⟨⟨![σ, 0, 0], ![0, 1, 0], n, -(imQ ![0, 0, 1] * x), D, f, r, c,
    rayBox σ μ (-1 / 4) (l - 1 / 4) δ, ⟨hf, fun p hp q hq hpq => ?_,
      ⟨hv, hn, norm_one, ?_, ?_, ?_, ?_, ?_⟩,
      fun p hp => hu _ (φ.map_source (h.source_eq ▸ (hs hp).2)), hr0, ?_, hF⟩,
    hbox _ _ _, hK.of_isClosed_subset isClosed_closure hsub, fun p hp => ?_, fun t z hz => ?_⟩,
    rfl, ?_, hr, rfl, hr', fun t => rfl, fun p => rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hA p
    obtain ⟨h4, h5, h6⟩ := hA q
    have h7 : spacePoint (A p) = spacePoint (A q) :=
      φ.injOn (h.source_eq ▸ (hs hp).2) (h.source_eq ▸ (hs hq).2) hpq
    have h8 : A p = A q := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simpa [spacePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h7
      · simpa [spacePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h7
      · simpa [spacePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h7
    have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ1
    rw [h8, h4, div_left_inj' hμ.ne', mul_right_inj' hσ0] at h1
    rw [h8, h5, div_left_inj' hμ.ne'] at h2
    rw [h8, h6, div_left_inj' hμ.ne', mul_right_inj' hσ0] at h3
    exact Prod.ext h1.symm (Complex.ext h2.symm h3.symm)
  · exact LargeField.norm_imQ hm
  · rw [norm_neg, norm_mul, hx, mul_one]
    exact LargeField.norm_imQ (by simp [Fin.sum_univ_three, dotProduct])
  · simp [Quaternion.inner_def, imQ_re]
  · simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · have h1 : imQ ![σ, 0, 0] * imQ ![0, 0, 1] = -(imQ ![0, 0, 1] * imQ ![σ, 0, 0]) := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc, hnx, mul_neg, neg_mul, mul_assoc]
  · exact H.isRayProfile.contDiff_length.comp (by fun_prop)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hsub hp
    exact ⟨⟨by nlinarith, by nlinarith⟩, h3.trans_lt (by nlinarith)⟩
  · exact ⟨hz.1, (norm_neg z).trans_lt hz.2⟩
  · have h1 : r / ‖r‖ = (-σ : ℝ) * I := by
      have h0 : (μ : ℂ) ≠ 0 := by simpa using hμ.ne'
      rw [hr, hr']
      push_cast
      field_simp
    have h2 : lineValue n (r / ‖r‖) = σ • imQ n := by
      rw [h1, lineValue_eq]
      simp
    have h3 : σ • (imQ ![0, 1, 0] * imQ ![0, 0, 1]) = imQ ![σ, 0, 0] := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    change -(imQ ![0, 1, 0] * -(imQ ![0, 0, 1] * x) * lineValue n (r / ‖r‖)) = x
    rw [h2, mul_neg, neg_mul, neg_neg, ← mul_assoc, mul_smul_comm, ← smul_mul_assoc,
      ← smul_mul_assoc, h3, hnx, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg,
      mul_one, neg_neg]

end SeibergWitten.HeegaardPlug
