/-
Explicit sections of the spinor line bundle near a flat ray that starts at a zero of the field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatCalculus

/-!
# Explicit sections near a zero of the field

A field is flat near a ray that starts at one of its zeros. If the direction of the spinors is
constant there, the part `α` of a constant spinor that belongs to `β` on the ray is a section of the
spinor line bundle whose zeros are the ray.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsFlatRay.isFlatRegion`: flat coordinates near the ray.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatRay.mem_ray_of_alphaPart_eq_zero`: the zeros.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatRay.isSectionAt`: the derivative at the zeros.
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {E : ExactField o}
  {u : (x : M) → TangentSpace (𝓡 3) x} {σ ρ l δ : ℝ} {k m : ℝ → ℝ} {f : ℂ × ℝ → M}

/-- The part `α` of a spinor that belongs to `β` for the field `a`. -/
private theorem alphaPart_eq {v a n : Fin 3 → ℝ} {w : ℍ[ℝ]} (h : imQ a * w = -(w * imQ n)) :
    alphaPart v n w = (1 / 2 : ℝ) • ((1 + imQ v * imQ a) * w) := by
  rw [alphaPart, mul_assoc, ← neg_neg (w * imQ n), ← h]
  noncomm_ring

/-- This part is zero for the field `a` only. -/
theorem alphaPart_eq_zero_iff {v a n : Fin 3 → ℝ} {w : ℍ[ℝ]} (ha : a ⬝ᵥ a = 1)
    (hw : w ≠ 0) (h : imQ a * w = -(w * imQ n)) : alphaPart v n w = 0 ↔ v = a := by
  rw [alphaPart_eq h, smul_eq_zero, or_iff_right (by norm_num), mul_eq_zero, or_iff_left hw]
  have h1 := imQ_mul_self_of_dotProduct_self ha
  refine ⟨fun h2 => ?_, fun h2 => by rw [h2, h1, add_neg_cancel]⟩
  have h3 : (1 + imQ v * imQ a) * imQ a = imQ a - imQ v := by
    rw [add_mul, mul_assoc, h1]
    noncomm_ring
  rw [h2, zero_mul] at h3
  have h4 : imQ v = imQ a := (sub_eq_zero.1 h3.symm).symm
  ext i
  fin_cases i
  exacts [congrArg QuaternionAlgebra.imI h4, congrArg QuaternionAlgebra.imJ h4,
    congrArg QuaternionAlgebra.imK h4]

/-- A field that is flat near a ray is so near a part of it. -/
theorem ExactField.IsFlatRay.mono (h : E.IsFlatRay σ ρ l δ k m f) {l' δ' : ℝ} (hl : l' ≤ l)
    (hδ : δ' ≤ δ) : E.IsFlatRay σ ρ l' δ' k m f := by
  have h1 : rayDomain l' δ' ⊆ rayDomain l δ := union_subset_union_right _
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_le hl⟩, hp.2.1.trans_le hδ, hp.2.2.trans_le hδ⟩
  exact ⟨h.contMDiffOn.mono h1, fun p hp => h.mfderiv_apply p (h1 hp),
    fun p hp => h.field_apply p (h1 hp)⟩

/-- The coordinates near a ray are those of an open set. -/
theorem isOpen_rayDomain : IsOpen (rayDomain l δ) := by
  have h1 : Continuous fun p : ℂ × ℝ => p.1.re := by fun_prop
  have h2 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
  have h3 : Continuous fun p : ℂ × ℝ => |p.2| := by fun_prop
  exact (isOpen_lt (f := fun p : ℂ × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2) (by fun_prop) continuous_const).union
    ((isOpen_Ioo.preimage h1).inter ((isOpen_lt h2 continuous_const).inter
      (isOpen_lt h3 continuous_const)))

/-- The closed box of length `r` about a ray is compact. -/
theorem isCompact_setOf_re_mem (r : ℝ) :
    IsCompact {p : ℂ × ℝ | p.1.re ∈ Icc (-1 / 2) r ∧ p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16} := by
  refine ((isCompact_Icc.reProdIm (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset ?_ fun q hq =>
      ⟨⟨hq.1, abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [hq.2, sq_nonneg q.2]) one_pos.le)⟩,
        abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [hq.2, sq_nonneg q.1.im]) one_pos.le)⟩
  exact (isClosed_Icc.preimage (continuous_re.comp continuous_fst)).inter
    (isClosed_le (f := fun q : ℂ × ℝ => q.1.im ^ 2 + q.2 ^ 2) (by fun_prop) continuous_const)

/-- Flat coordinates near a flat ray. -/
theorem ExactField.IsFlatRay.isFlatRegion (hf : E.IsFlatRay σ ρ l δ k m f) (hρ : 0 < ρ) :
    IsFlatRegion E.frame ![1, 0, 0] ![0, 1, 0]
      ((fun q : ℝ × ℂ => ((q.1 + q.2.re * I) / ρ, q.2.im / ρ)) ⁻¹' rayDomain l δ)
      fun q => f ((q.1 + q.2.re * I) / ρ, q.2.im / ρ) := by
  let G : (ℝ × ℂ) →L[ℝ] ℂ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun q => ((q.1 + q.2.re * I) / ρ, q.2.im / ρ)
      map_add' := fun p q => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
      map_smul' := fun r q => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring }
  refine ⟨isOpen_rayDomain.preimage G.continuous, hf.contMDiffOn.comp G.contMDiff.contMDiffOn
    fun q hq => hq, by simp, by simp, by simp, fun p hp q => ?_⟩
  have h1 := ((hf.contMDiffOn.contMDiffAt (isOpen_rayDomain.mem_nhds hp)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p G.hasMFDerivAt
  refine (congrArg (fun L : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L q) h1.mfderiv).trans
    ((hf.mfderiv_apply _ hp (G q)).trans (congrArg (fun a => E.vector a _) ?_))
  ext i
  fin_cases i <;> simp [G, crossProduct, mul_div_cancel₀, hρ.ne']

variable (hf : E.IsFlatRay σ ρ l δ k m f) (hσ : σ = 1 ∨ σ = -1) {n₀ : Fin 3 → ℝ} {w : ℍ[ℝ]}
  (hw : w ≠ 0) (hwn : imQ ![σ, 0, 0] * w = -(w * imQ n₀))

include hf hσ hw hwn

/-- **The zeros of the explicit section** are on the ray. -/
theorem ExactField.IsFlatRay.mem_ray_of_alphaPart_eq_zero {q : ℂ × ℝ} (hq : q ∈ rayDomain l δ)
    (h0 : q ≠ 0) (hm : 0 < m q.1.re) (hk : deriv k q.1.re ≤ m q.1.re / 4) (hk0 : ∀ t < 0, k t < 0)
    (h : alphaPart ((√(E.field (f q) ⬝ᵥ E.field (f q)))⁻¹ • E.field (f q)) n₀ w = 0) :
    0 < q.1.re ∧ q.1.im = 0 ∧ q.2 = 0 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 := (alphaPart_eq_zero_iff (by rcases hσ with rfl | rfl <;> simp) hw hwn).1 h
  set c := (√(E.field (f q) ⬝ᵥ E.field (f q)))⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg _)
  rw [hf.field_apply q hq] at h1
  have h2 : c * k q.1.re = 1 := by
    refine mul_left_cancel₀ hσ0 ?_
    have h2 := congrFun h1 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h2
    linarith
  have hc1 : c ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : q.1.im = 0 := by
    have h3 := congrFun h1 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_zero,
      hc1, hσ0, false_or] at h3
    exact h3.resolve_left (by linarith)
  have h4 : q.2 = 0 := by
    have h4 := congrFun h1 2
    simpa [hc1, hσ0, hm.ne'] using h4
  refine ⟨lt_of_not_ge fun h5 => ?_, h3, h4⟩
  rcases h5.lt_or_eq with h5 | h5
  · nlinarith [hk0 _ h5]
  · exact h0 (Prod.ext (Complex.ext h5 h3) h4)

/-- **The explicit section** has a complex linear derivative where the field has length one. -/
theorem ExactField.IsFlatRay.isSectionAt {r : ℝ} (hr : r ∈ Ioo 0 l) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hms : ContDiff ℝ ∞ m) (hkm : ∀ᶠ t in 𝓝 r, k t = 1 ∧ 0 < m t)
    (hn : ∀ᶠ y in 𝓝 (f (r, 0)), direction E.isFrame u y = n₀) {Γ : Set M}
    (hΓ : ∀ᶠ y in 𝓝 (f (r, 0)), y ∈ Γ ↔ ∃ t ∈ Ioo 0 l, y = f (t, 0)) {ι : Type*}
    {T : ι → LinearTube E.frame} :
    IsSectionAt E.isFrame u (fun y => (√(E.field y ⬝ᵥ E.field y))⁻¹ • E.field y) T 0 (univ ×ˢ Γ)
      (fun _ y => alphaPart ((√(E.field y ⬝ᵥ E.field y))⁻¹ • E.field y) (direction E.isFrame u y) w)
      (0, f (r, 0)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha : (![σ, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![σ, 0, 0] = 1 := by simp [hσ2]
  have ha1 := imQ_mul_self_of_dotProduct_self ha
  have hn1 : n₀ ⬝ᵥ n₀ = 1 := by
    have h1 : w * (imQ n₀ * imQ n₀) = w * -1 := by
      rw [← mul_assoc, ← neg_neg (w * imQ n₀), ← hwn, neg_mul, mul_assoc, ← neg_neg (w * imQ n₀),
        ← hwn, mul_neg, ← mul_assoc, ha1]
      noncomm_ring
    have h2 : imQ n₀ * imQ n₀ = -1 := mul_left_cancel₀ hw h1
    have h3 := congrArg QuaternionAlgebra.re h2
    simp only [Quaternion.re_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.re_neg,
      Quaternion.re_one] at h3
    rw [dotProduct, Fin.sum_univ_three]
    linarith
  set v : M → Fin 3 → ℝ := fun y => (√(E.field y ⬝ᵥ E.field y))⁻¹ • E.field y
  set s : M → ℍ[ℝ] := fun y => alphaPart (v y) (direction E.isFrame u y) w
  have hg := hf.isFlatRegion hρ
  set D := (fun q : ℝ × ℂ => ((q.1 + q.2.re * I) / (ρ : ℂ), q.2.im / ρ)) ⁻¹' rayDomain l δ
  set g : ℝ × ℂ → M := fun q => f ((q.1 + q.2.re * I) / ρ, q.2.im / ρ)
  have hg0 (t : ℝ) : g (t, 0) = f ((t / ρ : ℝ), 0) := by simp [g]
  have hr0 : ρ * r / ρ = r := mul_div_cancel_left₀ r hρ.ne'
  have hgr : g (ρ * r, 0) = f (r, 0) := by rw [hg0, hr0]
  have hDr : (ρ * r, (0 : ℂ)) ∈ D := by
    refine .inr ?_
    have h1 : ((ρ * r : ℝ) + (0 : ℂ).re * I) / (ρ : ℂ) = (r : ℝ) := by
      rw [zero_re, ofReal_zero, zero_mul, add_zero, ← ofReal_div, hr0]
    simp only [h1]
    simpa [hδ] using hr
  set c : ℝ × ℂ → ℝ := fun q => m (q.1 / ρ)
  set V : ℝ × ℂ → Fin 3 → ℝ := fun q => σ • ![1, c q * (q.2.re / ρ), -(c q * (q.2.im / ρ))]
  set N : ℝ × ℂ → ℝ := fun q => 1 + (c q * (q.2.re / ρ)) ^ 2 + (c q * (q.2.im / ρ)) ^ 2
  have hVN (q : ℝ × ℂ) : V q ⬝ᵥ V q = N q := by
    simp only [V, N, smul_dotProduct, dotProduct_smul, Matrix.vec3_dotProduct]
    simp [← mul_assoc, hσ2]
    ring
  have hN (q : ℝ × ℂ) : 0 < N q := by positivity
  set S : ℝ × ℂ → ℍ[ℝ] := fun q => alphaPart ((√(N q))⁻¹ • V q) n₀ w
  have h1 : ∀ᶠ q in 𝓝 ((ρ * r, 0) : ℝ × ℂ), q ∈ D ∧ q.1 / ρ ∈ Ioo 0 l ∧ E.field (g q) = V q ∧
      direction E.isFrame u (g q) = n₀ ∧ (g q ∈ Γ ↔ ∃ t ∈ Ioo 0 l, g q = f (t, 0)) ∧ 0 < c q := by
    have h2 : ContinuousAt (fun q : ℝ × ℂ => q.1 / ρ) (ρ * r, 0) := by fun_prop
    have h3 := (hg.contMDiffAt hDr).continuousAt
    have h4 : ∀ᶠ t in 𝓝 r, k t = 1 ∧ 0 < m t ∧ deriv k t = 0 := by
      filter_upwards [hkm, hkm.eventually_nhds] with t h4 h5
      exact ⟨h4.1, h4.2, (EventuallyEq.deriv_eq (h5.mono fun _ h => h.1)).trans (deriv_const _ _)⟩
    rw [← hgr] at hn hΓ
    filter_upwards [hg.isOpen.mem_nhds hDr, h2.eventually (hr0.symm ▸ isOpen_Ioo.mem_nhds hr),
      h2.eventually (hr0.symm ▸ h4), h3.eventually hn, h3.eventually hΓ] with q h5 h6 h7 h8 h9
    refine ⟨h5, h6, (hf.field_apply _ h5).trans ?_, h8, h9, h7.2.1⟩
    have h10 : ((q.1 + q.2.re * I) / (ρ : ℂ)).re = q.1 / ρ := by simp
    have h11 : ((q.1 + q.2.re * I) / (ρ : ℂ)).im = q.2.re / ρ := by simp
    simp only [h10, h11, h7, sub_zero]
    rfl
  have h2 : ∀ᶠ q in 𝓝 ((ρ * r, 0) : ℝ × ℂ), v (g q) = (√(N q))⁻¹ • V q ∧ s (g q) = S q := by
    filter_upwards [h1] with q hq
    have h3 : v (g q) = (√(N q))⁻¹ • V q := by rw [← hVN, ← hq.2.2.1]
    refine ⟨h3, ?_⟩
    simp only [s, S, h3, hq.2.2.2.1]
  have hmap {P : M → Prop} (hP : ∀ᶠ q in 𝓝 ((ρ * r, 0) : ℝ × ℂ), P (g q)) :
      ∀ᶠ p : ℝ × M in 𝓝 (0, f (r, 0)), P p.2 := by
    refine continuousAt_snd.eventually (p := P) ?_
    rw [← hgr, ← (hg.isLocalDiffeomorphAt (he := E.isFrame) hDr).map_nhds_eq', eventually_map]
    exact hP
  have hS0 (q : ℝ × ℂ) (hq : 0 < c q) : S q = 0 ↔ q.2 = 0 := by
    refine (alphaPart_eq_zero_iff ha hw hwn).trans ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : (√(N q))⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 (hN q))).ne'
      have h4 := congrFun h 1
      have h5 := congrFun h 2
      simp [V, h3, hσ0, hρ.ne', hq.ne'] at h4 h5
      exact Complex.ext h4 h5
    · simp [V, N, h]
  let B : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) •
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ ![σ, 0, 0] * w)).comp imQCLM
  let V' : ℝ × ℂ →L[ℝ] Fin 3 → ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun q => σ • ![0, q.2.re / ρ, -(q.2.im / ρ)]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r q => by
        ext i
        fin_cases i <;> simp <;> ring }
  have hVV (q : ℝ × ℂ) : V q = ![σ, 0, 0] + c q • V' q := by
    ext i
    fin_cases i <;> simp [V, V'] <;> ring
  have hSB (q : ℝ × ℂ) : S q = (1 / 2 : ℝ) • w + B ((√(N q))⁻¹ • (![σ, 0, 0] + c q • V' q)) := by
    rw [← hVV]
    refine (alphaPart_eq hwn).trans ?_
    rw [add_mul, one_mul, mul_assoc, smul_add]
    rfl
  have hc : ContDiff ℝ ∞ c := hms.comp (contDiff_fst.div_const ρ)
  have hl : ContDiff ℝ ∞ fun q => (√(N q))⁻¹ := by
    have h3 : ContDiff ℝ ∞ N := (contDiff_const.add ((hc.mul ((reCLM.contDiff.comp
      contDiff_snd).div_const ρ)).pow 2)).add ((hc.mul ((imCLM.contDiff.comp
        contDiff_snd).div_const ρ)).pow 2)
    exact (h3.sqrt fun q => (hN q).ne').inv fun q => (Real.sqrt_pos.2 (hN q)).ne'
  have hS : ContDiff ℝ ∞ S := by
    rw [funext hSB]
    exact contDiff_const.add (B.contDiff.comp (hl.smul (contDiff_const.add (hc.smul V'.contDiff))))
  have hSd (q : ℝ × ℂ) (hq : q.2 = 0) (x : ℝ × ℂ) : fderiv ℝ S q x = c q • B (V' x) := by
    have h3 : N q = 1 := by simp [N, hq]
    have h4 : HasFDerivAt (fun q => (√(N q))⁻¹) (0 : ℝ × ℂ →L[ℝ] ℝ) q := by
      refine ((hl.differentiable (by simp)) q).hasFDerivAt.congr_fderiv
        (IsLocalMax.fderiv_eq_zero (.of_forall fun p => ?_))
      change (√(N p))⁻¹ ≤ (√(N q))⁻¹
      rw [h3, Real.sqrt_one, inv_one]
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
      simp only [N]
      nlinarith [sq_nonneg (c p * (p.2.re / ρ)), sq_nonneg (c p * (p.2.im / ρ))]
    have h5 := (B.hasFDerivAt.comp q (h4.smul ((((hc.differentiable (by simp)) q).hasFDerivAt.smul
      V'.hasFDerivAt).const_add ![σ, 0, 0]))).const_add ((1 / 2 : ℝ) • w)
    have h6 : V' q = 0 := by
      ext i
      fin_cases i <;> simp [V', hq]
    rw [funext hSB]
    refine (congrArg (fun L : ℝ × ℂ →L[ℝ] ℍ[ℝ] => L x) h5.fderiv).trans ?_
    simp [h3, h6]
  have h3 : ∀ᶠ q in 𝓝 ((ρ * r, 0) : ℝ × ℂ), ∀ t,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => s p.2) (t, g q) := by
    filter_upwards [h1, h2.eventually_nhds] with q hq hq' t
    exact hg.contMDiffAt_of_steady (he := E.isFrame) hq.1 (g := fun _ => s)
      (hq'.mono fun _ h _ => h.2) hS.contDiffAt t
  have h4 : ∀ᶠ q in 𝓝 ((ρ * r, 0) : ℝ × ℂ), g q ∈ Γ ↔ s (g q) = 0 := by
    filter_upwards [h1, h2] with q hq hq'
    rw [hq.2.2.2.2.1, hq'.2, hS0 q hq.2.2.2.2.2]
    refine ⟨fun ⟨t, ht, h⟩ => ?_, fun h => ⟨q.1 / ρ, hq.2.1, ?_⟩⟩
    · have h4 := hf.field_apply (t, 0) (.inr (by simpa [hδ] using ht))
      rw [← h, hq.2.2.1] at h4
      have h5 := congrFun h4 1
      have h6 := congrFun h4 2
      simp [V, hσ0, hρ.ne', hq.2.2.2.2.2.ne'] at h5 h6
      exact Complex.ext h5 h6
    · rw [← hg0, ← h]
  have h5 : ∀ᶠ q in 𝓝 ((ρ * r, 0) : ℝ × ℂ), s (g q) = 0 → v (g q) = ![σ, 0, 0] ∧ ∃ a > 0, ∀ t h,
      pathDeriv E.frame (fun _ => s) t (g q) h = (a / 2 : ℝ) •
        (imQ (σ • ![0, h.imJ / ρ, -(h.imK / ρ)]) * (imQ ![σ, 0, 0] * w)) := by
    filter_upwards [h1, h2, h2.eventually_nhds, h3] with q hq hq' hq2 hq3 h0
    rw [hq'.2] at h0
    have hcq := hq.2.2.2.2.2
    refine ⟨hq'.1.trans ((alphaPart_eq_zero_iff ha hw hwn).1 h0), c q, hcq, fun t h => ?_⟩
    have h6 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) s (g q) :=
      ((hq3 0).comp (g q) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have h7 : (fun q => s (g q)) =ᶠ[𝓝 q] S := hq2.mono fun _ h => h.2
    have h8 (x : ℝ × ℂ) : fderiv ℝ (fun q => s (g q)) q x = c q • B (V' x) :=
      (DFunLike.congr_fun h7.fderiv_eq x).trans (hSd q ((hS0 q hcq).1 h0) x)
    rw [pathDeriv, deriv_const, smul_zero, zero_add]
    simp only [hg.frameDeriv_eq hq.1 h6, h8, ← map_smul, ← map_add]
    rw [div_eq_mul_one_div, mul_smul]
    refine (congrArg B ?_).trans (map_smul B (c q) (σ • ![0, h.imJ / ρ, -(h.imK / ρ)]))
    ext i
    fin_cases i <;> simp [V', crossProduct] <;> ring
  have h6 : ∀ᶠ q in 𝓝 ((ρ * r, 0) : ℝ × ℂ),
      imQ (v (g q)) * s (g q) = s (g q) * imQ (direction E.isFrame u (g q)) := by
    filter_upwards [h1, h2] with q hq hq'
    refine imQ_mul_alphaPart ?_ (hq.2.2.2.1 ▸ hn1)
    rw [hq'.1, smul_dotProduct, dotProduct_smul, hVN, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt (hN q).le, inv_mul_cancel₀ (hN q).ne']
  have h7 := hmap (P := fun y => s y = 0 → v y = ![σ, 0, 0] ∧ ∃ a > 0, ∀ t h,
    pathDeriv E.frame (fun _ => s) t y h = (a / 2 : ℝ) •
      (imQ (σ • ![0, h.imJ / ρ, -(h.imK / ρ)]) * (imQ ![σ, 0, 0] * w))) h5
  have h8 := hmap (P := fun y => y ∈ Γ ↔ s y = 0) h4
  refine ⟨(hmap (P := fun y => ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun p : ℝ × M => s p.2) (t, y)) h3).mono fun p hp => hp p.1, hmap (P := fun y =>
      imQ (v y) * s y = s y * imQ (direction E.isFrame u y)) h6, h8.mono fun p hp => ?_, ?_,
      fun hp => ?_, fun i t hi => absurd rfl hi⟩
  · refine hp.symm.trans ⟨fun h => .inl ⟨mem_univ _, h⟩, ?_⟩
    rintro (h | ⟨i, t, h, -⟩)
    exacts [h.2, absurd rfl h]
  · filter_upwards [h7, h8] with p h7 h8 hp h
    obtain ⟨h9, a, -, h10⟩ := h7 (h8.1 hp.2)
    rw [defect, h10, h10]
    rw [h9, mul_smul_comm, ← smul_add, ← mul_assoc (imQ ![σ, 0, 0]) (imQ (σ • _)), ← add_mul]
    have h11 : imQ (σ • ![0, (imQ ![σ, 0, 0] * h).imJ / ρ, -((imQ ![σ, 0, 0] * h).imK / ρ)]) +
        imQ ![σ, 0, 0] * imQ (σ • ![0, h.imJ / ρ, -(h.imK / ρ)]) = 0 := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
    rw [h11, zero_mul, smul_zero]
  · obtain ⟨-, a, ha0, h9⟩ := h7.self_of_nhds (h8.self_of_nhds.1 hp.2)
    refine ⟨unit 2, ?_⟩
    change pathDeriv E.frame (fun _ => s) 0 (f (r, 0)) (unit 2) ≠ 0
    rw [h9]
    refine smul_ne_zero (half_pos ha0).ne' (mul_ne_zero (fun h => ?_)
      (mul_ne_zero (fun h => ?_) hw))
    · have h10 := congrArg QuaternionAlgebra.imJ h
      simp [imQ_imJ, VortexSurface.unit, hσ0, hρ.ne'] at h10
    · rw [h, zero_mul] at ha1
      norm_num at ha1

end SeibergWitten.HeegaardPlug
