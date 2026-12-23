/-
The vacuum near a flat ray, and changes of scale.
-/
import Canon.Lemmas.Analysis.EllipticTorus.ModeMap
import Canon.Lemmas.Analysis.FieldParts
import Canon.Lemmas.SeibergWitten.FlatRay.AlongRay
import Canon.Lemmas.SeibergWitten.FlatRay.RayVacuum
import Canon.Lemmas.SeibergWitten.FlatRay.Zoom
import Canon.Lemmas.SeibergWitten.MovingField.HasPhase

/-!
# The vacuum near a flat ray

Where the field near a flat ray points forward it is the square of an explicit spinor. We bound its
derivatives and describe the part of a solution along it in coordinates of another scale.

## Main results

* `SeibergWitten.FlatRay.exists_isVacuumOn_rayVacuum`: the bounds.
* `SeibergWitten.FlatRay.rayPart_zoom`: the part along the field at another scale.
* `SeibergWitten.FlatRay.hasPhase_of_zoom`, `SeibergWitten.FlatRay.hasPhase_of_le`: phases at
  another scale.
-/

open Complex Metric Set SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The vacuum near a ray belongs to the field. -/
theorem norm_sq_rayVacuum {k : ℝ → ℝ} {p : ℂ × ℂ} (h : 0 < rayLength k p + rayFst k p) :
    ‖rayVacuumFst k p‖ ^ 2 - ‖rayVacuumSnd k p‖ ^ 2 = rayFst k p ∧
      conj (rayVacuumFst k p) * rayVacuumSnd k p = raySnd k p := by
  have h1 : rayLength k p ^ 2 = rayFst k p ^ 2 + 4 * ‖raySnd k p‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h2 := Real.sq_sqrt (half_pos h).le
  have h3 : (√((rayLength k p + rayFst k p) / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (half_pos h)).ne'
  constructor
  · rw [rayVacuumSnd, rayVacuumFst, norm_div, norm_real, div_pow, Real.norm_eq_abs, sq_abs, h2]
    field_simp
    linear_combination h1
  · rw [rayVacuumSnd, rayVacuumFst, conj_ofReal, mul_div_cancel₀ _ h3]

/-- The vacuum as a function of the length of the field on the ray, its derivative, and the
coordinate across the ray. -/
private def rootFunction (x : ℝ × ℝ × ℂ) : ℂ × ℂ :=
  let w : ℂ := -(I / 2) * (conj x.2.2 - (x.2.1 * x.2.2.re : ℝ))
  let r : ℂ := (√((√(x.1 ^ 2 + 4 * ‖w‖ ^ 2) + x.1) / 2) : ℝ)
  (r, w / r)

private theorem contDiffOn_rootFunction : ContDiffOn ℝ ∞ rootFunction {x | 0 < x.1} := by
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => -(I / 2) * (conj x.2.2 - (x.2.1 * x.2.2.re : ℝ)) :=
    contDiff_const.mul ((conjCLE.contDiff.comp contDiff_snd.snd).sub (ofRealCLM.contDiff.comp
      (contDiff_snd.fst.mul (reCLM.contDiff.comp contDiff_snd.snd))))
  have hm : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℂ => √(x.1 ^ 2 + 4 *
      ‖-(I / 2) * (conj x.2.2 - (x.2.1 * x.2.2.re : ℝ))‖ ^ 2)) {x | 0 < x.1} :=
    ((contDiff_fst.pow 2).add (contDiff_const.mul (hw.norm_sq ℝ))).contDiffOn.sqrt fun x hx => by
      have : 0 < x.1 := hx
      positivity
  have hr := ofRealCLM.contDiff.comp_contDiffOn (((hm.add contDiff_fst.contDiffOn).div_const
    2).sqrt fun x hx => by
      have : 0 < x.1 := hx
      positivity)
  exact hr.prodMk ((hw.contDiffOn.mul (hr.inv fun x hx => by
    have : 0 < x.1 := hx
    refine ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne'
    positivity)).congr fun x _ => div_eq_mul_inv _ _)

private theorem norm_iteratedFDeriv_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ × ℂ → E} {g : ℂ × ℂ → F} {p : ℂ × ℂ}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun q => (f q, g q)) p‖ =
      max ‖iteratedFDeriv ℝ n f p‖ ‖iteratedFDeriv ℝ n g p‖ := by
  rw [iteratedFDeriv_prodMk hf hg (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]

/-- **The vacuum near a ray** on which the field points forward has bounded derivatives. -/
theorem exists_isVacuumOn_rayVacuum (C : ℝ) {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ D : ℝ, ∀ {k : ℝ → ℝ}
    {V : Set (ℂ × ℂ)}, ContDiff ℝ ∞ k → IsOpen V → (∀ p ∈ V, ‖p.2‖ ≤ C ∧ k₁ ≤ k p.1.im ∧
      ∀ n ≤ 4, |iteratedDeriv n k p.1.im| ≤ C) →
        IsVacuumOn D V (rayVacuumFst k) (rayVacuumSnd k) := by
  let K : Set (ℝ × ℝ × ℂ) := Icc k₁ C ×ˢ Icc (-C) C ×ˢ closedBall 0 C
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 C))
  have hKO : K ⊆ {x | 0 < x.1} := fun x hx => hk₁.trans_le hx.1.1
  have hO : IsOpen {x : ℝ × ℝ × ℂ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  choose B hB using FieldParts.exists_norm_iteratedFDeriv_le (G := fun z : ℂ => z) isOpen_univ
    contDiff_id.contDiffOn (isCompact_closedBall 0 C) (subset_univ _)
  let N := max C (∑ j ∈ Finset.range 4, |B j|)
  obtain ⟨D, hD0, hD⟩ := FieldParts.exists_norm_iteratedFDeriv_comp_le (D := ℂ × ℂ) hO
    contDiffOn_rootFunction hK hKO 3 N
  refine ⟨max D k₁⁻¹, fun {k V} hk hV h => ?_⟩
  let f (p : ℂ × ℂ) : ℝ × ℝ × ℂ := (k p.1.im, deriv k p.1.im, p.2)
  have hk' : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 hk).2
  have hf : ContDiff ℝ ∞ f := (hk.comp (imCLM.contDiff.comp contDiff_fst)).prodMk
    ((hk'.comp (imCLM.contDiff.comp contDiff_fst)).prodMk contDiff_snd)
  let l : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hl : ‖l‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (abs_im_le_norm x.1).trans (norm_fst_le x)
  have h1 (p : ℂ × ℂ) (hp : p ∈ V) (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j f p‖ ≤ N := by
    obtain ⟨h1, h2, h3⟩ := h p hp
    refine (norm_iteratedFDeriv_prodMk hf.fst.contDiffAt hf.snd.contDiffAt j).trans_le
      (max_le ?_ ((norm_iteratedFDeriv_prodMk hf.snd.fst.contDiffAt hf.snd.snd.contDiffAt
        j).trans_le (max_le ?_ ?_)))
    · refine ((EllipticTorus.norm_iteratedFDeriv_comp_clm_le hk l hl j p).trans ?_).trans
        (le_max_left _ _)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact h3 j (by lia)
    · refine ((EllipticTorus.norm_iteratedFDeriv_comp_clm_le hk' l hl j p).trans ?_).trans
        (le_max_left _ _)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ']
      exact h3 (j + 1) (by lia)
    · refine ((EllipticTorus.norm_iteratedFDeriv_comp_clm_le (contDiff_id (E := ℂ))
        (ContinuousLinearMap.snd ℝ ℂ ℂ) (ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ) j p).trans
          (hB j _ (mem_closedBall_zero_iff.2 h1))).trans (le_trans ?_ (le_max_right _ _))
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by lia)))
  have hfK (p : ℂ × ℂ) (hp : p ∈ V) : f p ∈ K := by
    obtain ⟨h1, h2, h3⟩ := h p hp
    have h4 := h3 0 (by norm_num)
    have h5 := h3 1 (by norm_num)
    rw [iteratedDeriv_zero] at h4
    rw [iteratedDeriv_one] at h5
    exact ⟨⟨h2, (abs_le.1 h4).2⟩, abs_le.1 h5, mem_closedBall_zero_iff.2 h1⟩
  have h2 : ContDiffOn ℝ ∞ (fun p => rootFunction (f p)) V :=
    contDiffOn_rootFunction.comp hf.contDiffOn fun p hp => hKO (hfK p hp)
  have h3 (p : ℂ × ℂ) (hp : p ∈ V) (n : ℕ) (hn : n ≤ 3) :
      ‖iteratedFDeriv ℝ n (rayVacuumFst k) p‖ ≤ D ∧
        ‖iteratedFDeriv ℝ n (rayVacuumSnd k) p‖ ≤ D :=
    max_le_iff.1 ((norm_iteratedFDeriv_prodMk (h2.fst.contDiffAt (hV.mem_nhds hp))
      (h2.snd.contDiffAt (hV.mem_nhds hp)) n).symm.trans_le
        (hD hV hf.contDiffOn p hp (hfK p hp) (h1 p hp) n hn))
  refine ⟨hV, h2.fst, h2.snd, fun p hp => ?_, fun p hp n hn => ?_⟩
  · have h4 : k₁ ≤ rayFst k p := (h p hp).2.1
    have h5 : rayFst k p ≤ rayLength k p :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
    rw [norm_sq_add_norm_sq_eq_rayLength (norm_sq_rayVacuum (by linarith)).1
      (norm_sq_rayVacuum (by linarith)).2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
    rw [inv_mul_eq_div, one_le_div hk₁]
    linarith
  · exact ⟨(h3 p hp n hn).1.trans (le_max_left _ _), (h3 p hp n hn).2.trans (le_max_left _ _)⟩

section Zoom

variable {k : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (b : ℂ)
include hl

/-- The first part of the vacuum at another scale. -/
theorem rayVacuumFst_zoom :
    rayVacuumFst (zoomProfile b.im l k) = zoomSection b l (rayVacuumFst k) := by
  funext p
  rw [rayVacuumFst, rayLength_zoomProfile b p hl, rayFst_zoomProfile, ← mul_add, mul_div_assoc,
    Real.sqrt_mul (inv_nonneg.2 hl.le), Real.sqrt_inv, ofReal_mul]
  rfl

/-- The second part of the vacuum at another scale. -/
theorem rayVacuumSnd_zoom :
    rayVacuumSnd (zoomProfile b.im l k) = zoomSection b l (rayVacuumSnd k) := by
  funext p
  have h1 : ((√l)⁻¹ : ℝ) ^ 2 = l⁻¹ := by rw [inv_pow, Real.sq_sqrt hl.le]
  have h2 : ((√l)⁻¹ : ℂ) ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 hl).ne')
  rw [rayVacuumSnd, rayVacuumFst_zoom hl, raySnd_zoomProfile b p hl.ne', real_smul, ← h1]
  simp only [zoomSection, rayVacuumSnd]
  push_cast
  rw [sq, mul_assoc, mul_div_mul_left _ _ h2, mul_div_assoc]

/-- The part of the spinor along the field at another scale. -/
theorem rayPart_zoom (α β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    rayPart (zoomProfile b.im l k) (zoomSection b l α) (zoomSection b l β) p =
      rayPart k α β ((b, 0) + l • p) := by
  have h1 : ((√l)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hl).ne'
  simp only [rayPart, firstPart, rayVacuumFst_zoom hl, rayVacuumSnd_zoom hl, zoomSection]
  generalize ((√l)⁻¹ : ℝ) = q at h1
  generalize (b, 0) + l • p = x
  rw [norm_mul, norm_mul, norm_real, mul_pow, mul_pow, ← mul_add, Real.norm_eq_abs, sq_abs]
  simp only [map_mul, conj_ofReal]
  push_cast
  refine Eq.trans ?_ (mul_div_mul_left _ _ (pow_ne_zero 2 (ofReal_ne_zero.2 h1)))
  congr 1
  ring

end Zoom

/-- Phases in coordinates of another scale. -/
theorem hasPhase_of_zoom {ε R κ l m : ℝ} {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    {α β : Fin 2 → ℂ × ℂ → ℂ} {b : ℂ} {p : ℂ × ℂ} (hm : 0 < m) (h : HasPhase ε R (m ^ 3 * κ) l
      (fun i => zoomForm b m (A i)) (fun i => zoomSection b m (α i))
      (fun i => zoomSection b m (β i)) p) :
    HasPhase ε R κ (m * l) A α β ((b, 0) + m • p) := by
  obtain ⟨g, hg, h1⟩ := h
  have h2 : √(m ^ 3 * κ * l) = m * √(κ * (m * l)) := by
    rw [show m ^ 3 * κ * l = m ^ 2 * (κ * (m * l)) by ring, Real.sqrt_mul (sq_nonneg m),
      Real.sqrt_sq hm.le]
  let z (q : ℂ × ℂ) : ℂ × ℂ := m⁻¹ • (q - (b, 0))
  have hz (q : ℂ × ℂ) : (b, 0) + m • z q = q := by
    simp only [z, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
    abel
  have h3 (q : ℂ × ℂ) (hq : q ∈ ball ((b, 0) + m • p) (R / √(κ * (m * l)))) :
      z q ∈ ball p (R / √(m ^ 3 * κ * l)) := by
    have h3 : z q - p = m⁻¹ • (q - ((b, 0) + m • p)) := by
      simp only [z, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
      abel
    rw [mem_ball_iff_norm, h3, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le), h2,
      inv_mul_lt_iff₀ hm, ← mul_div_assoc, mul_div_mul_left _ _ hm.ne']
    exact mem_ball_iff_norm.1 hq
  have hzc (q : ℂ × ℂ) : HasFDerivAt z (m⁻¹ • ContinuousLinearMap.id ℝ (ℂ × ℂ)) q :=
    ((hasFDerivAt_id q).sub_const (b, 0)).fun_const_smul m⁻¹
  refine ⟨fun q => g (z q), hg.comp (ContDiff.contDiffOn (f := z)
    ((contDiff_id.sub contDiff_const).const_smul m⁻¹)) h3, fun q hq => ?_⟩
  obtain ⟨h4, h5, h6, h7⟩ := h1 (z q) (h3 q hq)
  have h8 (α : Fin 2 → ℂ × ℂ → ℂ) (h : ‖g (z q) * zoomSection b m (α 0) (z q) -
      zoomSection b m (α 1) (z q)‖ ≤ ε * √l) : ‖g (z q) * α 0 q - α 1 q‖ ≤ ε * √(m * l) := by
    rw [zoomSection, zoomSection, hz, mul_left_comm, ← mul_sub, norm_mul, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg m)),
      inv_mul_le_iff₀ (Real.sqrt_pos.2 hm)] at h
    exact h.trans_eq (by rw [Real.sqrt_mul hm.le]; ring)
  refine ⟨h4, h8 α h5, h8 β h6, fun x => ?_⟩
  have h9 := ((hg.contDiffAt (isOpen_ball.mem_nhds (h3 q hq))).differentiableAt
    (by simp)).hasFDerivAt.comp q (hzc q)
  have h10 : fderiv ℝ (fun q => g (z q)) q x = m⁻¹ • fderiv ℝ g (z q) x :=
    (DFunLike.congr_fun (HasFDerivAt.fderiv (f := fun q => g (z q)) h9) x).trans
      ((fderiv ℝ g (z q)).map_smul m⁻¹ x)
  have h11 := h7 x
  simp only [zoomForm, hz, smul_apply, smul_eq_mul, h2] at h11
  have h12 : A 0 q x - (conj (g (z q)) * fderiv ℝ (fun q => g (z q)) q x).im - A 1 q x =
      m⁻¹ * (m * A 0 q x - (conj (g (z q)) * fderiv ℝ g (z q) x).im - m * A 1 q x) := by
    rw [h10, mul_smul_comm, smul_im, smul_eq_mul]
    field_simp
  rw [h12, abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_iff₀ hm]
  exact h11.trans_eq (by ring)

/-- Phases in other units of length. -/
theorem hasPhase_of_le {ε R κ l ε' R' l' q : ℝ} {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    {α β : Fin 2 → ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : HasPhase ε R κ l A α β p) (hκ : 0 < κ) (hl : 0 < l)
    (hq : 0 < q) (hR : 0 ≤ R') (hll : q ^ 2 * l ≤ l') (hε : ε ≤ q * ε') (hRR : R' ≤ q * R) :
    HasPhase ε' R' κ l' A α β p := by
  obtain ⟨g, hg, h1⟩ := h
  have h2 : q * √l ≤ √l' := by
    rw [← Real.sqrt_sq hq.le, ← Real.sqrt_mul (sq_nonneg q)]
    exact Real.sqrt_le_sqrt hll
  have h3 : q * √(κ * l) ≤ √(κ * l') := by
    rw [Real.sqrt_mul hκ.le, Real.sqrt_mul hκ.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg κ)
  have h4 : ball p (R' / √(κ * l')) ⊆ ball p (R / √(κ * l)) := by
    refine ball_subset_ball ?_
    have h5 : 0 < √(κ * l) := Real.sqrt_pos.2 (mul_pos hκ hl)
    rw [div_le_div_iff₀ ((mul_pos hq h5).trans_le h3) h5]
    calc R' * √(κ * l) ≤ q * R * √(κ * l) := by gcongr
      _ = R * (q * √(κ * l)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left h3 ?_
        exact nonneg_of_mul_nonneg_right (hR.trans hRR) hq
  refine ⟨g, hg.mono h4, fun x hx => ?_⟩
  obtain ⟨h5, h6, h7, h8⟩ := h1 x (h4 hx)
  have h9 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h6) (Real.sqrt_pos.2 hl)
  have h10 : 0 ≤ ε' := nonneg_of_mul_nonneg_right (h9.trans hε) hq
  have h11 (a b : ℝ) (ha : 0 ≤ a) (hab : q * a ≤ b) : ε * a ≤ ε' * b :=
    calc ε * a ≤ q * ε' * a := by gcongr
      _ = ε' * (q * a) := by ring
      _ ≤ ε' * b := by gcongr
  exact ⟨h5, h6.trans (h11 _ _ (Real.sqrt_nonneg _) h2), h7.trans (h11 _ _ (Real.sqrt_nonneg _) h2),
    fun y => (h8 y).trans (mul_le_mul_of_nonneg_right (h11 _ _ (Real.sqrt_nonneg _) h3)
      (norm_nonneg y))⟩

end SeibergWitten.FlatRay
