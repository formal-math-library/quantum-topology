/-
Monopoles of the flat three-torus for perturbations along an axis against the degree.
-/
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.TorusChernSimonsDirac
import Canon.Lemmas.SeibergWitten.TorusWeitzenbockField

/-!
# Large perturbations against the degree on the flat three-torus

For a field on the flat three-torus with direction `n`, let `A` be the integral over the torus of
`n · (∂₁ n × ∂₂ n)`.  If the perturbation is, up to `ε`, the constant form `R dx₁ ∧ dx₂` with
`R A ≤ 0`, and `4 ε < |A|`, the Seiberg-Witten equations have no solution, however large `|R|`
is: in the integrated Weitzenböck formula the quartic term outweighs the pairing of the spinor
with the perturbation.

* `SeibergWitten.abs_unitPairing_sum_le`: the pairing `⟨ψ, e k ψ n⟩` is at most `|ψ|²`.
* `SeibergWitten.false_of_weitzenbock_bounds`: the inequality between the integrals.
* `SeibergWitten.not_isMonopole_torusFrame_of_axis_perturbation`: there is no monopole.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-- For a unit vector `n`, the pairing `⟨ψ, e k ψ n⟩` is at most `|ψ|²` in absolute value. -/
theorem abs_unitPairing_sum_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (ψ : ℍ[ℝ]) (k : Fin 3) :
    |∑ r, n r * unitPairing k r ψ ψ| ≤ normSq ψ := by
  have h := sum_sq_unitPairing n ψ
  rw [hn, mul_one] at h
  refine abs_le_of_sq_le_sq ?_ Quaternion.normSq_nonneg
  rw [← h]
  exact Finset.single_le_sum (f := fun k => (∑ r, n r * unitPairing k r ψ ψ) ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ k)

/-- The integrals of `|ψ|⁴`, of `|ψ|²` and of the pairing along the axis cannot satisfy the
Weitzenböck inequality against the degree: `Q ≥ 8 c S - 16 c²` for `c = M / 4`, `S ≥ M` and
`M` within `4 ε` of `4 (a + r)`, while `Q / 8 ≤ r M / 2 + 3 ε S / 2`, force `a ≤ 4 ε`. -/
theorem false_of_weitzenbock_bounds {a r ε M S Q : ℝ} (ha : 4 * ε < a) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hM : 4 * (a + r - ε) ≤ M) (hS : M ≤ S) (hQ : 8 * (M / 4) * S - 16 * (M / 4) ^ 2 ≤ Q)
    (hW : Q / 8 ≤ r * M / 2 + 3 * ε / 2 * S) : False := by
  have hM0 : 0 < M := by linarith
  have hc : 0 ≤ (M / 4 - 3 * ε / 2) * (S - M) := mul_nonneg (by linarith) (by linarith)
  have h : 0 < M * (M / 8 - 3 * ε / 2 - r / 2) := mul_pos hM0 (by linarith)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **No monopole against the degree.**  Let `u` be a smooth field without zeros on the flat
three-torus with its coordinate frame and `A` the integral of `n · (∂₁ n × ∂₂ n)` for its
direction `n`.  A two-form whose components differ from `(R, 0, 0)` by at most `ε`, with
`R A ≤ 0` and `4 ε < |A|`, has no monopole of class `L²_1`. -/
theorem not_isMonopole_torusFrame_of_axis_perturbation
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ q, u q ≠ 0) {R ε : ℝ}
    (hR : R * ∫ q, areaComponent torusFrame
      (direction (isLocalFrameOn_torusFrame (d := 3)) u) 1 2 q ∂haar 3 ≤ 0)
    (hA : 4 * ε < |∫ q, areaComponent torusFrame
      (direction (isLocalFrameOn_torusFrame (d := 3)) u) 1 2 q ∂haar 3|)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ᵐ q ∂haar 3, ∀ k,
      |η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] - if k = 0 then R else 0| ≤ ε)
    (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    ¬ IsMonopole (isLocalFrameOn_torusFrame (d := 3)) u η c := by
  intro hc
  obtain ⟨N, hN0, hN⟩ := hc.integralZero_weitzenbock_torusFrame hu hu0
  obtain ⟨hns, hunit⟩ := direction_torusFrame_unit hu hu0
  set n : FlatTorus 3 → Fin 3 → ℝ := direction (isLocalFrameOn_torusFrame (d := 3)) u with hndef
  set A : ℝ := ∫ q, areaComponent torusFrame n 1 2 q ∂haar 3 with hAdef
  set s : FlatTorus 3 → ℝ := fun q => normSq (c.1 q).1.1 with hsdef
  set X : Fin 3 → FlatTorus 3 → ℝ :=
    fun k q => ∑ r, n q r * unitPairing k r (c.1 q).1.1 (c.1 q).1.1 with hXdef
  set h : Fin 3 → FlatTorus 3 → ℝ :=
    fun k q => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] with hhdef
  have hε : 0 ≤ ε := by
    obtain ⟨q, hq⟩ := hη.exists
    exact (abs_nonneg _).trans (hq 0)
  -- integrability
  have hψ4 : MemLp (fun q => (c.1 q).1.1) 4 (haar 3) :=
    configuration_clm_memLp_four c (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hcont : Continuous n :=
    ((contMDiff_iff_contDiff_comp_proj (n := ∞) _).2 hns).continuous
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hs2 : MemLp s 2 (haar 3) := by
    refine ((hψ4.norm).mul' hψ4.norm).ae_eq (ae_of_all _ fun q => ?_)
    simp [hsdef, Quaternion.normSq_eq_norm_mul_self]
  have hs1 : Integrable s (haar 3) := hs2.integrable one_le_two
  have hssq : Integrable (fun q => s q ^ 2) (haar 3) := hs2.integrable_sq
  have hXle : ∀ k q, |X k q| ≤ s q := fun k q => abs_unitPairing_sum_le (hunit q).1 _ k
  have hXm : ∀ k, AEStronglyMeasurable (X k) (haar 3) := by
    intro k
    have hF : Continuous fun p : (Fin 3 → ℝ) × ℍ[ℝ] => ∑ r, p.1 r * unitPairing k r p.2 p.2 := by
      refine continuous_finsetSum _ fun r _ =>
        ((continuous_apply r).comp continuous_fst).mul (Quaternion.continuous_re.comp ?_)
      fun_prop
    exact hF.comp_aestronglyMeasurable (hcont.aestronglyMeasurable.prodMk hψ4.1)
  have hX1 : ∀ k, Integrable (X k) (haar 3) := fun k =>
    hs1.mono' (hXm k) (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hXle k q)
  -- the first component of the perturbation
  have hc' : ∀ᵐ q ∂haar 3, seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) u η q
      (c.1 q) = 0 := by
    rw [← frameVolume_torusFrame_eq_haar]
    exact hc
  set G : FlatTorus 3 → ℝ := fun q => ((c.1 q).2 1).2 2 - ((c.1 q).2 2).2 1 with hGdef
  have hG : IntegralZero G :=
    (IntegralZero.of_isWeakFrameDeriv (configuration_clm_isWeakFrameDeriv c (formCoord 2) 1)).sub
      (IntegralZero.of_isWeakFrameDeriv (configuration_clm_isWeakFrameDeriv c (formCoord 1) 2))
  have harea : Continuous (areaComponent torusFrame n 1 2) :=
    (contMDiff_areaComponent isLocalFrameOn_torusFrame
      ((contMDiff_iff_contDiff_comp_proj (n := ∞) _).2 hns) 1 2).continuous
  have hareai : Integrable (areaComponent torusFrame n 1 2) (haar 3) :=
    harea.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hX0 : ∀ᵐ q ∂haar 3, X 0 q = 4 * (areaComponent torusFrame n 1 2 q - G q - h 0 q) := by
    filter_upwards [hc'] with q hq
    rw [seibergWittenAt, Prod.mk_eq_zero] at hq
    have h0 := congrFun hq.2 0
    simp only [curvature, structureFunction_torusFrame, zero_mul, Finset.sum_const_zero,
      sub_zero, im_quadratic_single_eq, Pi.zero_apply, ← hndef] at h0
    simp only [hGdef, hhdef, hXdef, areaComponent]
    simp only [zero_add] at h0 ⊢
    linarith
  have hh0 : Integrable (h 0) (haar 3) := by
    refine ((hareai.sub hG.1).sub ((hX1 0).div_const 4)).congr ?_
    filter_upwards [hX0] with q hq
    simp only [Pi.sub_apply, hq]
    ring
  have hhR : |(∫ q, h 0 q ∂haar 3) - R| ≤ ε := by
    have e : (∫ q, h 0 q ∂haar 3) - R = ∫ q, (h 0 q - R) ∂haar 3 := by
      rw [integral_sub hh0 (integrable_const R)]
      simp
    rw [e]
    have h1 : ∀ᵐ q ∂haar 3, ‖h 0 q - R‖ ≤ ε := by
      filter_upwards [hη] with q hq
      simpa [Real.norm_eq_abs, hhdef] using hq 0
    simpa using norm_integral_le_of_norm_le_const h1
  have hint : ∫ q, X 0 q ∂haar 3 = 4 * (A - ∫ q, h 0 q ∂haar 3) := by
    rw [integral_congr_ae hX0, integral_const_mul, integral_sub _ hh0,
      integral_sub hareai hG.1, hG.2, sub_zero]
    exact hareai.sub hG.1
  -- the pointwise bound of the density
  have hlow : ∀ᵐ q ∂haar 3, s q ^ 2 / 8 + R / 2 * X 0 q - 3 * ε / 2 * s q ≤
      N q + (1 / 8) * s q ^ 2 + (1 / 2) * ∑ k, h k q * X k q := by
    filter_upwards [hη] with q hq
    have hb : ∀ k, -(ε * s q) ≤ (h k q - if k = 0 then R else 0) * X k q := fun k =>
      neg_le_of_abs_le (by
        rw [abs_mul]
        exact mul_le_mul (hq k) (hXle k q) (abs_nonneg _) hε)
    have hsum : ∑ k, h k q * X k q =
        (∑ k, (h k q - if k = 0 then R else 0) * X k q) + R * X 0 q := by
      simp [Fin.sum_univ_three]
      ring
    rw [hsum, Fin.sum_univ_three]
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    simp only [if_true, Fin.reduceEq, if_false, sub_zero] at h0 h1 h2 ⊢
    nlinarith [hN0 q]
  have hLi : Integrable (fun q => s q ^ 2 / 8 + R / 2 * X 0 q) (haar 3) :=
    (hssq.div_const 8).add ((hX1 0).const_mul (R / 2))
  have hW : (∫ q, s q ^ 2 ∂haar 3) / 8 + R / 2 * (∫ q, X 0 q ∂haar 3)
      - 3 * ε / 2 * (∫ q, s q ∂haar 3) ≤ 0 := by
    have h1 := integral_mono_ae (hLi.sub (hs1.const_mul (3 * ε / 2))) hN.1 hlow
    rw [hN.2] at h1
    have e1 : ∫ q, (s q ^ 2 / 8 + R / 2 * X 0 q) - 3 * ε / 2 * s q ∂haar 3 =
        (∫ q, s q ^ 2 ∂haar 3) / 8 + R / 2 * (∫ q, X 0 q ∂haar 3)
          - 3 * ε / 2 * (∫ q, s q ∂haar 3) := by
      rw [integral_sub hLi (hs1.const_mul _),
        integral_add (hssq.div_const 8) ((hX1 0).const_mul _), integral_div, integral_const_mul,
        integral_const_mul]
    exact e1 ▸ h1
  have hS : |∫ q, X 0 q ∂haar 3| ≤ ∫ q, s q ∂haar 3 :=
    (abs_integral_le_integral_abs).trans (integral_mono_ae (hX1 0).abs hs1
      (ae_of_all _ fun q => hXle 0 q))
  have hQ : ∀ b : ℝ, 8 * b * (∫ q, s q ∂haar 3) - 16 * b ^ 2 ≤ ∫ q, s q ^ 2 ∂haar 3 := by
    intro b
    have h1 := integral_mono_ae ((hs1.const_mul (8 * b)).sub (integrable_const (16 * b ^ 2))) hssq
      (ae_of_all _ fun q => by
        simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (s q - 4 * b)])
    simp only [Pi.sub_apply] at h1
    rw [integral_sub (hs1.const_mul _) (integrable_const _), integral_const_mul] at h1
    simpa using h1
  obtain ⟨hS1, hS2⟩ := abs_le.1 hS
  obtain ⟨hh1, hh2⟩ := abs_le.1 hhR
  rcases le_or_gt 0 A with hA0 | hA0
  · rw [abs_of_nonneg hA0] at hA
    have hR0 : R ≤ 0 := by nlinarith
    refine false_of_weitzenbock_bounds (r := -R) (M := ∫ q, X 0 q ∂haar 3) hA (by linarith) hε
      ?_ hS2 (hQ _) ?_
    · linarith [hint]
    · linarith [hW]
  · rw [abs_of_neg hA0] at hA
    have hR0 : 0 ≤ R := by nlinarith
    refine false_of_weitzenbock_bounds (r := R) (M := -∫ q, X 0 q ∂haar 3) hA hR0 hε
      ?_ (by linarith) (hQ _) ?_
    · linarith [hint]
    · linarith [hW]

end SeibergWitten
