/-
The covariant Sobolev bound for the rescaling of the spinor on the flat torus.
-/
import Canon.Lemmas.MonopoleFloer.CylinderSobolev
import Canon.Lemmas.SeibergWitten.TorusLinearization

/-!
# The rescaled spinor in the covariant norm

A change of the connection by a one-form `b` changes the covariant derivative of a spinor `Φ` by
`b ⊗ Φ`, which is in `L²` on the cylinder as soon as both are in `L²_1`, by the embedding in
`L⁴`.  So the covariant `L²_1` norm of `r • Φ` for a connection is bounded by a function of the
norm of `(b, Φ)` for a reference connection, and by no multiple of it.

## Main results

* `MonopoleFloer.exists_covariantNormSq_scale_le`: the bound on the flat torus.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Manifold.FlatTorus SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- Changing the coefficient of a summand changes the square of the norm by at most a multiple of
the square of the change. -/
theorem norm_sub_smul_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x w : V)
    (a b : ℝ) : ‖x - (a / 2) • w‖ ^ 2 ≤ 2 * ‖x - (b / 2) • w‖ ^ 2 + (a - b) ^ 2 / 2 * ‖w‖ ^ 2 := by
  have h : x - (a / 2) • w = x - (b / 2) • w - ((a - b) / 2) • w := by
    rw [sub_sub, ← add_smul]
    ring_nf
  have h1 := norm_sub_le (x - (b / 2) • w) (((a - b) / 2) • w)
  rw [← h, norm_smul, Real.norm_eq_abs] at h1
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith [sq_nonneg (‖x - (b / 2) • w‖ - |(a - b) / 2| * ‖w‖), sq_abs ((a - b) / 2)]

/-- Continuous functions are integrable on the cylinder. -/
theorem integrable_cylinder {F : ℝ × FlatTorus 3 → ℝ} (hF : Continuous F) :
    Integrable F ((volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3)) := by
  rw [← Measure.restrict_univ (μ := haar 3), Measure.prod_restrict]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

/-- An iterated integral over the cylinder is an integral over the product. -/
theorem integral_cylinder_eq {F : ℝ × FlatTorus 3 → ℝ} (hF : Continuous F) :
    ∫ t in Icc (0 : ℝ) 1, ∫ y, F (t, y) ∂haar 3 =
      ∫ p, F p ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3) :=
  (integral_prod _ (integrable_cylinder hF)).symm

/-- The inequality of fourth powers in the form of an integral over the product. -/
theorem integral_pow_four_cylinder_le' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : ℝ → FlatTorus 3 → V}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × FlatTorus 3 => G p.1 p.2)
    {H : ℝ × FlatTorus 3 → ℝ} (hH : Continuous H)
    (hle : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (FlatTorus 3)), ‖G p.1 p.2‖ ^ 2 +
      ‖deriv (fun s => G s p.2) p.1‖ ^ 2 + ∑ j, ‖frameDeriv torusFrame j (G p.1) p.2‖ ^ 2 ≤ H p) :
    ∫ p, ‖G p.1 p.2‖ ^ 4 ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3) ≤
      5184 * (∫ p, H p ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3)) ^ 2 := by
  have hR : Continuous fun p : ℝ × FlatTorus 3 => ‖G p.1 p.2‖ ^ 2 +
      ‖deriv (fun s => G s p.2) p.1‖ ^ 2 + ∑ j, ‖frameDeriv torusFrame j (G p.1) p.2‖ ^ 2 :=
    ((hG.continuous.norm.pow 2).add ((contMDiff_deriv_family hG).continuous.norm.pow 2)).add
      (continuous_finsetSum _ fun j _ => (contMDiff_frameDeriv_family
        (isLocalFrameOn_torusFrame (d := 3)) j hG).continuous.norm.pow 2)
  have h := integral_pow_four_cylinder_le hG
  rw [integral_cylinder_eq (F := fun p => ‖G p.1 p.2‖ ^ 4) (hG.continuous.norm.pow 4),
    integral_cylinder_eq hR] at h
  refine h.trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun p => by positivity)
    (integral_mono_ae (integrable_cylinder hR) (integrable_cylinder hH) ?_) 2) (by norm_num)
  rw [← Measure.restrict_univ (μ := haar 3), Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono hle

/-- The quaternion of the third coordinate vector has norm one. -/
theorem norm_imQ_single_two : ‖imQ (Pi.single 2 1)‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (imQ (Pi.single 2 1))
  rw [Quaternion.normSq_def'] at h
  simp +decide [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h
  nlinarith [norm_nonneg (imQ (Pi.single 2 1))]

/-- The integrand of the covariant norm of `w` on the cylinder over the flat torus, for the
connection with time component `c` and slices `a`. -/
def covariantDensity (c : ℝ → FlatTorus 3 → ℝ) (a : ℝ → FlatTorus 3 → Fin 3 → ℝ)
    (w : ℝ → Field (FlatTorus 3)) (p : ℝ × FlatTorus 3) : ℝ :=
  ‖(w p.1).2 p.2‖ ^ 2 + ∑ i, (w p.1).1 p.2 i ^ 2 +
    ‖deriv (fun s => (w s).2 p.2) p.1 -
      (c p.1 p.2 / 2) • ((w p.1).2 p.2 * imQ (Pi.single 2 1))‖ ^ 2 +
    ∑ j, ‖frameDeriv torusFrame j (w p.1).2 p.2 -
      (a p.1 p.2 j / 2) • ((w p.1).2 p.2 * imQ (Pi.single 2 1))‖ ^ 2 +
    ∑ i, deriv (fun s => (w s).1 p.2 i) p.1 ^ 2 +
    ∑ i, ∑ j, frameDeriv torusFrame j (fun y => (w p.1).1 y i) p.2 ^ 2

/-- The integrand of the covariant norm is continuous. -/
theorem continuous_covariantDensity {c : ℝ → FlatTorus 3 → ℝ}
    (hc : Continuous fun p : ℝ × FlatTorus 3 => c p.1 p.2)
    {a : ℝ → FlatTorus 3 → Fin 3 → ℝ} (ha : Continuous fun p : ℝ × FlatTorus 3 => a p.1 p.2)
    {w : ℝ → Field (FlatTorus 3)} (hw : IsSmoothFamily w) :
    Continuous (covariantDensity c a w) := by
  have he := isLocalFrameOn_torusFrame (d := 3)
  have hψ := hw.2.continuous
  have hψK : Continuous fun p : ℝ × FlatTorus 3 => (w p.1).2 p.2 * imQ (Pi.single 2 1) :=
    hψ.mul continuous_const
  exact (((((hψ.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
    (hw.form_apply i).continuous.pow 2)).add
    (((contMDiff_deriv_family (F := fun t => (w t).2) hw.2).continuous.sub
      ((hc.div_const 2).smul hψK)).norm.pow 2)).add
    (continuous_finsetSum _ fun j _ =>
      ((contMDiff_frameDeriv_family he j (F := fun t => (w t).2) hw.2).continuous.sub
        ((((continuous_apply j).comp ha).div_const 2).smul hψK)).norm.pow 2)).add
    (continuous_finsetSum _ fun i _ =>
      (contMDiff_deriv_family (F := fun t y => (w t).1 y i) (hw.form_apply i)).continuous.pow 2)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (contMDiff_frameDeriv_family he j (F := fun t y => (w t).1 y i)
        (hw.form_apply i)).continuous.pow 2)

/-- The covariant norm on the flat torus as the integral of its integrand. -/
theorem covariantNormSq_torus_eq {c : ℝ → FlatTorus 3 → ℝ}
    (hc : Continuous fun p : ℝ × FlatTorus 3 => c p.1 p.2)
    {a : ℝ → FlatTorus 3 → Fin 3 → ℝ} (ha : Continuous fun p : ℝ × FlatTorus 3 => a p.1 p.2)
    {w : ℝ → Field (FlatTorus 3)} (hw : IsSmoothFamily w) :
    covariantNormSq (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) c a w =
      ∫ p, covariantDensity c a w p ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3) := by
  rw [← integral_cylinder_eq (continuous_covariantDensity hc ha hw), covariantNormSq,
    frameVolume_torusFrame_eq_haar]
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun y => ?_))
  simp [covariantDensity, spinorSMul, spinorDeriv, direction_torusFrame_two, spinCoeff_torusFrame,
    frameDeriv_torusFrame_const, sub_eq_add_neg]

/-- The integrand of the `L²_1` norm of a function. -/
def sobolevDensity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : ℝ → FlatTorus 3 → V) (p : ℝ × FlatTorus 3) : ℝ :=
  ‖G p.1 p.2‖ ^ 2 + ‖deriv (fun s => G s p.2) p.1‖ ^ 2 +
    ∑ j, ‖frameDeriv torusFrame j (G p.1) p.2‖ ^ 2

/-- The integrand of the norm of a component of the one-form is at most the covariant one. -/
theorem sobolevDensity_form_le (c : ℝ → FlatTorus 3 → ℝ) (a : ℝ → FlatTorus 3 → Fin 3 → ℝ)
    (w : ℝ → Field (FlatTorus 3)) (i : Fin 3) (p : ℝ × FlatTorus 3) :
    sobolevDensity (fun t y => (w t).1 y i) p ≤ covariantDensity c a w p := by
  have h1 := Finset.single_le_sum (f := fun i => (w p.1).1 p.2 i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun i => deriv (fun s => (w s).1 p.2 i) p.1 ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := Finset.single_le_sum
    (f := fun i => ∑ j, frameDeriv torusFrame j (fun y => (w p.1).1 y i) p.2 ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [sobolevDensity, covariantDensity, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ‖(w p.1).2 p.2‖, sq_nonneg ‖deriv (fun s => (w s).2 p.2) p.1 -
      (c p.1 p.2 / 2) • ((w p.1).2 p.2 * imQ (Pi.single 2 1))‖,
    Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg ‖frameDeriv torusFrame j (w p.1).2 p.2 -
        (a p.1 p.2 j / 2) • ((w p.1).2 p.2 * imQ (Pi.single 2 1))‖]

/-- Where the connection is bounded the integrand of the norm of the spinor is bounded by a
multiple of the covariant one. -/
theorem sobolevDensity_spinor_le {c : ℝ → FlatTorus 3 → ℝ} {a : ℝ → FlatTorus 3 → Fin 3 → ℝ}
    {w : ℝ → Field (FlatTorus 3)} {p : ℝ × FlatTorus 3} {B : ℝ}
    (hB : c p.1 p.2 ^ 2 + ∑ i, a p.1 p.2 i ^ 2 ≤ B) :
    sobolevDensity (fun t => (w t).2) p ≤ (2 + B) * covariantDensity c a w p := by
  set ψ := (w p.1).2 p.2
  have hψ : ‖ψ * imQ (Pi.single 2 1)‖ = ‖ψ‖ := by rw [norm_mul, norm_imQ_single_two, mul_one]
  have e1 := norm_sub_smul_sq_le (deriv (fun s => (w s).2 p.2) p.1)
    (ψ * imQ (Pi.single 2 1)) 0 (c p.1 p.2)
  have e2 := fun j => norm_sub_smul_sq_le (frameDeriv torusFrame j (w p.1).2 p.2)
    (ψ * imQ (Pi.single 2 1)) 0 (a p.1 p.2 j)
  simp only [zero_div, zero_smul, sub_zero, zero_sub, neg_sq, hψ] at e1 e2
  have hB0 : 0 ≤ B :=
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans hB
  have hD : 0 ≤ covariantDensity c a w p - ‖ψ‖ ^ 2 := by
    simp only [covariantDensity, Fin.sum_univ_three, ψ]
    ring_nf
    positivity
  have hD' := mul_nonneg hB0 hD
  simp only [sobolevDensity, covariantDensity, Fin.sum_univ_three] at *
  nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg ‖ψ‖), e2 0, e2 1, e2 2,
    sq_nonneg ((w p.1).1 p.2 0), sq_nonneg ((w p.1).1 p.2 1), sq_nonneg ((w p.1).1 p.2 2)]

/-- The integrand of the covariant norm of the rescaled spinor. -/
theorem covariantDensity_spinor_smul (r : ℝ) (c : ℝ → FlatTorus 3 → ℝ)
    (a : ℝ → FlatTorus 3 → Fin 3 → ℝ) {z : ℝ → Field (FlatTorus 3)} (hz : IsSmoothFamily z)
    (p : ℝ × FlatTorus 3) :
    covariantDensity c a (fun t => (0, r • (z t).2)) p = r ^ 2 * (‖(z p.1).2 p.2‖ ^ 2 +
      ‖deriv (fun s => (z s).2 p.2) p.1 -
        (c p.1 p.2 / 2) • ((z p.1).2 p.2 * imQ (Pi.single 2 1))‖ ^ 2 +
      ∑ j, ‖frameDeriv torusFrame j (z p.1).2 p.2 -
        (a p.1 p.2 j / 2) • ((z p.1).2 p.2 * imQ (Pi.single 2 1))‖ ^ 2) := by
  have hz' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (z p.1).2 p.2 :=
    (hz.2.comp ((contMDiff_const (c := p.1)).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hd := fun j => frameDeriv_const_smul (e := torusFrame (d := 3)) j r hz'
  have ht : deriv (fun s => r • (z s).2 p.2) p.1 = r • deriv (fun s => (z s).2 p.2) p.1 :=
    deriv_fun_const_smul_field r _
  simp [covariantDensity, hd, ht, smul_comm _ r, ← smul_sub, norm_smul, mul_pow, mul_add,
    Finset.mul_sum, frameDeriv_torusFrame_const]

/-- A product of squares is at most a combination of fourth powers. -/
theorem sq_div_two_mul_sq_le (x y : ℝ) : x ^ 2 / 2 * y ^ 2 ≤ (x ^ 4 + y ^ 4) / 4 := by
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- The integrand of the covariant norm of the rescaled spinor, against that of the difference
from a reference connection and fourth powers. -/
theorem covariantDensity_scale_le (r : ℝ) (c c₀ : ℝ → FlatTorus 3 → ℝ)
    (a₀ : ℝ → FlatTorus 3 → Fin 3 → ℝ) {z : ℝ → Field (FlatTorus 3)} (hz : IsSmoothFamily z)
    (p : ℝ × FlatTorus 3) :
    covariantDensity c (fun t => (z t).1) (fun t => (0, r • (z t).2)) p ≤
      r ^ 2 * (2 * covariantDensity c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) p +
        1 / 4 * ((c p.1 p.2 - c₀ p.1 p.2) ^ 4 + ∑ i, ((z p.1).1 p.2 i - a₀ p.1 p.2 i) ^ 4 +
          4 * ‖(z p.1).2 p.2‖ ^ 4)) := by
  rw [covariantDensity_spinor_smul r c _ hz p]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  set K := imQ (Pi.single 2 1)
  set ψ := (z p.1).2 p.2
  have hψ : ‖ψ * K‖ = ‖ψ‖ := by rw [norm_mul, norm_imQ_single_two, mul_one]
  have e1 := norm_sub_smul_sq_le (deriv (fun s => (z s).2 p.2) p.1) (ψ * K) (c p.1 p.2)
    (c₀ p.1 p.2)
  have e2 := Finset.sum_le_sum (s := Finset.univ) fun j _ => norm_sub_smul_sq_le
    (frameDeriv torusFrame j (z p.1).2 p.2) (ψ * K) ((z p.1).1 p.2 j) (a₀ p.1 p.2 j)
  rw [hψ] at e1 e2
  have m1 := sq_div_two_mul_sq_le (c p.1 p.2 - c₀ p.1 p.2) ‖ψ‖
  have m2 := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    sq_div_two_mul_sq_le ((z p.1).1 p.2 j - a₀ p.1 p.2 j) ‖ψ‖
  have hD : 0 ≤ ∑ i, deriv (fun s => (z s).1 p.2 i - a₀ s p.2 i) p.1 ^ 2 +
      ∑ i, ∑ j, frameDeriv torusFrame j (fun y => (z p.1).1 y i - a₀ p.1 y i) p.2 ^ 2 := by
    positivity
  simp only [covariantDensity, Fin.sum_univ_three, Pi.sub_apply] at *
  linarith [sq_nonneg ‖ψ‖, sq_nonneg ((z p.1).1 p.2 0 - a₀ p.1 p.2 0),
    sq_nonneg ((z p.1).1 p.2 1 - a₀ p.1 p.2 1), sq_nonneg ((z p.1).1 p.2 2 - a₀ p.1 p.2 2)]

/-- **The covariant bound for the rescaled spinor.** -/
theorem exists_covariantNormSq_scale_le (r : ℝ) (c₀ : ℝ → FlatTorus 3 → ℝ)
    (a₀ : ℝ → FlatTorus 3 → Fin 3 → ℝ)
    (hc₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × FlatTorus 3 => c₀ p.1 p.2)
    (ha₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × FlatTorus 3 => a₀ p.1 p.2) :
    ∃ μ : ℝ → ℝ, ∀ (c : ℝ → FlatTorus 3 → ℝ) (z : ℝ → Field (FlatTorus 3)),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × FlatTorus 3 => c p.1 p.2) →
      IsSmoothFamily z →
      √(covariantNormSq (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) c (fun t => (z t).1)
          fun t => (0, r • (z t).2)) ≤
        μ √(covariantNormSq (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) c₀ a₀
            (fun t => ((z t).1 - a₀ t, (z t).2)) +
          functionNormSq (torusFrame (d := 3)) (c - c₀)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := FlatTorus 3)) |>.exists_bound_of_continuousOn
      (f := fun p : ℝ × FlatTorus 3 => c₀ p.1 p.2 ^ 2 + ∑ i, a₀ p.1 p.2 i ^ 2)
      ((hc₀.continuous.pow 2).add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp ha₀.continuous).pow 2)).continuousOn
  refine ⟨fun s => √(r ^ 2 * (2 * s ^ 2 + 5184 * (1 + (2 + B) ^ 2) * s ^ 4)),
    fun c z hc hz => Real.sqrt_le_sqrt ?_⟩
  set w : ℝ → Field (FlatTorus 3) := fun t => ((z t).1 - a₀ t, (z t).2)
  have hw : IsSmoothFamily w := ⟨hz.1.sub ha₀, hz.2⟩
  have hq : IsSmoothFamily fun t => ((0, r • (z t).2) : Field (FlatTorus 3)) :=
    ⟨contMDiff_const,
      (contMDiff_const (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓘(ℝ, ℝ)) (c := r)).smul hz.2⟩
  have hcd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × FlatTorus 3 => (c - c₀) p.1 p.2 := hc.sub hc₀
  have hRc := continuous_covariantDensity hc₀.continuous ha₀.continuous hw
  have hFc : Continuous (sobolevDensity (c - c₀)) :=
    ((hcd.continuous.norm.pow 2).add ((contMDiff_deriv_family hcd).continuous.norm.pow 2)).add
      (continuous_finsetSum _ fun j _ => (contMDiff_frameDeriv_family
        (isLocalFrameOn_torusFrame (d := 3)) j hcd).continuous.norm.pow 2)
  have hFe : functionNormSq (torusFrame (d := 3)) (c - c₀) =
      ∫ p, sobolevDensity (c - c₀) p ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3) := by
    rw [← integral_cylinder_eq hFc, functionNormSq, frameVolume_torusFrame_eq_haar]
    simp [sobolevDensity]
  rw [covariantNormSq_torus_eq hc.continuous hz.1.continuous hq,
    covariantNormSq_torus_eq hc₀.continuous ha₀.continuous hw, hFe]
  set ν := (volume.restrict (Icc (0 : ℝ) 1)).prod (haar 3) with hν
  have h40 : ∫ p, (c p.1 p.2 - c₀ p.1 p.2) ^ 4 ∂ν ≤
      5184 * (∫ p, sobolevDensity (c - c₀) p ∂ν) ^ 2 := by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p => ?_)))
      (integral_pow_four_cylinder_le' hcd hFc fun p _ => le_rfl)
    simp [(Even.pow_abs (by decide : Even 4))]
  have h4 : ∀ i, ∫ p, ((z p.1).1 p.2 i - a₀ p.1 p.2 i) ^ 4 ∂ν ≤
      5184 * (∫ p, covariantDensity c₀ a₀ w p ∂ν) ^ 2 := fun i => by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun p => ?_)))
      (integral_pow_four_cylinder_le' (G := fun t y => (w t).1 y i) (hw.form_apply i) hRc
        fun p _ => sobolevDensity_form_le c₀ a₀ w i p)
    simp [w, (Even.pow_abs (by decide : Even 4))]
  have h4ψ : ∫ p, ‖(z p.1).2 p.2‖ ^ 4 ∂ν ≤
      5184 * ((2 + B) * ∫ p, covariantDensity c₀ a₀ w p ∂ν) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_pow_four_cylinder_le' (G := fun t => (w t).2) hw.2
      (continuous_const.mul hRc) fun p hp =>
        sobolevDensity_spinor_le ((le_abs_self _).trans (hB p hp))
  have i0 : Integrable (fun p => (c p.1 p.2 - c₀ p.1 p.2) ^ 4) ν :=
    integrable_cylinder ((hc.continuous.sub hc₀.continuous).pow 4)
  have i1 : ∀ i, Integrable (fun p => ((z p.1).1 p.2 i - a₀ p.1 p.2 i) ^ 4) ν := fun i =>
    integrable_cylinder (((hz.form_apply i).continuous.sub
      ((continuous_apply i).comp ha₀.continuous)).pow 4)
  have i2 : Integrable (fun p => 4 * ‖(z p.1).2 p.2‖ ^ 4) ν :=
    integrable_cylinder (continuous_const.mul (hz.2.continuous.norm.pow 4))
  have iR : Integrable (covariantDensity c₀ a₀ w) ν := integrable_cylinder hRc
  have i01 : Integrable (fun p => (c p.1 p.2 - c₀ p.1 p.2) ^ 4 +
      ∑ i, ((z p.1).1 p.2 i - a₀ p.1 p.2 i) ^ 4) ν :=
    i0.fun_add (integrable_finsetSum _ fun i _ => i1 i)
  refine (integral_mono (integrable_cylinder
    (continuous_covariantDensity hc.continuous hz.1.continuous hq))
    (((iR.const_mul 2).fun_add ((i01.fun_add i2).const_mul (1 / 4))).const_mul (r ^ 2))
    (covariantDensity_scale_le r c c₀ a₀ hz)).trans ?_
  rw [integral_const_mul, integral_add (iR.const_mul 2) ((i01.fun_add i2).const_mul (1 / 4)),
    integral_const_mul, integral_const_mul, integral_add i01 i2,
    integral_add i0 (integrable_finsetSum _ fun i _ => i1 i), integral_const_mul,
    integral_finsetSum _ fun i _ => i1 i]
  have hR0 : 0 ≤ ∫ p, covariantDensity c₀ a₀ w p ∂ν :=
    integral_nonneg fun p => by unfold covariantDensity; positivity
  have hF0 : 0 ≤ ∫ p, sobolevDensity (c - c₀) p ∂ν :=
    integral_nonneg fun p => by unfold sobolevDensity; positivity
  set I := ∫ p, covariantDensity c₀ a₀ w p ∂ν
  set J := ∫ p, sobolevDensity (c - c₀) p ∂ν
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  rw [show √(I + J) ^ 4 = (√(I + J) ^ 2) ^ 2 by ring, Real.sq_sqrt (add_nonneg hR0 hF0)]
  simp only [Fin.sum_univ_three]
  nlinarith [h4 0, h4 1, h4 2, sq_nonneg (2 + B), mul_nonneg hR0 hF0,
    mul_nonneg (sq_nonneg (2 + B)) (mul_nonneg hR0 hF0),
    mul_nonneg (sq_nonneg (2 + B)) (mul_nonneg hF0 hF0), mul_nonneg hF0 hF0, mul_nonneg hR0 hR0]

end MonopoleFloer
