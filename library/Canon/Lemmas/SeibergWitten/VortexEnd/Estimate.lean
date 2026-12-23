/-
The linear estimate near an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Parts

/-!
# The linear estimate near an end with many sheets

Near an elliptic orbit several sheets of a holomorphic curve may come together. We show that the
adjoint of the linearised equation at a section `P exp g` close to a vortex in each plane is bounded
below there, with one constant for all large `ρ`.

The equations along the planes are bounded by the adjoint equation, up to a small multiple of the
fields. The fields are bounded by the equations along the planes and the parts along the powers, and
these are bounded by the adjoint equation.

## Main results

* `SeibergWitten.VortexEnd.endIntegral_le_add`, `SeibergWitten.VortexEnd.endIntegral_le_of_parts`:
  the estimate follows from those for the planes and the parts.
* `SeibergWitten.VortexEnd.IsSheets.exists_endIntegral_linearised_le`: the equations along the
  planes.
* `SeibergWitten.VortexEnd.IsSheets.exists_endIntegral_le`: the estimate.
-/

open Complex Filter MeasureTheory Set Metric Topology Polynomial SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ} {α : ℂ → ℂ → ℂ} {b : ℂ}
  {r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The size of the derivative of a section along the cylinder. -/
theorem norm_del_le {g : ℂ → ℝ} {α : ℂ → ℂ} {δ : ℝ} (hg : DifferentiableAt ℝ g b)
    (h1 : ‖fderiv ℝ g b‖ ≤ δ) (h2 : ‖fderiv ℝ α b‖ ≤ δ) (h3 : ‖α b‖ ≤ 2) :
    ‖del (realConnection g) α b‖ ≤ 6 * δ := by
  have h4 : ‖fderiv ℝ (fun c => (g c : ℂ)) b‖ ≤ δ := by
    have h5 := (ofRealCLM.hasFDerivAt.comp b hg.hasFDerivAt).fderiv
    refine (congrArg norm h5).trans_le ((ofRealLI.norm_toContinuousLinearMap_comp).trans_le h1)
  have h5 := (norm_wirtinger_le (fun c => (g c : ℂ)) b).1.trans h4
  have h6 := (norm_wirtinger_le α b).1.trans h2
  have hδ := (norm_nonneg _).trans h1
  rw [del, conj_realConnection hg]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat, one_mul, mul_one]
  have h7 := mul_le_mul (mul_le_mul_of_nonneg_left h5 zero_le_two) h3 (norm_nonneg _)
    (by positivity)
  linarith

private theorem norm_inner_mixed_le {x y : EuclideanSpace ℂ (Fin 2)} {v w : ℂ} {δ : ℝ}
    (hv : ‖v‖ ≤ δ) (hw : ‖w‖ ≤ 6 * δ) :
    ‖inner ℂ (y 1) (8 * v * x 1 + I * √(2 * κ) * w * x 0)‖ ≤
      (8 + 6 * √(2 * κ)) * δ * (‖x‖ * ‖y‖) := by
  have hδ := (norm_nonneg _).trans hv
  have h1 : ‖8 * v * x 1 + I * √(2 * κ) * w * x 0‖ ≤ 8 * δ * ‖x‖ + √(2 * κ) * (6 * δ) * ‖x‖ := by
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_mul, norm_mul, norm_ofNat]
      gcongr
      exact PiLp.norm_apply_le x 1
    · rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exact PiLp.norm_apply_le x 0
  calc _ ≤ ‖y 1‖ * ‖8 * v * x 1 + I * √(2 * κ) * w * x 0‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (8 * δ * ‖x‖ + √(2 * κ) * (6 * δ) * ‖x‖) :=
        mul_le_mul (PiLp.norm_apply_le y 1) h1 (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- The derivative of the section along the cylinder is smooth. -/
theorem IsEndPair.contDiffOn_del_base {m : ℤ} (h : IsEndPair τ φ S m g α) : ContDiffOn ℝ ∞
    (fun p : ℂ × ℂ => del (realConnection fun c => g c p.2) (fun c => α c p.2) p.1)
      {p | S < p.1.re} :=
  (contDiffOn_const.mul
    (contDiffOn_wirtinger_fiber (isOpen_end S) h.contDiffOn_section).2.1).sub
      ((contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn h.contDiffOn_connection.2)).mul
        h.contDiffOn_section)

/-- The mixed term in the square of the adjoint equation is smooth. -/
private theorem contDiff_mixed (h : IsEndPair τ φ S m g α) (hr : IsEndField τ φ S 1 m r)
    (hu : IsEndField τ φ S 0 (m + 1) u) : Continuous (fun p : ℂ × ℂ => inner ℂ (u p.1 p.2 1)
        (8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) p.2) p.1 * r p.1 p.2 1 +
          I * √(2 * κ) * del (realConnection fun c => g c p.2) (fun c => α c p.2) p.1 *
            r p.1 p.2 0)) ∧
      HasEndSupport S fun p : ℂ × ℂ => inner ℂ (u p.1 p.2 1)
        (8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) p.2) p.1 * r p.1 p.2 1 +
          I * √(2 * κ) * del (realConnection fun c => g c p.2) (fun c => α c p.2) p.1 *
            r p.1 p.2 0) := by
  have hΩ := isOpen_end S
  obtain ⟨S', N, hS, h0⟩ := hu.eq_zero
  have s1 : HasEndSupport S fun p : ℂ × ℂ => inner ℂ (u p.1 p.2 1)
      (8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) p.2) p.1 * r p.1 p.2 1 +
        I * √(2 * κ) * del (realConnection fun c => g c p.2) (fun c => α c p.2) p.1 *
          r p.1 p.2 0) := ⟨S', N, hS, fun p hp => by simp [h0 p.1 p.2 hp]⟩
  have h1 := (contDiffOn_wirtinger_fiber hΩ (f := fun b z => (g b z : ℂ))
    (ofRealCLM.contDiff.comp_contDiffOn h.contDiffOn_real)).1.2
  have h2 := (contDiffOn_wirtinger_fiber hΩ (f := fun b z => wirtingerBar (fun w => (g b w : ℂ)) z)
    h1).2.1
  have hc {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {k l : ℤ} (hx : IsEndField τ φ S k l x)
      (i : Fin 2) := (contDiff_component hx.contDiff i).contDiffOn (s := {p | S < p.1.re})
  exact ⟨(s1.contDiff ((hc hu 1).inner ℂ (((contDiffOn_const.mul h2).mul (hc hr 1)).add
    ((contDiffOn_const.mul h.contDiffOn_del_base).mul (hc hr 0))))).continuous, s1⟩

/-- If the square of an equation is a sum of squares up to a small mixed term, then it bounds the
squares. -/
theorem endIntegral_le_add {ρ E δ : ℝ} {f₁ f₂ f₃ : ℂ × ℂ → ℝ} {M : ℂ × ℂ → ℂ} (hτ : 0 ≤ τ)
    (hρ : 1 ≤ ρ) (h1 : Continuous f₁ ∧ HasEndSupport S f₁) (h2 : Continuous f₂ ∧ HasEndSupport S f₂)
    (h3 : Continuous f₃ ∧ HasEndSupport S f₃) (hM : Continuous M ∧ HasEndSupport S M)
    (h0 : ∀ p, 0 ≤ f₁ p) (hδ : ∀ p, 2 * ρ * (M p).re ≤ ρ ^ 2 * (δ * f₃ p)) (hE : 0 ≤ E)
    (h : E = endIntegral τ fun b z => f₁ (b, z) + ρ ^ 2 * f₂ (b, z) - 2 * ρ * (M (b, z)).re) :
    endIntegral τ (fun b z => f₂ (b, z)) ≤ E + δ * endIntegral τ fun b z => f₃ (b, z) := by
  obtain ⟨c1, s1⟩ := h1
  obtain ⟨c2, s2⟩ := h2
  obtain ⟨c3, s3⟩ := hM
  obtain ⟨c4, s4⟩ := h3
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have s5 := (s1.map₂ s2 (F := fun x y => x + ρ ^ 2 * y) (by simp)).map₂ s3
    (F := fun x w => x - 2 * ρ * w.re) (by simp)
  have c5 := (c1.add (continuous_const.mul c2 (f := fun _ => ρ ^ 2))).sub
    (continuous_const.mul (continuous_re.comp c3) (f := fun _ => 2 * ρ))
  have e2 := endIntegral_eq hτ s5 c5
  have i2 := s2.integrableOn (τ := τ) c2
  have i4 := s4.integrableOn (τ := τ) c4
  have i5 := s5.integrableOn (τ := τ) c5
  have h2 := setIntegral_mono (i2.const_mul (ρ ^ 2)) (i5.add (i4.const_mul (ρ ^ 2 * δ)))
    fun p => by
      have h2 := hδ p
      have h3 := h0 p
      simp only [Pi.add_apply]
      linarith
  rw [integral_const_mul, integral_add' i5 (i4.const_mul _), integral_const_mul,
    ← h.trans e2, ← endIntegral_eq hτ s2 c2, ← endIntegral_eq hτ s4 c4] at h2
  have h3 := le_mul_of_one_le_left hE (one_le_pow₀ hρ : 1 ≤ ρ ^ 2)
  refine le_of_mul_le_mul_left (h2.trans ?_) (by positivity : 0 < ρ ^ 2)
  rw [mul_add, ← mul_assoc]
  exact add_le_add_left h3 _

/-- If an equation bounds the parts of a field and, up to a small multiple of the field, the
equations along the planes, then it bounds the field. -/
theorem endIntegral_le_of_parts {ι : Type*} [Fintype ι] {A K : ℝ} {f₁ f₂ : ℂ × ℂ → ℝ}
    {l : ι → ℝ × ℝ → ℝ} {L : ι → ℝ} (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (h1 : Continuous f₁ ∧ HasEndSupport S f₁) (h2 : Continuous f₂ ∧ HasEndSupport S f₂)
    (h0 : ∀ p, 0 ≤ f₁ p)
    (hl : ∀ k, Integrable (l k) (periodMeasure τ) ∧ ∫ p, l k p ∂periodMeasure τ ≤ L k * A)
    (h3 : ∀ p : ℝ × ℝ,
      ∫ z, f₁ (⟨p.1, p.2⟩, z) ≤ K * ((∫ z, f₂ (⟨p.1, p.2⟩, z)) + ∑ k, l k p))
    (h4 : endIntegral τ (fun b z => f₂ (b, z)) ≤
      A + 1 / (2 * K + 1) * endIntegral τ fun b z => f₁ (b, z)) :
    endIntegral τ (fun b z => f₁ (b, z)) ≤ 2 * K * (1 + ∑ k, L k) * A := by
  obtain ⟨i1, e1⟩ := h1.2.endIntegral_eq_integral h1.1 hτ
  obtain ⟨i2, e2⟩ := h2.2.endIntegral_eq_integral h2.1 hτ
  have hN : 0 ≤ endIntegral τ fun b z => f₁ (b, z) :=
    integral_nonneg fun s => intervalIntegral.integral_nonneg hτ fun t _ =>
      integral_nonneg fun z => h0 _
  have i3 := integrable_finsetSum Finset.univ fun k _ => (hl k).1
  have h7 := integral_mono i1 ((i2.fun_add i3).const_mul K) h3
  rw [integral_const_mul, integral_add i2 i3, integral_finsetSum _ fun k _ => (hl k).1, ← e1,
    ← e2] at h7
  have h8 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hl k).2).trans_eq
    (Finset.sum_mul _ _ _).symm
  have h9 : K * (1 / (2 * K + 1) * endIntegral τ fun b z => f₁ (b, z)) ≤
      (endIntegral τ fun b z => f₁ (b, z)) / 2 := by
    rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  linarith [mul_le_mul_of_nonneg_left (add_le_add h4 h8) hK]

/-- **The equations along the plane** are bounded by the adjoint equation and a small multiple of
the fields. -/
theorem IsSheets.exists_endIntegral_linearised_le (ha : IsSheets τ φ S a) (hκ : 0 < κ) (hτ : 0 < τ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧ ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ)
      (r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ ρ → S' ≤ R →
      IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m r →
      IsEndField τ φ R 0 (m + 1) u → endIntegral τ (fun b z =>
          ‖adjointLinearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (u b) z‖ ^ 2 +
          ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (r b) z‖ ^ 2) ≤
        endIntegral τ (fun b z => ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
          ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2) +
        δ * endIntegral τ fun b z => ‖r b z‖ ^ 2 + ‖u b z‖ ^ 2 := by
  obtain ⟨D, hD⟩ := ha.exists_forall_slow hκ
  obtain ⟨ε, S', hε, hS, h⟩ := hD (min (1 / 8) (δ / (8 + 6 * √(2 * κ)))) (by positivity)
  refine ⟨ε, S', hε, hS, fun ρ R g r u hρ hR hg hr hu => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have ha' := ha.mono (hS.trans hR)
  have hp := ha'.isEndPair hg
  have hA := hp.isEndField_linearised (κ := κ) hr
  have hB := hp.isEndField_adjointLinearised (κ := κ) hu
  set d := min (1 / 8) (δ / (8 + 6 * √(2 * κ)))
  have hd0 : 0 < d := by positivity
  have hd8 : d ≤ 1 / 8 := min_le_left _ _
  have hdδ : (8 + 6 * √(2 * κ)) * d ≤ δ := by
    rw [← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  have hA0 : 0 ≤ endIntegral τ (fun b z =>
      ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
        ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2) :=
    integral_nonneg fun s => intervalIntegral.integral_nonneg hτ.le fun t _ =>
      integral_nonneg fun z => by positivity
  refine endIntegral_le_add hτ.le hρ ((hp.isEndField_base hr).1.norm_sq_add
    (hp.isEndField_base hu).2) (hB.norm_sq_add hA) (hr.norm_sq_add hu)
    (contDiff_mixed (κ := κ) hp hr hu) (fun p => by positivity) (fun p => ?_) hA0
    (endIntegral_adjoint ha' hτ hg hr hu)
  obtain hb | hb := lt_or_ge R p.1.re
  · obtain ⟨⟨h1, -⟩, -, h2, h3, h4⟩ := h ρ R g p.1 p.2 hρ hR hg hb
    have h5 : ‖endSection (sheetPolynomial ρ a) g p.1 p.2‖ ≤ 2 := by
      have h6 := (potential_spec hκ (monic_sheetPolynomial ρ a p.1).1).2.norm_le_one p.2
      have h7 := (norm_sub_norm_le_of_abs_sub_le (sheetPolynomial ρ a p.1) (h1.trans hd8)).1
      rw [endSection]
      linarith
    have h6 := norm_inner_mixed_le (κ := κ) (x := r p.1 p.2) (y := u p.1 p.2) h4
      (norm_del_le (differentiableAt_fiber_base hg.contDiffOn hb p.2).2 h3 h2 h5)
    refine (mul_le_mul_of_nonneg_left ((re_le_norm _).trans h6) (by positivity)).trans ?_
    calc _ = ρ ^ 2 * ((8 + 6 * √(2 * κ)) * d * (2 * ‖r p.1 p.2‖ * ‖u p.1 p.2‖)) := by ring
      _ ≤ _ := by
        gcongr
        exact two_mul_le_add_sq _ _
  · obtain ⟨S₃, N, hS₃, h0⟩ := hu.eq_zero
    simp only [h0 p.1 p.2 (.inl (hb.trans hS₃.le)), PiLp.zero_apply, inner_zero_left, zero_re,
      mul_zero]
    positivity

/-- **The linear estimate near an end with many sheets.** The adjoint of the linearised equation is
bounded below with one constant for all large `ρ`. -/
theorem IsSheets.exists_endIntegral_le (ha : IsSheets τ φ S a) (hκ : 0 < κ) (hτ : 0 < τ)
    (hφ : Irrational (φ / (2 * π))) : ∃ K ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧
      ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ) (r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ ρ → S' ≤ R →
        IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m r →
          IsEndField τ φ R 0 (m + 1) u →
            endIntegral τ (fun b z => ‖r b z‖ ^ 2 + ‖u b z‖ ^ 2) ≤
              K * endIntegral τ fun b z => ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
                ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 := by
  obtain ⟨T, μ, M, S₁, hS₁, hμ, hT, hW⟩ := ha.exists_weights hκ hτ hφ
  have h1 (k : Fin m) := ha.exists_integral_part_le hκ hτ (T := T k) (μ := μ) (j := m - 1 - k)
    (M := M) (S₁ := S₁) (hμ k) (fun A hA N => by
      have h1 : ((m - 1 - k : ℕ) : ℝ) = m - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by have := k.2; omega), Nat.cast_one]
      rw [h1]
      convert hT k A hA N using 3
      ring) fun ρ b z hρ hb => (hW ρ b hρ hb).1 k z
  choose K₁ ε₁ S₂ hK₁ hε₁ hS₂ h1 using h1
  obtain ⟨K₃, ε₃, S₃, hK₃, hε₃, hS₃, h3⟩ := ha.exists_integral_plane_le hκ (M := M) (S₁ := S₁)
    (W := fun k ρ b => ∏ i ∈ T k, (1 + ρ * Real.exp (-(μ i * b.re))))
    fun ρ b hρ hb => (hW ρ b hρ hb).2
  obtain ⟨ε₄, S₄, hε₄, hS₄, h4⟩ := ha.exists_endIntegral_linearised_le hκ hτ
    (δ := 1 / (2 * K₃ + 1)) (by positivity)
  obtain ⟨ε, hε₁, hε₃, hε₄, hε⟩ : ∃ ε, (∀ k, ε ≤ ε₁ k) ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ 0 < ε := by
    have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, ε ∈ Ioc 0 (ε₁ k) :=
      eventually_all.2 fun k => Ioc_mem_nhdsGT (hε₁ k)
    obtain ⟨ε, h6, h7, h8⟩ := (h5.and ((eventually_mem_set.2 (Ioc_mem_nhdsGT hε₃)).and
      (Ioc_mem_nhdsGT hε₄))).exists
    exact ⟨ε, fun k => (h6 k).2, h7.2, h8.2, h7.1⟩
  obtain ⟨S', hS'₂, hS'₃, hS'₄⟩ := ((eventually_all.2 fun k => eventually_ge_atTop (S₂ k)).and
    ((eventually_ge_atTop S₃).and (eventually_ge_atTop S₄))).exists
  refine ⟨2 * K₃ * (1 + ∑ k, K₁ k), ε, S', hε, hS₃.trans hS'₃, fun ρ R g r u hρ hR hg hr hu => ?_⟩
  have hR₃ := hS'₃.trans hR
  have hR₄ := hS'₄.trans hR
  have hp := (ha.mono (hS₃.trans hR₃)).isEndPair hg
  exact endIntegral_le_of_parts hτ.le hK₃ (hr.norm_sq_add hu)
    ((hp.isEndField_adjointLinearised (κ := κ) hu).norm_sq_add
      (hp.isEndField_linearised (κ := κ) hr)) (fun p => by positivity)
    (fun k => h1 k ρ R g r u hρ ((hS'₂ k).trans hR) (hg.mono (hε₁ k)) hr hu)
    (fun p => h3 ρ R g r u ⟨p.1, p.2⟩ hρ hR₃ (hg.mono hε₃) hr hu)
    (h4 ρ R g r u hρ hR₄ (hg.mono hε₄) hr hu)

end SeibergWitten.VortexEnd
