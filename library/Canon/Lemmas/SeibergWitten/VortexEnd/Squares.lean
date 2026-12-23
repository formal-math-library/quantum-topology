/-
The square of the adjoint of the linearised equation on an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Adjoint

/-!
# The square of the adjoint equation on an end

The integral of the square of the adjoint of the linearised equation on an end with many sheets is
the sum of those of its parts along the plane and along the cylinder, up to a term of order zero.
Infinitesimal changes of gauge are orthogonal to the rest, so they only make it larger.

## Main results

* `SeibergWitten.VortexEnd.endIntegral_adjoint`: the square.
* `SeibergWitten.VortexEnd.endIntegral_adjoint_le`: the part of the changes of gauge.
-/

open Complex Filter Set Metric Topology MeasureTheory SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ ρ τ φ S ε : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ}
  {r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The integral of the sum of the squares of two fields. -/
theorem IsEndField.endIntegral_norm_sq {k l k' l' : ℤ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : IsEndField τ φ S k l x) (hy : IsEndField τ φ S k' l' y) (hτ : 0 ≤ τ) :
    IntegrableOn (fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) (period τ) ∧
      endIntegral τ (fun b z => ‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) =
        ∫ p in period τ, (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) :=
  have h := hx.norm_sq_add hy
  ⟨h.2.integrableOn h.1, endIntegral_eq hτ h.2 h.1⟩

/-- **The square of the adjoint equation** on an end with many sheets. -/
theorem endIntegral_adjoint (ha : IsSheets τ φ S a) (hτ : 0 < τ)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hr : IsEndField τ φ S 1 m r)
    (hu : IsEndField τ φ S 0 (m + 1) u) :
    endIntegral τ (fun b z => ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
        ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2) =
      endIntegral τ (fun b z => ‖baseDel g r b z‖ ^ 2 + ‖baseBar g u b z‖ ^ 2 +
        ρ ^ 2 * (‖adjointLinearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (u b) z‖ ^ 2 +
          ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (r b) z‖ ^ 2) -
        2 * ρ * (inner ℂ (u b z 1)
          (8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) z) b * r b z 1 +
            I * √(2 * κ) * del (realConnection fun c => g c z)
              (fun c => endSection (sheetPolynomial ρ a) g c z) b * r b z 0)).re) := by
  have h := ha.isEndPair hg
  simp only [adjointFirst, adjointSecond]
  set α := endSection (sheetPolynomial ρ a) g
  set A : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    linearised κ (realConnection (g b)) (α b) (r b) with hA'
  set B : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (u b) with hB'
  have hA : IsEndField τ φ S 0 (m + 1) A := h.isEndField_linearised hr
  have hB : IsEndField τ φ S 1 m B := h.isEndField_adjointLinearised hu
  have hd := (h.isEndField_base hr).1
  have he := (h.isEndField_base hu).2
  have hDd := h.isEndField_linearised (κ := κ) hd
  have hdA := (h.isEndField_base hA).1
  -- the mixed terms
  obtain ⟨c1, s1⟩ := hd.inner hB
  obtain ⟨c2, s2⟩ := hA.inner he
  obtain ⟨c3, s3⟩ := hDd.inner hu
  obtain ⟨c4, s4⟩ := hdA.inner hu
  have i1 := s1.integrableOn (τ := τ) c1.continuous
  have i2 := s2.integrableOn (τ := τ) c2.continuous
  have i3 := s3.integrableOn (τ := τ) c3.continuous
  have i4 := s4.integrableOn (τ := τ) c4.continuous
  set H : ℂ × ℂ → ℂ := fun p =>
    inner ℂ (baseDel g r p.1 p.2) (B p.1 p.2) -
        inner ℂ (linearised κ (realConnection (g p.1)) (α p.1) (baseDel g r p.1) p.2) (u p.1 p.2) +
      (inner ℂ (A p.1 p.2) (baseBar g u p.1 p.2) + inner ℂ (baseDel g A p.1 p.2) (u p.1 p.2))
    with hH
  have h1 : ∫ p in period τ, H p = 0 := by
    refine (integral_add (i1.sub i3) (i2.add i4)).trans ?_
    rw [integral_sub' i1 i3, integral_add' i2 i4, h.integral_inner_linearised hd hu,
      h.integral_inner_baseDel hτ.le hA hu, sub_self, add_neg_cancel, add_zero]
  let c : ℂ → ℂ → ℂ := fun b z =>
    8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) z) b * r b z 1 +
      I * √(2 * κ) * del (realConnection fun c => g c z) (fun c => α c z) b * r b z 0
  have h2 (b z : ℂ) :
      inner ℂ (linearised κ (realConnection (g b)) (α b) (baseDel g r b) z) (u b z) -
        inner ℂ (baseDel g A b z) (u b z) = inner ℂ (c b z) (u b z 1) := by
    obtain hb | hb := lt_or_ge S b.re
    · rw [h.linearised_baseDel hr.contDiff hb z, inner_add_left, add_sub_cancel_left]
      simp [PiLp.inner_apply, c]
    · obtain ⟨S', R, hS, h0⟩ := hu.eq_zero
      simp [h0 b z (.inl (hb.trans hS.le))]
  have x1 := hB.smul_sub hd ρ
  have x2 := hA.smul_sub he ρ
  obtain ⟨i5, e5⟩ := x1.endIntegral_norm_sq x2 hτ.le
  have h3 : (fun b z => ‖baseDel g r b z‖ ^ 2 + ‖baseBar g u b z‖ ^ 2 +
        ρ ^ 2 * (‖B b z‖ ^ 2 + ‖A b z‖ ^ 2) - 2 * ρ * (inner ℂ (u b z 1) (c b z)).re) =
      fun b z => (fun p : ℂ × ℂ => (‖(ρ : ℂ) • B p.1 p.2 - baseDel g r p.1 p.2‖ ^ 2 +
        ‖(ρ : ℂ) • A p.1 p.2 - baseBar g u p.1 p.2‖ ^ 2) + 2 * ρ * (H p).re) (b, z) := by
    funext b z
    have h4 := congrArg re (h2 b z)
    have h5 := inner_re_symm (𝕜 := ℂ) (baseDel g r b z) (B b z)
    have h6 := inner_re_symm (𝕜 := ℂ) (u b z 1) (c b z)
    simp only [hH, @norm_sub_sq ℂ, norm_smul, inner_smul_left, norm_real, add_re, sub_re,
      RCLike.re_eq_complex_re, conj_ofReal, re_ofReal_mul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h4 h5 h6 ⊢
    rw [h6, ← h4, h5]
    ring
  have s5 : HasEndSupport S H := (s1.map₂ s3 (F := fun x y => x - y) (sub_zero 0)).map₂
    (s2.map₂ s4 (F := fun x y => x + y) (add_zero 0)) (F := fun x y => x + y) (add_zero 0)
  have c5 : Continuous H :=
    (c1.continuous.sub c3.continuous).add (c2.continuous.add c4.continuous)
  have i6 : IntegrableOn (fun p => (H p).re) (period τ) :=
    reCLM.integrable_comp (s5.integrableOn c5)
  refine e5.trans (Eq.trans ?_ (congrArg (endIntegral τ) h3.symm))
  refine Eq.trans ?_ (endIntegral_eq hτ.le ((x1.hasEndSupport.map₂ x2.hasEndSupport
    (F := fun x y => ‖x‖ ^ 2 + ‖y‖ ^ 2) (by simp)).map₂ s5 (F := fun s w => s + 2 * ρ * w.re)
      (by simp)) (((x1.contDiff.continuous.norm.pow 2).add
        (x2.contDiff.continuous.norm.pow 2)).add
          (continuous_const.mul (continuous_re.comp c5)))).symm
  refine Eq.trans ?_ (integral_add i5 (i6.const_mul (2 * ρ))).symm
  have h4 : ∫ p in period τ, (H p).re = 0 :=
    (reCLM.integral_comp_comm (s5.integrableOn c5)).trans (by rw [h1, map_zero])
  rw [integral_const_mul, h4, mul_zero, add_zero]

/-- **Changes of gauge** only make the adjoint equation larger. -/
theorem endIntegral_adjoint_le (ha : IsSheets τ φ S a) (hτ : 0 < τ)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hr : IsEndField τ φ S 1 m r)
    (hu : IsEndField τ φ S 0 (m + 1) u) :
    endIntegral τ (fun b z =>
        ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r (fun b z => !₂[0, u b z 1]) b z‖ ^ 2 +
        ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r (fun b z => !₂[0, u b z 1]) b z‖ ^ 2) ≤
      endIntegral τ (fun b z => ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
        ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2) := by
  have h := ha.isEndPair hg
  simp only [adjointFirst, adjointSecond]
  set α := endSection (sheetPolynomial ρ a) g
  obtain ⟨hv, hw⟩ := hu.component
  set v : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b z => !₂[u b z 0, 0]
  set w : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b z => !₂[0, u b z 1]
  set D : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    linearised κ (realConnection (g b)) (α b) (r b)
  set V : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (v b)
  set W : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (w b)
  have hD : IsEndField τ φ S 0 (m + 1) D := h.isEndField_linearised hr
  have hV : IsEndField τ φ S 1 m V := h.isEndField_adjointLinearised hv
  have hW : IsEndField τ φ S 1 m W := h.isEndField_adjointLinearised hw
  have hU : IsEndField τ φ S 1 m fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (u b) := h.isEndField_adjointLinearised hu
  have hd := (h.isEndField_base hr).1
  have hbv := (h.isEndField_base hv).2
  have hbw := (h.isEndField_base hw).2
  have hbu := (h.isEndField_base hu).2
  have hgauge (b z : ℂ) (hb : S < b.re) := h.adjointLinearised_gauge (κ := κ)
    (f := fun b z => u b z 0) (contDiff_component hu.contDiff 0).contDiffOn hb z
  obtain ⟨c1, s1⟩ := hV.inner hW
  obtain ⟨c2, s2⟩ := hd.inner hV
  obtain ⟨c3, s3⟩ := hD.inner hbv
  have i1 := s1.integrableOn (τ := τ) c1.continuous
  have i2 := s2.integrableOn (τ := τ) c2.continuous
  have i3 := s3.integrableOn (τ := τ) c3.continuous
  have j1 : ∫ p in period τ, inner ℂ (V p.1 p.2) (W p.1 p.2) = 0 := by
    rw [← h.integral_inner_linearised hV hw]
    refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
    obtain hb | hb := lt_or_ge S p.1.re
    · have h1 := (hgauge p.1 p.2 hb).2
      simp only [PiLp.inner_apply, Fin.sum_univ_two]
      rw [h1]
      simp [w]
    · obtain ⟨S', R, hS, h0⟩ := hw.eq_zero
      simp [h0 p.1 p.2 (.inl (hb.trans hS.le))]
  have j2 : (∫ p in period τ, inner ℂ (baseDel g r p.1 p.2) (V p.1 p.2)) +
      ∫ p in period τ, inner ℂ (D p.1 p.2) (baseBar g v p.1 p.2) = 0 := by
    rw [h.integral_inner_baseDel hτ.le hr hV, h.integral_inner_linearised hr hbv, neg_add_eq_zero]
    refine integral_congr_ae (.of_forall fun p => ?_)
    obtain hb | hb := lt_or_ge S p.1.re
    · exact congrArg (inner ℂ (r p.1 p.2)) (hgauge p.1 p.2 hb).1
    · obtain ⟨S', R, hS, h0⟩ := hr.eq_zero
      simp [h0 p.1 p.2 (.inl (hb.trans hS.le))]
  have h1 (b : ℂ) : adjointLinearised κ (realConnection (g b)) (α b) (u b) =
      fun z => W b z + V b z := by
    funext z
    ext i
    fin_cases i
    · simp [W, V, v, w, adjointLinearised, wirtinger_zero, add_comm]
    · simp [W, V, v, w, adjointLinearised, wirtinger_zero, del]
      ring
  have h2 (b z : ℂ) : baseBar g u b z = baseBar g w b z + baseBar g v b z ∧
      inner ℂ (baseBar g w b z) (baseBar g v b z) = 0 := by
    constructor
    · ext i
      fin_cases i <;> simp [v, w, baseBar, dbar, wirtinger_zero]
    · simp [v, w, baseBar, dbar, wirtinger_zero, PiLp.inner_apply]
  obtain ⟨i5, e5⟩ := (hW.smul_sub hd ρ).endIntegral_norm_sq (hD.smul_sub hbw ρ) hτ.le
  obtain ⟨i6, e6⟩ := (hU.smul_sub hd ρ).endIntegral_norm_sq (hD.smul_sub hbu ρ) hτ.le
  refine e5.trans_le (le_trans ?_ e6.ge)
  set H : ℂ × ℂ → ℂ := fun p => (ρ ^ 2 : ℂ) * inner ℂ (V p.1 p.2) (W p.1 p.2) -
    ρ * (inner ℂ (baseDel g r p.1 p.2) (V p.1 p.2) + inner ℂ (D p.1 p.2) (baseBar g v p.1 p.2))
    with hH
  have i7 : IntegrableOn H (period τ) := (i1.const_mul _).sub ((i2.add i3).const_mul _)
  have j3 : ∫ p in period τ, H p = 0 := by
    refine (integral_sub (i1.const_mul _) ((i2.add i3).const_mul _)).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_add' i2 i3, j1, j2, mul_zero, mul_zero,
      sub_zero]
  have i8 : IntegrableOn (fun p => (H p).re) (period τ) := reCLM.integrable_comp i7
  have j4 : ∫ p in period τ, (H p).re = 0 :=
    (reCLM.integral_comp_comm i7).trans (by rw [j3, map_zero])
  rw [← add_zero (∫ p in period τ, _), ← mul_zero 2, ← j4, ← integral_const_mul,
    ← integral_add i5 (i8.const_mul 2)]
  refine integral_mono (i5.add (i8.const_mul 2)) i6 fun p => ?_
  obtain ⟨b, z⟩ := p
  have h3 := (h2 b z).2
  have h4 := @norm_add_sq ℂ _ _ _ _ ((ρ : ℂ) • W b z - baseDel g r b z) ((ρ : ℂ) • V b z)
  have h5 := @norm_sub_sq ℂ _ _ _ _ ((ρ : ℂ) • D b z - baseBar g w b z) (baseBar g v b z)
  rw [← add_sub_right_comm, ← smul_add, ← congrFun (h1 b) z] at h4
  rw [sub_sub, ← (h2 b z).1] at h5
  have h6 := inner_re_symm (𝕜 := ℂ) (W b z) (V b z)
  simp only [inner_sub_left, inner_smul_left, inner_smul_right, h3, sub_zero, conj_ofReal,
    RCLike.re_eq_complex_re, sub_re, re_ofReal_mul] at h4 h5 h6
  dsimp only
  rw [h4, h5, h6, hH]
  simp only [sub_re, ← ofReal_pow, re_ofReal_mul, add_re]
  linarith [sq_nonneg ‖(ρ : ℂ) • V b z‖, sq_nonneg ‖baseBar g v b z‖]

end SeibergWitten.VortexEnd
