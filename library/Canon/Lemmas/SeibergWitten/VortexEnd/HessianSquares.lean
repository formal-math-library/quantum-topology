/-
The square of the linearised equation on an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Hessian
import Canon.Lemmas.SeibergWitten.VortexEnd.Squares

/-!
# The square of the linearised equation on an end

The integral of the square of the linearised equation on an end with many sheets is the sum of those
of its parts along the plane and along the cylinder, up to a term of order zero. This term has only
the first component of the second field, so the integral is smaller without the other component.

## Main results

* `SeibergWitten.VortexEnd.endIntegral_hessian`: the square.
* `SeibergWitten.VortexEnd.endIntegral_hessian_le`: the part without the second component.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ ρ τ φ S ε : ℝ} {g : ℂ → ℂ → ℝ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

section Commute

variable {k : ℤ} {α : ℂ → ℂ → ℂ} {b : ℂ} (h : IsEndPair τ φ S k g α)
include h

/-- The operators along the plane and the cylinder commute. -/
private theorem dbar_dbar {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re}) (hb : S < b.re) (z : ℂ) :
    dbar (realConnection (g b))
        (fun w => dbar (realConnection fun c => g c w) (fun c => f c w) b) z =
      dbar (realConnection fun c => g c z) (fun c => dbar (realConnection (g c)) (f c) z) b := by
  have hΩ := isOpen_end S
  have hg : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (g p.1 p.2 : ℂ)) {p | S < p.1.re} :=
    ofRealCLM.contDiff.comp_contDiffOn h.contDiffOn_real
  have h1 := contDiffOn_wirtinger_fiber hΩ hf
  have h2 := contDiffOn_wirtinger_fiber (f := fun b z => (g b z : ℂ)) hΩ hg
  have h3 (q : ℂ → ℝ) (z : ℂ) :
      I * realConnection q z = 2 * wirtingerBar (fun w => (q w : ℂ)) z := by
    rw [realConnection]
    linear_combination (-2 * wirtingerBar (fun w => (q w : ℂ)) z) * I_mul_I
  simp only [dbar, h3]
  rw [(wirtinger_covariant 2 2 (differentiableAt_fiber_base
      (f := fun b w => wirtingerBar (fun c => f c w) b) h1.2.2 hb z).1
      (differentiableAt_fiber_base (f := fun b w => wirtingerBar (fun c => (g c w : ℂ)) b) h2.2.2 hb
        z).1 (differentiableAt_fiber_base hf hb z).1).2,
    (wirtinger_covariant 2 2 (differentiableAt_fiber_base
      (f := fun b w => wirtingerBar (f b) w) h1.1.2 hb z).2
      (differentiableAt_fiber_base (f := fun b w => wirtingerBar (fun w => (g b w : ℂ)) w) h2.1.2 hb
        z).2 (differentiableAt_fiber_base hf hb z).2).2, (wirtinger_comm hΩ hf hb).2.2,
    (wirtinger_comm (f := fun b z => (g b z : ℂ)) hΩ hg hb).2.2]
  ring

/-- The linearised equation commutes with the operator along the cylinder up to a term of order
zero. -/
theorem IsEndPair.linearised_baseBar (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hb : S < b.re)
    (z : ℂ) : linearised κ (realConnection (g b)) (α b) (baseBar g x b) z =
      baseBar g (fun b => linearised κ (realConnection (g b)) (α b) (x b)) b z -
        !₂[I * √(2 * κ) * conj (del (realConnection fun c => g c z) (fun c => α c z) b) * x b z 1,
          0] := by
  have hΩ := isOpen_end S
  have hx' (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2 i) {p | S < p.1.re} :=
    (contDiff_component hx i).contDiffOn
  have h0 := contDiffOn_wirtinger_fiber (f := fun b z => x b z 0) hΩ (hx' 0)
  have h1 := contDiffOn_wirtinger_fiber (f := fun b z => x b z 1) hΩ (hx' 1)
  have hα := (differentiableAt_fiber_base h.contDiffOn_section hb z).2
  have hd (i : Fin 2) := (differentiableAt_fiber_base (f := fun b z => x b z i) (hx' i) hb z)
  ext i
  fin_cases i
  · have h2 : (fun c => linearised κ (realConnection (g c)) (α c) (x c) z 0) = fun c =>
        2 * wirtinger (fun w => x c w 0) z - -(I * √(2 * κ)) * conj (α c z) * x c z 1 :=
      funext fun c => by simp [linearised]
    have hα' : DifferentiableAt ℝ (fun c => conj (α c z)) b := conjCLE.differentiableAt.comp b hα
    change 2 * wirtinger (fun w => 2 * wirtingerBar (fun c => x c w 0) b) z +
      I * √(2 * κ) * conj (α b z) * (2 * wirtingerBar (fun c => x c z 1) b -
        I * realConnection (fun c => g c z) b * x b z 1) =
      2 * wirtingerBar (fun c => linearised κ (realConnection (g c)) (α c) (x c) z 0) b -
        I * √(2 * κ) * conj (del (realConnection fun c => g c z) (fun c => α c z) b) * x b z 1
    rw [h2, (wirtinger_covariant 2 (-(I * √(2 * κ))) (differentiableAt_fiber_base
        (f := fun b w => wirtinger (fun w => x b w 0) w) h0.1.1 hb z).2 hα' (hd 1).2).2,
      (wirtinger_const_mul 2 (differentiableAt_fiber_base
        (f := fun b w => wirtingerBar (fun c => x c w 0) b) h0.2.2 hb z).1).1,
      (wirtinger_comm (f := fun b z => x b z 0) hΩ (hx' 0) hb).2.1, (wirtinger_conj hα).2, del,
      map_sub, map_mul, map_mul, map_mul, conj_I, Complex.conj_ofNat, conj_conj]
    ring
  · have h2 : (fun c => linearised κ (realConnection (g c)) (α c) (x c) z 1) = fun c =>
        1 * dbar (realConnection (g c)) (fun w => x c w 1) z - I * √(2 * κ) * α c z * x c z 0 :=
      funext fun c => by simp [linearised]
    have h3 := dbar_dbar h (f := fun b z => x b z 1) (hx' 1) hb z
    have h4 : DifferentiableAt ℝ (fun c => dbar (realConnection (g c)) (fun w => x c w 1) z) b :=
      ((differentiableAt_fiber_base (f := fun b w => wirtingerBar (fun w => x b w 1) w) h1.1.2 hb
        z).2.const_mul 2).sub (((differentiableAt_fiber_base (f := fun b => realConnection (g b))
          h.contDiffOn_connection.1 hb z).2.const_mul I).mul (hd 1).2)
    have h5 := h.dbar_base b z hb
    change dbar (realConnection (g b)) (fun w => dbar (realConnection fun c => g c w)
        (fun c => x c w 1) b) z - I * √(2 * κ) * α b z * (2 * wirtingerBar (fun c => x c z 0) b) =
      2 * wirtingerBar (fun c => linearised κ (realConnection (g c)) (α c) (x c) z 1) b -
        I * realConnection (fun c => g c z) b *
          linearised κ (realConnection (g b)) (α b) (x b) z 1 - 0
    rw [dbar] at h5
    rw [h3, h2, (wirtinger_covariant 1 (I * √(2 * κ)) h4 hα (hd 0).2).2, congrFun h2 b, dbar]
    linear_combination (I * √(2 * κ) * x b z 0) * h5

end Commute

/-- Sums of fields. -/
theorem IsEndField.smul_add {k l : ℤ} (hx : IsEndField τ φ S k l x)
    (hy : IsEndField τ φ S k l y) (c : ℂ) : IsEndField τ φ S k l fun b z => c • x b z + y b z := by
  simpa using hx.smul_sub (hy.smul_sub hy 0) c

variable {m : ℕ} {a : Fin m → ℂ → ℂ} (ha : IsSheets τ φ S a) (hτ : 0 < τ)
  (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hx : IsEndField τ φ S 1 m x)
  (hy : IsEndField τ φ S 0 (m + 1) y)
include ha hτ hg hx hy

/-- **The square of the linearised equation** on an end with many sheets. -/
theorem endIntegral_hessian :
    endIntegral τ (fun b z => ‖hessianFirst κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 +
        ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2) =
      endIntegral τ (fun b z => ‖baseBar g x b z‖ ^ 2 + ‖baseDel g y b z‖ ^ 2 +
        ρ ^ 2 * (‖adjointLinearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (y b) z‖ ^ 2 +
          ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (x b) z‖ ^ 2) -
        2 * ρ * (inner ℂ (y b z 0) (I * √(2 * κ) * conj (del (realConnection fun c => g c z)
          (fun c => endSection (sheetPolynomial ρ a) g c z) b) * x b z 1)).re) := by
  have h := ha.isEndPair hg
  simp only [hessianFirst, hessianSecond]
  set α := endSection (sheetPolynomial ρ a) g
  set A : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    linearised κ (realConnection (g b)) (α b) (x b) with hA'
  set B : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (y b) with hB'
  have hA : IsEndField τ φ S 0 (m + 1) A := h.isEndField_linearised hx
  have hB : IsEndField τ φ S 1 m B := h.isEndField_adjointLinearised hy
  have hd := (h.isEndField_base hx).2
  have he := (h.isEndField_base hy).1
  have hDd := h.isEndField_linearised (κ := κ) hd
  have hdA := (h.isEndField_base hA).2
  -- the mixed terms
  obtain ⟨c1, s1⟩ := hd.inner hB
  obtain ⟨c2, s2⟩ := he.inner hA
  obtain ⟨c3, s3⟩ := hDd.inner hy
  obtain ⟨c4, s4⟩ := hy.inner hdA
  have i1 := s1.integrableOn (τ := τ) c1.continuous
  have i2 := s2.integrableOn (τ := τ) c2.continuous
  have i3 := s3.integrableOn (τ := τ) c3.continuous
  have i4 := s4.integrableOn (τ := τ) c4.continuous
  set H : ℂ × ℂ → ℂ := fun p =>
    inner ℂ (baseBar g x p.1 p.2) (B p.1 p.2) -
        inner ℂ (linearised κ (realConnection (g p.1)) (α p.1) (baseBar g x p.1) p.2) (y p.1 p.2) +
      (inner ℂ (baseDel g y p.1 p.2) (A p.1 p.2) + inner ℂ (y p.1 p.2) (baseBar g A p.1 p.2))
    with hH
  have h1 : ∫ p in period τ, H p = 0 := by
    refine (integral_add (i1.sub i3) (i2.add i4)).trans ?_
    rw [integral_sub' i1 i3, integral_add' i2 i4, h.integral_inner_linearised hd hy,
      h.integral_inner_baseDel hτ.le hy hA, sub_self, neg_add_cancel, add_zero]
  let c : ℂ → ℂ → ℂ := fun b z =>
    I * √(2 * κ) * conj (del (realConnection fun c => g c z) (fun c => α c z) b) * x b z 1
  have h2 (b z : ℂ) :
      inner ℂ (baseBar g A b z) (y b z) -
        inner ℂ (linearised κ (realConnection (g b)) (α b) (baseBar g x b) z) (y b z) =
          inner ℂ (c b z) (y b z 0) := by
    obtain hb | hb := lt_or_ge S b.re
    · rw [h.linearised_baseBar hx.contDiff hb z, inner_sub_left, sub_sub_cancel]
      simp [PiLp.inner_apply, c]
    · obtain ⟨S', R, hS, h0⟩ := hy.eq_zero
      simp [h0 b z (.inl (hb.trans hS.le))]
  have x1 := hB.smul_add hd ρ
  have x2 := hA.smul_add he ρ
  obtain ⟨i5, e5⟩ := x1.endIntegral_norm_sq x2 hτ.le
  have h3 : (fun b z => ‖baseBar g x b z‖ ^ 2 + ‖baseDel g y b z‖ ^ 2 +
        ρ ^ 2 * (‖B b z‖ ^ 2 + ‖A b z‖ ^ 2) - 2 * ρ * (inner ℂ (y b z 0) (c b z)).re) =
      fun b z => (fun p : ℂ × ℂ => (‖(ρ : ℂ) • B p.1 p.2 + baseBar g x p.1 p.2‖ ^ 2 +
        ‖(ρ : ℂ) • A p.1 p.2 + baseDel g y p.1 p.2‖ ^ 2) - 2 * ρ * (H p).re) (b, z) := by
    funext b z
    have h4 := congrArg re (h2 b z)
    have h5 := inner_re_symm (𝕜 := ℂ) (baseBar g x b z) (B b z)
    have h6 := inner_re_symm (𝕜 := ℂ) (y b z 0) (c b z)
    have h7 := inner_re_symm (𝕜 := ℂ) (baseDel g y b z) (A b z)
    have h8 := inner_re_symm (𝕜 := ℂ) (y b z) (baseBar g A b z)
    simp only [hH, @norm_add_sq ℂ, norm_smul, inner_smul_left, norm_real, add_re, sub_re,
      RCLike.re_eq_complex_re, conj_ofReal, re_ofReal_mul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h4 h5 h6 h7 h8 ⊢
    rw [h6, ← h4, h5, h7, h8]
    ring
  have s5 : HasEndSupport S H := (s1.map₂ s3 (F := fun x y => x - y) (sub_zero 0)).map₂
    (s2.map₂ s4 (F := fun x y => x + y) (add_zero 0)) (F := fun x y => x + y) (add_zero 0)
  have c5 : Continuous H :=
    (c1.continuous.sub c3.continuous).add (c2.continuous.add c4.continuous)
  have i6 : IntegrableOn (fun p => (H p).re) (period τ) :=
    reCLM.integrable_comp (s5.integrableOn c5)
  refine e5.trans (Eq.trans ?_ (congrArg (endIntegral τ) h3.symm))
  refine Eq.trans ?_ (endIntegral_eq hτ.le ((x1.hasEndSupport.map₂ x2.hasEndSupport
    (F := fun x y => ‖x‖ ^ 2 + ‖y‖ ^ 2) (by simp)).map₂ s5 (F := fun s w => s - 2 * ρ * w.re)
      (by simp)) (((x1.contDiff.continuous.norm.pow 2).add
        (x2.contDiff.continuous.norm.pow 2)).sub
          (continuous_const.mul (continuous_re.comp c5)))).symm
  refine Eq.trans ?_ (integral_sub i5 (i6.const_mul (2 * ρ))).symm
  have h4 : ∫ p in period τ, (H p).re = 0 :=
    (reCLM.integral_comp_comm (s5.integrableOn c5)).trans (by rw [h1, map_zero])
  rw [integral_const_mul, h4, mul_zero, sub_zero]

/-- **Without the second component** of the second field the linearised equation is smaller. -/
theorem endIntegral_hessian_le :
    endIntegral τ (fun b z =>
        ‖hessianFirst κ ρ (sheetPolynomial ρ a) g x (fun b z => !₂[y b z 0, 0]) b z‖ ^ 2 +
        ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x (fun b z => !₂[y b z 0, 0]) b z‖ ^ 2) ≤
      endIntegral τ (fun b z => ‖hessianFirst κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 +
        ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2) := by
  have h := ha.isEndPair hg
  simp only [hessianFirst, hessianSecond]
  set α := endSection (sheetPolynomial ρ a) g
  obtain ⟨hv, hw⟩ := hy.component
  set v : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b z => !₂[y b z 0, 0]
  set w : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b z => !₂[0, y b z 1]
  set A : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    linearised κ (realConnection (g b)) (α b) (x b)
  set V : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (v b)
  set W : ℂ → ℂ → EuclideanSpace ℂ (Fin 2) := fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (w b)
  have hA : IsEndField τ φ S 0 (m + 1) A := h.isEndField_linearised hx
  have hV : IsEndField τ φ S 1 m V := h.isEndField_adjointLinearised hv
  have hW : IsEndField τ φ S 1 m W := h.isEndField_adjointLinearised hw
  have hY : IsEndField τ φ S 1 m fun b =>
    adjointLinearised κ (realConnection (g b)) (α b) (y b) := h.isEndField_adjointLinearised hy
  have hd := (h.isEndField_base hx).2
  have hbv := (h.isEndField_base hv).1
  have hbw := (h.isEndField_base hw).1
  have hby := (h.isEndField_base hy).1
  obtain ⟨c1, s1⟩ := hV.inner hW
  obtain ⟨c2, s2⟩ := hd.inner hW
  obtain ⟨c3, s3⟩ := hbw.inner hA
  have i1 := s1.integrableOn (τ := τ) c1.continuous
  have i2 := s2.integrableOn (τ := τ) c2.continuous
  have i3 := s3.integrableOn (τ := τ) c3.continuous
  have j1 : ∫ p in period τ, inner ℂ (V p.1 p.2) (W p.1 p.2) = 0 := by
    rw [← h.integral_inner_linearised hV hw]
    refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
    obtain hb | hb := lt_or_ge S p.1.re
    · have h1 := (h.adjointLinearised_gauge (κ := κ) (f := fun b z => y b z 0)
        (contDiff_component hy.contDiff 0).contDiffOn hb p.2).2
      simp only [PiLp.inner_apply, Fin.sum_univ_two]
      rw [h1]
      simp [w]
    · obtain ⟨S', R, hS, h0⟩ := hw.eq_zero
      simp [h0 p.1 p.2 (.inl (hb.trans hS.le))]
  have j2 : ((∫ p in period τ, inner ℂ (baseBar g x p.1 p.2) (W p.1 p.2)) +
      ∫ p in period τ, inner ℂ (baseDel g w p.1 p.2) (A p.1 p.2)).re = 0 := by
    rw [← h.integral_inner_linearised hd hw, h.integral_inner_baseDel hτ.le hw hA, add_re, neg_re,
      ← conj_re (∫ p in period τ, inner ℂ (w p.1 p.2) _), ← integral_conj, ← sub_eq_add_neg,
      sub_eq_zero]
    refine congrArg re (integral_congr_ae (.of_forall fun p => ?_))
    dsimp only
    rw [inner_conj_symm]
    obtain hb | hb := lt_or_ge S p.1.re
    · rw [h.linearised_baseBar hx.contDiff hb p.2, inner_sub_left, sub_eq_self]
      simp [w, PiLp.inner_apply]
    · obtain ⟨S', R, hS, h0⟩ := hw.eq_zero
      simp [h0 p.1 p.2 (.inl (hb.trans hS.le))]
  have h1 (b : ℂ) : adjointLinearised κ (realConnection (g b)) (α b) (y b) =
      fun z => V b z + W b z := by
    funext z
    ext i
    fin_cases i
    · simp [W, V, v, w, adjointLinearised, wirtinger_zero]
    · simp [W, V, v, w, adjointLinearised, wirtinger_zero, del]
      ring
  have h2 (b z : ℂ) : baseDel g y b z = baseDel g v b z + baseDel g w b z ∧
      inner ℂ (baseDel g v b z) (baseDel g w b z) = 0 := by
    constructor
    · ext i
      fin_cases i <;> simp [v, w, baseDel, del, wirtinger_zero]
    · simp [v, w, baseDel, del, wirtinger_zero, PiLp.inner_apply]
  obtain ⟨i5, e5⟩ := (hV.smul_add hd ρ).endIntegral_norm_sq (hA.smul_add hbv ρ) hτ.le
  obtain ⟨i6, e6⟩ := (hY.smul_add hd ρ).endIntegral_norm_sq (hA.smul_add hby ρ) hτ.le
  refine e5.trans_le (le_trans ?_ e6.ge)
  set H : ℂ × ℂ → ℂ := fun p => (ρ ^ 2 : ℂ) * inner ℂ (V p.1 p.2) (W p.1 p.2) +
    ρ * (inner ℂ (baseBar g x p.1 p.2) (W p.1 p.2) + inner ℂ (baseDel g w p.1 p.2) (A p.1 p.2))
    with hH
  have i7 : IntegrableOn H (period τ) := (i1.const_mul _).add ((i2.add i3).const_mul _)
  have i8 : IntegrableOn (fun p => (H p).re) (period τ) := reCLM.integrable_comp i7
  have j4 : ∫ p in period τ, (H p).re = 0 := by
    refine (reCLM.integral_comp_comm i7).trans
      ((congrArg re (integral_add (i1.const_mul _) ((i2.add i3).const_mul _))).trans ?_)
    rw [integral_const_mul, integral_const_mul, integral_add' i2 i3, j1, mul_zero, zero_add,
      re_ofReal_mul, j2, mul_zero]
  rw [← add_zero (∫ p in period τ, _), ← mul_zero 2, ← j4, ← integral_const_mul,
    ← integral_add i5 (i8.const_mul 2)]
  refine integral_mono (i5.add (i8.const_mul 2)) i6 fun p => ?_
  obtain ⟨b, z⟩ := p
  have h3 := (h2 b z).2
  have h4 := @norm_add_sq ℂ _ _ _ _ ((ρ : ℂ) • V b z + baseBar g x b z) ((ρ : ℂ) • W b z)
  have h5 := @norm_add_sq ℂ _ _ _ _ ((ρ : ℂ) • A b z + baseDel g v b z) (baseDel g w b z)
  rw [add_right_comm, ← smul_add, ← congrFun (h1 b) z] at h4
  rw [add_assoc, ← (h2 b z).1] at h5
  have h6 := inner_re_symm (𝕜 := ℂ) (baseDel g w b z) (A b z)
  simp only [inner_add_left, inner_smul_left, inner_smul_right, h3, add_zero, conj_ofReal,
    RCLike.re_eq_complex_re, add_re, re_ofReal_mul] at h4 h5 h6
  dsimp only
  rw [h4, h5, hH]
  simp only [← ofReal_pow, re_ofReal_mul, add_re, h6]
  linarith [sq_nonneg ‖(ρ : ℂ) • W b z‖, sq_nonneg ‖baseDel g w b z‖]

end SeibergWitten.VortexEnd
