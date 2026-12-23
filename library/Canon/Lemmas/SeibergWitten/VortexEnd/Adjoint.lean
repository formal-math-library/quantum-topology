/-
The adjoint of the linearised equation on an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Adjoint
import Canon.Lemmas.SeibergWitten.VortexEnd.Field

/-!
# The adjoint of the linearised equation on an end

We integrate by parts on an end with many sheets, along the plane and along the cylinder, and
compute how the operators along them commute.

## Main results

* `SeibergWitten.VortexEnd.IsEndPair.integral_inner_linearised`,
  `SeibergWitten.VortexEnd.IsEndPair.integral_inner_baseDel`: integration by parts.
* `SeibergWitten.VortexEnd.IsEndPair.linearised_baseDel`: the operators commute up to terms of order
  zero.
* `SeibergWitten.VortexEnd.IsEndPair.adjointLinearised_gauge`: infinitesimal changes of gauge.
-/

open Complex Filter Set Metric Topology MeasureTheory SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S : ℝ} {m k l k' l' : ℤ} {g : ℂ → ℂ → ℝ} {α : ℂ → ℂ → ℂ}
  {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {b : ℂ}

/-- The scalar product of two fields. -/
theorem IsEndField.inner (hx : IsEndField τ φ S k l x) (hy : IsEndField τ φ S k' l' y) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => inner ℂ (x p.1 p.2) (y p.1 p.2)) ∧
      HasEndSupport S fun p : ℂ × ℂ => inner ℂ (x p.1 p.2) (y p.1 p.2) :=
  ⟨hx.contDiff.inner ℂ hy.contDiff, hx.hasEndSupport.map₂ hy.hasEndSupport
    (F := fun x y => Inner.inner ℂ x y) (inner_zero_left _)⟩

/-- The adjoint equation for pairs of which the second part is zero. -/
theorem adjointLinearised_pair_zero (κ : ℝ) (q α f : ℂ → ℂ) (z : ℂ) :
    adjointLinearised κ q α (fun z => !₂[f z, 0]) z =
      !₂[-2 * wirtingerBar f z, -(I * √(2 * κ)) * (α z * f z)] := by
  ext i
  fin_cases i
  · simp [adjointLinearised]
  · simp [adjointLinearised, del, wirtinger_zero]
    ring

/-- The derivatives of a scalar product along the cylinder. -/
theorem wirtinger_inner (g : ℂ → ℂ → ℝ) {z : ℂ}
    (hx : ∀ i, DifferentiableAt ℝ (fun c => x c z i) b)
    (hy : ∀ i, DifferentiableAt ℝ (fun c => y c z i) b) :
    2 * wirtinger (fun c => inner ℂ (x c z) (y c z)) b =
        inner ℂ (baseBar g x b z) (y b z) + inner ℂ (x b z) (baseDel g y b z) ∧
      2 * wirtingerBar (fun c => inner ℂ (x c z) (y c z)) b =
        inner ℂ (baseDel g x b z) (y b z) + inner ℂ (x b z) (baseBar g y b z) := by
  have hc (i : Fin 2) : DifferentiableAt ℝ (fun c => conj (x c z i : ℂ)) b :=
    conjCLE.differentiableAt.comp b (hx i)
  have h1 : (fun c => inner ℂ (x c z) (y c z)) = fun c =>
      conj (x c z 0 : ℂ) * y c z 0 + conj (x c z 1 : ℂ) * y c z 1 := funext fun c => by
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', RCLike.inner_apply']
  have h2 := wirtinger_add ((hc 0).fun_mul (hy 0)) ((hc 1).fun_mul (hy 1))
  rw [h1, h2.1, h2.2, (wirtinger_mul (hc 0) (hy 0)).1, (wirtinger_mul (hc 1) (hy 1)).1,
    (wirtinger_mul (hc 0) (hy 0)).2, (wirtinger_mul (hc 1) (hy 1)).2, (wirtinger_conj (hx 0)).1,
    (wirtinger_conj (hx 1)).1, (wirtinger_conj (hx 0)).2, (wirtinger_conj (hx 1)).2]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, baseDel, baseBar,
    dbar, del, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul, conj_I,
    Complex.conj_ofNat, conj_conj]
  constructor <;> ring

namespace IsEndPair

variable (h : IsEndPair τ φ S m g α)
include h

/-- **Integration by parts** along the cylinder. -/
theorem integral_inner_baseDel (hτ : 0 ≤ τ) (hx : IsEndField τ φ S k l x)
    (hy : IsEndField τ φ S k l y) :
    ∫ p in period τ, inner ℂ (baseDel g x p.1 p.2) (y p.1 p.2) =
      -∫ p in period τ, inner ℂ (x p.1 p.2) (baseBar g y p.1 p.2) := by
  obtain ⟨h1, h2⟩ := hx.inner hy
  obtain ⟨h3, h4⟩ := h2.integral_wirtingerBar (f := fun b z => Inner.inner ℂ (x b z) (y b z)) h1 hτ
    (φ := φ) (fun b z => by
      simp only [hx.apply_add, hy.apply_add, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
      linear_combination (y b z 0 * conj (x b z 0)) * (exp_weight φ k).2 +
        (y b z 1 * conj (x b z 1)) * (exp_weight φ l).2)
  have hd {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsEndField τ φ S k l x) (p : ℂ × ℂ)
      (i : Fin 2) : DifferentiableAt ℝ (fun c => x c p.2 i) p.1 :=
    (((contDiff_component hx.contDiff i).differentiable (by simp)) p).comp
      (f := fun c => (c, p.2)) p.1 (by fun_prop)
  have h5 (p : ℂ × ℂ) : inner ℂ (baseDel g x p.1 p.2) (y p.1 p.2) =
      2 * wirtingerBar (fun c => inner ℂ (x c p.2) (y c p.2)) p.1 -
        inner ℂ (x p.1 p.2) (baseBar g y p.1 p.2) :=
    eq_sub_of_add_eq (wirtinger_inner g (hd hx p) (hd hy p)).2.symm
  obtain ⟨h6, h7⟩ := hx.inner (h.isEndField_base hy).2
  simp only [h5]
  rw [integral_sub h3 (h7.integrableOn h6.continuous), h4, zero_sub]

/-- **Integration by parts** along the plane. -/
theorem integral_inner_linearised (hx : IsEndField τ φ S 1 m x)
    (hy : IsEndField τ φ S 0 (m + 1) y) :
    ∫ p in period τ, inner ℂ (linearised κ (realConnection (g p.1)) (α p.1) (x p.1) p.2)
        (y p.1 p.2) =
      ∫ p in period τ, inner ℂ (x p.1 p.2)
        (adjointLinearised κ (realConnection (g p.1)) (α p.1) (y p.1) p.2) := by
  obtain ⟨h1, h2⟩ := (h.isEndField_linearised (κ := κ) hx).inner hy
  obtain ⟨h3, h4⟩ := hx.inner (h.isEndField_adjointLinearised (κ := κ) hy)
  rw [(h2.setIntegral_period h1.continuous).1, (h4.setIntegral_period h3.continuous).1]
  refine integral_congr_ae (.of_forall fun s => integral_congr_ae (.of_forall fun t => ?_))
  dsimp only
  set b : ℂ := ⟨s, t⟩
  obtain hb | hb := le_or_gt b.re S
  · have h5 {f : ℂ × ℂ → ℂ} (hf : HasEndSupport S f) (z : ℂ) : f (b, z) = 0 := by
      obtain ⟨S', R, hS, h0⟩ := hf
      exact h0 _ (.inl (hb.trans hS.le))
    exact integral_congr_ae (.of_forall fun z => (h5 h2 z).trans (h5 h4 z).symm)
  · have h6 : ContDiff ℝ ∞ (realConnection (g b)) := contDiff_fiber h.contDiffOn_connection.1 hb
    have h7 : ContDiff ℝ ∞ (α b) := contDiff_fiber h.contDiffOn_section hb
    have h8 : ContDiff ℝ ∞ (x b) := hx.contDiff.comp (contDiff_prodMk_right b)
    have h9 : ContDiff ℝ ∞ (y b) := hy.contDiff.comp (contDiff_prodMk_right b)
    exact PlaneVortex.integral_inner_linearised h6 h7 h8 h9
      (.inl (hx.hasEndSupport.hasCompactSupport b))

/-- The operators along the plane and the cylinder commute up to the curvature. -/
theorem dbar_del {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re}) (hb : S < b.re) (z : ℂ) :
    dbar (realConnection (g b))
        (fun w => del (realConnection fun c => g c w) (fun c => f c w) b) z =
      del (realConnection fun c => g c z) (fun c => dbar (realConnection (g c)) (f c) z) b +
        8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) z) b * f b z := by
  have hΩ := isOpen_end S
  have hg : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (g p.1 p.2 : ℂ)) {p | S < p.1.re} :=
    ofRealCLM.contDiff.comp_contDiffOn h.contDiffOn_real
  have h1 := contDiffOn_wirtinger_fiber hΩ hf
  have h2 := contDiffOn_wirtinger_fiber (f := fun b z => (g b z : ℂ)) hΩ hg
  have h3 (w : ℂ) : I * conj (realConnection (fun c => g c w) b) =
      -2 * wirtinger (fun c => (g c w : ℂ)) b := by
    rw [conj_realConnection (differentiableAt_fiber_base h.contDiffOn_real hb w).2]
    linear_combination (2 * wirtinger (fun c => (g c w : ℂ)) b) * I_mul_I
  have h4 (c : ℂ) : I * realConnection (g c) z = 2 * wirtingerBar (fun w => (g c w : ℂ)) z := by
    rw [realConnection]
    linear_combination (-2 * wirtingerBar (fun w => (g c w : ℂ)) z) * I_mul_I
  simp only [dbar, del, h3, h4]
  rw [(wirtinger_covariant 2 (-2) (differentiableAt_fiber_base
      (f := fun b w => wirtinger (fun c => f c w) b) h1.2.1 hb z).1
      (differentiableAt_fiber_base (f := fun b w => wirtinger (fun c => (g c w : ℂ)) b) h2.2.1 hb
        z).1 (differentiableAt_fiber_base hf hb z).1).2,
    (wirtinger_covariant 2 2 (differentiableAt_fiber_base
      (f := fun b w => wirtingerBar (f b) w) h1.1.2 hb z).2
      (differentiableAt_fiber_base (f := fun b w => wirtingerBar (fun w => (g b w : ℂ)) w) h2.1.2 hb
        z).2 (differentiableAt_fiber_base hf hb z).2).1, (wirtinger_comm hΩ hf hb).1.2,
    (wirtinger_comm (f := fun b z => (g b z : ℂ)) hΩ hg hb).1.2]
  ring

/-- The linearised equation commutes with the operator along the cylinder up to terms of order
zero. -/
theorem linearised_baseDel (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hb : S < b.re) (z : ℂ) :
    linearised κ (realConnection (g b)) (α b) (baseDel g x b) z =
      baseDel g (fun b => linearised κ (realConnection (g b)) (α b) (x b)) b z +
        !₂[0, 8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) z) b * x b z 1 +
          I * √(2 * κ) * del (realConnection fun c => g c z) (fun c => α c z) b * x b z 0] := by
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
    have h3 := congrArg conj (h.dbar_base b z hb)
    have hα' : DifferentiableAt ℝ (fun c => conj (α c z)) b := conjCLE.differentiableAt.comp b hα
    change 2 * wirtinger (fun w => 2 * wirtinger (fun c => x c w 0) b) z +
      I * √(2 * κ) * conj (α b z) * (2 * wirtinger (fun c => x c z 1) b -
        I * conj (realConnection (fun c => g c z) b) * x b z 1) =
      2 * wirtinger (fun c => linearised κ (realConnection (g c)) (α c) (x c) z 0) b + 0
    rw [h2, (wirtinger_covariant 2 (-(I * √(2 * κ))) (differentiableAt_fiber_base
        (f := fun b w => wirtinger (fun w => x b w 0) w) h0.1.1 hb z).2 hα' (hd 1).2).1,
      (wirtinger_const_mul 2 (differentiableAt_fiber_base
        (f := fun b w => wirtinger (fun c => x c w 0) b) h0.2.1 hb z).1).1,
      (wirtinger_comm (f := fun b z => x b z 0) hΩ (hx' 0) hb).1.1, (wirtinger_conj hα).1]
    rw [dbar, map_zero, map_sub, map_mul, map_mul, map_mul, conj_I, Complex.conj_ofNat] at h3
    linear_combination (-I * √(2 * κ) * x b z 1) * h3
  · have h2 : (fun c => linearised κ (realConnection (g c)) (α c) (x c) z 1) = fun c =>
        1 * dbar (realConnection (g c)) (fun w => x c w 1) z - I * √(2 * κ) * α c z * x c z 0 :=
      funext fun c => by simp [linearised]
    have h3 := h.dbar_del (f := fun b z => x b z 1) (hx' 1) hb z
    have h4 : DifferentiableAt ℝ (fun c => dbar (realConnection (g c)) (fun w => x c w 1) z) b :=
      ((differentiableAt_fiber_base (f := fun b w => wirtingerBar (fun w => x b w 1) w) h1.1.2 hb
        z).2.const_mul 2).sub (((differentiableAt_fiber_base (f := fun b => realConnection (g b))
          h.contDiffOn_connection.1 hb z).2.const_mul I).mul (hd 1).2)
    change dbar (realConnection (g b)) (fun w => del (realConnection fun c => g c w)
        (fun c => x c w 1) b) z - I * √(2 * κ) * α b z * (2 * wirtinger (fun c => x c z 0) b) =
      2 * wirtinger (fun c => linearised κ (realConnection (g c)) (α c) (x c) z 1) b -
        I * conj (realConnection (fun c => g c z) b) *
          linearised κ (realConnection (g b)) (α b) (x b) z 1 +
        (8 * wirtinger (fun c => wirtingerBar (fun w => (g c w : ℂ)) z) b * x b z 1 +
          I * √(2 * κ) * del (realConnection fun c => g c z) (fun c => α c z) b * x b z 0)
    rw [h3, h2, (wirtinger_covariant 1 (I * √(2 * κ)) h4 hα (hd 0).2).1, congrFun h2 b, del, del]
    ring

/-- On the pairs `(f, 0)` the adjoint is an infinitesimal change of gauge: it commutes with the
operator along the cylinder, and its values satisfy the second part of the linearised equation. -/
theorem adjointLinearised_gauge {f : ℂ → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re}) (hb : S < b.re) (z : ℂ) :
    baseBar g
        (fun b => adjointLinearised κ (realConnection (g b)) (α b) fun z => !₂[f b z, 0]) b z =
        adjointLinearised κ (realConnection (g b)) (α b) (baseBar g (fun b z => !₂[f b z, 0]) b) z ∧
      linearised κ (realConnection (g b)) (α b)
        (adjointLinearised κ (realConnection (g b)) (α b) fun z => !₂[f b z, 0]) z 1 = 0 := by
  have hΩ := isOpen_end S
  have h0 := contDiffOn_wirtinger_fiber hΩ hf
  have hα := differentiableAt_fiber_base h.contDiffOn_section hb z
  have hd := differentiableAt_fiber_base hf hb z
  have h1 : baseBar g (fun b z => !₂[f b z, 0]) b =
      fun z => !₂[2 * wirtingerBar (fun c => f c z) b, 0] := by
    funext z
    ext i
    fin_cases i
    · simp [baseBar]
    · simp [baseBar, dbar, wirtinger_zero]
  have h4 := h.dbar_base b z hb
  have h5 := h.dbar_fiber b z hb
  simp only [dbar] at h4 h5
  rw [h1, adjointLinearised_pair_zero]
  constructor
  · ext i
    fin_cases i
    · simp only [baseBar, adjointLinearised_pair_zero, Matrix.cons_val_zero, Fin.zero_eta]
      rw [(wirtinger_const_mul _ (differentiableAt_fiber_base
          (f := fun b w => wirtingerBar (f b) w) h0.1.2 hb z).2).2,
        (wirtinger_const_mul _ (differentiableAt_fiber_base
          (f := fun b w => wirtingerBar (fun c => f c w) b) h0.2.2 hb z).1).2,
        (wirtinger_comm hΩ hf hb).2.2]
      ring
    · simp only [baseBar, adjointLinearised_pair_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        dbar, Fin.mk_one]
      rw [(wirtinger_const_mul _ (hα.2.fun_mul hd.2)).2, (wirtinger_mul hα.2 hd.2).2]
      linear_combination (-(I * √(2 * κ)) * f b z) * h4
  · simp only [linearised, adjointLinearised_pair_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      dbar]
    rw [(wirtinger_const_mul _ (hα.1.fun_mul hd.1)).2, (wirtinger_mul hα.1 hd.1).2]
    linear_combination (-(I * √(2 * κ)) * f b z) * h5

end IsEndPair

end SeibergWitten.VortexEnd
