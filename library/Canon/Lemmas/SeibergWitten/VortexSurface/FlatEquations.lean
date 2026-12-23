/-
The Seiberg-Witten equations on flat space in terms of pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion

/-!
# The equations on flat space in terms of pairs

In a frame of flat space a connection and a spinor are a pair `(x, y)` of functions with values in
`ℂ²`. The first components belong to the connection, and the second ones are the two parts of the
spinor. In these terms the Seiberg-Witten equations consist of derivatives along the planes of the
frame and of products.

## Main results

* `SeibergWitten.VortexSurface.IsFlatFrame.fieldTerm_eq`: the terms of order zero of the linearised
  equations.
* `SeibergWitten.VortexSurface.IsFlatFrame.flatHessian_add_pathQuadratic`: the equations.
* `SeibergWitten.VortexSurface.IsFlatRegion.pathError_eq_flatCopair`: the equations on regions of a
  three-manifold with a flat frame, with the perturbation.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The quadratic part of the equations is half of the terms of order zero of the linearised
equations. -/
theorem pathQuadratic_self (n : Fin 3 → ℝ) (V : SpinorPair) :
    pathQuadratic n V V = (1 / 2 : ℝ) • fieldTerm 1 n (-(2 * star V.fst)) V.snd V := by
  have h1 : fieldTerm 1 n (-(2 * star V.fst)) V.snd (WithLp.toLp 2 (V.fst, V.snd)) =
      WithLp.toLp 2 (-(V.snd * (imQ n * star V.snd)), (2 : ℝ) • (V.fst * (V.snd * imQ n))) := by
    refine fieldTerm_eq rfl ?_
    have h2 : star (-(2 * star V.fst)) = -((2 : ℝ) • V.fst) := by
      rw [two_mul, star_neg, star_add, star_star, two_smul]
    rw [h2, neg_mul, smul_mul_assoc]
    module
  refine Eq.trans ?_ (congrArg _ h1.symm)
  refine pair_ext ?_ ?_
  · change -(1 / 4 : ℝ) • (V.snd * imQ n * star V.snd + V.snd * imQ n * star V.snd) =
      (1 / 2 : ℝ) • -(V.snd * (imQ n * star V.snd))
    rw [mul_assoc]
    module
  · change (1 / 2 : ℝ) • ((V.fst * V.snd + V.fst * V.snd) * imQ n) =
      (1 / 2 : ℝ) • ((2 : ℝ) • (V.fst * (V.snd * imQ n)))
    rw [← two_smul ℝ, smul_mul_assoc, mul_assoc]

variable {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]}

/-- The terms of order zero of the linearised equations at any field near the flat vortex. -/
theorem IsFlatFrame.fieldTerm_eq (h : IsFlatFrame v n τ ν w) (X Y x y : EuclideanSpace ℂ (Fin 2)) :
    fieldTerm 1 n (-(2 * star (flatPair v n τ ν w X Y).fst)) (flatPair v n τ ν w X Y).snd
        (flatPair v n τ ν w x y) =
      flatCopair v n τ ν w
        !₂[I * (conj (X 1) * x 1 - Y 1 * conj (y 1)),
          -(I * (X 0 * x 1 + x 0 * X 1 + conj (Y 0) * y 1 + conj (y 0) * Y 1))]
        !₂[I * (conj (X 1) * y 1 + conj (x 1) * Y 1),
          I * (conj (X 0) * y 1 + conj (x 0) * Y 1 - Y 0 * x 1 - y 0 * X 1)] := by
  obtain ⟨h1, h2, h3, -⟩ := h.rules
  obtain ⟨h9, h10, h11, h12, -⟩ := h.rules'
  have h4 : imQ n = lineValue n (-I) := by simp [lineValue]
  have h5 (a b : ℂ) (q : ℍ[ℝ]) :
      lineValue v a * (lineValue v b * q) = lineValue v (a * b) * q := by
    rw [← mul_assoc, h12]
  have h6 (a : ℂ) : w * lineValue n a = lineValue v a * w := by
    have := h10 a 1
    rwa [mul_one, mul_one, eq_comm] at this
  have h8 (a : ℂ) : lineValue v a * (ν * star τ) = ν * star τ * lineValue v (conj a) := by
    have := h9 a 1
    rwa [mul_one, mul_one] at this
  unfold flatPair flatCopair
  generalize ν * star τ = j at *
  have hL (a b : ℂ) : lineValue v (a - b) = lineValue v a - lineValue v b := by
    rw [sub_eq_add_neg, lineValue_add, lineValue_neg, sub_eq_add_neg]
  have hv {a a' b b' : ℂ} (ha : a = a') (hb : b = b') :
      lineValue v a - j * lineValue v b = lineValue v a' - j * lineValue v b' := by rw [ha, hb]
  refine VortexSurface.fieldTerm_eq ?_ ?_
  · change -((w * lineValue n (x 1) - j * (w * lineValue n (y 1))) *
      (imQ n * star (w * lineValue n (X 1) - j * (w * lineValue n (Y 1))))) =
        lineValue v (I * (conj (X 1) * x 1 - Y 1 * conj (y 1))) -
          j * lineValue v (I * (conj (X 1) * y 1 + conj (x 1) * Y 1))
    have h14 (q : ℍ[ℝ]) : w * (lineValue n (-I) * (star w * q)) = lineValue v (-I) * q := by
      rw [← mul_assoc (lineValue n _), ← mul_assoc, h11]
    have h15 (a b c d : ℂ) : -(lineValue v a - j * lineValue v b -
        -(j * lineValue v c - -lineValue v d)) =
          lineValue v (-a - d) - j * lineValue v (c - b) := by
      rw [hL, hL, lineValue_neg, mul_sub]
      abel
    simp only [h6, star_sub, star_mul, star_lineValue, h1, h4, sub_mul, mul_sub, mul_assoc, h14,
      mul_neg, h9, h8, h12, h3, neg_mul]
    have h16 := h15 (x 1 * (-I * conj (X 1))) (y 1 * (-I * conj (X 1)))
      (conj (x 1) * (conj (-I) * conj (conj (Y 1)))) (conj (y 1) * (conj (-I) * conj (conj (Y 1))))
    simp only [neg_mul, mul_neg] at h16
    refine h16.trans (hv ?_ ?_)
    · simp
      ring
    · simp
      ring
  · change star τ * (lineValue v (y 0) - j * lineValue v (x 0)) *
      ((w * lineValue n (X 1) - j * (w * lineValue n (Y 1))) * imQ n) -
        (1 / 2 : ℝ) • (star (-(2 * star (star τ * (lineValue v (Y 0) - j * lineValue v (X 0))))) *
          ((w * lineValue n (x 1) - j * (w * lineValue n (y 1))) * imQ n)) = star τ *
            (w * lineValue n (I * (conj (X 0) * y 1 + conj (x 0) * Y 1 - Y 0 * x 1 - y 0 * X 1)) -
              j * (w * lineValue n (-(I * (X 0 * x 1 + x 0 * X 1 + conj (Y 0) * y 1 +
                conj (y 0) * Y 1)))))
    have h14 (p q : ℍ[ℝ]) : (1 / 2 : ℝ) • (star (-(2 * star p)) * q) = -(p * q) := by
      rw [star_neg, star_mul, star_star]
      simp [mul_two]
      rw [add_mul, ← two_smul ℝ, smul_smul]
      norm_num
    have h15 (a b c d : ℂ) : (lineValue v a - j * lineValue v b) *
        ((w * lineValue n c - j * (w * lineValue n d)) * lineValue n (-I)) =
          lineValue v (-I * (a * c - conj b * d)) * w -
            j * (lineValue v (-I * (conj a * d + b * c)) * w) := by
      have h16 (c : ℂ) : w * (lineValue n c * lineValue n (-I)) = lineValue v (c * -I) * w := by
        rw [← mul_assoc, h6, mul_assoc, h6, h5]
      have h17 : lineValue v (-I * (a * c - conj b * d)) =
          lineValue v (a * (c * -I)) - lineValue v (conj b * (d * -I)) := by
        rw [← hL]
        ring_nf
      have h18 : lineValue v (-I * (conj a * d + b * c)) =
          lineValue v (conj a * (d * -I)) + lineValue v (b * (c * -I)) := by
        rw [← lineValue_add]
        ring_nf
      rw [h17, h18]
      simp only [sub_mul, mul_sub, mul_assoc, h16, h5, h9, h3, add_mul, mul_add]
      abel
    rw [h14, mul_assoc, mul_assoc, h4, h15, h15, sub_neg_eq_add, ← mul_add, h6, h6]
    congr 1
    have h16 (a b c d : ℂ) : lineValue v a * w - j * (lineValue v b * w) +
        (lineValue v c * w - j * (lineValue v d * w)) =
          lineValue v (a + c) * w - j * (lineValue v (b + d) * w) := by
      rw [lineValue_add, lineValue_add, add_mul, add_mul, mul_add]
      abel
    rw [h16]
    congr 3
    · ring_nf
    · ring_nf

/-- **The Seiberg-Witten equations** on flat space, without the perturbation. -/
theorem IsFlatFrame.flatHessian_add_pathQuadratic (h : IsFlatFrame v n τ ν w)
    {V : ℂ → ℂ → SpinorPair} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {b z : ℂ}
    (hx : DifferentiableAt ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z))
    (hy : DifferentiableAt ℝ (fun p : ℂ × ℂ => y p.1 p.2) (b, z))
    (hV : ∀ b z, V b z = flatPair v n τ ν w (x b z) (y b z)) :
    flatHessian 1 v n τ ν 0 0 V b z + pathQuadratic n (V b z) (V b z) = flatCopair v n τ ν w
      (fderiv ℝ (fun a => y a z) b 1 - I • fderiv ℝ (fun a => y a z) b I +
        linearised 0 0 0 (x b) z + !₂[I / 2 * (‖x b z 1‖ ^ 2 - ‖y b z 1‖ ^ 2 : ℝ),
          -(I * (x b z 0 * x b z 1 + conj (y b z 0) * y b z 1))])
      (fderiv ℝ (fun a => x a z) b 1 + I • fderiv ℝ (fun a => x a z) b I +
        adjointLinearised 0 0 0 (y b) z + !₂[I * conj (x b z 1) * y b z 1,
          I * (conj (x b z 0) * y b z 1 - y b z 0 * x b z 1)]) := by
  have h1 : DifferentiableAt ℝ (fun a => x a z) b ∧ DifferentiableAt ℝ (x b) z :=
    ⟨hx.comp b (f := fun a => (a, z)) (differentiableAt_id.prodMk (differentiableAt_const _)),
      hx.comp z (f := fun z => (b, z)) ((differentiableAt_const _).prodMk differentiableAt_id)⟩
  have h2 : DifferentiableAt ℝ (fun a => y a z) b ∧ DifferentiableAt ℝ (y b) z :=
    ⟨hy.comp b (f := fun a => (a, z)) (differentiableAt_id.prodMk (differentiableAt_const _)),
      hy.comp z (f := fun z => (b, z)) ((differentiableAt_const _).prodMk differentiableAt_id)⟩
  have h3 : (fun a => V a z) = fun a => flatPair v n τ ν w (x a z) (y a z) :=
    funext fun a => hV a z
  have h4 : V b = fun z => flatPair v n τ ν w (x b z) (y b z) := funext fun z => hV b z
  have h5 (V : SpinorPair) : fieldTerm 1 n ((0 : ℂ → ℍ[ℝ]) z) ((0 : ℂ → ℍ[ℝ]) z) V = 0 := by
    simp [fieldTerm]
  rw [pathQuadratic_self, flatHessian, h3, h4, fderiv_flatPair h1.1 h2.1, fderiv_flatPair h1.1 h2.1,
    fderiv_flatPair h1.2 h2.2, fderiv_flatPair h1.2 h2.2, h.pathSymbol_base, h.pathSymbol_base_I,
    h.pathSymbol_normal, h.pathSymbol_normal_I, h.fieldTerm_eq, ← flatCopair_smul,
    h5, add_zero, ← flatCopair_add, ← flatCopair_add, ← flatCopair_add, ← flatCopair_add]
  congr 1
  · ext i
    fin_cases i
    · simp [linearised, wirtinger, fderiv_coordinate h1.2]
      linear_combination I / 2 * (conj_mul' (x b z 1) - mul_conj' (y b z 1))
    · simp [linearised, dbar, wirtingerBar, fderiv_coordinate h1.2]
      ring
  · ext i
    fin_cases i
    · simp [adjointLinearised, wirtingerBar, fderiv_coordinate h2.2]
      ring
    · simp [adjointLinearised, del, wirtinger, fderiv_coordinate h2.2]
      ring

section Region

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {m : Fin 3 → ℝ}
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The Seiberg-Witten equations** on a region with a flat frame, in terms of pairs. The
perturbation has the component `c` along the line and `q` across it. -/
theorem IsFlatRegion.pathError_eq_flatCopair (hf : IsFlatRegion e v m D f)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ∀ q ∈ D, direction he u (f q) = n) (hw : IsFlatFrame v n 1 (imQ m) w)
    {r : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    {b z : ℂ} (hb : (b.im, z) ∈ D) {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : DifferentiableAt ℝ (fun p : ℂ × ℂ => x p.1 p.2) (b, z))
    (hy : DifferentiableAt ℝ (fun p : ℂ × ℂ => y p.1 p.2) (b, z))
    (hV : ∀ b z, WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A b.re (f (b.im, z))),
      φ b.re (f (b.im, z))) = flatPair v n 1 (imQ m) w (x b z) (y b z)) {c : ℝ} {q : ℂ}
    (hr : r b.re (f (b.im, z)) = c • v + q.re • m + q.im • (v ⨯₃ m))
    {S F : EuclideanSpace ℂ (Fin 2)}
    (hS : S = fderiv ℝ (fun a => y a z) b 1 - I • fderiv ℝ (fun a => y a z) b I +
      linearised 0 0 0 (x b) z + !₂[I / 2 * (‖x b z 1‖ ^ 2 - ‖y b z 1‖ ^ 2 - c : ℝ),
        -(I * (x b z 0 * x b z 1 + conj (y b z 0) * y b z 1))])
    (hF : F = fderiv ℝ (fun a => x a z) b 1 + I • fderiv ℝ (fun a => x a z) b I +
      adjointLinearised 0 0 0 (y b) z + !₂[I * conj (x b z 1) * y b z 1 - q / 2,
        I * (conj (x b z 0) * y b z 1 - y b z 0 * x b z 1)]) :
    pathError he u r A φ b.re (f (b.im, z)) =
      flatCopair v n 1 (imQ m) w !₂[I * (S 0).im, S 1] F := by
  have h0 : imQ m * imQ v = -imQ (v ⨯₃ m) := by
    have h1 : m ⨯₃ v = -(v ⨯₃ m) := (cross_anticomm v m).symm
    rw [imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero, h1]
    ext <;> simp [-cross_anticomm, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 : WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (r b.re (f (b.im, z))), (0 : ℍ[ℝ])) =
      flatCopair v n 1 (imQ m) w !₂[-(I / 2 * c), 0] !₂[-(q / 2), 0] := by
    refine pair_ext ?_ ?_
    · have h3 : imQ (r b.re (f (b.im, z))) = c • imQ v + q.re • imQ m + q.im • imQ (v ⨯₃ m) := by
        rw [hr]
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      change (1 / 2 : ℝ) • imQ (r b.re (f (b.im, z))) = lineValue v (-(I / 2 * c)) -
        imQ m * star 1 * lineValue v (-(q / 2))
      rw [h3, star_one, mul_one, lineValue_eq, lineValue_eq, mul_sub, mul_smul_comm, mul_smul_comm,
        h0, mul_one]
      simp
      module
    · change 0 = star 1 * (w * lineValue n 0 - imQ m * star 1 * (w * lineValue n 0))
      simp [lineValue]
  refine (hf.pathError_eq hn hu hu0 hA hφ hb (r := r) (E := flatCopair v n 1 (imQ m) w S F)
    rfl ?_).trans (pair_ext ?_ rfl)
  · have h3 := hw.flatHessian_add_pathQuadratic hx hy hV
    rw [h3, h2, ← flatCopair_add, hS, hF]
    congr 1
    · ext i
      fin_cases i
      · simp
        ring
      · simp
    · ext i
      fin_cases i
      · simp
        ring
      · simp
  · change (lineValue v (S 0) - imQ m * star 1 * lineValue v (F 0)).im =
      lineValue v (I * (S 0).im) - imQ m * star 1 * lineValue v (F 0)
    rw [star_one, mul_one, lineValue_eq, lineValue_eq, lineValue_eq, mul_sub, mul_smul_comm,
      mul_smul_comm, h0, mul_one]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

end Region

end SeibergWitten.VortexSurface
