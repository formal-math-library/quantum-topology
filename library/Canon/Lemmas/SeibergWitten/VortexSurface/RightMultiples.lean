/-
The linearised Seiberg-Witten equations on the product for right multiples.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.Gauge
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Right multiples of variations

One-forms and spinors are quaternions, and the symbol of the linearised Seiberg-Witten equations
multiplies them from the left. So multiplication of the one-form by a quaternion field from the
right commutes with the equations, up to a term of order zero.

## Main definition

* `SeibergWitten.VortexSurface.formDefect`: this term.

## Main result

* `SeibergWitten.VortexSurface.fst_pathHessian_mul`: the equations for the one-form of a right
  multiple.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The term of order zero of the extended Hessian on functions and one-forms. -/
def formTerm (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun p := -((∑ i, frameDivergence he i y * ![p.imI, p.imJ, p.imK] i : ℝ) : ℍ[ℝ]) -
      imQ fun k => ∑ i, structureFunction he (k + 1) (k + 2) i y * ![p.imI, p.imJ, p.imK] i
    map_add' p q := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three] <;> ring
    map_smul' c p := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three] <;> ring }

/-- Multiplication from the right. -/
def rightMul : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip

/-- The linearised equations for the one-form `a g`, less the values for `a` times `g`. -/
def formDefect (s : ℝ) (g : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  formTerm he y ∘L rightMul (g t y) - rightMul (g t y) ∘L formTerm he y +
    ∑ k, ContinuousLinearMap.mul ℝ ℍ[ℝ] ((unit k).im + (s * (unit k).re : ℝ)) ∘L
      rightMul (pathDeriv e g t y (unit k))

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The terms of order zero on one-forms. -/
theorem fst_sliceTerm (y : Y) (V : SpinorPair) :
    (sliceTerm u 0 he y V).fst = formTerm he y V.fst := by
  have h1 : sliceTerm u 0 he y V =
      tripleValue (linearizationSymbol he u y 0 0 (valueTriple V, 0)) := by
    simp [sliceTerm]
    rfl
  rw [h1]
  ext <;> simp [formTerm, linearizationSymbol, linearizationForm, linearizationFunction,
    tripleValue_apply, valueTriple_apply, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    Fin.sum_univ_three, quadraticPolar_im, spinorInner, spinorSMul, clifford] <;> ring

/-- The term of order zero is smooth. -/
theorem contMDiff_formTerm
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (formTerm he) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ]
  refine contMDiff_clm_of_apply fun p => ?_
  have h := (contMDiff_sliceTerm (he := he) hu hu0 (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).clm_apply (contMDiff_const (c := L p))
  exact ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h).congr fun y =>
    (fst_sliceTerm (u := u) y (L p)).symm

/-- **The one-form of the linearised equations for right multiples.** -/
theorem fst_pathHessian_mul {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {g w : ℝ → Y → ℍ[ℝ]}
    {s t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => g p.1 p.2) (t, y))
    (hw : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => w p.1 p.2) (t, y)) :
    (pathHessian he u s A φ (fun t y => WithLp.toLp 2 ((V t y).fst * g t y, w t y)) t y).fst =
      ((pathHessian he u s A φ V t y).fst -
          (V t y).snd * star (φ t y * imQ (direction he u y))) * g t y +
        formDefect he s g t y (V t y).fst + w t y * star (φ t y * imQ (direction he u y)) := by
  have hV1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => (V p.1 p.2).fst)
      (t, y) := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV
  have hJ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y =>
      (WithLp.toLp 2 ((V p.1 p.2).fst * g p.1 p.2, w p.1 p.2) : SpinorPair)) (t, y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.differentiableAt.comp_mdifferentiableAt
      ((hV1.mul hg).prodMk_space hw)
  have h1 (k : Fin 4) := pathDeriv_quaternion_mul (e := e) (f := fun s z => (V s z).fst)
    (g := g) (p := (t, y)) hV1 hg (h := unit k)
  rw [pathHessian_fst hV, pathHessian_fst hJ, fst_sliceTerm, fst_sliceTerm]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, h1, mul_add, Finset.sum_add_distrib, formDefect,
    rightMul]
  simp [Finset.sum_mul, mul_assoc, add_mul]
  abel

/-- The term is smooth. -/
theorem contMDiff_formDefect
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {g : ℝ → Y → ℍ[ℝ]}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => g p.1 p.2) (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      fun p : ℝ × Y => formDefect he s g p.1 p.2 := by
  have hF := (contMDiff_formTerm (he := he) hu hu0).comp
    (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (J := 𝓡 3) (N := Y))
  have hR {f : ℝ × Y → ℍ[ℝ]} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun p => rightMul (f p) :=
    contMDiff_clm_of_apply fun _ => contMDiff_bilin (.mul ℝ ℍ[ℝ]) contMDiff_const hf
  exact ((contMDiff_bilin (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ]) hF (hR hg)).sub
    (contMDiff_bilin (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ]) (hR hg) hF)).add (ContMDiff.sum fun k _ =>
      contMDiff_bilin (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ]) contMDiff_const
        (hR (contMDiff_pathDeriv he hg (unit k))))

/-- The size of the term. -/
theorem exists_norm_formDefect_le [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) : ∃ C, 0 ≤ C ∧
    ∀ (s : ℝ) (g : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y), |s| ≤ 1 → ‖formDefect he s g t y‖ ≤
      C * (‖g t y‖ + ∑ k, ‖pathDeriv e g t y (unit k)‖) := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) isCompact_univ
    (contMDiff_formTerm (he := he) hu hu0).continuous.continuousOn
  refine ⟨2 * |C| + 1, by positivity, fun s g t y hs => ?_⟩
  have h1 (p : ℍ[ℝ]) : ‖formTerm he y p‖ ≤ |C| * ‖p‖ :=
    (formTerm he y).le_of_opNorm_le ((hC y trivial).trans (le_abs_self C)) p
  have h2 (k : Fin 4) : ‖(unit k).im + (s * (unit k).re : ℝ)‖ ≤ 1 := by
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [show (unit 0).im = 0 from rfl, show (unit 0).re = 1 from rfl, zero_add, mul_one,
        Quaternion.norm_coe]
      exact hs
    · have h3 : (unit k.succ).re = 0 ∧ (unit k.succ).im = imQ (Pi.single k 1) := by
        fin_cases k <;> exact ⟨rfl, rfl⟩
      rw [h3.1, h3.2, mul_zero, Quaternion.coe_zero, add_zero, norm_imQ (by simp)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have h3 : formDefect he s g t y p = formTerm he y (p * g t y) - formTerm he y p * g t y +
      ∑ k, ((unit k).im + (s * (unit k).re : ℝ)) * (p * pathDeriv e g t y (unit k)) := by
    simp only [formDefect, rightMul, add_apply, sub_apply, sum_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
  have h4 := h1 (p * g t y)
  have h5 := mul_le_mul_of_nonneg_right (h1 p) (norm_nonneg (g t y))
  have h6 : ‖∑ k, ((unit k).im + (s * (unit k).re : ℝ)) * (p * pathDeriv e g t y (unit k))‖ ≤
      ‖p‖ * ∑ k, ‖pathDeriv e g t y (unit k)‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (h2 k)
  rw [norm_mul] at h4
  rw [h3]
  refine (norm_add_le_of_le (norm_sub_le_of_le h4 ((norm_mul _ _).trans_le h5)) h6).trans ?_
  have h7 : 0 ≤ ‖p‖ * ‖g t y‖ := by positivity
  have h8 : 0 ≤ |C| * (‖p‖ * ∑ k, ‖pathDeriv e g t y (unit k)‖) := by positivity
  linarith

/-- The term comes to rest if the quaternion field does. -/
theorem isSteady_formDefect [CompactSpace Y] [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {g : ℝ → Y → ℍ[ℝ]}
    (hg : IsSteady e g) (s : ℝ) : IsSteady e (formDefect he s g) := by
  have hF : IsSteady e fun _ => formTerm he := .const he (contMDiff_formTerm hu hu0)
  have hR (f : ℝ → Y → ℍ[ℝ]) (hf : IsSteady e f) : IsSteady e fun t y => rightMul (f t y) :=
    IsSteady.clm (G := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he hf rightMul
  have h1 : IsSteady e fun t y => formTerm he y ∘L rightMul (g t y) :=
    hF.bilin he (hR g hg) (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ])
  have h2 : IsSteady e fun t y => -(rightMul (g t y) ∘L formTerm he y) :=
    IsSteady.clm (G := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he ((hR g hg).bilin he hF (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ]))
      (-.id ℝ _)
  have h3 (k : Fin 4) : IsSteady e fun t y =>
      ContinuousLinearMap.mul ℝ ℍ[ℝ] ((unit k).im + (s * (unit k).re : ℝ)) ∘L
        rightMul (pathDeriv e g t y (unit k)) :=
    IsSteady.clm (G := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (hR _ (hg.pathDeriv he k)) (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ]
      (.mul ℝ ℍ[ℝ] ((unit k).im + (s * (unit k).re : ℝ))))
  have h4 := (h1.add he h2).add he (.sum he Finset.univ h3)
  simp only [← sub_eq_add_neg] at h4
  exact h4

end SeibergWitten.VortexSurface
