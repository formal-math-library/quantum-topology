/-
Unit sections of the line bundle near a holomorphic curve, with uniform bounds.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionQuotient

/-!
# Unit sections of the line bundle

Every unit element of the line bundle has an extension to a section with bounded derivatives, which
has length one where its projection is not small. In terms of this section a section is a complex
function, with almost the same derivative.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pathDeriv_cutSection_le`: the bounds.
* `SeibergWitten.VortexSurface.exists_norm_pathDeriv_sectionCoordinate_sub_le`: the derivative of a
  section in terms of the unit section.
-/

open Complex Filter Manifold SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The unit vector in the direction of `x`, cut off near zero. -/
def cutUnit (x : ℍ[ℝ]) : ℍ[ℝ] := (Real.smoothTransition (8 * ‖x‖ ^ 2 - 1) * ‖x‖⁻¹) • x

theorem norm_cutUnit {x : ℍ[ℝ]} (hx : 1 / 2 ≤ ‖x‖) : ‖cutUnit x‖ = 1 := by
  have h1 : Real.smoothTransition (8 * ‖x‖ ^ 2 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith)
  rw [cutUnit, h1, one_mul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

theorem cutUnit_of_norm_eq_one {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : cutUnit x = x := by
  rw [cutUnit, hx, Real.smoothTransition.one_of_one_le (by norm_num)]
  simp

theorem norm_cutUnit_le (x : ℍ[ℝ]) : ‖cutUnit x‖ ≤ 1 := by
  have h1 : Real.smoothTransition (8 * ‖x‖ ^ 2 - 1) * (‖x‖⁻¹ * ‖x‖) ≤ 1 * 1 :=
    mul_le_mul (Real.smoothTransition.le_one _) inv_mul_le_one (by positivity) zero_le_one
  rw [cutUnit, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (by positivity)), mul_assoc]
  exact h1.trans_eq (one_mul 1)

theorem contDiff_cutUnit : ContDiff ℝ ∞ cutUnit := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℍ[ℝ]) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    have h1 : ‖x‖ < 1 / 4 := mem_ball_zero_iff.1 hx
    rw [cutUnit, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x]), zero_mul,
      zero_smul]
  · have h1 : ContDiffAt ℝ ∞ (fun x : ℍ[ℝ] => ‖x‖) x := contDiffAt_norm ℝ hx
    exact ((Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.mul (h1.pow 2)).sub contDiffAt_const)).mul
        (h1.inv (norm_ne_zero_iff.2 hx))).smul contDiffAt_id

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)

/-- The unit section of the line bundle through the projections of `c`, cut off where they are
small. -/
def cutSection (c : ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  cutUnit (alphaPart (v t y) (direction he u y) c)

/-- The section `σ` of the line bundle as a complex function. -/
def sectionCoordinate (c : ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℂ :=
  spinorQuotient (direction he u y) (cutSection he u v c t y) (σ t y)

variable {he u v} {c : ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn hv in
theorem contMDiff_cutSection : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × Y => cutSection he u v c p.1 p.2 :=
  contDiff_cutUnit.comp_contMDiff
    ((contMDiff_alphaMap (he := he) hn hv).clm_apply contMDiff_const)

include hn1 hv1 in
theorem imQ_mul_cutSection : imQ (v t y) * cutSection he u v c t y =
    cutSection he u v c t y * imQ (direction he u y) := by
  rw [cutSection, cutUnit, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 t y) (hn1 y)]

/-- The quotient by a unit spinor has the length of the projection to the line bundle. -/
theorem norm_spinorQuotient_eq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {s : ℍ[ℝ]}
    (hs : imQ v * s = s * imQ n) (h1 : ‖s‖ = 1) (x : ℍ[ℝ]) :
    ‖spinorQuotient n s x‖ = ‖alphaPart v n x‖ := by
  have h2 : imQ v * (s * imQ n) = s * imQ n * imQ n := by rw [← mul_assoc, hs]
  rw [← norm_spinorQuotient hn hs (imQ_mul_alphaPart hv hn) h1]
  congr 1
  refine Complex.ext ?_ ?_
  · show ⟪s, x⟫ = ⟪s, alphaPart v n x⟫
    rw [real_inner_comm, ← inner_alphaPart_left hv hn hs x, real_inner_comm]
  · show -⟪s * imQ n, x⟫ = -⟪s * imQ n, alphaPart v n x⟫
    rw [real_inner_comm, ← inner_alphaPart_left hv hn h2 x, real_inner_comm]

section Coordinate

variable (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hn1 hv1 hσm in
theorem norm_sectionCoordinate (h : ‖cutSection he u v c t y‖ = 1) :
    ‖sectionCoordinate he u v c σ t y‖ = ‖σ t y‖ :=
  norm_spinorQuotient (hn1 y) (imQ_mul_cutSection hn1 hv1) (hσm t y) h

include hn hv hσ in
theorem contMDiff_sectionCoordinate : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × Y => sectionCoordinate he u v c σ p.1 p.2 := by
  simp only [sectionCoordinate, ← quotientCLM_apply]
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℂ) ∞
      fun q : ℝ × Y => quotientCLM (direction he u q.2) (cutSection he u v c q.1 q.2) :=
    contDiff_quotientCLM.comp_contMDiff
      (f := fun q : ℝ × Y => (direction he u q.2, cutSection he u v c q.1 q.2))
      ((hn.comp contMDiff_snd).prodMk_space (contMDiff_cutSection hn hv))
  exact h2.clm_apply hσ

end Coordinate

section Bounds

variable [CompactSpace Y] (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
include hn hn1 hv hv1 hvl

/-- **Unit sections** have derivatives with uniform bounds. -/
theorem exists_norm_pathDeriv_cutSection_le : ∃ K, 0 ≤ K ∧ ∀ c : ℍ[ℝ], ‖c‖ = 1 → ∀ t y h,
    ‖pathDeriv e (fun t y => alphaPart (v t y) (direction he u y) c) t y h‖ ≤ K * ‖h‖ ∧
      ‖pathDeriv e (cutSection he u v c) t y h‖ ≤ K * ‖h‖ := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_pathDeriv_le_of_forall hvl
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_norm_pathDeriv_le_of_forall
    (exists_norm_pathDerivs_const_le he hn)
  obtain ⟨K₃, hK₃⟩ := (isCompact_closedBall (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn
    (contDiff_cutUnit.continuous_fderiv (by simp)).continuousOn
  have hK₃0 : 0 ≤ K₃ := (norm_nonneg _).trans (hK₃ 0 (by simp))
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w, ‖imQ w‖ ≤ N * ‖w‖ := imQCLM.bound
  have h1 (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
      ‖pathDeriv e (fun t y => alphaPart (v t y) (direction he u y) c) t y h‖ ≤
        N * (K₁ + K₂) * ‖h‖ := by
    have hv2 := hv.mdifferentiableAt (x := (t, y)) (by simp)
    have hn2 := (LargeField.isSmoothFunctionFamily_const (P := ℝ) hn).mdifferentiableAt
      (x := (t, y)) (by simp)
    set B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).bilinearComp imQCLM
        (ContinuousLinearMap.mul ℝ ℍ[ℝ] c ∘L imQCLM)
    have hB (a b : Fin 3 → ℝ) : B a b = imQ a * (c * imQ b) := rfl
    have h2 := pathDeriv_bilin (e := e) B hv2 (g := fun _ => direction he u) hn2 h
    have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
        (fun p : ℝ × Y => B (v p.1 p.2) (direction he u p.2)) (t, y) :=
      (((B.isBoundedBilinearMap.contDiff (n := ∞)).comp_contMDiff
        (hv.prodMk_space (hn.comp contMDiff_snd))).mdifferentiable (by simp)) (t, y)
    have h4 : HasFDerivAt (fun x : ℍ[ℝ] => (1 / 2 : ℝ) • (c - x))
        ((1 / 2 : ℝ) • -ContinuousLinearMap.id ℝ ℍ[ℝ]) (B (v t y) (direction he u y)) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (B (v t y) (direction he u y))).const_sub c).fun_const_smul _
    have h5 := pathDeriv_comp (e := e) (f := fun t y => B (v t y) (direction he u y)) h3
      h4.differentiableAt h
    have h6 : (fun t y => alphaPart (v t y) (direction he u y) c) =
        fun t y => (1 / 2 : ℝ) • (c - B (v t y) (direction he u y)) := by
      funext t y
      rw [alphaPart, hB, mul_assoc]
    have h7 : ‖B (pathDeriv e v t y h) (direction he u y)‖ ≤ N * (K₁ * ‖h‖) := by
      rw [hB, norm_mul, norm_mul, norm_imQ (hn1 y), hc, mul_one, mul_one]
      exact (hN' _).trans (mul_le_mul_of_nonneg_left (hK₁ t y h) hN.le)
    have h8 : ‖B (v t y) (pathDeriv e (fun _ => direction he u) t y h)‖ ≤ N * (K₂ * ‖h‖) := by
      rw [hB, norm_mul, norm_mul, norm_imQ (hv1 t y), hc, one_mul, one_mul]
      exact (hN' _).trans (mul_le_mul_of_nonneg_left (hK₂ t y h) hN.le)
    rw [h6, h5, h4.fderiv, h2, smul_apply, neg_apply, ContinuousLinearMap.id_apply, norm_smul,
      norm_neg, Real.norm_of_nonneg (by norm_num)]
    have h9 := norm_add_le (B (pathDeriv e v t y h) (direction he u y))
      (B (v t y) (pathDeriv e (fun _ => direction he u) t y h))
    have h10 := norm_nonneg (B (pathDeriv e v t y h) (direction he u y) +
      B (v t y) (pathDeriv e (fun _ => direction he u) t y h))
    linarith
  refine ⟨(1 + K₃) * (N * (K₁ + K₂)), by positivity, fun c hc t y h => ⟨(h1 c hc t y h).trans ?_,
    ?_⟩⟩
  · have : 0 ≤ K₃ * (N * (K₁ + K₂)) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
  · have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
        (fun p : ℝ × Y => alphaPart (v p.1 p.2) (direction he u p.2) c) (t, y) :=
      ((contMDiff_alphaMap (he := he) hn hv).clm_apply contMDiff_const).mdifferentiable (by simp) _
    have h3 := pathDeriv_comp (e := e) (f := fun t y => alphaPart (v t y) (direction he u y) c)
      (g := cutUnit) h2 (contDiff_cutUnit.differentiable (by simp) _) h
    have h4 : ‖alphaPart (v t y) (direction he u y) c‖ ≤ 1 := by
      have h5 := norm_sq_eq (φ := c) (hv1 t y) (hn1 y)
      rw [hc] at h5
      nlinarith [sq_nonneg ‖betaPart (v t y) (direction he u y) c‖,
        norm_nonneg (alphaPart (v t y) (direction he u y) c)]
    have h5 := (fderiv ℝ cutUnit (alphaPart (v t y) (direction he u y) c)).le_of_opNorm_le
      (hK₃ _ (mem_closedBall_zero_iff.2 h4))
      (pathDeriv e (fun t y => alphaPart (v t y) (direction he u y) c) t y h)
    refine (congrArg norm h3).trans_le (h5.trans ?_)
    have h6 := mul_le_mul_of_nonneg_left (h1 c hc t y h) hK₃0
    have h7 : 0 ≤ N * (K₁ + K₂) * ‖h‖ := by positivity
    linarith

/-- **The derivative of a section** is that of its function, up to terms of order zero. -/
theorem exists_norm_pathDeriv_sectionCoordinate_sub_le
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) :
    ∃ K, 0 ≤ K ∧ ∀ c : ℍ[ℝ], ‖c‖ = 1 → ∀ t y h,
      ‖pathDeriv e (sectionCoordinate he u v c σ) t y h - spinorQuotient (direction he u y)
        (cutSection he u v c t y) (pathDeriv e σ t y h)‖ ≤ K * ‖σ t y‖ * ‖h‖ := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_pathDeriv_cutSection_le (e := e) hn hn1 hv hv1 hvl
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_norm_pathDeriv_le_of_forall
    (exists_norm_pathDerivs_const_le he hn)
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w, ‖imQ w‖ ≤ N * ‖w‖ := imQCLM.bound
  refine ⟨2 * K₁ + N * K₂, by positivity, fun c hc t y h => ?_⟩
  have hσ2 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hs := (contMDiff_cutSection (he := he) (c := c) hn hv).mdifferentiableAt (x := (t, y))
    (by simp)
  have hn2 := (LargeField.isSmoothFunctionFamily_const (P := ℝ) hn).mdifferentiableAt
    (x := (t, y)) (by simp)
  set M : ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).bilinearComp (.id ℝ ℍ[ℝ]) imQCLM
  have hM (a : ℍ[ℝ]) (b : Fin 3 → ℝ) : M a b = a * imQ b := rfl
  have h1 := pathDeriv_bilin (e := e) M hs (g := fun _ => direction he u) hn2 h
  have hs' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => M (cutSection he u v c p.1 p.2) (direction he u p.2)) (t, y) :=
    (((M.isBoundedBilinearMap.contDiff (n := ∞)).comp_contMDiff
      ((contMDiff_cutSection (he := he) (c := c) hn hv).prodMk_space
        (hn.comp contMDiff_snd))).mdifferentiable (by simp)) (t, y)
  have h2 := pathDeriv_prodMk (e := e) hs
    (g := fun t y => M (cutSection he u v c t y) (direction he u y)) hs' h
  set Q₁ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℂ :=
    ContinuousLinearMap.compL ℝ ℍ[ℝ] ℝ ℂ ofRealCLM ∘L innerSL ℝ
  set Q : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℂ :=
    Q₁ ∘L ContinuousLinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ] - I • (Q₁ ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ])
  have hQ (a : ℍ[ℝ] × ℍ[ℝ]) (x : ℍ[ℝ]) : Q a x = (⟪a.1, x⟫ : ℂ) - I * (⟪a.2, x⟫ : ℂ) := rfl
  have h3 := pathDeriv_bilin (e := e) Q (f := fun t y => (cutSection he u v c t y,
    M (cutSection he u v c t y) (direction he u y))) (g := σ) (hs.prodMk_space hs') hσ2 h
  have h4 (s x : ℍ[ℝ]) (n : Fin 3 → ℝ) : Q (s, M s n) x = spinorQuotient n s x := by
    rw [hQ, hM]
    refine Complex.ext ?_ ?_ <;> simp [spinorQuotient]
  have h5 : sectionCoordinate he u v c σ = fun t y => Q (cutSection he u v c t y,
      M (cutSection he u v c t y) (direction he u y)) (σ t y) := by
    funext t y
    rw [h4, sectionCoordinate]
  have h6 : ‖cutSection he u v c t y‖ ≤ 1 := norm_cutUnit_le _
  have h7 : ‖pathDeriv e (cutSection he u v c) t y h‖ ≤ K₁ * ‖h‖ := (hK₁ c hc t y h).2
  have h8 : ‖M (pathDeriv e (cutSection he u v c) t y h) (direction he u y) +
      M (cutSection he u v c t y) (pathDeriv e (fun _ => direction he u) t y h)‖ ≤
        K₁ * ‖h‖ + N * (K₂ * ‖h‖) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hM, norm_mul, norm_imQ (hn1 y), mul_one]
      exact h7
    · rw [hM, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h6).trans
        ((hN' _).trans (mul_le_mul_of_nonneg_left (hK₂ t y h) hN.le))
  rw [h5, h3, h4, add_sub_cancel_right, h2, h1, hQ]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul, norm_real, norm_real]
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (add_le_add h7 h8) (norm_nonneg _)).trans_eq ?_
  ring

end Bounds

end SeibergWitten.VortexSurface
