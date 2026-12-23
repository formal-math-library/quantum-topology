/-
Normal sections in another frame.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowVortex

/-!
# Normal sections in another frame

An isometry between two frames carries transverse sections to transverse sections. If it turns the
spinors in a way that is parallel on the normal discs of the curve of their zeros, then it also
carries normal sections to normal sections.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_norm_normalVector_sub_le`: normal vectors in
  both frames.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.isNormalSection`: **normal sections.**
* `SeibergWitten.VortexSurface.FrameTurn.Carries.isTransverseSection`: transverse sections.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

/-- The transpose is the adjoint. -/
private theorem inner_rotQ (A : Matrix (Fin 3) (Fin 3) ℝ) (p q : ℍ[ℝ]) :
    ⟪rotQ A p, q⟫ = ⟪p, rotQ Aᵀ q⟫ := by
  simp only [Quaternion.inner_def, re_mul_imVec, imVec_star, Quaternion.re_star, rotQ_re,
    imVec_rotQ, dotProduct_neg]
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {T : FrameTurn Y} (hT : T.Carries he u he' u')
include hT

/-- Vectors of the line bundle in the other frame are turned vectors. -/
theorem exists_turn_eq {y : Y} {v : Fin 3 → ℝ} {w' : ℍ[ℝ]}
    (h : imQ (T.matrix y *ᵥ v) * w' = w' * imQ (direction he' u' y)) :
    ∃ w, T.turn y w = w' ∧ imQ v * w = w * imQ (direction he u (T.map y)) := by
  have h1 : Function.Injective (T.turn y : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) :=
    (injective_iff_map_eq_zero _).2 fun p hp => by
      rw [← norm_eq_zero, ← hT.norm_turn y p]
      exact norm_eq_zero.2 hp
  obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective h1 w'
  refine ⟨w, rfl, h1 ?_⟩
  change T.turn y _ = T.turn y _
  rw [hT.turn_mul, rotQ_imQ, hT.turn_mul_direction]
  exact h

/-- The normal vectors of a turned section. -/
private theorem inner_normalVector_spinor {t : ℝ} {y : Y}
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2)
      (t, T.map y)) (w h : ℍ[ℝ]) :
    ⟪normalVector e' (T.spinor σ) t y (T.turn y w) -
        rotQ (T.matrix y) (normalVector e σ t (T.map y) w), h⟫ =
      ⟪pathDeriv e' (fun _ => T.turn) t y h (σ t (T.map y)), T.turn y w⟫ := by
  rw [inner_sub_left, ← inner_pathDeriv_eq_inner_normalVector, hT.pathDeriv_spinor hσ,
    inner_add_left, hT.inner_turn, inner_pathDeriv_eq_inner_normalVector, inner_rotQ,
    add_sub_cancel_left]

variable [CompactSpace Y]

/-- **Normal vectors** of turned sections are near the turned normal vectors, where the sections are
small. -/
theorem exists_norm_normalVector_sub_le : ∃ D, 0 ≤ D ∧ ∀ {σ : ℝ → Y → ℍ[ℝ]},
    (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) →
    ∀ t y w, ‖normalVector e' (T.spinor σ) t y (T.turn y w) -
      rotQ (T.matrix y) (normalVector e σ t (T.map y) w)‖ ≤ D * ‖σ t (T.map y)‖ * ‖w‖ := by
  choose C hC using fun k : Fin 4 =>
    (hasBoundedDerivs_const he' hT.contMDiff_turn).exists_norm_le [k]
  have hC' (k : Fin 4) : C k ≤ ∑ k, |C k| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  refine ⟨4 * ∑ k, |C k|, by positivity, fun {σ} hσ t y w => ?_⟩
  set n := normalVector e' (T.spinor σ) t y (T.turn y w) -
    rotQ (T.matrix y) (normalVector e σ t (T.map y) w)
  rcases (norm_nonneg n).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  refine le_of_mul_le_mul_left ?_ h0
  rw [← real_inner_self_eq_norm_mul_norm, hT.inner_normalVector_spinor
    (hσ.mdifferentiableAt (by simp))]
  refine (real_inner_le_norm _ _).trans ?_
  rw [hT.norm_turn, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg w)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_comm ‖n‖]
  exact norm_pathDeriv_le (fun k => (hC k t y).trans (hC' k)) n

/-- **Normal sections** in the other frame. -/
theorem isNormalSection (hp : T.IsParallel he u e' v Ω σ) (h : IsNormalSection he u v Ω σ P B) :
    IsNormalSection he' u' (fun t y => T.matrix y *ᵥ v t (T.map y)) (T.point ⁻¹' Ω) (T.spinor σ)
      (T.form P) (T.spinor B) := by
  have h1 {V : ℝ → Y → ℍ[ℝ]}
      (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => V p.1 p.2)
      (h : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e V l t y‖ ≤ C) : HasBoundedDerivs e V :=
    ⟨hV, h⟩
  have hσ := hT.hasBoundedDerivs_spinor (h1 h.contMDiff fun l =>
    (h.exists_norm_le l).imp fun C hC t y => (hC t y).1)
  have hP := hT.hasBoundedDerivs_form (h1 h.contMDiff_form fun l =>
    (h.exists_norm_le l).imp fun C hC t y => (hC t y).2.1)
  have hB := hT.hasBoundedDerivs_spinor (h1 h.contMDiff_spinor fun l =>
    (h.exists_norm_le l).imp fun C hC t y => (hC t y).2.2)
  have hn (t : ℝ) (y : Y) : ‖T.spinor σ t y‖ = ‖σ t (T.map y)‖ := hT.norm_turn _ _
  refine ⟨hσ.contMDiff, hP.contMDiff, hB.contMDiff, fun l => ?_, fun t y => ?_, fun t y => ?_, ?_,
    ?_⟩
  · obtain ⟨C, hC⟩ := hσ.exists_norm_le l
    obtain ⟨C', hC'⟩ := hP.exists_norm_le l
    obtain ⟨C'', hC''⟩ := hB.exists_norm_le l
    exact ⟨max C (max C' C''), fun t y => ⟨(hC t y).trans (le_max_left _ _),
      (hC' t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC'' t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · rw [← rotQ_imQ, spinor, ← hT.turn_mul, h.imQ_mul, hT.turn_mul_direction]
  · rw [← rotQ_imQ, spinor, ← hT.turn_mul, h.imQ_mul_spinor, map_neg, hT.turn_mul_direction]
  · obtain ⟨C, hC⟩ := h.exists_pathDirac_le
    refine ⟨C, fun t y hy => ?_⟩
    have h2 := hT.pathGradient_comp (f := fun s z => ‖σ s z‖ ^ 2) (t := t) (y := y)
      (((contDiff_norm_sq ℝ).contMDiff.comp h.contMDiff).mdifferentiableAt (by simp))
    simp only [hn]
    rw [hT.pathDirac_eq h.contMDiff, h2, ← rotQ_star, spinor, ← hT.turn_mul, ← map_smul, ← map_sub,
      hT.norm_turn]
    exact hC t _ hy
  · obtain ⟨C, hC⟩ := h.exists_normalVector_le
    obtain ⟨D, hD0, hD⟩ := hT.exists_norm_normalVector_sub_le
    obtain ⟨C', hC'⟩ := hp
    refine ⟨C + 2 * C' + D ^ 2, fun t y hy w' hw' => ?_⟩
    obtain ⟨w, rfl, hw⟩ := hT.exists_turn_eq hw'
    have h2 := hC t _ hy w hw
    have h3 := hD h.contMDiff t y w
    have h4 := hC' t y hy (σ t (T.map y)) w w (by
      rintro x (rfl | rfl | rfl)
      exacts [h.imQ_mul _ _, hw, hw])
    rw [← hT.inner_normalVector_spinor (h.contMDiff.mdifferentiableAt (by simp))] at h4
    rw [hn, hT.norm_turn]
    set n' := normalVector e' (T.spinor σ) t y (T.turn y w)
    set n := rotQ (T.matrix y) (normalVector e σ t (T.map y) w) with hn'
    rw [← norm_rotQ (hT.mul_transpose y), ← hn'] at h2
    have h5 : ‖n'‖ ^ 2 = ‖n‖ ^ 2 + 2 * ⟪n' - n, n⟫ + ‖n' - n‖ ^ 2 := by
      have h5 := norm_add_sq_real (n' - n) n
      rw [sub_add_cancel] at h5
      rw [h5]
      ring
    have h6 : ‖n' - n‖ ^ 2 ≤ D ^ 2 * ‖σ t (T.map y)‖ ^ 2 * ‖w‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by ring)
    rw [h5, abs_le]
    rw [abs_le] at h2 h4
    constructor <;> nlinarith [sq_nonneg ‖n' - n‖]

/-- **Transverse sections** in the other frame. -/
theorem isTransverseSection (h : IsTransverseSection he u v σ) :
    IsTransverseSection he' u' (fun t y => T.matrix y *ᵥ v t (T.map y)) (T.spinor σ) := by
  have hσ := hT.hasBoundedDerivs_spinor ⟨h.contMDiff, h.exists_norm_le⟩
  obtain ⟨c, hc, h1⟩ := h.exists_le
  obtain ⟨D, hD0, hD⟩ := hT.exists_norm_normalVector_sub_le
  refine ⟨hσ.contMDiff, hσ.exists_norm_le, fun t y => ?_, c / (1 + D + c), by positivity,
    fun t y hy w' hw' => ?_⟩
  · rw [← rotQ_imQ, spinor, ← hT.turn_mul, h.imQ_mul, hT.turn_mul_direction]
  · obtain ⟨w, rfl, hw⟩ := hT.exists_turn_eq hw'
    rw [show ‖T.spinor σ t y‖ = ‖σ t (T.map y)‖ from hT.norm_turn _ _,
      lt_div_iff₀ (by positivity)] at hy
    have h2 := norm_nonneg (σ t (T.map y))
    have h3 := h1 t (T.map y) (by nlinarith) w hw
    have h4 := hD h.contMDiff t y w
    rw [← norm_rotQ (hT.mul_transpose y) (normalVector _ _ _ _ _)] at h3
    rw [hT.norm_turn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h5 := norm_sub_norm_le (rotQ (T.matrix y) (normalVector e σ t (T.map y) w))
      (normalVector e' (T.spinor σ) t y (T.turn y w))
    rw [norm_sub_rev] at h5
    have h6 : c * ‖w‖ - D * ‖σ t (T.map y)‖ * ‖w‖ ≤
        ‖normalVector e' (T.spinor σ) t y (T.turn y w)‖ := by linarith
    have h7 := mul_le_mul_of_nonneg_left hy.le (mul_nonneg hD0 (norm_nonneg w))
    have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 1 + D + c by positivity)
    nlinarith [mul_nonneg (mul_nonneg hc.le hc.le) (norm_nonneg w)]

end SeibergWitten.VortexSurface.FrameTurn.Carries
