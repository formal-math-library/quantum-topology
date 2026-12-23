/-
Fields on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeEntries

/-!
# Fields on normal discs

On the normal discs of a holomorphic curve the fields that describe the geometry differ from those
at the centre by multiples of the distance. So the vortex on a disc is near a flat vortex.

## Main definition

* `SeibergWitten.VortexSurface.HasDiscBounds`: bounds for the differences.

## Main results

* `SeibergWitten.VortexSurface.exists_hasDiscBounds`: the bounds hold.
* `SeibergWitten.VortexSurface.HasDiscBounds.norm_vortexSpinor_sub_le`,
  `SeibergWitten.VortexSurface.HasDiscBounds.norm_vortexForm_sub_le`: the vortex on a disc.
-/

open Complex Filter Manifold Set SeibergWitten.LargeField MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Bounds

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- On a normal disc the fields differ from those at the centre by multiples of the distance. -/
structure HasDiscBounds (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ])
    (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (c : ℍ[ℝ]) (C : ℝ) (p q : ℝ × Y) : Prop where
  norm_field_le : ‖imQ (v p.1 p.2) - imQ (v q.1 q.2)‖ ≤ C * ‖σ p.1 p.2‖
  norm_direction_le : ‖imQ (direction he u p.2) - imQ (direction he u q.2)‖ ≤ C * ‖σ p.1 p.2‖
  norm_plane_le : ‖imQ (m p.1 p.2) - imQ (m q.1 q.2)‖ ≤ C * ‖σ p.1 p.2‖
  norm_cutSection_le :
    ‖cutSection he u v c p.1 p.2 - cutSection he u v c q.1 q.2‖ ≤ C * ‖σ p.1 p.2‖
  norm_deriv_le (h : ℍ[ℝ]) :
    ‖pathDeriv e σ p.1 p.2 h - pathDeriv e σ q.1 q.2 h‖ ≤ C * ‖σ p.1 p.2‖ * ‖h‖
  norm_retraction_le (h : ℍ[ℝ]) : ‖R p.1 p.2 h - R q.1 q.2 h‖ ≤ C * ‖σ p.1 p.2‖ * ‖h‖

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hn hn1 hv hvl hv1 hm hml hσ hd hc

/-- **Fields on normal discs** are near their values at the centre. -/
theorem exists_hasDiscBounds : ∃ C, 0 ≤ C ∧ ∀ c : ℍ[ℝ], ‖c‖ = 1 → ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
    foot p ∈ Ω → HasDiscBounds he u v m σ R c C p (foot p) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  -- the retraction
  obtain ⟨K₁, hK₁⟩ : ∃ K, ∀ t y, ‖σ t y‖ < d → ∀ k, ‖pathDeriv e R t y (unit k)‖ ≤ K := by
    choose K hK using fun k : Fin 4 => hd.exists_le [k]
    exact ⟨∑ k, |K k|, fun t y h k => ((hK k t y h).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))⟩
  -- the other fields
  obtain ⟨K₂, hK₂⟩ : ∃ K, ∀ t y k, ‖pathDeriv e (fun t y => imQ (m t y)) t y (unit k)‖ ≤ K := by
    obtain ⟨K, -, hK⟩ := exists_norm_pathDeriv_le_of_forall hml
    refine ⟨‖imQCLM‖ * K, fun t y k => ?_⟩
    have h1 := pathDeriv_comp (e := e) (g := imQCLM) (hm.mdifferentiableAt (x := (t, y)) (by simp))
      imQCLM.differentiableAt (unit k)
    rw [imQCLM.fderiv] at h1
    refine (congrArg norm h1).trans_le ((imQCLM.le_opNorm _).trans ?_)
    refine mul_le_mul_of_nonneg_left ((hK t y _).trans_eq ?_) (norm_nonneg _)
    rw [norm_unit, mul_one]
  obtain ⟨K₃, hK₃⟩ : ∃ K, ∀ t y k l,
      ‖pathDeriv e (fun t y => pathDeriv e σ t y (unit k)) t y (unit l)‖ ≤ K := by
    choose A hA using hσ.exists_norm_le
    refine ⟨∑ k, ∑ l, |A [l, k]|, fun t y k l => ?_⟩
    refine ((hA [l, k] t y).1.trans (le_abs_self _)).trans ?_
    exact (Finset.single_le_sum (f := fun l => |A [l, k]|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k => ∑ l, |A [l, k]|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  obtain ⟨K₄, hK₄0, hK₄⟩ := exists_norm_pathDeriv_cutSection_le (e := e) hn hn1 hv hv1 hvl
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_field_sub_foot_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K₂
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K₃
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K₄
  refine ⟨C₁ + C₂ + 4 * C₃ + C₄ + 4 * (4 * |K₁| * C), by positivity, fun c hc1 p hp hf => ?_⟩
  have hr := hσ.mem_regularSet hn1 hv1 hf (hd.eq_zero p hp)
  have hσ0 := norm_nonneg (σ p.1 p.2)
  have hle {x b : ℝ} (hx : x ≤ b * ‖σ p.1 p.2‖)
      (hb : b ≤ C₁ + C₂ + 4 * C₃ + C₄ + 4 * (4 * |K₁| * C)) :
      x ≤ (C₁ + C₂ + 4 * C₃ + C₄ + 4 * (4 * |K₁| * C)) * ‖σ p.1 p.2‖ :=
    hx.trans (mul_le_mul_of_nonneg_right hb hσ0)
  have hK₁0 : 0 ≤ 4 * |K₁| * C := by positivity
  have hsum {F G : ℍ[ℝ] → ℍ[ℝ]} (hF : IsLinearMap ℝ F) (hG : IsLinearMap ℝ G) {b : ℝ}
      (hFG : ∀ k, ‖F (unit k) - G (unit k)‖ ≤ b) (h : ℍ[ℝ]) : ‖F h - G h‖ ≤ 4 * b * ‖h‖ := by
    have h5 : F h - G h = ∑ k, ⟪unit k, h⟫ • (F (unit k) - G (unit k)) := by
      conv_lhs => rw [← sum_inner_unit_smul h, ← hF.mk'_apply, ← hG.mk'_apply, map_sum, map_sum]
      simp only [map_smul, IsLinearMap.mk'_apply, smul_sub, Finset.sum_sub_distrib]
    rw [h5]
    refine (norm_sum_le_of_le _ (n := fun _ => b * ‖h‖) fun k _ => ?_).trans_eq (by simp; ring)
    rw [norm_smul, mul_comm]
    refine mul_le_mul (hFG k) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hFG k))
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_unit, one_mul])
  refine ⟨hle (h1 p hp hf).1 (by linarith), hle (h1 p hp hf).2 (by linarith),
    hle (h2 _ (imQCLM.contMDiff.comp hm) hK₂ p hp hf) (by linarith),
    hle (h4 _ (contMDiff_cutSection hn hv) (fun t y k => ?_) p hp hf) (by linarith),
    fun h => ?_, fun h => ?_⟩
  · exact (hK₄ c hc1 t y (unit k)).2.trans_eq (by rw [norm_unit, mul_one])
  · refine (hsum (isLinearMap_pathDeriv _ _ _) (isLinearMap_pathDeriv _ _ _) (fun k =>
      h3 (fun t y => pathDeriv e σ t y (unit k)) (contMDiff_pathDeriv he hσ.contMDiff (unit k))
        (fun t y l => hK₃ t y k l) p hp hf) h).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hσ0
  · refine (hsum (R p.1 p.2).isLinear (R (foot p).1 (foot p).2).isLinear (b := 4 * |K₁| * C *
      ‖σ p.1 p.2‖) (fun k => ?_) h).trans ?_
    · refine norm_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hp hr
        (F := fun t y => R t y (unit k)) fun q hq _ => ⟨?_, fun h => ?_⟩
      · have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} :=
          isOpen_lt hσ.contMDiff.continuous.norm continuous_const
        filter_upwards [hU.mem_nhds (hq.trans_lt hp)] with x hx
        exact (hd.contMDiffAt he hσ.contMDiff.continuous hx).clm_apply contMDiffAt_const
      · have h5 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
            (fun p : ℝ × Y => R p.1 p.2) q :=
          (hd.contMDiffAt he hσ.contMDiff.continuous (hq.trans_lt hp)).mdifferentiableAt (by simp)
        have h6 := pathDeriv_comp (e := e) (t := q.1) (y := q.2)
          (g := ContinuousLinearMap.apply ℝ ℍ[ℝ] (unit k)) h5
          (ContinuousLinearMap.differentiableAt _) h
        rw [ContinuousLinearMap.fderiv] at h6
        refine (congrArg norm h6).trans_le ?_
        refine ((pathDeriv e R q.1 q.2 h).le_opNorm (unit k)).trans ?_
        rw [norm_unit, mul_one]
        exact norm_pathDeriv_le (fun k => (hK₁ q.1 q.2 (hq.trans_lt hp) k).trans (le_abs_self _)) h
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hσ0

end Bounds

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {c : ℍ[ℝ]} {p q : ℝ × Y}
  {κ ρ C C₀ K δ : ℝ} {g : ℂ → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hC : HasDiscBounds he u v m σ R c C p q) (hp1 : ‖cutSection he u v c p.1 p.2‖ = 1)
  (hq1 : ‖cutSection he u v c q.1 q.2‖ = 1)
include hn1 hv1 hσ hC hp1 hq1

/-- The section on a disc, in terms of the unit spinor at the centre. -/
theorem HasDiscBounds.norm_section_sub_le :
    ‖σ p.1 p.2 - ((sectionCoordinate he u v c σ p.1 p.2).re • cutSection he u v c q.1 q.2 -
      (sectionCoordinate he u v c σ p.1 p.2).im • (cutSection he u v c q.1 q.2 *
        imQ (direction he u q.2)))‖ ≤ 3 * C * ‖σ p.1 p.2‖ ^ 2 := by
  have h1 := spinorSMul_spinorQuotient (hn1 p.2) (imQ_mul_cutSection (c := c) hn1 hv1)
    (hσ.imQ_mul p.1 p.2) hp1
  have h2 := norm_sectionCoordinate hn1 hv1 hσ.imQ_mul hp1
  have h3 := hC.norm_cutSection_le
  have h4 := hC.norm_direction_le
  rw [sectionCoordinate] at h2 ⊢
  generalize spinorQuotient (direction he u p.2) (cutSection he u v c p.1 p.2) (σ p.1 p.2) = z at *
  have h5 : σ p.1 p.2 - (z.re • cutSection he u v c q.1 q.2 -
      z.im • (cutSection he u v c q.1 q.2 * imQ (direction he u q.2))) =
        z.re • (cutSection he u v c p.1 p.2 - cutSection he u v c q.1 q.2) -
          z.im • ((cutSection he u v c p.1 p.2 - cutSection he u v c q.1 q.2) *
            imQ (direction he u p.2) + cutSection he u v c q.1 q.2 *
              (imQ (direction he u p.2) - imQ (direction he u q.2))) := by
    conv_lhs => rw [← h1, spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm]
    rw [sub_mul, mul_sub]
    module
  rw [h5]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h6 := norm_add_le ((cutSection he u v c p.1 p.2 - cutSection he u v c q.1 q.2) *
    imQ (direction he u p.2)) (cutSection he u v c q.1 q.2 *
      (imQ (direction he u p.2) - imQ (direction he u q.2)))
  rw [norm_mul, norm_mul, norm_imQ (hn1 _), hq1, mul_one, one_mul] at h6
  have h7 := abs_re_le_norm z
  have h8 := abs_im_le_norm z
  rw [h2, ← Real.norm_eq_abs] at h7 h8
  have h9 := mul_le_mul h7 h3 (norm_nonneg _) (norm_nonneg _)
  have h10 := mul_le_mul h8 (h6.trans (add_le_add h3 h4)) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- The spinor of the vortex on a disc, compared with a flat vortex. -/
theorem HasDiscBounds.norm_vortexSpinor_sub_le (hC₀ : HasRadialBounds g C₀ δ)
    (hK : HasFieldBounds he u v σ P B K) (hρ : 0 ≤ ρ) :
    ‖vortexSpinor κ g ρ σ B p.1 p.2 - flatSpinor κ g ρ (direction he u q.2)
      (cutSection he u v c q.1 q.2) (sectionCoordinate he u v c σ p.1 p.2)‖ ≤
        3 * C * C₀ * √(2 * κ) * (ρ * ‖σ p.1 p.2‖) + √(κ / 2) * C₀ ^ 2 * K := by
  have h1 := hC.norm_section_sub_le hn1 hv1 hσ hp1 hq1
  have h2 := norm_sectionCoordinate hn1 hv1 hσ.imQ_mul hp1
  have hr : 0 ≤ ρ * ‖σ p.1 p.2‖ := by positivity
  have h3 := hC₀.radius_mul_exp_le hr
  have h4 := hC₀.one_sub_mul_exp_neg_nonneg hr
  have h5 := hC₀.one_sub_mul_exp_neg_le_const hr
  have hC0 : 0 ≤ C * ‖σ p.1 p.2‖ := (norm_nonneg _).trans hC.norm_cutSection_le
  rw [vortexSpinor, flatSpinor, h2, add_sub_right_comm, ← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h6 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ 3 * (C * ‖σ p.1 p.2‖) * √(2 * κ) * ρ by positivity)
    linarith
  · rw [norm_smul, mul_assoc √(κ / 2), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg h4, mul_assoc, mul_assoc √(κ / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul h5 (hK.norm_spinor_le _ _) (norm_nonneg _) (sq_nonneg C₀)

include hn hv in
/-- The connection of the vortex on a disc, compared with a flat vortex. -/
theorem HasDiscBounds.norm_vortexForm_sub_le (hg : IsProfile κ g) (hC₀ : HasRadialBounds g C₀ δ)
    (hK : HasFieldBounds he u v σ P B K) (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hq : q ∈ Ω)
    (h0 : σ q.1 q.2 = 0) :
    ‖vortexForm he u v g ρ P σ p.1 p.2 - flatForm g ρ (v q.1 q.2)
      (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2))
      (sectionCoordinate he u v c σ p.1 p.2)‖ ≤ 11 * C₀ * K + 18 * C * C₀ := by
  have h1 := hC.norm_section_sub_le hn1 hv1 hσ hp1 hq1
  have h2 := norm_sectionCoordinate hn1 hv1 hσ.imQ_mul hp1
  have hr : 0 ≤ ρ * ‖σ p.1 p.2‖ := by positivity
  have ha := imQ_mul_cutSection (he := he) (c := c) hn1 hv1 (t := q.1) (y := q.2)
  have hν1 := (hσ.norm_normalVector h0 hq ha).trans hq1
  have hDq := hσ.pathDeriv_eq_sub hn hn1 hv hv1 h0 hq ha hq1
  have h3 := fun h => abs_inner_vortexForm_add_le hg hρ hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hC₀ hK
    p.1 p.2 h
  have h4 := hC₀.sq_mul_slope_le hr
  have h5 := hC.norm_direction_le
  have h6 := hC.norm_deriv_le
  rw [flatForm, h2]
  generalize sectionCoordinate he u v c σ p.1 p.2 = z at *
  generalize cutSection he u v c q.1 q.2 = a at *
  generalize normalVector e σ q.1 q.2 a = ν at *
  obtain ⟨b, hb⟩ : ∃ b, b = z.re • a - z.im • (a * imQ (direction he u q.2)) := ⟨_, rfl⟩
  rw [← hb] at h1
  have ha2 : ⟪a, a * imQ (direction he u q.2)⟫ = 0 := by
    have h1 := inner_mul_imQ (direction he u q.2) a a
    rw [real_inner_comm] at h1
    linarith
  have ha3 : ‖a * imQ (direction he u q.2)‖ = 1 := by
    rw [norm_mul, norm_imQ (hn1 _), hq1, one_mul]
  have hbn : b * imQ (direction he u q.2) = z.re • (a * imQ (direction he u q.2)) + z.im • a := by
    rw [hb, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc a,
      imQ_mul_self_of_dotProduct_self (hn1 _), mul_neg_one]
    module
  have h7 (h : ℍ[ℝ]) : ⟪(2 * ρ ^ 2 * slope g (ρ * ‖σ p.1 p.2‖)) • (imQ (v q.1 q.2) *
      (z.re • ν + z.im • (imQ (v q.1 q.2) * ν))), h⟫ = -(2 * ρ ^ 2 * slope g (ρ * ‖σ p.1 p.2‖) *
        ⟪pathDeriv e σ q.1 q.2 h, b * imQ (direction he u q.2)⟫) := by
    rw [hDq, hbn, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc (imQ (v q.1 q.2)),
      imQ_mul_self_of_dotProduct_self (hv1 _ _), neg_one_mul]
    simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, inner_neg_left, real_inner_self_eq_norm_sq, hq1, ha3, ha2,
      real_inner_comm a (a * imQ (direction he u q.2))]
    ring
  have h8 (h : ℍ[ℝ]) : ‖pathDeriv e σ q.1 q.2 h‖ ≤ 2 * ‖h‖ := by
    have h9 := abs_real_inner_le_norm ν h
    have h10 := abs_real_inner_le_norm (imQ (v q.1 q.2) * ν) h
    rw [norm_mul, norm_imQ (hv1 _ _), hν1, one_mul, one_mul] at h10
    rw [hν1, one_mul] at h9
    rw [hDq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hq1, ha3, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hs0 := norm_nonneg (σ p.1 p.2)
  have h9 : ‖σ p.1 p.2 * imQ (direction he u p.2) - b * imQ (direction he u q.2)‖ ≤
      4 * C * ‖σ p.1 p.2‖ ^ 2 := by
    have h10 : σ p.1 p.2 * imQ (direction he u p.2) - b * imQ (direction he u q.2) =
        (σ p.1 p.2 - b) * imQ (direction he u q.2) +
          σ p.1 p.2 * (imQ (direction he u p.2) - imQ (direction he u q.2)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [h10]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_imQ (hn1 _), mul_one]
    have h11 := mul_le_mul_of_nonneg_left h5 hs0
    linarith
  have h10 (h : ℍ[ℝ]) : |⟪pathDeriv e σ p.1 p.2 h, σ p.1 p.2 * imQ (direction he u p.2)⟫ -
      ⟪pathDeriv e σ q.1 q.2 h, b * imQ (direction he u q.2)⟫| ≤
        9 * C * ‖σ p.1 p.2‖ ^ 2 * ‖h‖ := by
    have h11 : ⟪pathDeriv e σ p.1 p.2 h, σ p.1 p.2 * imQ (direction he u p.2)⟫ -
        ⟪pathDeriv e σ q.1 q.2 h, b * imQ (direction he u q.2)⟫ =
          ⟪pathDeriv e σ p.1 p.2 h - pathDeriv e σ q.1 q.2 h,
            σ p.1 p.2 * imQ (direction he u p.2)⟫ + ⟪pathDeriv e σ q.1 q.2 h,
              σ p.1 p.2 * imQ (direction he u p.2) - b * imQ (direction he u q.2)⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [h11]
    refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _)).trans ?_)
    rw [norm_mul (σ p.1 p.2), norm_imQ (hn1 _), mul_one]
    have h12 := mul_le_mul_of_nonneg_right (h6 h) hs0
    have h13 := mul_le_mul (h8 h) h9 (norm_nonneg _) (by positivity)
    linarith
  have h11 (h : ℍ[ℝ]) : |⟪vortexForm he u v g ρ P σ p.1 p.2 -
      (2 * ρ ^ 2 * slope g (ρ * ‖σ p.1 p.2‖)) • (imQ (v q.1 q.2) *
        (z.re • ν + z.im • (imQ (v q.1 q.2) * ν))), h⟫| ≤ (11 * C₀ * K + 18 * C * C₀) * ‖h‖ := by
    have h12 := h3 h
    have h13 := mul_le_mul_of_nonneg_left (h10 h)
      (abs_nonneg (2 * ρ ^ 2 * slope g (ρ * ‖σ p.1 p.2‖)))
    rw [← abs_mul] at h13
    have h14 : |2 * ρ ^ 2 * slope g (ρ * ‖σ p.1 p.2‖)| * (9 * C * ‖σ p.1 p.2‖ ^ 2 * ‖h‖) ≤
        18 * C * C₀ * ‖h‖ := by
      rw [abs_mul, abs_of_nonneg (a := 2 * ρ ^ 2) (by positivity)]
      have h15 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 18 * C * ‖h‖ by positivity)
      linarith
    have h15 : ∀ a b c d : ℝ, a - -(c * d) = a + c * b - c * (b - d) := fun a b c d => by ring
    rw [inner_sub_left, h7, h15 _ ⟪pathDeriv e σ p.1 p.2 h, σ p.1 p.2 * imQ (direction he u p.2)⟫]
    refine (abs_sub _ _).trans ((add_le_add h12 (h13.trans h14)).trans_eq ?_)
    ring
  have h12 := h11 (vortexForm he u v g ρ P σ p.1 p.2 -
      (2 * ρ ^ 2 * slope g (ρ * ‖σ p.1 p.2‖)) • (imQ (v q.1 q.2) *
        (z.re • ν + z.im • (imQ (v q.1 q.2) * ν))))
  rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (by positivity)] at h12
  by_contra! h13
  have hK0 := hK.one_le
  have hC₀0 := hC₀.nonneg
  exact h12.not_gt (mul_lt_mul_of_pos_right h13 (lt_of_le_of_lt (by positivity) h13))

end SeibergWitten.VortexSurface
