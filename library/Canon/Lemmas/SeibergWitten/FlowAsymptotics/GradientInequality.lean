/-
The gradient inequality for the Chern-Simons-Dirac functional with a fixed one-form.
-/
import Canon.Lemmas.Analysis.GradientInequality.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate
import Canon.Lemmas.SeibergWitten.VortexLine.GradientAdd

/-!
# The gradient inequality for monopoles

The equations for a function and a pair, with the gauge condition at the reference connection, are a
system of Dirac type with a quadratic term, and the gradient of a function.  On pairs the function
is the Chern-Simons-Dirac functional.  So the inequality of Łojasiewicz and Simon holds near every
stationary pair, degenerate or not.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_abs_functional_sub_le`: the inequality.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm meanNorm)

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The polarisation of the quadratic term `(p, q) ↦ (-q n q̄ / 2, Im (p) q n)` of the equations. -/
def quadraticTerm (n : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  (-(1 / 2) : ℝ) • LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun v w => WithLp.toLp 2
        (w.snd * n * star v.snd, (star w.fst - w.fst) * v.snd * n))
      (fun v v' w => by simp only [WithLp.add_snd, star_add, mul_add, add_mul]; rfl)
      (fun c v w => by
        simp only [WithLp.smul_snd, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc]
        rfl)
      (fun v w w' => by
        simp only [WithLp.add_snd, WithLp.add_fst, star_add, add_sub_add_comm, add_mul]
        rfl)
      (fun c v w => by
        simp only [WithLp.smul_snd, WithLp.smul_fst, Quaternion.star_smul, ← smul_sub,
          smul_mul_assoc]
        rfl)))

/-- The value of the quadratic term. -/
theorem quadraticTerm_apply (n : ℍ[ℝ]) (v w : SpinorPair) : quadraticTerm n v w =
    (-(1 / 2) : ℝ) • WithLp.toLp 2
      (w.snd * n * star v.snd, (star w.fst - w.fst) * v.snd * n) :=
  rfl

/-- The quadratic term is continuous. -/
theorem continuous_quadraticTerm : Continuous quadraticTerm := by
  refine (continuous_clm_apply (𝕜 := ℝ) (E := SpinorPair) (F := SpinorPair →L[ℝ] SpinorPair)).2
    fun v => continuous_clm_apply.2 fun w => ?_
  simp only [quadraticTerm_apply]
  fun_prop

/-- The quadratic term is the gradient of a cubic function. -/
theorem inner_quadraticTerm {n : ℍ[ℝ]} (hn : n.re = 0) (x v w : SpinorPair) :
    ⟪quadraticTerm n x v + quadraticTerm n v x, w⟫ =
      ⟪v, quadraticTerm n x w + quadraticTerm n w x⟫ := by
  simp only [quadraticTerm_apply, WithLp.prod_inner_apply, Quaternion.inner_def]
  simp [hn]
  ring

section Pointwise

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : Y → Fin 3 → ℝ}

/-- The equations are of degree two. -/
theorem extendedSection_gradient (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (h0 : IsSmoothField (0 : MonopoleFloer.Field Y))
    {V : FrameFields he SpinorPair} {z : MonopoleFloer.Field Y} (hV : ⇑V = extendedSection (0, z))
    (y : Y) : extendedSection (orbitAdjoint he u 0 z, gradient he u (fun _ => (c, 0)) z) y =
      extendedSection (0, gradient he u (fun _ => (c, 0)) 0) y +
        sliceOperator hn isSmoothMap_zero h0 V y +
          quadraticTerm (imQ (direction he u y)) (V y) (V y) := by
  have h1 := VortexLine.extendedSection_gradient_add (v := c) (b := 0) hn h0 V 1 y
  have h2 : LargeField.perturbation c 0 1 = fun _ => ((c, 0) : MonopoleFloer.Field Y) :=
    funext fun _ => by simp [LargeField.perturbation]
  have h3 : orbitDirection he u z 0 = 0 := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · simp [orbitDirection, Pi.zero_def, frameDeriv_fun_const]
    · simp [orbitDirection]
  rw [h2, hV, LinearEquiv.symm_apply_apply, zero_add, h3, add_zero, ← hV] at h1
  rw [h1]
  congr 1
  have h4 : (V y).fst = (1 / 2 : ℝ) • imQ (z.1 y) := by
    rw [hV, extendedSection_apply]
    simp
  have h5 : star (V y).fst = -(V y).fst := by
    rw [h4]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h6 : -(V y).fst - (V y).fst = (-2 : ℝ) • (V y).fst := by module
  rw [quadraticTerm_apply, h5, h6, ← WithLp.toLp_smul, Prod.smul_mk, smul_mul_assoc, smul_mul_assoc,
    smul_smul]
  norm_num

end Pointwise

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {c : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)

include hu hu0 hc

/-- The gradient of the functional with a linear term. -/
theorem isGradientOf_chernSimonsDirac_add : IsGradientOf e
    (fun x => chernSimonsDirac he u x + fieldInner e (c, 0) x) (gradient he u fun _ => (c, 0)) := by
  intro x h hx hh
  have hc' : IsSmoothField ((c, 0) : MonopoleFloer.Field Y) := ⟨hc, contMDiff_const⟩
  have h1 (s : ℝ) : fieldInner e (c, 0) (x + s • h) =
      fieldInner e (c, 0) x + s * fieldInner e (c, 0) h := by
    have hs : IsSmoothField (s • h) := by
      simpa using isSmoothField_add_smul (x := 0) ⟨contMDiff_const, contMDiff_const⟩ hh s
    rw [fieldInner_comm, fieldInner_add_left he hx hs hc', fieldInner_smul_left, fieldInner_comm,
      fieldInner_comm h]
  have h2 : HasDerivAt (fun s : ℝ => fieldInner e (c, 0) (x + s • h))
      (fieldInner e (c, 0) h) 0 := by
    simpa only [h1] using (hasDerivAt_mul_const _).const_add (fieldInner e (c, 0) x)
  refine ((isGradientOf_chernSimonsDirac he u hu hu0 x h hx hh).add h2).congr_deriv ?_
  rw [gradient_eq_add he u fun _ => (c, 0), fieldInner_add_left he
    (isSmoothField_gradient he (contMDiff_direction he u hu hu0) hx) hc' hh]

/-- **The gradient inequality** for the perturbed functional. -/
theorem exists_abs_functional_sub_le {x₀ : MonopoleFloer.Field Y}
    (h₀ : IsStationary he u (fun _ => (c, 0)) x₀) (h₀' : orbitAdjoint he u 0 x₀ = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x, IsSmoothField x → orbitAdjoint he u 0 x = 0 → fieldNorm e 1 (x - x₀) ≤ ρ →
      |chernSimonsDirac he u x + fieldInner e (c, 0) x -
        (chernSimonsDirac he u x₀ + fieldInner e (c, 0) x₀)| ≤
          ε * fieldNorm e 0 (gradient he u (fun _ => (c, 0)) x) := by
  have hn := contMDiff_direction he u hu hu0
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hg {z : MonopoleFloer.Field Y} (hz : IsSmoothField z) :
      IsSmoothField (gradient he u (fun _ => (c, 0)) z) := by
    rw [gradient_eq_add he u fun _ => (c, 0)]
    have h := isSmoothField_gradient he hn hz
    exact ⟨h.1.add hc, h.2.add contMDiff_const⟩
  have hV {z : MonopoleFloer.Field Y} (hz : IsSmoothField z) :
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection (0, z)) :=
    contMDiff_extendedSection ⟨contMDiff_const, hz⟩
  let G (v : FrameFields he SpinorPair) (y : Y) : SpinorPair :=
    extendedSection (0, gradient he u (fun _ => (c, 0)) 0) y +
      sliceOperator hn isSmoothMap_zero h0 v y +
        quadraticTerm (imQ (direction he u y)) (v y) (v y)
  have hG {z : MonopoleFloer.Field Y} (hz : IsSmoothField z) : G (.mk he _ (hV hz)) =
      extendedSection (orbitAdjoint he u 0 z, gradient he u (fun _ => (c, 0)) z) :=
    funext fun y => (extendedSection_gradient hn h0 (FrameFields.coe_mk _ _) y).symm
  obtain ⟨f, hf, hfo⟩ := SpectralFlow.exists_abs_sub_le_dirac (he := he) (G := G)
    (continuous_quadraticTerm.comp (continuous_imQ.comp hn.continuous))
    (fun _ => inner_quadraticTerm (imQ_re _)) finrank_euclideanSpace_fin
    isCliffordSystem_sliceSymbol (contMDiff_sliceTerm hu hu0 h0).continuous
    (coe_sliceOperator_zero hn h0)
    (isSymmetric_sliceOperator hn isSmoothMap_zero h0 (isGradientOf_chernSimonsDirac he u hu hu0))
    (hV (hg h0)).continuous (fun _ _ => rfl) (v₀ := .mk he _ (hV h₀.smooth)) (by
      rw [hG h₀.smooth, h₀', h₀.gradient_eq_zero]
      exact map_zero extendedSection)
  obtain ⟨C₀, hC₀⟩ := exists_jetNorm_extendedSection_le he 0
  obtain ⟨C₁, hC₁⟩ := exists_jetNorm_extendedSection_le he 1
  obtain ⟨ρ, hρ, h⟩ := hfo (ε / (|C₀| + 1)) (by positivity)
  refine ⟨ρ / (|C₁| + 1), by positivity, fun x hx hx' hxρ => ?_⟩
  have hd : IsSmoothField (x - x₀) := ⟨hx.1.sub h₀.smooth.1, hx.2.sub h₀.smooth.2⟩
  have hs := isSmoothField_add_smul h₀.smooth hd
  have h1 (s : ℝ) : FrameFields.mk he _ (hV h₀.smooth) + s • .mk he _ (hV hd) =
      .mk he _ (hV (hs s)) := FrameFields.ext' (by
    simp only [FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_mk, ← map_smul, ← map_add]
    simp)
  have h2 : FrameFields.mk he _ (hV h₀.smooth) + .mk he _ (hV hd) = .mk he _ (hV hx) := by
    simpa using h1 1
  have h3 (s : ℝ) := ((hf (.mk he _ (hV h₀.smooth)) (.mk he _ (hV hd)) s).sub
    ((isGradientOf_chernSimonsDirac_add (he := he) hu hu0 hc).hasDerivAt_line h₀.smooth hd
      s)).congr_deriv (sub_eq_zero.2 (integral_congr_ae (ae_of_all _ fun y => by
        simp only [h1, hG (hs s), FrameFields.coe_mk, inner_extendedSection]
        simp)))
  have h4 := is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt)
    (fun s => (h3 s).deriv) 1 0
  simp only [Pi.sub_apply, one_smul, zero_smul, add_zero, add_sub_cancel, h2] at h4
  have h5 := h (.mk he _ (hV hx)) (by
    rw [← h2, add_sub_cancel_left, FrameFields.coe_mk]
    refine (hC₁ _ hd).trans ((mul_le_mul (le_abs_self C₁) hxρ (Real.sqrt_nonneg _)
      (abs_nonneg _)).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C₁])
  have h6 : 0 ≤ fieldNorm e 0 (gradient he u (fun _ => (c, 0)) x) := Real.sqrt_nonneg _
  have h7 := (hC₀ _ (hg hx)).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) h6)
  rw [hG hx, hx', sub_eq_sub_iff_sub_eq_sub.1 h4] at h5
  refine h5.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_)
  rw [← mul_assoc, div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) h6
  nlinarith [abs_nonneg C₀]

end SeibergWitten.FlowAsymptotics
