import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction
import Canon.Lemmas.TangleGeneral.SmoothGraph

/-!
# Restrictions of smooth families of functions to an axis

For a family of functions of coordinates smooth in the coordinates and the parameter on an open
set, the derivatives of the restrictions to an axis are smooth in the point of the axis and the
parameter where this point lies in the set.  So a point without curvature along the axis at which
the third derivative does not vanish persists as a smooth function of the parameter.

## Main results

* `TangleGeneral.contDiffOn_iteratedDeriv_axisRestriction`: smoothness of the derivatives.
* `TangleGeneral.exists_inflectionSection`: the points without curvature along the axis.
-/

open Set Filter Metric CobordismGeneral
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

variable {N : ℕ} {p : Fin N} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : (Fin N → ℝ) × E → ℝ} {O : Set ((Fin N → ℝ) × E)}

omit [NormedSpace ℝ E] in
/-- The points of the axis and parameters over an open set form an open set. -/
theorem isOpen_axisDomain (hO : IsOpen O) :
    IsOpen {z : ℝ × E | ((Pi.single p z.1 : Fin N → ℝ), z.2) ∈ O} :=
  hO.preimage (((continuous_single (A := fun _ : Fin N ↦ ℝ) p).comp continuous_fst).prodMk
    continuous_snd)

/-- **The derivatives along the axis are smooth** in the point and the parameter. -/
theorem contDiffOn_iteratedDeriv_axisRestriction (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ iteratedDeriv i (axisRestriction (fun y ↦ F (y, z.2)) p) z.1)
      {z : ℝ × E | ((Pi.single p z.1 : Fin N → ℝ), z.2) ∈ O} := by
  induction i with
  | zero =>
    simp only [iteratedDeriv_zero, axisRestriction]
    exact hF.comp ((((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp
      contDiff_fst).prodMk contDiff_snd).contDiffOn) fun z hz ↦ hz
  | succ i ih =>
    set h := fun z : ℝ × E ↦ iteratedDeriv i (axisRestriction (fun y ↦ F (y, z.2)) p) z.1
    have hA := isOpen_axisDomain (p := p) hO
    refine ((((contDiffOn_infty_iff_fderiv_of_isOpen hA).1 ih).2.clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : E))))).congr fun z hz ↦ ?_)
    have hh : HasFDerivAt h (fderiv ℝ h z) (z.1, z.2) :=
      ((ih.contDiffAt (hA.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun X ↦ h (X, z.2)) (fderiv ℝ h z (1, 0)) z.1 :=
      hh.comp_hasDerivAt (f := fun X ↦ (X, z.2)) z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    rw [iteratedDeriv_succ]
    exact hd.deriv

variable [FiniteDimensional ℝ E]

/-- **Inflections persist**: near a point without curvature along the axis at which the third
derivative does not vanish these points are one smooth function of the parameter, and the third
derivative does not vanish. -/
theorem exists_inflectionSection (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {X : ℝ} {s : E}
    (hmem : ((Pi.single p X : Fin N → ℝ), s) ∈ O)
    (h₂ : iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, s)) p) X = 0)
    (h₃ : iteratedDeriv 3 (axisRestriction (fun y ↦ F (y, s)) p) X ≠ 0) :
    ∃ (θ η : ℝ) (c : E → ℝ), 0 < θ ∧ 0 < η ∧ ContDiffOn ℝ ∞ c (ball s η) ∧ c s = X ∧
      (∀ t ∈ ball s η, c t ∈ ball X θ) ∧
      ∀ t ∈ ball s η, ∀ Y ∈ ball X θ, ((Pi.single p Y : Fin N → ℝ), t) ∈ O ∧
        iteratedDeriv 3 (axisRestriction (fun y ↦ F (y, t)) p) Y ≠ 0 ∧
        (iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, t)) p) Y = 0 ↔ Y = c t) := by
  set A := {z : ℝ × E | ((Pi.single p z.1 : Fin N → ℝ), z.2) ∈ O}
  have hA : IsOpen A := isOpen_axisDomain hO
  set g₂ := fun z : ℝ × E ↦ iteratedDeriv 2 (axisRestriction (fun y ↦ F (y, z.2)) p) z.1
  set g₃ := fun z : ℝ × E ↦ iteratedDeriv 3 (axisRestriction (fun y ↦ F (y, z.2)) p) z.1
  have h₂' := contDiffOn_iteratedDeriv_axisRestriction (p := p) hO hF 2
  have hU : IsOpen (A ∩ g₃ ⁻¹' {0}ᶜ) :=
    (contDiffOn_iteratedDeriv_axisRestriction hO hF 3).continuousOn.isOpen_inter_preimage hA
      isOpen_compl_singleton
  have hlin : ∀ r : ℝ, fderiv ℝ g₂ (X, s) (r, 0) = r * g₃ (X, s) := fun r ↦ by
    have hd : HasDerivAt (fun Y ↦ g₂ (Y, s)) (fderiv ℝ g₂ (X, s) (1, 0)) X :=
      ((h₂'.contDiffAt (hA.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt X
        ((hasDerivAt_id X).prodMk (hasDerivAt_const X s))
    have h₁ : fderiv ℝ g₂ (X, s) (1, 0) = g₃ (X, s) := by
      rw [← hd.deriv]
      simp only [g₂, g₃, iteratedDeriv_succ]
    rw [← h₁, show (r, (0 : E)) = r • ((1 : ℝ), (0 : E)) by simp, map_smul, smul_eq_mul]
  obtain ⟨θ, η, c, hθ, hη, hc, hc0, hball, hzero⟩ := exists_smoothZeroSection hU
    (h₂'.mono inter_subset_left) (b := (X, s)) ⟨hmem, h₃⟩ h₂ (by
      rw [funext hlin]
      exact ⟨fun a b h ↦ mul_right_cancel₀ h₃ h, fun y ↦ ⟨y / g₃ (X, s), div_mul_cancel₀ y h₃⟩⟩)
  exact ⟨θ, η, c, hθ, hη, hc, hc0, hball, fun t ht Y hY ↦
    ⟨(hzero t ht Y hY).1.1, (hzero t ht Y hY).1.2, (hzero t ht Y hY).2⟩⟩

end TangleGeneral
