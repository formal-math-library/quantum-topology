/-
The tubes of the cores of linear tubes, and fields that are not opposite.
-/
import Canon.Lemmas.Knot.RadialShrink
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFrame

/-!
# The core of a linear tube as a knot

The core of a linear tube is a knot, and the linear tube is a tube of the knot after the distance
from the core is changed so that it takes all values.

## Main results

* `SeibergWitten.VortexLine.LinearTube.exists_knotTube`: the tube of the knot.
-/

open Complex Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) {δ : ℝ}

/-- The point of a linear tube with the coordinates of a tube of a knot. -/
def knotPoint (T : LinearTube e) (δ : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (T.period / (2 * Real.pi) * p.1, δ • Knot.radialShrink 1 p.2)

theorem norm_knotPoint_lt (hδ : 0 < δ) (p : ℝ × ℂ) : ‖(T.knotPoint δ p).2‖ < δ := by
  have h := Knot.mul_normSq_radialShrink_lt zero_le_one p.2
  rw [one_mul, Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)] at h
  rw [knotPoint, norm_smul, Real.norm_of_nonneg hδ.le]
  exact mul_lt_of_lt_one_right hδ h

theorem sq_norm_knotPoint (p : ℝ × ℂ) :
    ‖(T.knotPoint δ p).2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) = δ ^ 2 * ‖p.2‖ ^ 2 := by
  have h := Knot.normSq_radialShrink zero_le_one p.2
  rw [one_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    eq_div_iff (by positivity)] at h
  rw [knotPoint, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc, h]

/-- The tube of the knot consists of the points at distance less than `δ` from the core. -/
theorem exists_knotPoint_eq {q : ℝ × ℂ} (hq : ‖q.2‖ < δ) : ∃ p, T.knotPoint δ p = q := by
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hq
  have h1 : 0 < δ ^ 2 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
  have h2 := Real.sqrt_pos.2 h1
  refine ⟨(q.1 / (T.period / (2 * Real.pi)), (√(δ ^ 2 - ‖q.2‖ ^ 2))⁻¹ • q.2), Prod.ext ?_ ?_⟩
  · have := T.period_pos.ne'
    simp only [knotPoint]
    field_simp
  · have h3 : 1 + ‖(√(δ ^ 2 - ‖q.2‖ ^ 2))⁻¹ • q.2‖ ^ 2 = (δ / √(δ ^ 2 - ‖q.2‖ ^ 2)) ^ 2 := by
      rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg h2.le, div_pow, inv_pow,
        Real.sq_sqrt h1.le]
      field_simp
      ring
    simp only [knotPoint, Knot.radialShrink, one_mul, Complex.normSq_eq_norm_sq, h3]
    rw [Real.sqrt_sq (by positivity), smul_smul, smul_smul, inv_div, mul_div_cancel₀ _ hδ.ne',
      mul_inv_cancel₀ h2.ne', one_smul]

theorem hasFDerivAt_knotPoint (p : ℝ × ℂ) : HasFDerivAt (T.knotPoint δ)
    (((T.period / (2 * Real.pi)) • ContinuousLinearMap.id ℝ ℝ).prodMap
      (δ • fderiv ℝ (Knot.radialShrink 1) p.2)) p := by
  have h : HasFDerivAt (Knot.radialShrink 1) (fderiv ℝ (Knot.radialShrink 1) p.2) p.2 :=
    (((Knot.contDiff_radialShrink (g := fun _ : ℂ => 1) contDiff_const contDiff_id
      fun _ => zero_le_one).differentiable (by simp)) p.2).hasFDerivAt
  exact HasFDerivAt.prodMap p ((hasFDerivAt_id p.1).const_smul (T.period / (2 * Real.pi)))
    (h.const_smul δ)

variable [IsManifold (𝓡 3) ∞ Y]

/-- **The core of a linear tube is a knot with a tube.** -/
theorem exists_knotTube [T2Space Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hδ : 0 < δ) (hδ' : δ ≤ T.radius) :
    ∃ (K : Knot.Link (𝓡 3) Y 1) (V : Knot.Tube K), ∀ p, V 0 p = T (T.knotPoint δ p) ∧
      ∀ q : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (V 0) p q =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (T.knotPoint δ p) ((T.period / (2 * Real.pi) * q.1,
          δ • fderiv ℝ (Knot.radialShrink 1) p.2 q.2) : ℝ × ℂ) := by
  have hc : 0 < T.period / (2 * Real.pi) := div_pos T.period_pos Real.two_pi_pos
  have hp (p : ℝ × ℂ) := (T.norm_knotPoint_lt hδ p).trans_le hδ'
  have hg : ContDiff ℝ ∞ (T.knotPoint δ) := (contDiff_const.mul contDiff_fst).prodMk
    ((Knot.contDiff_radialShrink (g := fun _ : ℝ × ℂ => 1) contDiff_const contDiff_snd
      fun _ => zero_le_one).const_smul δ)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T ∘ T.knotPoint δ) := fun p =>
    (contMDiffAt (hp p)).comp p hg.contMDiff.contMDiffAt
  have hd (p : ℝ × ℂ) (q : ℝ × ℂ) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T ∘ T.knotPoint δ) p q =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (T.knotPoint δ p)
        ((T.period / (2 * Real.pi) * q.1, δ • fderiv ℝ (Knot.radialShrink 1) p.2 q.2) : ℝ × ℂ) := by
    rw [mfderiv_comp p ((contMDiffAt (hp p)).mdifferentiableAt (by simp))
      (T.hasFDerivAt_knotPoint p).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      (T.hasFDerivAt_knotPoint p).fderiv]
    rfl
  have hp1 (t : ℝ) (w : ℂ) :
      (T ∘ T.knotPoint δ) (t + 2 * Real.pi, w) = (T ∘ T.knotPoint δ) (t, w) :=
    (T.eq_iff _ _ (hp _) (hp _)).2 ⟨rfl, -1, by
      simp only [knotPoint]
      field_simp
      push_cast
      ring⟩
  have hi (s t : ℝ) (w w' : ℂ) (h : (T ∘ T.knotPoint δ) (s, w) = (T ∘ T.knotPoint δ) (t, w')) :
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    obtain ⟨h1, k, h2⟩ := (T.eq_iff _ _ (hp _) (hp _)).1 h
    refine ⟨Knot.radialShrink_injective zero_le_one (smul_right_injective ℂ hδ.ne' h1), -k, ?_⟩
    simp only [knotPoint] at h2
    have := T.period_pos.ne'
    field_simp at h2
    push_cast
    linarith
  have hinj (p : ℝ × ℂ) : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T ∘ T.knotPoint δ) p) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have h1 : ((_, _) : ℝ × ℂ) = 0 := (isInvertible_mfderiv (he := he) (hp p)).bijective.1
      (((hd p q).symm.trans hq).trans (map_zero _).symm)
    exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst h1)).resolve_left hc.ne')
      (Knot.fderiv_radialShrink_injective zero_le_one p.2
        (((smul_eq_zero.1 (congrArg Prod.snd h1)).resolve_left hδ.ne').trans (map_zero _).symm))
  obtain ⟨K, V, hV⟩ := Knot.Tube.exists_of_family (fun _ : Fin 1 => T ∘ T.knotPoint δ)
    (fun _ => by rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]) (fun _ => hp1)
    (fun _ p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hinj p)
    (fun i j s t w w' h => ⟨Subsingleton.elim i j, hi s t w w' h⟩)
  refine ⟨K, V, fun p => ?_⟩
  rw [hV]
  exact ⟨rfl, hd p⟩

end SeibergWitten.VortexLine.LinearTube
