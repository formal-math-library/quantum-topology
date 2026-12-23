/-
The first Chern class of a spin-c structure is torsion or has a value that is not zero.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.TwiceDegree
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ExactSlice
import Canon.MonopoleFloer.Configuration
import Canon.MonopoleFloer.SuturedHomology

/-!
# Flat connections and values of the first Chern class

The curvature of a connection on the determinant line of a spin-c structure is a closed two-form. If
its products with the angular forms of all maps to the circle have the integral zero, so have those
with the harmonic forms, because the harmonic parts of the angular forms are cocompact.  Then the
form is exact, and there is a flat connection.

## Main results

* `MonopoleFloer.integral_mul_harmonic_eq_zero`: forms orthogonal to all angular forms.
* `MonopoleFloer.hasFlatConnection_of_integral_eq_zero`: flat connections.
* `MonopoleFloer.hasFlatConnection_or_exists_hasChernValue`: there is a flat connection or a surface
  on which the first Chern class does not vanish.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.FrameHodge MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- **A form is orthogonal to the harmonic forms** if it is orthogonal to the angular forms of the
maps to the circle. -/
theorem integral_mul_harmonic_eq_zero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {b h : Y → Fin 3 → ℝ}
    (hb : Continuous b) (hg : ∀ g ∈ gaugeGroup Y,
      ∫ y, ∑ i, angularForm (𝓡 3) g y (fun _ => e i y) * b y i ∂frameVolume e = 0)
    (hh : h ∈ harmonicForms he) : ∫ y, ∑ i, b y i * h y i ∂frameVolume e = 0 := by
  obtain ⟨n, k, hk, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨R, hR⟩ := exists_bound_sub_angular he hk horth hexp
  have := isLocallyFiniteMeasure_frameVolume he
  have hint (j : Fin n) : Integrable (fun y => ∑ i, k j y i * b y i) (frameVolume e) :=
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      (contMDiff_and_signature_eq_zero (hk j)).1.continuous).mul
        ((continuous_apply i).comp hb)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let c (j : Fin n) : ℝ := ∫ y, ∑ i, k j y i * b y i ∂frameVolume e
  have hc (w : Fin n → ℝ) :
      ∫ y, ∑ i, (∑ j, w j * k j y i) * b y i ∂frameVolume e = ∑ j, w j * c j := by
    have h1 (y : Y) : ∑ i, (∑ j, w j * k j y i) * b y i = ∑ j, w j * ∑ i, k j y i * b y i := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    simp only [h1]
    rw [integral_finsetSum _ fun j _ => (hint j).const_mul _]
    simp only [integral_const_mul, c]
  have h0 : ∑ j, c j * c j = 0 := by
    by_contra h0
    obtain ⟨l, ⟨g, hg0, hg1, hgl⟩, hl⟩ := hR (((R * ∑ j, |c j| + 1) / ∑ j, c j * c j) • c)
    have h1 : ∑ j, l j * c j = 0 := by
      rw [← hc, ← hg g ⟨hg0, hg1⟩]
      simp only [hgl]
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ j).trans hl)
        (abs_nonneg (c j))))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, h1,
      sub_zero, mul_assoc, ← Finset.mul_sum] at h2
    rw [div_mul_cancel₀ _ h0] at h2
    linarith
  have h1 : c = 0 := funext fun j => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (c j)).1 h0 j
      (Finset.mem_univ j)
  have h2 := hc fun j => ∫ x, ∑ i, h x i * k j x i ∂frameVolume e
  simp only [h1, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h2
  refine .trans (integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun i _ => ?_)) h2
  have h3 := congrFun (congrFun (hexp h hh) y) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  rw [← h3, mul_comm]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **There is a flat connection** if the curvature is orthogonal to all angular forms. -/
theorem hasFlatConnection_of_integral_eq_zero [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (h : ∀ g ∈ gaugeGroup Y, ∫ y, ∑ i, angularForm (𝓡 3) g y (fun _ => e i y) *
      areaComponent e (direction he u) (i + 1) (i + 2) y ∂frameVolume e = 0) :
    HasFlatConnection he u := by
  have hn := contMDiff_direction he u hu hu0
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun y k => areaComponent e (direction he u) (k + 1) (k + 2) y :=
    contMDiff_pi_space.2 fun k => contMDiff_areaComponent he hn _ _
  obtain ⟨a, ha, haβ⟩ := FurtherProofs.PropertyP.exists_frameCurl_eq he hβ
    (fun y => neg_eq_zero.2 (sum_frameDeriv_areaComponent he hn
      (.of_forall fun y => dotProduct_direction_self he u (hu0 y))))
    fun h' => integral_mul_harmonic_eq_zero he hβ.continuous h
  exact ⟨a, ha, funext fun y => funext fun k => sub_eq_zero.2 (haβ k y)⟩

/-- **The first Chern class is torsion or has a value that is not zero.** -/
theorem hasFlatConnection_or_exists_hasChernValue {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hs : Manifold.VectorFieldClass.mk u hu = s)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) :
    HasFlatConnection he u ∨ ∃ (θ : Y → ℂ) (k : ℤ), k ≠ 0 ∧ HasChernValue o s θ k := by
  borelize Y
  refine or_iff_not_imp_right.2 fun hc =>
    hasFlatConnection_of_integral_eq_zero he hus hu.2.1 fun g hg => ?_
  obtain ⟨m, hm⟩ := FloerAnalysis.SpinAdmissible.exists_int_two_mul_degree o he ho hg.1 hg.2 hus
    hu.2.1
  obtain rfl : m = 0 := by_contra fun h => hc ⟨g, m, h, e, he, u, hu, ho, hs, hus, hg.1, hg.2, hm⟩
  rw [IsTuraevClass.degree,
    integral_wedgeOne_angularForm_halfChernForm o he ho hg.1 he u hus hu.2.1] at hm
  simpa [Real.pi_ne_zero] using hm.symm

end MonopoleFloer
