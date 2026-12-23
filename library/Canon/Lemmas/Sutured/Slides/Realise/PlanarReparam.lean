/-
A hole of a planar piece of a surface reparametrised to end in a given band.
-/
import Canon.Lemmas.Manifold.BandLift
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Manifold.RadialShell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Reparametrised holes

Let `P` map a closed round shell about `w` smoothly and regularly into a surface, with its inner
circle on the core of a band `e`.  A diffeomorphism `F` of the plane without `w` onto the outside
of the inner circle, the identity far out, makes `P` near `w` the band in polar coordinates, with
possibly the circle inverted and the sides exchanged.

## Main results

* `Sutured.Slides.exists_planarReparam`: the diffeomorphism and its inverse.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real

noncomputable section

namespace Sutured.Slides

open Manifold (shellMap radialAbout)

/-- A squashed line: a regular radius with value `r₀` at `0` and values within `δ` of it. -/
theorem exists_squashedRadius (r₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ h 0 = r₀ ∧ StrictMono h ∧
      ∀ t, r₀ - δ < h t ∧ h t < r₀ + δ := by
  have ha0 : 0 < 2 * δ / π := by positivity
  have e₁ : 2 * δ / π * (π / 2) = δ := by field_simp
  refine ⟨fun t => r₀ + 2 * δ / π * arctan t, contDiff_const.add (contDiff_const.mul contDiff_arctan),
    fun t => ?_, by simp,
    fun x y hxy => add_lt_add_right (mul_lt_mul_of_pos_left (arctan_strictMono hxy) ha0) _,
    fun t => ⟨?_, ?_⟩⟩
  · rw [(((hasDerivAt_arctan t).const_mul _).const_add r₀).deriv]
    positivity
  · linarith [mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan t) ha0]
  · linarith [mul_lt_mul_of_pos_left (arctan_lt_pi_div_two t) ha0]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The composite of a regular map of the plane with a shell. -/
private theorem isLocalDiffeomorph_comp_shell {P : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) {Z : Circle × ℝ → ℂ}
    (hZ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ Z) (hZU : ∀ q, Z q ∈ U) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (P ∘ Z) := fun q => by
  have hPat : ∀ q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P (Z q) := fun q =>
    hP.contMDiffAt (hU.mem_nhds (hZU q))
  have h : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (Z q)) := by
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (Z q)
    exact ⟨hPd _ (hZU q), (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) rfl).1 (hPd _ (hZU q))⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => (hPat y).comp y (hZ.contMDiff y)) ?_
  rw [mfderiv_comp q ((hPat q).mdifferentiableAt (by simp))
    ((hZ.contMDiff q).mdifferentiableAt (by simp))]
  exact h.comp ((hZ.mfderivToContinuousLinearEquiv (by simp) q).bijective)

/-- **Reparametrisation of a hole.** -/
theorem exists_planarReparam {w : ℂ} {r₀ : ℝ} (hr : 0 < r₀) {U : Set ℂ} (hU : IsOpen U) {R : ℝ}
    (hR : r₀ < R) (hRU : ∀ z, r₀ ≤ ‖z - w‖ → ‖z - w‖ ≤ R → z ∈ U) {P : ℂ → S}
    (hinj : InjOn P U) (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) {e : Circle × ℝ → S}
    (he : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ e) (hei : Injective e)
    (hcore : ∀ z : Circle, ∃ z', P (w + r₀ * z) = e (z', 0)) :
    ∃ (F G : ℂ → ℂ) (κ : Circle → Circle) (s : ℝ),
      (κ = id ∨ κ = fun z => z⁻¹) ∧ (s = 1 ∨ s = -1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F {w}ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G {z | r₀ < ‖z - w‖} ∧
      MapsTo F {w}ᶜ {z | r₀ < ‖z - w‖} ∧ MapsTo G {z | r₀ < ‖z - w‖} {w}ᶜ ∧
      LeftInvOn G F {w}ᶜ ∧ LeftInvOn F G {z | r₀ < ‖z - w‖} ∧
      (∀ z, R ≤ ‖z - w‖ → F z = z) ∧
      ∃ ε > 0, ∀ (z : Circle) (r : ℝ), 0 < r → r < ε →
        F (w + r * z) ∈ U ∧ P (F (w + r * z)) = e (κ z, s * r) := by
  -- a thin shell about the inner circle
  obtain ⟨δ₁, hδ₁, hδU⟩ := (isCompact_sphere w r₀).exists_cthickening_subset_open hU fun z hz =>
    have h : ‖z - w‖ = r₀ := by rwa [← mem_sphere_iff_norm]
    hRU z h.ge (h.trans_le hR.le)
  obtain ⟨δ, hδ, hδ₁', hδr, hδR⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ r₀ / 2 ∧ 3 * δ ≤ R - r₀ :=
    ⟨min δ₁ (min (r₀ / 2) ((R - r₀) / 3)),
      lt_min hδ₁ (lt_min (by linarith) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      by linarith [(min_le_right δ₁ (min (r₀ / 2) ((R - r₀) / 3))).trans (min_le_right _ _)]⟩
  obtain ⟨h, hh, hhd, hh0, hhm, hhb⟩ := exists_squashedRadius r₀ hδ
  have hhp : ∀ t, 0 < h t := fun t => by linarith [(hhb t).1]
  have hh0' : ∀ t, r₀ < h t ↔ 0 < t := fun t => by rw [← hh0]; exact hhm.lt_iff_lt
  set Z : Circle × ℝ → ℂ := shellMap w h with hZ
  have hrad : ∀ q : Circle × ℝ, ‖Z q - w‖ = h q.2 := fun q =>
    Manifold.norm_shellMap_sub (hhp q.2).le
  have hZl := Manifold.isLocalDiffeomorph_shellMap (w := w) hh hhp fun t => (hhd t).ne'
  have hZi : Injective Z := Manifold.injective_shellMap hhm.injective hhp
  have hZU : ∀ q, Z q ∈ U := fun q => by
    refine hδU (mem_cthickening_of_dist_le _ (w + r₀ * q.1) _ _ ?_ ?_)
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hr.le]
    · rw [dist_eq_norm, hZ, shellMap,
        show w + ((h q.2 : ℝ) : ℂ) * q.1 - (w + r₀ * q.1) = ((h q.2 - r₀ : ℝ) : ℂ) * q.1 by
          push_cast; ring,
        norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.2 ⟨by linarith [(hhb q.2).1], by linarith [(hhb q.2).2]⟩).trans hδ₁'
  -- the piece read in the shell, straightened
  obtain ⟨Γ, κ, s, ε, R', hκ, hs, hε, hΓR, hΓpos, hΓe⟩ :=
    Manifold.exists_band_straighten (isLocalDiffeomorph_comp_shell hU hP hPd hZl hZU)
      (fun q q' e => hZi (hinj (hZU q) (hZU q') e)) he hei fun z => by
        obtain ⟨z', hz'⟩ := hcore z
        exact ⟨z', by simpa [hZ, shellMap, hh0] using hz'⟩
  obtain ⟨T, hTZ, hTout⟩ := Manifold.exists_diffeomorph_comp_eq hZi hZl
    ((isCompact_univ (X := Circle)).prod (isCompact_Icc (a := -R') (b := R'))) Γ fun q hq =>
      hΓR q (by
        by_contra hlt
        push Not at hlt
        exact hq ⟨mem_univ _, (abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩)
  have hTring : ∀ y, r₀ < ‖y - w‖ ↔ r₀ < ‖T y - w‖ := fun y => by
    by_cases hy : y ∈ range Z
    · obtain ⟨q, rfl⟩ := hy
      rw [hTZ, hrad, hrad, hh0', hh0']
      exact hΓpos q
    · rw [hTout y hy]
  obtain ⟨u, v, hus, hu1, hu2, hvu, huv⟩ :=
    Manifold.exists_radiusBlend hh hhd hr.le hδ hh0 fun t => (hhb t).2
  have hring : ∀ y : ℂ, r₀ < ‖y - w‖ → y ≠ w := fun y hy h => by
    rw [h, sub_self, norm_zero] at hy
    linarith
  have hdist : ∀ z : ℂ, z ≠ w → 0 < ‖z - w‖ := fun z hz => norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hQmem : ∀ z, z ≠ w → r₀ < ‖radialAbout w u z - w‖ := fun z hz => by
    have h := (hvu _ (hdist z hz)).1
    rwa [Manifold.norm_radialAbout_sub hz (hr.le.trans h.le)]
  have hGring : ∀ y, r₀ < ‖y - w‖ → r₀ < ‖T.symm y - w‖ := fun y hy =>
    (hTring _).2 (by rwa [T.apply_symm_apply])
  refine ⟨T ∘ radialAbout w u, radialAbout w v ∘ T.symm, κ, s, hκ, hs, fun z hz => ?_,
    fun y hy => ?_, fun z hz => (hTring _).1 (hQmem z hz), fun y hy h => ?_, fun z hz => ?_,
    fun y hy => ?_, fun z hz => ?_, min ε δ, lt_min hε hδ, fun z r hr' hlt => ?_⟩
  · exact (T.contMDiff.contMDiffAt.comp z
      (Manifold.contMDiffAt_radialAbout hz hus.contDiffAt)).contMDiffWithinAt
  · exact ((Manifold.contMDiffAt_radialAbout (hring _ (hGring y hy))
      (huv _ (hGring y hy)).2.2).comp y T.symm.contMDiff.contMDiffAt).contMDiffWithinAt
  · obtain ⟨h1, -, -⟩ := huv _ (hGring y hy)
    have h2 := Manifold.norm_radialAbout_sub (h := v) (hring _ (hGring y hy)) h1.le
    rw [show radialAbout w v (T.symm y) = w from h, sub_self, norm_zero] at h2
    exact h1.ne h2
  · show radialAbout w v (T.symm (T (radialAbout w u z))) = z
    rw [T.symm_apply_apply]
    obtain ⟨h1, h2⟩ := hvu _ (hdist z hz)
    exact Manifold.radialAbout_radialAbout hz (hr.trans h1) h2
  · show T (radialAbout w u (radialAbout w v (T.symm y))) = y
    obtain ⟨h1, h2, -⟩ := huv _ (hGring y hy)
    rw [Manifold.radialAbout_radialAbout (hring _ (hGring y hy)) h1 h2, T.apply_symm_apply]
  · show T (radialAbout w u z) = z
    rw [Manifold.radialAbout_of_eq (hring z (hR.trans_le hz)) (hu2 _ (by linarith))]
    exact hTout z fun ⟨q, hq⟩ => by
      rw [← hq, hrad] at hz
      linarith [(hhb q.2).2]
  · have hrδ : r ≤ r₀ + δ := by linarith [min_le_right ε δ]
    have hn : ‖(w + r * z) - w‖ = r := by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hr'.le]
    have hQ : radialAbout w u (w + r * z) = Z (z, r) := by
      rw [radialAbout, hn, hu1 r hrδ, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hr'.ne', hZ, shellMap]
    show T (radialAbout w u (w + r * z)) ∈ U ∧ P (T (radialAbout w u (w + r * z))) = _
    rw [hQ, hTZ]
    exact ⟨hZU _, hΓe z r (by rw [abs_of_pos hr']; exact hlt.trans_le (min_le_left _ _))⟩

end Sutured.Slides

end
