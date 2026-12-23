/-
Non-degenerate critical points of the blow-up by the spectrum of the derivative.
-/
import Canon.Lemmas.RefinedNotions.Monopole.ComplexSpectrum
import Canon.Lemmas.RefinedNotions.Monopole.SobolevTangent
import Canon.Lemmas.RefinedNotions.Monopole.TangentSolutions

/-!
# The spectrum of the derivative on Sobolev completions

At a critical point of the blow-up the derivative of the vector field on the quotient by gauge is a
bounded operator from the Sobolev completion `T_(k+1)` of the tangent space to `T_k`.  Its spectrum
consists of the eigenvalues with smooth eigenvectors, so it does not depend on `k`.  The critical
point is non-degenerate exactly if zero is not in the spectrum.

## Main definitions

* `RefinedNotions.Monopole.IsEigenvalue he u q c z`: smooth complex eigenvectors modulo gauge.
* `RefinedNotions.Monopole.sobolevDerivative`: the derivative from `T_(k+1)` to `T_k`.
* `RefinedNotions.Monopole.sobolevSpectrum`: its spectrum.

## Main results

* `RefinedNotions.Monopole.mem_sobolevSpectrum_iff`: the spectrum consists of eigenvalues.
* `RefinedNotions.Monopole.isNondegenerate_iff`: non-degenerate critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions.Monopole

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y}

variable (he u q c) in
/-- The complex number `z` is an *eigenvalue modulo gauge* of the derivative of the vector field at
`c`: there is a smooth complex variation `v + i w` which is not tangent to the gauge orbit and is an
eigenvector up to tangents of the orbit. -/
def IsEigenvalue (z : ℂ) : Prop :=
  ∃ v w, IsTangent e c v ∧ IsTangent e c w ∧
    ¬ (IsOrbitTangent he u c v ∧ IsOrbitTangent he u c w) ∧
    IsOrbitTangent he u c (hessian he u q c v - z.re • v + z.im • w) ∧
    IsOrbitTangent he u c (hessian he u q c w - z.re • w - z.im • v)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : IsCriticalPoint he u q c)

/-- The derivative of the vector field on smooth variations. -/
def hessianMap : tangentSpace he hc.1 →ₗ[ℝ] tangentSpace he hc.1 where
  toFun v := ⟨hessian he u q c v, hc.isTangent_hessian hu hu0 hq v.2⟩
  map_add' v w := Subtype.ext (hessian_add hu hu0 hq hc.1.1 v.2.1 w.2.1)
  map_smul' r v := Subtype.ext (hessian_smul c r v)

include hu hu0 hq hc in
omit [ConnectedSpace Y] in
/-- The derivative vanishes on the tangents of the gauge orbit. -/
theorem hessian_eq_zero {v : Tangent Y} (hv : IsOrbitTangent he u c v) :
    hessian he u q c v = 0 := by
  obtain ⟨f, hf, rfl⟩ := hv
  rw [hessian_gaugeDirection hu hu0 hq hc.1.1 hf, hc.2]
  exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [SeibergWitten.spinorSMul]))

/-- **The derivative of the vector field** on the quotient by gauge, from `T_(k+1)` to `T_k`. -/
def sobolevDerivative (k : ℕ) :
    SobolevTangent he u hc.1 (k + 1) →L[ℝ] SobolevTangent he u hc.1 k :=
  sobolevMap (hessianMap hu hu0 hq hc) (fun v hv => by
    have h : (hessianMap hu hu0 hq hc v).1 = 0 := hessian_eq_zero hu hu0 hq hc hv
    rw [h]
    exact (orbitSpace he u c).zero_mem) (by
    obtain ⟨C, -, hC⟩ := exists_tangentNorm_hessian_le hu hu0 hq hc k
    exact ⟨C, fun v => hC v v.2⟩)

variable {k : ℕ}

/-- The derivative on smooth variations. -/
theorem sobolevDerivative_toSobolev (v : tangentSpace he hc.1) :
    sobolevDerivative hu hu0 hq hc k (toSobolev he u hc.1 (k + 1) v) =
      toSobolev he u hc.1 k (hessianMap hu hu0 hq hc v) :=
  sobolevMap_toSobolev _ _ _ v

/-- The derivative minus a complex number on smooth complex variations. -/
theorem complexSub_toSobolev (z : ℂ) (v w : tangentSpace he hc.1) :
    complexSub (sobolevDerivative hu hu0 hq hc k) (sobolevInclusion he u hc.1 k) z
      (toSobolev he u hc.1 (k + 1) v, toSobolev he u hc.1 (k + 1) w) =
        (toSobolev he u hc.1 k (hessianMap hu hu0 hq hc v - z.re • v + z.im • w),
          toSobolev he u hc.1 k (hessianMap hu hu0 hq hc w - z.re • w - z.im • v)) :=
  Prod.ext (by simp [complexSub, sobolevDerivative_toSobolev, sobolevInclusion_toSobolev])
    (by simp [complexSub, sobolevDerivative_toSobolev, sobolevInclusion_toSobolev])

/-- The solutions on smooth complex variations for a number which is no eigenvalue. -/
private theorem exists_hessianMap_eq {z : ℂ} (hz : ¬ IsEigenvalue he u q c z) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v' w' : tangentSpace he hc.1, ∃ v w : tangentSpace he hc.1,
      IsOrbitTangent he u c (hessianMap hu hu0 hq hc v - z.re • v + z.im • w - v').1 ∧
      IsOrbitTangent he u c (hessianMap hu hu0 hq hc w - z.re • w - z.im • v - w').1 ∧
      max (tangentNorm e (k + 1) v.1) (tangentNorm e (k + 1) w.1) ≤
        C * (‖toSobolev he u hc.1 k v'‖ + ‖toSobolev he u hc.1 k w'‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_hessian_eq hu hu0 hq hc (m := z.re) (τ := z.im)
    (fun v w hv hw h h' => by_contra fun h0 => hz ⟨v, w, hv, hw, h0, h, h'⟩) k
  refine ⟨C, hC0, fun v' w' => ?_⟩
  obtain ⟨v, w, hv, hw, h1, h2, h3⟩ := hC v' w' v'.2 w'.2
  refine ⟨⟨v, hv⟩, ⟨w, hw⟩, h1, h2, ?_⟩
  have h4 (ε : ℝ) (hε : 0 < ε) : max (tangentNorm e (k + 1) v) (tangentNorm e (k + 1) w) ≤
      C * (‖toSobolev he u hc.1 k v'‖ + ‖toSobolev he u hc.1 k w'‖ + 2 * ε) := by
    obtain ⟨g, hg, h5⟩ := exists_tangentNorm_sub_lt (u := u) (k := k) v' hε
    obtain ⟨g', hg', h6⟩ := exists_tangentNorm_sub_lt (u := u) (k := k) w' hε
    obtain ⟨h7, h8⟩ := h3 g g' hg hg'
    exact max_le (h7.trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
      (h8.trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
  have h5 : Tendsto (fun ε => C * (‖toSobolev he u hc.1 k v'‖ + ‖toSobolev he u hc.1 k w'‖ +
      2 * ε)) (𝓝[>] 0) (𝓝 (C * (‖toSobolev he u hc.1 k v'‖ + ‖toSobolev he u hc.1 k w'‖ +
        2 * 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at h5
  exact ge_of_tendsto h5 (eventually_mem_nhdsWithin.mono h4)

/-- **Numbers which are no eigenvalue** are not in the spectrum. -/
theorem notMem_complexSpectrum {z : ℂ} (hz : ¬ IsEigenvalue he u q c z) :
    z ∉ complexSpectrum (sobolevDerivative hu hu0 hq hc k) (sobolevInclusion he u hc.1 k) := by
  obtain ⟨C, hC0, hC⟩ := exists_hessianMap_eq hu hu0 hq hc hz k
  refine not_not.2 (bijective_of_denseRange (C := 2 * C)
    (denseRange_toSobolev.prodMap denseRange_toSobolev) ?_ fun p => ?_)
  · refine (denseRange_toSobolev.prodMap denseRange_toSobolev).mono ?_
    rintro _ ⟨⟨v', w'⟩, rfl⟩
    obtain ⟨v, w, h1, h2, -⟩ := hC v' w'
    refine ⟨(v, w), (complexSub_toSobolev hu hu0 hq hc z v w).trans
      (Prod.ext (sub_eq_zero.1 ?_) (sub_eq_zero.1 ?_))⟩
    · exact (map_sub (toSobolev he u hc.1 k) _ _).symm.trans (toSobolev_eq_zero h1)
    · exact (map_sub (toSobolev he u hc.1 k) _ _).symm.trans (toSobolev_eq_zero h2)
  · obtain ⟨v, w⟩ := p
    rw [Prod.map_apply, complexSub_toSobolev]
    obtain ⟨v₁, w₁, h1, h2, h3⟩ := hC (hessianMap hu hu0 hq hc v - z.re • v + z.im • w)
      (hessianMap hu hu0 hq hc w - z.re • w - z.im • v)
    -- solutions are unique modulo gauge
    obtain ⟨h4, h5⟩ : IsOrbitTangent he u c (v₁ - v).1 ∧ IsOrbitTangent he u c (w₁ - w).1 := by
      refine by_contra fun h0 => hz ⟨_, _, (v₁ - v).2, (w₁ - w).2, h0, ?_, ?_⟩
      · change IsOrbitTangent he u c (hessianMap hu hu0 hq hc (v₁ - v) - z.re • (v₁ - v) +
          z.im • (w₁ - w)).1
        convert h1 using 2
        rw [map_sub]
        module
      · change IsOrbitTangent he u c (hessianMap hu hu0 hq hc (w₁ - w) - z.re • (w₁ - w) -
          z.im • (v₁ - v)).1
        convert h2 using 2
        rw [map_sub]
        module
    have h6 := toSobolev_eq_zero (k := k + 1) h4
    have h7 := toSobolev_eq_zero (k := k + 1) h5
    rw [map_sub, sub_eq_zero] at h6 h7
    rw [← h6, ← h7]
    refine (max_le_max (norm_toSobolev_le _) (norm_toSobolev_le _)).trans (h3.trans ?_)
    rw [mul_comm 2 C, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hC0

include hu hu0 hq hc in
omit [ConnectedSpace Y] in
/-- Eigenvalues modulo gauge other than zero have genuine eigenvectors. -/
theorem IsEigenvalue.exists_eq {z : ℂ} (hz : IsEigenvalue he u q c z) (hz0 : z ≠ 0) :
    ∃ v w, IsTangent e c v ∧ IsTangent e c w ∧ ¬ (v = 0 ∧ w = 0) ∧
      hessian he u q c v = z.re • v - z.im • w ∧ hessian he u q c w = z.re • w + z.im • v := by
  obtain ⟨v, w, hv, hw, h0, hg, hg'⟩ := hz
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  set g := hessian he u q c v - z.re • v + z.im • w with hgv
  set g' := hessian he u q c w - z.re • w - z.im • v with hgw
  have hN : z.re * z.re + z.im * z.im ≠ 0 := fun h => hz0 (Complex.normSq_eq_zero.1 h)
  set N := z.re * z.re + z.im * z.im with hNz
  set a := N⁻¹ • (z.re • g + z.im • g') with haz
  set b := N⁻¹ • (z.re • g' - z.im • g) with hbz
  have ha : IsOrbitTangent he u c a := (orbitSpace he u c).smul_mem _
    ((orbitSpace he u c).add_mem ((orbitSpace he u c).smul_mem _ hg)
      ((orbitSpace he u c).smul_mem _ hg'))
  have hb : IsOrbitTangent he u c b := (orbitSpace he u c).smul_mem _
    ((orbitSpace he u c).sub_mem ((orbitSpace he u c).smul_mem _ hg')
      ((orbitSpace he u c).smul_mem _ hg))
  have ha' := isTangent_of_isOrbitTangent hc.1 hn ha
  have hb' := isTangent_of_isOrbitTangent hc.1 hn hb
  refine ⟨v + a, w + b, (tangentSpace he hc.1).add_mem hv ha',
    (tangentSpace he hc.1).add_mem hw hb', fun h => h0 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [eq_neg_of_add_eq_zero_left h.1]
    exact (orbitSpace he u c).neg_mem ha
  · rw [eq_neg_of_add_eq_zero_left h.2]
    exact (orbitSpace he u c).neg_mem hb
  · have h1 : z.re • a - z.im • b = g := by
      have h2 : z.re • a - z.im • b = (N⁻¹ * N) • g := by
        rw [haz, hbz, hNz]
        module
      rw [h2, inv_mul_cancel₀ hN, one_smul]
    have h2 : hessian he u q c v = g + z.re • v - z.im • w := by
      rw [hgv]
      module
    rw [hessian_add hu hu0 hq hc.1.1 hv.1 ha'.1, hessian_eq_zero hu hu0 hq hc ha, add_zero, h2,
      ← h1]
    module
  · have h1 : z.re • b + z.im • a = g' := by
      have h2 : z.re • b + z.im • a = (N⁻¹ * N) • g' := by
        rw [haz, hbz, hNz]
        module
      rw [h2, inv_mul_cancel₀ hN, one_smul]
    have h2 : hessian he u q c w = g' + z.re • w + z.im • v := by
      rw [hgw]
      module
    rw [hessian_add hu hu0 hq hc.1.1 hw.1 hb'.1, hessian_eq_zero hu hu0 hq hc hb, add_zero, h2,
      ← h1]
    module

include hu hu0 hq hc in
omit [ConnectedSpace Y] in
/-- **The eigenvalues are real.** -/
theorem IsEigenvalue.im_eq_zero {z : ℂ} (hz : IsEigenvalue he u q c z) : z.im = 0 := by
  by_contra h
  obtain ⟨v, w, hv, hw, h0, h1, h2⟩ := hz.exists_eq hu hu0 hq hc fun h0 => h (by rw [h0]; rfl)
  exact h0 (hc.eq_zero_of_hessian hu hu0 hq hv hw h h1 h2)

include hu hu0 hq hc in
/-- **The tangents of the gauge orbit are closed**: a smooth variation which is zero in a completion
is tangent to the orbit. -/
theorem toSobolev_eq_zero_iff {v : tangentSpace he hc.1} :
    toSobolev he u hc.1 k v = 0 ↔ IsOrbitTangent he u c v.1 := by
  refine ⟨fun h => ?_, toSobolev_eq_zero⟩
  have hI : ¬ IsEigenvalue he u q c Complex.I := fun h =>
    one_ne_zero (Complex.I_im.symm.trans (h.im_eq_zero hu hu0 hq hc))
  obtain ⟨C, -, hC⟩ := exists_hessianMap_eq hu hu0 hq hc hI k
  obtain ⟨x, y, h1, -, h2⟩ := hC v 0
  rw [h, map_zero, norm_zero, add_zero, mul_zero, max_le_iff] at h2
  obtain rfl : x = 0 := Subtype.ext (eq_zero_of_tangentNorm_le he x.2 h2.1)
  obtain rfl : y = 0 := Subtype.ext (eq_zero_of_tangentNorm_le he y.2 h2.2)
  rw [map_zero, smul_zero, smul_zero, sub_zero, add_zero, zero_sub] at h1
  exact neg_neg v.1 ▸ (orbitSpace he u c).neg_mem h1

/-- The *spectrum* of the derivative of the vector field on the quotient by gauge at a critical
point, as an operator from `T_(k+1)` to `T_k`: the complex numbers `z` for which the derivative
minus `z` is not invertible. -/
def sobolevSpectrum (k : ℕ) : Set ℂ :=
  complexSpectrum (sobolevDerivative hu hu0 hq hc k) (sobolevInclusion he u hc.1 k)

/-- **The spectrum consists of the eigenvalues** with smooth eigenvectors.  It does not depend on
the order. -/
theorem mem_sobolevSpectrum_iff {z : ℂ} :
    z ∈ sobolevSpectrum hu hu0 hq hc k ↔ IsEigenvalue he u q c z := by
  refine ⟨not_imp_not.1 (notMem_complexSpectrum hu hu0 hq hc),
    fun ⟨v, w, hv, hw, h0, h1, h2⟩ hb => h0 ?_⟩
  have h3 := hb.1 (((complexSub_toSobolev hu hu0 hq hc z ⟨v, hv⟩ ⟨w, hw⟩).trans
    (Prod.ext (toSobolev_eq_zero h1) (toSobolev_eq_zero h2))).trans (map_zero _).symm)
  exact ⟨(toSobolev_eq_zero_iff hu hu0 hq hc).1 (congrArg Prod.fst h3),
    (toSobolev_eq_zero_iff hu hu0 hq hc).1 (congrArg Prod.snd h3)⟩

/-- **Non-degenerate critical points**: zero is not in the spectrum of the derivative of the vector
field.  For half-integral orders see `RefinedNotions.Monopole.isNondegenerate_iff_halfOrder`. -/
theorem isNondegenerate_iff (k : ℕ) :
    IsNondegenerate he u q c ↔ 0 ∉ sobolevSpectrum hu hu0 hq hc k := by
  rw [mem_sobolevSpectrum_iff]
  refine ⟨fun h ⟨v, w, hv, hw, h0, h1, h2⟩ => h0 ⟨h.2 v hv (by simpa using h1),
    h.2 w hw (by simpa using h2)⟩, fun h => ⟨hc, fun v hv h1 => by_contra fun h0 =>
      h ⟨v, 0, hv, (tangentSpace he hc.1).zero_mem, fun h2 => h0 h2.1, by simpa using h1, ?_⟩⟩⟩
  have h2 : hessian he u q c 0 = 0 := by simpa using hessian_smul (q := q) c 0 0
  rw [h2, Complex.zero_im, zero_smul, smul_zero, sub_zero, sub_zero]
  exact (orbitSpace he u c).zero_mem

end RefinedNotions.Monopole
