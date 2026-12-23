/-
The connection for which a unit section solves the Dirac equation.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.LargeField.TruncatedSeries

/-!
# The vacuum of a section

Let `v` be a unit field without divergence. For every spinor `φ` of length one with `v φ = φ n`
there is a connection for which `φ` solves the Dirac equation.

## Main definition

* `SeibergWitten.LargeField.diracForm`: the form that corrects a given connection.

## Main results

* `SeibergWitten.LargeField.codifferential_spinorVector`: the divergence of the vector of a spinor.
* `SeibergWitten.LargeField.isVacuum_add`: the corrected connection.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Quaternion Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- The Dirac operator and the covariant derivatives. -/
theorem dirac_eq_sum_covariantPath (x : MonopoleFloer.Field Y) (y : Y) :
    dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) = ∑ k : Fin 3,
      imQ (Pi.single k 1) * covariantPath he u (fun _ => x.1) (some k) (fun _ => x.2) 0 y := by
  simp only [covariantPath_some]
  rfl

include hdir hn in
/-- **The divergence of the vector of a spinor.** -/
theorem codifferential_spinorVector {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y) :
    FrameHodge.codifferential he (fun i y => spinorVector (direction he u y) (x.2 y) i) y =
      2 * ⟪dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) *
        imQ (direction he u y), x.2 y⟫ := by
  have hφ : IsSmoothFunctionFamily fun (_ : ℝ) => x.2 := isSmoothFunctionFamily_const hx.2
  have hφN : IsSmoothFunctionFamily fun (_ : ℝ) y => x.2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  set P : Fin 3 → ℍ[ℝ] := fun k => covariantPath he u (fun _ => x.1) (some k) (fun _ => x.2) 0 y *
    imQ (direction he u y) * star (x.2 y)
  have h1 (k : Fin 3) : unitDeriv he (some k)
      (fun y => imQ (spinorVector (direction he u y) (x.2 y))) y = P k - star (P k) := by
    simp only [imQ_spinorVector]
    rw [unitDeriv_mul_star (a := fun _ => x.1) hφN hφ hdir hn (t := 0),
      covariantPath_mul_direction hdir hn _ hφ, sub_eq_add_neg]
    congr 1
    simp only [P, star_mul, star_star, star_imQ]
    noncomm_ring
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => spinorVector (direction he u y) (x.2 y) :=
    (contMDiff_pi_space.2 fun k => (isSmoothFunctionFamily_spinorVector hdir hφ k).contMDiff 0)
  have h2 := congrArg QuaternionAlgebra.re (sum_units_mul_unitDeriv_imQ (he := he) hs y)
  have h3 (c : ℝ) (w : Fin 3 → ℝ) : ((c : ℍ[ℝ]) + imQ w).re = c := by simp [imQ_re]
  have h4 (k : Fin 3) : (imQ (Pi.single k 1) * (P k - star (P k))).re =
      2 * (imQ (Pi.single k 1) * P k).re := by
    have h5 : (imQ (Pi.single k (1 : ℝ))).re = 0 := imQ_re _
    simp only [Quaternion.re_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, h5]
    ring
  have h5 : dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) *
      imQ (direction he u y) * star (x.2 y) = ∑ k : Fin 3, imQ (Pi.single k 1) * P k := by
    simp only [dirac_eq_sum_covariantPath, P, Finset.sum_mul, mul_assoc]
  rw [h3] at h2
  rw [← h2, Quaternion.inner_def, h5]
  simp only [h1, Fin.sum_univ_three, Quaternion.re_add, h4]
  ring

/-- A quaternion less its component along `q`. -/
theorem imQ_inner_mul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (d : ℍ[ℝ]) :
    imQ (fun k => ⟪d, imQ (Pi.single k 1) * q⟫) * q = d - ⟪d, q⟫ • q := by
  have h1 : imQ (fun k => ⟪d, imQ (Pi.single k 1) * q⟫) = d * star q - (⟪d, q⟫ : ℝ) := by
    ext <;> simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub] <;>
      simp <;> ring
  have h2 : star q * q = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, mul_one,
      Quaternion.coe_one]
  rw [h1, sub_mul, mul_assoc, h2, mul_one, Quaternion.coe_mul_eq_smul]

/-- The form that corrects the connection of a unit section. -/
def diracForm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (x : MonopoleFloer.Field Y) (y : Y) (k : Fin 3) : ℝ :=
  2 * ⟪dirac he u y (x.1 y) (x.2 y) fun i => frameDeriv e i x.2 y,
    imQ (Pi.single k 1) * x.2 y * imQ (direction he u y)⟫

include hdir in
theorem contMDiff_diracForm {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (diracForm he u x) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun y => dirac he u y (x.1 y) (x.2 y) fun i => frameDeriv e i x.2 y := by
    simp only [dirac_eq_sum_covariantPath]
    exact ContMDiff.sum fun k _ => (ContinuousLinearMap.mul ℝ ℍ[ℝ]
      (imQ (Pi.single k 1))).contMDiff.comp ((isSmoothFunctionFamily_covariantPath hdir
        (isSmoothFunctionFamily_const (P := ℝ) hx.1) (some k)
          (isSmoothFunctionFamily_const hx.2)).contMDiff 0)
  refine contMDiff_pi_space.2 fun k => ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp
    (contMDiff_bilin (innerSL ℝ) h1 (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single k 1))).contMDiff.comp hx.2)
        (imQCLM.contMDiff.comp hdir)))

theorem diracForm_eventuallyEq {x x' : MonopoleFloer.Field Y} {y : Y} (h1 : x'.1 =ᶠ[𝓝 y] x.1)
    (h2 : x'.2 =ᶠ[𝓝 y] x.2) : diracForm he u x' =ᶠ[𝓝 y] diracForm he u x := by
  filter_upwards [h1.eventuallyEq_nhds, h2.eventuallyEq_nhds] with z h3 h4
  funext k
  simp only [diracForm, h3.eq_of_nhds, h4.eq_of_nhds, frameDeriv_eq_of_eventuallyEq h4]

variable [CompactSpace Y] [T2Space Y]

/-- A field that is smooth near a point is smooth there after a change far away. -/
theorem exists_isSmoothField_eventuallyEq {U : Set Y} (hU : IsOpen U) {x : MonopoleFloer.Field Y}
    (hx : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 U) (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x.2 U)
    {y : Y} (hy : y ∈ U) : ∃ x' : MonopoleFloer.Field Y, IsSmoothField x' ∧ x'.1 =ᶠ[𝓝 y] x.1 ∧
      x'.2 =ᶠ[𝓝 y] x.2 := by
  obtain ⟨a, ha, ha'⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (f := x.1) (x := y) (by
    filter_upwards [hU.mem_nhds hy] with z hz using hx.contMDiffAt (hU.mem_nhds hz))
  obtain ⟨φ, hφ, hφ'⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (f := x.2) (x := y) (by
    filter_upwards [hU.mem_nhds hy] with z hz using hφ.contMDiffAt (hU.mem_nhds hz))
  exact ⟨(a, φ), ⟨ha, hφ⟩, ha', hφ'⟩

include hdir hn in
/-- **The vacuum of a section.** For every unit section `φ` with `v φ = φ n` some connection solves
the Dirac equation, as `v` has no divergence. -/
theorem isVacuum_add
    (hdiv : ∀ y, ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0)
    {U : Set Y} (hU : IsOpen U) {x : MonopoleFloer.Field Y}
    (hx : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 U) (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x.2 U)
    (h1 : ∀ y ∈ U, ‖x.2 y‖ = 1) (h2 : ∀ y ∈ U, imQ (v y) * x.2 y = x.2 y * imQ (direction he u y)) :
    IsVacuum he u v Uᶜ (fun y k => x.1 y k + diracForm he u x y k, x.2) := by
  refine ⟨?_, by rwa [compl_compl], fun y hy => h1 y (notMem_compl_iff.1 hy),
    fun y hy => h2 y (notMem_compl_iff.1 hy), fun y hy => ?_⟩
  · rw [compl_compl]
    intro y hy
    obtain ⟨x', hx', h3, h4⟩ := exists_isSmoothField_eventuallyEq hU hx hφ hy
    refine ((hx'.1.add (contMDiff_diracForm (he := he)
      hdir hx')).contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [h3, diracForm_eventuallyEq (he := he) (u := u) h3 h4] with z h5 h6
    funext k
    simp [h5, h6]
  · have hy := notMem_compl_iff.1 hy
    obtain ⟨x', hx', h3, h4⟩ := exists_isSmoothField_eventuallyEq hU hx hφ hy
    set N := imQ (direction he u y)
    set D := dirac he u y (x.1 y) (x.2 y) fun i => frameDeriv e i x.2 y
    have h5 : ⟪D, x.2 y * N⟫ = 0 := by
      have h6 := codifferential_spinorVector (he := he) hdir hn hx' y
      have h7 : ∀ᶠ z in 𝓝 y, spinorVector (direction he u z) (x'.2 z) = v z := by
        filter_upwards [h4, hU.mem_nhds hy] with z h8 hz
        refine (coe_add_imQ_inj (c := 0) (d := 0) ?_).2
        have h9 : x.2 z * star (x.2 z) = 1 := by
          rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1 z hz, mul_one,
            Quaternion.coe_one]
        rw [h8, imQ_spinorVector, ← h2 z hz, mul_assoc, h9, mul_one]
      have h8 : FrameHodge.codifferential he
          (fun i y => spinorVector (direction he u y) (x'.2 y) i) y = 0 := by
        have h9 (i : Fin 3) : frameDeriv e i (fun y => spinorVector (direction he u y) (x'.2 y) i)
            y = frameDeriv e i (fun y => v y i) y :=
          frameDeriv_eq_of_eventuallyEq (h7.mono fun z hz => congrFun hz i) i
        rw [FrameHodge.codifferential]
        simp only [h9, h7.self_of_nhds, hdiv, neg_zero]
      rw [h8, h3.eq_of_nhds, h4.eq_of_nhds, inner_mul_imQ] at h6
      simp only [frameDeriv_eq_of_eventuallyEq h4] at h6
      linarith
    have h6 : imQ (diracForm he u x y) = (2 : ℝ) • imQ fun k => ⟪D, imQ (Pi.single k 1) *
        (x.2 y * N)⟫ := by
      simp only [← mul_assoc]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, diracForm, D, N]
    change dirac he u y (x.1 y + diracForm he u x y) (x.2 y) _ = 0
    rw [dirac_add_form, h6, mul_assoc, smul_mul_assoc, smul_smul, imQ_inner_mul, h5]
    · norm_num
      exact sub_self D
    · rw [norm_mul, h1 y hy, norm_imQ (hn y), one_mul]

end SeibergWitten.LargeField
