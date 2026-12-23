/-
A potential for which the sphere of Hermitian matrices is no Lagrangian.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Phase
import Canon.Lemmas.SymplecticKhovanov.Potential.EntryForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A potential without symmetry

The square of the modulus on the complex line, changed a little near one point, is still a potential
for the slice of one arc.  If the point is not real, then the form of this potential does not vanish
on the sphere of Hermitian matrices in a fibre.

## Main results

* `SymplecticKhovanov.exists_isSlicePotential_laplacian_ne`
* `SymplecticKhovanov.exists_kahlerForm_realSphere_ne_zero`
-/

open EmbeddedKahler KhovanovStudies.SymplecticKhovanov KahlerPotential Set Topology
open scoped ComplexConjugate ContDiff Laplacian

noncomputable section

namespace SymplecticKhovanov

/-- The Laplacian of the square of the distance to a point. -/
theorem laplacian_norm_sub_sq (c z : ℂ) : Δ (fun z : ℂ => ‖z - c‖ ^ 2) z = 4 := by
  have h1 : ContDiff ℝ 2 fun z : ℂ => z - c := contDiff_id.sub contDiff_const
  have h2 := levi_eq_laplacian (h1.norm_sq ℝ) z 1
  have h3 := SeidelSmith.levi_comp (Φ := fun z : ℂ => ‖z‖ ^ 2) (contDiff_norm_sq ℝ) h1
    (differentiable_id.sub_const c) (y := z) (v := 1)
  rw [h3, SeidelSmith.levi_norm_sq] at h2
  simpa using h2.symm

/-- The Laplacian of a function of compact support is bounded. -/
theorem exists_abs_laplacian_le {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    ∃ M, ∀ z, |Δ η z| ≤ M := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ η)) := h1.continuous_fderiv (by simp)
  have h3 : Continuous fun z => SeidelSmith.levi η z 1 :=
    ((h2.clm_apply continuous_const).clm_apply continuous_const).add
      ((h2.clm_apply continuous_const).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := hs.isCompact.exists_bound_of_continuousOn h3.continuousOn
  refine ⟨max M 0, fun z => ?_⟩
  have h4 := levi_eq_laplacian hη z 1
  rw [norm_one, one_pow, one_mul] at h4
  rw [← h4]
  by_cases hz : z ∈ tsupport η
  · exact (hM z hz).trans (le_max_left _ _)
  · rw [SeidelSmith.levi_congr (notMem_tsupport_iff_eventuallyEq.1 hz)]
    simp [SeidelSmith.levi]

/-- Some potential for one block has different Laplacians at a point and its conjugate. -/
theorem exists_isSlicePotential_laplacian_ne {c : ℂ} (hc : conj c ≠ c) :
    ∃ φ, IsSlicePotential 1 2 φ ∧ Δ (φ 0) (conj c) < Δ (φ 0) c := by
  have hd : 0 < ‖conj c - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  let b : ContDiffBump c := ⟨‖conj c - c‖ / 4, ‖conj c - c‖ / 2, by positivity, by linarith⟩
  obtain ⟨η, hη, hs, h1, h2⟩ : ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      Δ η (conj c) = 0 ∧ Δ η c = 4 := by
    refine ⟨fun z => b z * ‖z - c‖ ^ 2, b.contDiff.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ),
      b.hasCompactSupport.mul_right, ?_, ?_⟩
    · have h1 : conj c ∉ tsupport b := by
        rw [b.tsupport_eq, Metric.mem_closedBall, dist_eq_norm]
        exact not_le.2 (half_lt_self hd)
      refine (InnerProductSpace.laplacian_congr_nhds (f₂ := fun _ => (0 : ℝ))
        ((notMem_tsupport_iff_eventuallyEq.1 h1).mono fun z hz => ?_)).self_of_nhds.trans ?_
      · simp [hz]
      · exact congrFun InnerProductSpace.laplacian_const _
    · refine (InnerProductSpace.laplacian_congr_nhds (f₂ := fun z => ‖z - c‖ ^ 2)
        (b.eventuallyEq_one.mono fun z hz => ?_)).self_of_nhds.trans (laplacian_norm_sub_sq c c)
      simp [hz]
  have hη2 := contDiff_infty.1 hη 2
  obtain ⟨M, hM⟩ := exists_abs_laplacian_le hη2 hs
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hL : ∀ z, Δ (fun z => ‖z‖ ^ 2 + (M + 1)⁻¹ * η z) z = 4 + (M + 1)⁻¹ * Δ η z := fun z => by
    have hc : ContDiff ℝ 2 fun z => (M + 1)⁻¹ * η z := contDiff_const.mul hη2
    have h3 := levi_eq_laplacian ((contDiff_norm_sq ℝ).add hc) z 1
    rw [SeidelSmith.levi_add (contDiff_norm_sq ℝ) hc,
      SeidelSmith.levi_const_mul hη2, SeidelSmith.levi_norm_sq, levi_eq_laplacian hη2] at h3
    simpa using h3.symm
  refine ⟨fun _ z => ‖z‖ ^ 2 + (M + 1)⁻¹ * η z, ⟨by norm_num, fun _ _ =>
    (contDiff_norm_sq ℝ).add (contDiff_const.mul hη), fun i hi => ?_, fun _ _ z => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := by omega
    have h3 := hs.mul_left (f := fun _ => (M + 1)⁻¹)
    simpa [Pi.mul_def] using h3
  · rw [hL]
    have h3 := (abs_le.1 (hM z)).1
    have h4 : (M + 1)⁻¹ * (M + 1) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [inv_pos.2 (show 0 < M + 1 by positivity)]
  · beta_reduce
    rw [hL, hL, h1, h2]
    have : 0 < (M + 1)⁻¹ := by positivity
    linarith

/-- **A potential without symmetry**: its form does not vanish on the sphere of the Hermitian
matrices with the eigenvalues `-1 / 2` and `1 / 2`. -/
theorem exists_kahlerForm_realSphere_ne_zero : ∃ φ, IsSlicePotential 1 2 φ ∧
    ∃ y ∈ realSphere (E := Slice 1) adjointMap (1 / 2),
      ∃ v ∈ tangent (realSphere (E := Slice 1) adjointMap (1 / 2)) y,
        ∃ w ∈ tangent (realSphere (E := Slice 1) adjointMap (1 / 2)) y,
          kahlerForm (slicePotential 1 φ) y v w ≠ 0 := by
  -- the Hermitian matrix with the diagonal entry `a` and the entry `b` above the diagonal
  let m (a : ℝ) (b : ℂ) : Slice 1 := ⟨WithLp.toLp 2 fun p => !![(a : ℂ), b; conj b, -a] p.2.1 p.2.2,
    fun i _ => by simp⟩
  have hm : ∀ a b, adjointMap (m a b) = m a b := fun a b => by
    ext ⟨i, k, l⟩
    fin_cases k <;> fin_cases l <;> simp [m]
  obtain ⟨φ, hφ, h⟩ := exists_isSlicePotential_laplacian_ne (c := ⟨0, 3 / 10⟩) fun h => by
    norm_num [Complex.ext_iff] at h
  have hy : m (2 / 5) ⟨0, 3 / 10⟩ ∈ realSphere (E := Slice 1) adjointMap (1 / 2) := by
    refine ⟨hm _ _, ?_⟩
    rw [quad_adjointMap]
    norm_num [m, Complex.ext_iff, sq]
  have ht : ∀ a b, a * (2 / 5) + b.im * (3 / 10) = 0 →
      m a b ∈ tangent (realSphere (E := Slice 1) adjointMap (1 / 2)) (m (2 / 5) ⟨0, 3 / 10⟩) :=
      fun a b hab => by
    rw [tangent_realSphere (by norm_num) hy]
    refine ⟨hm a b, ?_⟩
    have h25 : ((2 : ℂ) / 5).re = 2 / 5 ∧ ((2 : ℂ) / 5).im = 0 := by norm_num
    simp [m, PiLp.inner_apply, Fintype.sum_prod_type, Complex.ext_iff, map_ofNat, h25]
    linarith
  refine ⟨φ, hφ, _, hy, m 0 1, ht _ _ (by simp), m (-3 / 10) ⟨0, 2 / 5⟩, ht _ _ (by norm_num), ?_⟩
  rw [kahlerForm_slicePotential fun i hi => contDiff_infty.1 (hφ.contDiff i hi) 2]
  intro h0
  simp [m, Fintype.sum_prod_type] at h0
  linarith

end SymplecticKhovanov

end
