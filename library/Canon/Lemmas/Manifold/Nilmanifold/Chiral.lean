import Canon.Lemmas.Manifold.Nilmanifold.Basic
import Canon.Lemmas.Manifold.Nilmanifold.Degree
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Topology.Homotopy.Lifting

/-!
# The Heisenberg nilmanifold is chiral

A smooth map of the Heisenberg nilmanifold to itself is covered by a smooth map of `ℝ³`, and the
integral of the Jacobian determinant of the latter over the unit cube is a square.  So the Jacobian
determinant is not negative everywhere, and the map does not reverse orientation.

## Main results

* `Manifold.Nilmanifold.exists_lift`: the covering map of `ℝ³`.
* `Manifold.Nilmanifold.not_reverses`: no smooth map of the nilmanifold to itself reverses
  orientation.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Nilmanifold

/-- Euclidean space of dimension three. -/
private abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- Every smooth map of the nilmanifold to itself is covered by a smooth map of `ℝ³`, which carries
the translations by elements of the lattice to translations by elements of the lattice. -/
theorem exists_lift {φ : Nilmanifold → Nilmanifold} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) :
    ∃ Φ : V → V, ContDiff ℝ ∞ Φ ∧ (∀ p, proj (Φ p) = φ (proj p)) ∧
      ∀ g : Lattice, ∃ h : Lattice, ∀ p, Φ (g • p) = h • Φ p := by
  have hproj : Continuous proj := isCoveringMap_proj.continuous
  obtain ⟨q, hq⟩ := surjective_proj (φ (proj 0))
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := isCoveringMap_proj.existsUnique_continuousMap_lifts
    ⟨φ ∘ proj, hφ.continuous.comp hproj⟩ 0 q hq
  have hΦ' : ∀ p, proj (Φ p) = φ (proj p) := congrFun hΦ
  refine ⟨Φ, ?_, hΦ', fun g => ?_⟩
  · refine contMDiff_iff_contDiff.1 fun p => ?_
    have hp := isLocalDiffeomorph_proj (Φ p)
    have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (proj ∘ Φ) p := by
      rw [hΦ]
      exact (hφ.comp isLocalDiffeomorph_proj.contMDiff) p
    refine (ContMDiffAt.comp (g := hp.localInverse) p hp.localInverse_contMDiffAt
      h).congr_of_eventuallyEq ?_
    filter_upwards [Φ.continuous.continuousAt.eventually hp.localInverse_eventuallyEq_left]
      with z hz using hz.symm
  · have h0 : proj (Φ (g • 0)) = proj (Φ 0) := by rw [hΦ', hΦ', proj_smul]
    obtain ⟨h, hh⟩ := proj_eq_proj_iff.1 h0
    refine ⟨h, congrFun (isCoveringMap_proj.eq_of_comp_eq
      (Φ.continuous.comp (continuous_const_smul g)) (Φ.continuous.const_smul h)
      (funext fun p => ?_) 0 hh.symm)⟩
    change proj (Φ (g • p)) = proj (h • Φ p)
    rw [hΦ', proj_smul, proj_smul, hΦ']

/-- **The Heisenberg nilmanifold is chiral**: no smooth map of it to itself reverses orientation. -/
theorem not_reverses {φ : Nilmanifold → Nilmanifold} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) :
    ¬ orientation.Reverses orientation φ := by
  intro hrev
  obtain ⟨Φ, hΦ, hφΦ, hlat⟩ := exists_lift hφ
  have hdet : ∀ p, (fderiv ℝ Φ p).det < 0 := by
    intro p
    have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ proj := isLocalDiffeomorph_proj.contMDiff
    have h1 : (Orientation.euclidean 3).PreservesAt (-orientation) (proj ∘ Φ) p := by
      rw [show proj ∘ Φ = φ ∘ proj from funext hφΦ]
      exact (hrev (proj p)).comp (preserves_proj p) ((hφ _).mdifferentiableAt (by simp))
        ((hπ _).mdifferentiableAt (by simp))
    have h2 : (Orientation.euclidean 3).PreservesAt (-Orientation.euclidean 3) Φ p :=
      (Orientation.PreservesAt.neg_neg (preserves_proj (Φ p))).of_comp_left h1
        ((hπ _).mdifferentiableAt (by simp)) ((hΦ.contMDiff p).mdifferentiableAt (by simp))
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) ?_
    · exact (Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 h).not_neg h2
    · obtain ⟨A, hA, -⟩ := h2
      let B : V ≃ₗ[ℝ] V := A
      have hB : (B : V →ₗ[ℝ] V) = (fderiv ℝ Φ p : V →ₗ[ℝ] V) :=
        LinearMap.ext fun v => (hA v).trans (by rw [mfderiv_eq_fderiv]; rfl)
      rw [ContinuousLinearMap.det, ← hB]
      exact (LinearEquiv.isUnit_det' B).ne_zero
  obtain ⟨h₁, hh₁⟩ := hlat ⟨1, 0, 0⟩
  obtain ⟨h₂, hh₂⟩ := hlat ⟨0, 1, 0⟩
  have key := cubeIntegral_det hΦ (a₁ := h₁.fst) (b₁ := h₁.snd) (c₁ := h₁.thd) (a₂ := h₂.fst)
    (b₂ := h₂.snd) (c₂ := h₂.thd) (fun p => by simpa [Lattice.smul_eq] using hh₁ p)
    (fun p => by simpa [Lattice.smul_eq] using hh₂ p)
  have hcont : Continuous fun p => (fderiv ℝ Φ p).det :=
    ContinuousLinearMap.continuous_det.comp (hΦ.continuous_fderiv (by simp))
  have hpos := cubeIntegral_pos hcont.neg fun p => neg_pos.2 (hdet p)
  have hadd := cubeIntegral_add hcont hcont.neg
  simp only [Pi.neg_apply, add_neg_cancel, cubeIntegral_const] at hadd
  nlinarith [sq_nonneg ((h₁.fst : ℝ) * h₂.snd - h₂.fst * h₁.snd)]

end Manifold.Nilmanifold
