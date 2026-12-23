/-
The kernel of the linearised equation with gauge fixing between neighbouring eigenvectors.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.LineSolutions
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart

/-!
# Solutions with gauge fixing between neighbouring eigenvectors

The trajectories of the blow-up between the eigenvectors of two neighbouring eigenvalues of the
Dirac operator of a connection are a plane without its origin.  If the eigenvalue at the start is
positive, the solutions of the linearised equation with gauge fixing along these trajectories are
tangent to the boundary, so up to gauge they are tangent vectors of this plane.

## Main results

* `MonopoleFloer.exists_toTangent_eq_lineVariation`: **the solutions** with gauge fixing.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {φ ψ : Y → ℍ[ℝ]} [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {q : Field Y → Field Y} {A : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q}
  (hac : a.IsRepresentedBy he u q ⟨A, 0, φ⟩) (hbc : b.IsRepresentedBy he u q ⟨A, 0, ψ⟩)
  (h0 : 0 < rate he u q ⟨A, 0, φ⟩)
  (hlt : rate he u q ⟨A, 0, ψ⟩ < rate he u q ⟨A, 0, φ⟩)
  (hgap : ∀ c, IsCriticalPoint he u q c → c.radius = 0 → c.form = A →
    rate he u q c ≤ rate he u q ⟨A, 0, ψ⟩ ∨ rate he u q ⟨A, 0, φ⟩ ≤ rate he u q c) {δ : ℝ}
  (hδ : rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩ = δ)

include hu hu0 hq ha hac hbc h0 hlt hgap hδ

/-- **The kernel of the linearised equation** with gauge fixing along the trajectories between
neighbouring eigenvectors with positive rates: its members hold, up to gauge directions, derivatives
with respect to the parameter. -/
theorem exists_toTangent_eq_lineVariation {z : ℂ} (hz : z ≠ 0) {w : ExtendedPath Y}
    (hw : w ∈ weightedPaths Y)
    (h : pathOperator he u q (linePath he u A φ ψ δ z) (fun _ => 0) w = 0) :
    ∃ (v : ℂ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (v = 0 → w = 0) ∧
      toTangent e (linePath he u A φ ψ δ z 0) (w 0).2 = lineVariation he u φ ψ δ z v 0 +
        gaugeDirection (e := e) he u (linePath he u A φ ψ δ z 0) f := by
  subst hδ
  have hγ := isTrajectory_linePath hu hu0 hq hac.1 hbc.1 hlt hac hbc hz
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  obtain ⟨F, hF, hF', hd, hl⟩ := exists_isDecaying_of_pathOperator hu hu0 hq hγ (ha.1 _ hc.1)
    (ha.1 _ hc'.1) h₀ h₁ hw h
  have hr (t : ℝ) := toTangent_radial_eq_zero hu hu0 hq hγ (fun _ => rfl) ha.1
    (fun ⟨⟨d, hd, _, h1⟩, _⟩ => h1.not_gt ((hac.rate_eq hu hu0 hq hd).2 ▸ h0)) hw h t
  obtain ⟨v, f, hf, hv⟩ := exists_eq_lineVariation hu hu0 hq ha hac hbc hlt hgap hz
    (fun t => (congrArg (· + (0 : ℝ)) (hr t)).trans (add_zero 0)) hd hl
  have hFt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F t) :=
    FarTopology.InstantonClosed.contMDiff_slice hF t
  have key (t : ℝ) := eq_sub_of_add_eq (hv t)
  refine ⟨v, f - F 0, hf.sub (hFt 0), fun hv0 => ?_, ?_⟩
  · refine eq_zero_of_pathOperator_of_gaugeDirection hu hu0 hq hγ (ha.1 _ hc.1) (ha.1 _ hc'.1) h₀ h₁
      hw h (F := fun t => F t - f) (hF.sub (hf.comp contMDiff_snd)) (fun t y => ?_) fun t => ?_
    · exact (hF' t y).trans (deriv_sub_const _).symm
    · have h1 : unitDeriv (Real.exp ((rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) * t) • z)
          (Real.exp ((rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) * t) • 0) = 0 := by
        simp [unitDeriv]
      rw [gaugeDirection_sub _ (hFt t) hf, ← add_sub_assoc, hv t, add_sub_cancel_right, hv0,
        lineVariation, h1, map_zero]
      rfl
  · rw [key, gaugeDirection_sub _ hf (hFt 0), add_sub_assoc]

end MonopoleFloer
