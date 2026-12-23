import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Sections
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents

/-!
# Sheets off the cores above the fingers

Below some height the fingers of a frame are products. A sheet that is off all cores above half such
a height is swapped, for a frame of the same measure, so that it meets each core in cross-sections
only.

## Main results

* `Canon.Sutured.Frame.exists_fingerHeight`
* `Canon.Sutured.Frame.exists_sectioned_of_off`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] in
/-- Below some height the fingers of the cores are products. -/
theorem exists_fingerHeight (F : Frame O P) :
    ∃ η > (0 : ℝ), ∀ i x, P.height x ∈ Icc 0 η →
      (0 ≤ F.core i x → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0) ∧
      (F.core i x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x)) := by
  have hh := P.isCompactSide.contMDiff
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  set good : Set N := interior {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0 ∧ ∀ i, F.core i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x)}
  have hedge : ∀ x, P.height x = 0 → x ∈ good := fun x hx => by
    rw [mem_interior_iff_mem_nhds]
    refine (eventually_mfderiv_ne_zero hh (P.isCompactSide.regular x hx)).and
      (eventually_all.2 fun i => ?_)
    by_cases hi : F.core i x = 0
    · exact (eventually_surjective_mfderiv_prod hh (hk i) (F.core_transverse i x hx hi)).mono
        fun y hy _ => hy
    · exact ((hk i).continuous.continuousAt.eventually_ne hi).mono fun y hy h => absurd h hy
  obtain ⟨m, hm, hmK⟩ := (P.isCompact_side.diff isOpen_interior).exists_forall_le' (a := (0 : ℝ))
    hh.continuous.continuousOn fun x hx => (show 0 ≤ P.height x from hx.1).lt_of_ne
      fun h => hx.2 (hedge x h.symm)
  refine ⟨m / 2, half_pos hm, fun i x hx => ?_⟩
  have hgood : x ∈ good := by
    by_contra h
    linarith [hmK x ⟨hx.1, h⟩, hx.2]
  exact ⟨fun _ => (interior_subset hgood).1, (interior_subset hgood).2 i⟩

/-- A sheet off the cores above half a finger height is swapped so that it meets each core only in
cross-sections, for a frame of the same measure. -/
theorem exists_sectioned_of_off (F : Frame O P) {η : ℝ} (hη : 0 < η)
    (hfinger : ∀ i x, P.height x ∈ Icc 0 η →
      (0 ≤ F.core i x → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0) ∧
      (F.core i x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x)))
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hoff : ∀ i x, η / 2 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1) :
    ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ EqOn φ' φ P.edge ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      ∃ F' : Frame O P, F'.measure = F.measure ∧ ∀ i, F'.IsSectioned φ' i := by
  obtain ⟨φ', hφ', hedge, hclass, hm', ⟨e⟩, F', hF', hc, hsec⟩ :=
    F.exists_sections hη (fun i x hx => (hfinger i x hx).2) (fun i x hx => (hfinger i x hx).1)
      hφ hoff
  refine ⟨φ', hφ', hm' hm, hedge, hclass, fun x hx => ⟨fun f => ?_⟩,
    (eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv).le, F', hF',
    fun i => ⟨η, hη, (hsec i).2⟩⟩
  obtain ⟨z, hz, hz0⟩ := hm' hm x hx
  exact hφ'.height_ne_zero_of_sphere hz f hz0

end Canon.Sutured.Frame

end
