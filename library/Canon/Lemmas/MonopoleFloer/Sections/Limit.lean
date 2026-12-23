/-
Sections of the line bundle of a basepoint are continuous.
-/
import Canon.Lemmas.MonopoleFloer.Push.PointLimits
import Canon.Lemmas.MonopoleFloer.Sections.Order

/-!
# Limits of zeros of sections

If points of the blow-up converge in all Sobolev norms and a parameter converges, then so do the
values of a section which depends smoothly on the parameter.  So a limit of zeros of the sections of
data with hills is a zero of the section of the datum.

## Main results

* `MonopoleFloer.IsSectionFamily.tendsto`: sections are continuous.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eq_zero_of_tendsToPair`: limits of zeros.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : Y} {S : F → BlownUp Y → ℂ}

/-- **Sections are continuous**, also in a parameter on which they depend smoothly. -/
theorem IsSectionFamily.tendsto {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) (hS : IsSectionFamily he u p S) {κ : ℕ → F} {κ₀ : F}
    (hκ : Tendsto κ atTop (𝓝 κ₀)) {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}
    (hc : ∀ i, IsConfiguration e (c i)) (hc₀ : IsConfiguration e c₀) (h : TendsToPair e c c₀) :
    Tendsto (fun i => S (κ i) (c i)) atTop (𝓝 (S κ₀ c₀)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have h1 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : pairPoint e.toFun (extendedSection.symm
      ⇑(FurtherProofs.MonopoleKnot.pairSection e.isFrame hc.isSmoothField_toPair)).2 = c :=
    (congrArg (fun x => pairPoint e.toFun x.2) (extendedSection.symm_apply_apply _)).trans
      (pairPoint_toPair hc)
  have h2 := hS.tendsto_embed hu hu0 (hT := hT)
    (v₀ := FurtherProofs.MonopoleKnot.pairSection e.isFrame hc₀.isSmoothField_toPair) ?_ hκ
    (v := fun i => FurtherProofs.MonopoleKnot.pairSection e.isFrame (hc i).isSmoothField_toPair)
    fun m => ?_
  · rwa [h1 hc₀, funext fun i => congrArg (S (κ i)) (h1 (hc i))] at h2
  · intro h3
    have h4 : (1 + c₀.radius) • c₀.spinor = 0 :=
      (congrArg (fun x => x.2.2) (extendedSection.symm_apply_apply (0, c₀.toPair))).symm.trans h3
    have h5 : c₀.spinor = 0 := (smul_eq_zero.1 h4).resolve_left (by linarith [hc₀.2.1])
    have h6 := hc₀.2.2
    simp [h5] at h6
  · exact h.tendsto_embed (isJetScale_freeOperator hu hu0 hn hT) hc hc₀ m

end MonopoleFloer

/-- A **limit of zeros** of the sections of data with hills is a zero of the section of the
datum. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.Push.eq_zero_of_tendsToPair {D : SliceDatum}
    {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (P : D.Push p σ k) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {c : ℕ → BlownUp D.Slice} {c₀ : BlownUp D.Slice}
    (hc : ∀ i, IsConfiguration D.frame (c i)) (hc₀ : IsConfiguration D.frame c₀)
    (h : TendsToPair D.frame c c₀) (h0 : ∀ i, (P.cut (φ i)).1 (c i) = 0) : σ c₀ = 0 := by
  have h1 := P.isSectionFamily.tendsto D.contMDiff_field D.field_ne_zero
    (P.tendsto_parameter.comp hφ.tendsto_atTop) hc hc₀ h
  rw [P.sections_zero] at h1
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun i => (h0 i).symm)
