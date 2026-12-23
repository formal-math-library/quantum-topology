/-
The levels of monopoles near generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentLevels

/-!
# The levels of monopoles near generators

We perturb the monopole equations by a large multiple of the field of a variant of the plug. The
level of a monopole near a generator of the Floer complex is nearly the action of the generator, if
the curvature has a bounded integral.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.eventually_abs_level_sub_le`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε δ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o}

omit [T2Space M] [ConnectedSpace M] in
/-- The energy of a pair is bounded if its curvature has a bounded integral. -/
private theorem exists_energy_le {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {l : M → Fin 3 → ℝ}
    (hl : Continuous l) {W : M → Fin 3 → ℝ} (hW : Integrable W (frameVolume e)) (C : ℝ) :
    ∃ C', ∀ x : MonopoleFloer.Field M, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 →
      ∫ y, ‖starCurvature he u x.1 y‖ ∂frameVolume e ≤ C → VortexLine.energy he u l W x ≤ C' := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨(4 * π)⁻¹ * (3 * |K| * (∫ y, ‖W y‖ ∂frameVolume e + C)), fun x hx hC => ?_⟩
  have h1 : Integrable (starCurvature he u x.1) (frameVolume e) := .of_eval fun k =>
    integrable_frameVolume he (continuous_starCurvature hu hx k)
  refine mul_le_mul_of_nonneg_left ((integral_mono (integrable_dotProduct hl (hW.sub h1))
    ((hW.norm.add h1.norm).const_mul (3 * |K|)) fun y => ?_).trans ?_) (by positivity)
  · refine (le_abs_self _).trans ((LargeField.abs_dotProduct_le _ _).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (by linarith [hK y trivial, le_abs_self K]) (norm_sub_le _ _) (norm_nonneg _)
      (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_add hW.norm h1.norm).trans_le
      (add_le_add_right hC _)) (by positivity)

/-- **The level of a monopole near a generator** is near its action, if the curvature has a bounded
integral. -/
theorem PlugField.IsVariant.eventually_abs_level_sub_le (hv : F.IsVariant A G E μ)
    (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε) {Q : DataPath M} (hQ : ∀ r, Q.frame r = G.frame)
    (hd : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1) {β : ℝ} (hβ : G.IsZeroEnergy Q.direction β)
    (C : ℝ) (hδ : 0 < δ) : ∀ᶠ r in atTop, let B := Q.opposite.datum r
      ∀ h : IsTame B.isLocalFrameOn B.field fun _ => (r • G.field, 0), ∀ x,
        FurtherProofs.MonopoleKnot.IsMonopole B.isLocalFrameOn B.field
          (fun _ => (r • G.field, 0)) x →
        ∫ y, ‖starCurvature B.isLocalFrameOn B.field x.1 y‖ ∂frameVolume B.frame ≤ C →
        ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ,
          F.HasLabel Q.direction ε y k (-x.1, (√r)⁻¹ • x.2) → ∀ m, B.HasDegree x m →
            |(π * r)⁻¹ * (B.perturb h).value x m + β - (F.action y + k)| ≤ g * μ + δ := by
  borelize M
  have hG := hv.hasMildZeros.isMildSegment.toIsMildPath
  have hn := Q.contMDiff_direction
  have hdir := ExactField.direction_eq (G := G) hd
  obtain ⟨W, τ, hW, hWi, -⟩ := id hβ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨C', hC'⟩ := exists_energy_le (he := G.isFrame) (u := fun y => G.vector (Q.direction y) y)
    (hdir.symm ▸ hn) (ContMDiff.continuous G.contMDiff_form) hWi C
  obtain ⟨R, hR⟩ := PlugField.exists_abs_energy_sub_le_of_hasLabel hD hG (fun _ _ => hv) hn hd
    (fun _ => hW) hε (half_pos hδ) C'
  filter_upwards [hG.exists_abs_level_sub_le hn hd (fun _ => hW) (fun _ _ => hβ) C' (half_pos hδ),
    eventually_ge_atTop R, eventually_gt_atTop 0] with r h1 hr hr0 B h x hx hC y hy k hL m hm
  have hf : Q.opposite.frame r = fun k x => -G.frame k x :=
    congrArg (fun f k x => -f k x) (hQ r)
  have hK : starCurvature B.isLocalFrameOn B.field x.1 =
      starCurvature G.isFrame (fun y => G.vector (Q.direction y) y) (-x.1) :=
    ((ExactField.areOpposite_smul hf Q.direction r).starCurvature (Q.opposite.isLocalFrameOn r)
      G.isFrame x.1).symm
  have hV : frameVolume B.frame = frameVolume G.frame := ExactField.frameVolume_opposite hf
  rw [hK, hV] at hC
  have h2 := hC' (-x.1, (√r)⁻¹ • x.2) hx.smooth.1.neg hC
  have h3 := hR 0 h0 r hr _ (ExactField.isPath_of_isStationary (Q.opposite.isLocalFrameOn r) hf hr0
    hx.toIsStationary) h2 y hy k hL
  have h4 := h1 0 h0 Q.opposite r hf rfl h x hx.toIsStationary _
    (SliceDatum.zeroPart_mem_symmOps hx.smooth) (by simp) m hm (.inr h2)
  exact (abs_sub_le _ _ _).trans ((add_le_add h4 h3).trans (by linarith))

end SeibergWitten.HeegaardPlug
