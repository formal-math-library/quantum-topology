/-
Uniform limits of lines in Coulomb gauge for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LineLimits
import Canon.Lemmas.MonopoleFloer.Stable.SystemSteps
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Uniform limits of lines for small changes of the perturbation

Let lines in Coulomb gauge for small changes of the perturbation be near an isolated system at all
times which are far from finitely many, and let their ends converge.  If the flow between the limits
is at most one then the lines do not break: translates subconverge uniformly.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_subseq_tendstoUniformly`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)
open SemilinearFlow (IsCircleAction)
open BrokenLines (RunsBetween SubconvergesTo)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.orientedFrame.isFrame D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
  {G : Type*} [Finite G] {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  (h : D.IsIsolatedSystem A x)
  {a : G → MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  (ha : ∀ m, (a m).IsRepresentedBy D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (x m)))
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.orientedFrame.isFrame D.field)}
  {hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn)} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields D.orientedFrame.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)} {hJ : IsCircleAction b lam J}
  {N : ℕ → E → Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => D.perturbation + Q.map ε) N)
  {ρ₀ : ℝ} (hρ₀ : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y → ∀ m,
    IsNearPair D.isLocalFrameOn D.field 0 ρ₀ y (x m) →
      ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x m) {ρ : ℝ} (hρ : ρ < ρ₀)
  (hM : IsMorse D.isLocalFrameOn D.field D.perturbation (nearPairs D.isLocalFrameOn D.field x ρ))
  {M L : ℝ} {v w : ℕ → ℝ → FrameFields D.orientedFrame.isFrame SpinorPair}
  (hv : ∀ n, IsRatedLine D.field D.perturbation M L (D.change Q (ε n)).perturbation (v n) (w n))
  {ι' : Type*} [Finite ι'] {τ : ι' → ℕ → ℝ} {R : ℝ}
  (hR : ∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) → ∃ m,
    IsNearPair D.isLocalFrameOn D.field 0 ρ (extendedSection.symm ⇑(w n s)).2 (x m))
  (hA : ∀ n s t, (D.change Q (ε n)).functional (extendedSection.symm ⇑(w n s)).2 -
    (D.change Q (ε n)).functional (extendedSection.symm ⇑(w n t)).2 ≤ A)
  {z z' : ℕ → FrameFields D.orientedFrame.isFrame SpinorPair}
  (hz : ∀ n, Tendsto (fun t => hT.embed 2 (v n t)) atBot (𝓝 (hT.embed 2 (z n))) ∧
    Tendsto (fun t => hT.embed 2 (v n t)) atTop (𝓝 (hT.embed 2 (z' n))))
  {z₀ z₁ : FrameFields D.orientedFrame.isFrame SpinorPair} {m m' : G}
  (hz₀ : (a m).IsRestPoint (e := D.orientedFrame) z₀)
  (hz₁ : (a m').IsRestPoint (e := D.orientedFrame) z₁)
  (h₀ : Tendsto (fun n => hT.embed 2 (z n)) atTop (𝓝 (hT.embed 2 z₀)))
  (h₁ : Tendsto (fun n => hT.embed 2 (z' n)) atTop (𝓝 (hT.embed 2 z₁)))
  (hflow : D.flow (belowTriple D.frame (extendedSection.symm ⇑z₀)).2
    (belowTriple D.frame (extendedSection.symm ⇑z₁)).2 ≤ 1)
  (hne : ¬ Inseparable (orbitPoint hJ hT z₀) (orbitPoint hJ hT z₁))

include hε h ha hF hρ₀ hρ hM hv hR hA hz hz₀ hz₁ h₀ h₁ hflow hne

/-- **Uniform limits** of lines in Coulomb gauge. -/
theorem IsIsolatedSystem.exists_subseq_tendstoUniformly : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ s : ℕ → ℝ, ∃ v' ∈ D.systemLines x ρ A M L,
      RunsBetween (fun t => orbitPoint hJ hT (v' t)) (orbitPoint hJ hT z₀)
        (orbitPoint hJ hT z₁) ∧
      TendstoUniformly (fun n t => orbitPoint hJ hT (v (φ n) (s n + t)))
        (fun t => orbitPoint hJ hT (v' t)) atTop ∧
      ∀ k t, Tendsto (fun n => hT.embed k (v (φ n) (s n + t))) atTop (𝓝 (hT.embed k (v' t))) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hj := isJetScale_freeOperator (e := D.orientedFrame) hu hu0 hn hT
  have hxs (m : G) := (h.isNondegenerate m).1.smooth
  by_contra hG
  obtain ⟨H, hW⟩ := h.exists_isDescending ha hF hρ₀ hρ hM M L hJ
  obtain ⟨d, hd, hstep⟩ := h.exists_forall_isStep_lt (hJ := hJ) ha hF hρ₀ hρ hM M L
  have hp₀ : orbitPoint hJ hT z₀ ∈ classOrbits hT hJ (range a) := ⟨z₀, ⟨_, ⟨m, rfl⟩, hz₀⟩, rfl⟩
  have hp₁ : orbitPoint hJ hT z₁ ∈ classOrbits hT hJ (range a) := ⟨z₁, ⟨_, ⟨m', rfl⟩, hz₁⟩, rfl⟩
  have hsub := subconvergesTo_systemLines hε hxs hv hR hA (hJ := hJ) (hT := hT)
  have hcont (n : ℕ) := continuous_orbitPoint (hJ := hJ) hj (hv n).isSmoothFamily
  -- times at which the lines are far from the rest points
  obtain ⟨r, hr, hrP⟩ := hW.exists_le_dist
  have h2 : ∀ᶠ n in atTop, ∃ s, dist (orbitPoint hJ hT (v n s)) (orbitPoint hJ hT z₀) = r / 2 := by
    have h3 : r / 2 < dist (orbitPoint hJ hT z₁) (orbitPoint hJ hT z₀) := by
      rw [dist_comm]
      have h4 := (hrP _ hp₀ _ hp₁).resolve_left fun h => hne (Metric.inseparable_iff.2 h)
      exact (half_lt_self hr).trans_le h4
    filter_upwards [(tendsto_orbitPoint hJ h₀).eventually (Metric.ball_mem_nhds _ (half_pos hr)),
      ((tendsto_orbitPoint hJ h₁).dist tendsto_const_nhds).eventually_const_lt h3] with n h4 h5
    refine mem_range_of_exists_le_of_exists_ge ((hcont n).dist continuous_const) ?_ ?_
    · exact (((tendsto_orbitPoint hJ (hz n).1).dist
        tendsto_const_nhds).eventually_le_const h4).exists
    · exact (((tendsto_orbitPoint hJ (hz n).2).dist
        tendsto_const_nhds).eventually_const_le h5).exists
  obtain ⟨χ, hχ, hs⟩ := extraction_of_eventually_atTop h2
  choose s hs using hs
  -- translates subconverge
  obtain ⟨M', hM'⟩ := exists_norm_le_of_isBounded (hJ := hJ) (hT := hT)
    (x := fun n => v (χ n) (s n)) (Metric.isBounded_closedBall.subset
      (range_subset_iff.2 fun n => Metric.mem_closedBall.2 (hs n).le))
  obtain ⟨φ, hφ, v', hv', hlim⟩ := exists_subseq_systemLines hε hxs hv hR hA (hT := hT) hχ hM'
  have hχφ := hχ.comp hφ
  have hγ := tendstoLocallyUniformly_orbitPoint (hJ := hJ) (hlim 2)
  have h3 : dist (orbitPoint hJ hT (v' 0)) (orbitPoint hJ hT z₀) = r / 2 := by
    refine tendsto_nhds_unique ((BrokenLines.tendsto_at hγ 0).dist tendsto_const_nhds)
      (tendsto_const_nhds.congr fun n => ?_)
    rw [add_zero, hs]
  -- and do not break
  obtain ⟨h4, h5⟩ := BrokenLines.runsBetween_of_le_add_one hW
    (γ := fun n t => orbitPoint hJ hT (v (χ (φ n)) (s (φ n) + t)))
    (fun n => (hcont _).comp (continuous_const.add continuous_id)) (fun ψ σ hψ hb => by
      obtain ⟨κ, hκ, w, hw, h4⟩ := hsub (χ ∘ φ ∘ ψ) (fun n => s (φ (ψ n)) + σ n)
        (hχφ.comp hψ) hb
      exact ⟨κ, hκ, w, hw, by simpa only [Function.comp_apply, add_assoc] using h4⟩) hp₀
    (c := fun n => orbitPoint hJ hT (z (χ (φ n)))) (c' := fun n => orbitPoint hJ hT (z' (χ (φ n))))
    (fun n => ⟨tendsto_orbitPoint hJ ((hz _).1.comp (tendsto_atBot_add_const_left _ _ tendsto_id)),
      tendsto_orbitPoint hJ ((hz _).2.comp (tendsto_atTop_add_const_left _ _ tendsto_id))⟩)
    ((tendsto_orbitPoint hJ h₀).comp hχφ.tendsto_atTop) hγ hstep hp₁
    ((tendsto_orbitPoint hJ h₁).comp hχφ.tendsto_atTop) (by
      have h4 := flow_add (D := D) (x := 0) ⟨contMDiff_const, contMDiff_const⟩
        (isSmoothField_belowTriple z₀) (isSmoothField_belowTriple z₁)
      rw [hd, hd]
      omega) (mem_image_of_mem _ hv') ⟨0, fun p hp h4 => by
        have h5 := dist_triangle_left (orbitPoint hJ hT z₀) p (orbitPoint hJ hT (v' 0))
        have h6 := dist_triangle_right (orbitPoint hJ hT (v' 0)) (orbitPoint hJ hT z₀) p
        rcases hrP _ hp₀ p hp with h7 | h7 <;> linarith⟩
  exact hG ⟨χ ∘ φ, hχφ, s ∘ φ, v', hv', h4, h5, fun k t => BrokenLines.tendsto_at (hlim k) t⟩

end FurtherProofs.MonopoleKnot.SliceDatum
