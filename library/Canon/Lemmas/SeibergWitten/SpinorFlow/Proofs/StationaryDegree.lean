/-
Degrees of monopoles near closed orbits, for different sections over the tubes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CylinderResolution
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.SeibergWitten.LargeField.CylinderEnds
import Canon.Lemmas.SeibergWitten.LargeField.LinePath
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.SeibergWitten.SpinorFlow.EndFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.LevelDegree
import Canon.Lemmas.SeibergWitten.SpinorFlow.LineZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatOrbits
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.OrbitSets

/-!
# Degrees of monopoles

For large perturbations the zeros of a constant path of monopoles converge to cylinders over closed
orbits. So the monopoles follow these cylinders, and their degrees for different sections over the
tubes differ by the turns along the orbits.

## Main result

* `SeibergWitten.SpinorFlow.eventually_sub_eq_sum_turns_of_isStationary`: this difference.
-/

open EmbeddedContact Filter Manifold Manifold3 MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {L : ℝ}

/-- **Degrees of monopoles** near closed orbits, for different sections over the tubes. -/
theorem eventually_sub_eq_sum_turns_of_isStationary (hα : IsReebFrame o he α v)
    (hL : IsFlatBelow v L T)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hT : ∀ i, (T i).IsAdapted he u v 0) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hr0 : ∀ n, 0 < r n) {w : ℕ → MonopoleFloer.Field Y}
    (hw : ∀ n, IsStationary he u (perturbation v 0 (r n)) (w n)) {m : ι → ℕ}
    (hm : ∑ i, m i * (T i).period < L) {Λ : ℝ}
    (hwm : ∀ δ : ℝ, 0 < δ → (∀ i, δ < (T i).radius) → ∀ᶠ n in atTop, IsNearOrbits T m δ
      (alphaPath he u v (fun _ => ((w n).1, (√(r n))⁻¹ • (w n).2)) 0))
    (hΛ : ∀ n, |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ starCurvature he u (w n).1 y
      ∂frameVolume e| ≤ Λ) {β β' : Y → ℍ[ℝ]}
    (hβ : IsTubeSection hα.orientedFrame T v (direction he u) β)
    (hβ' : IsTubeSection hα.orientedFrame T v (direction he u) β') :
    ∀ᶠ n in atTop, ∀ (χ χ' : ι → ℤ) (k k' : ℝ), HasTubeDegree hα.orientedFrame T v
      (direction he u) β (alphaPath he u v (fun _ => ((w n).1, (√(r n))⁻¹ • (w n).2)) 0) χ k →
      HasTubeDegree hα.orientedFrame T v (direction he u) β'
        (alphaPath he u v (fun _ => ((w n).1, (√(r n))⁻¹ • (w n).2)) 0) χ' k' →
          k' - k = (∑ i, m i * (χ' i - χ i) : ℤ) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  set z : ℕ → ℝ → MonopoleFloer.Field Y := fun n _ => ((w n).1, (√(r n))⁻¹ • (w n).2) with hz
  have hz' (n : ℕ) : IsPath he u v 0 (r n) (z n) := by
    refine isPath_of_timeDeriv_eq (y := fun _ => w n) (hr0 n)
      ⟨(hw n).smooth.1.comp contMDiff_snd, (hw n).smooth.2.comp contMDiff_snd⟩ fun t => ?_
    rw [(hw n).gradient_eq_zero, neg_zero, timeDeriv_one]
    simp only [deriv_const]
    rfl
  have hzs (n : ℕ) : IsSmoothField (z n 0) := isSmoothField_slice (hz' n).smooth 0
  have hb0 (y : Y) : FrameHodge.codifferential he (fun k y => (0 : Y → Fin 3 → ℝ) y k) y = 0 := by
    simp only [FrameHodge.codifferential, Pi.zero_apply, FrameHodge.frameDeriv_constant, mul_zero,
      add_zero, Finset.sum_const_zero, neg_zero]
  choose τ hτ using fun n => exists_isWindingForm hn hn1 hα.contMDiff (hz' n).smooth
  choose c hc hcτ hcw using fun n => (hτ n).exists_isDiscCount hn hn1 hα.contMDiff
    hα.dotProduct_self (hz' n).smooth
  have h0 : imQ (fun _ => 0) = 0 := map_zero imQCLM
  have hzt (n : ℕ) (l : Filter ℝ) : TendsToField e l (z n) (z n 0) :=
    ⟨fun _ ε hε => .of_forall fun _ _ => by simpa [hz] using hε,
      fun _ ε hε => .of_forall fun _ _ => by simpa [hz] using hε⟩
  obtain ⟨q, hq, hqm, hqT, b₀, hb₀⟩ := exists_forall_tendstoCurve hn hn1 contMDiff_const hr hz'
    (fun n => (hz' n).exists_norm_le hn (hzs n) (hzs n) (hzt n _) (hzt n _)) (D := 0)
    (fun n s => by simp [hz, h0]) hτ (fun n => ⟨hc n, hcτ n⟩) hT hL.disjoint hb0 hα 1
    (p := m) (Λ := Λ) fun δ hδ hδ' => (hwm δ hδ hδ').mono fun n hn => .of_forall fun s => ⟨hn, hΛ n⟩
  have hqL : action α q < L := by
    rw [action_eq_sum_period (T := T) hα.isContactForm hL.disjoint (fun i t => by
      simpa [(hT i).field_eq (t, 0) (by simpa using (T i).radius_pos), Fin.sum_univ_three]
        using hα.isReebVector (T i (t, 0))) hqT]
    simpa only [hqm] using hm
  obtain ⟨p, hp⟩ := exists_isResolution_cylinderCurrent hα.isContactForm he
    (isTamedStructure_leftMul hα) (hL.isNondegenerateBelow hα) hq hqL
  obtain ⟨ψ, hψ, hψα, hψT⟩ := hL.exists_section hα
  have hT1 (i : ι) : ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0] := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hT i).field_eq p hp
  have hend (k : ↥(cylinderCurrent q).support) (z : (p k).Domain) (hz : z ∈ (p k).punctures) :
      ∃ σ i m, (p k).IsEnd α z σ (T i).orbit m := by
    obtain ⟨σ, C, hC, l, h1⟩ := hp.hasFamilyEnds.exists_isEnd_mem (Finsupp.mem_support_iff.1 k.2) hz
    obtain ⟨i, rfl⟩ := (Finset.mem_union.1 hC).elim (hqT C) (hqT C)
    exact ⟨σ, i, l, h1⟩
  have hps (k : ↥(cylinderCurrent q).support) : IsFramedSurface α ψ (p k) := by
    obtain ⟨h1, h2, -, h3, h4, -⟩ := hp.isTamedCurve k
    refine ⟨h3, h1, h2, h4, fun z hz => ?_⟩
    obtain ⟨σ, i, l, h5⟩ := hend k z hz
    exact ⟨σ, _, l, h5, fun y hy => ⟨hψα y, hψT i y hy ▸
      (he.linearIndependent (mem_univ y)).ne_zero 1⟩, fun y _ => hψ.continuous.continuousAt⟩
  have key (θ : ℕ → ℕ) (b : ℕ → ℝ) (hθ : StrictMono θ) (hb : ∀ᶠ j in atTop, b₀ (θ j) ≤ b j) :
      TendstoCurve α (leftMul he v) univ ((fun n => smallSet he u v (z n)) ∘ θ) (c ∘ θ) b
        (cylinderWeight q) := by
    have h1 := (hb₀ (Function.extend θ (fun j => max (b j) (b₀ (θ j))) b₀) fun n => by
      by_cases h : ∃ j, θ j = n
      · obtain ⟨j, rfl⟩ := h
        simp [hθ.injective.extend_apply]
      · simp [Function.extend_apply' _ _ _ h]).2.comp hθ
    have h2 : ∀ᶠ j in atTop, (Function.extend θ (fun j => max (b j) (b₀ (θ j))) b₀ ∘ θ) j = b j :=
      hb.mono fun j hj => (hθ.injective.extend_apply _ _ j).trans (max_eq_left hj)
    exact ⟨fun K hK hKΩ hm => (h1.eventually_notMem K hK hKΩ hm).mp (h2.mono fun j hj h => hj ▸ h),
      fun φ D hφ hD hDΩ h0 hr hm hs => (h1.eventually_eq φ D hφ hD hDΩ h0 hr hm hs).mp
        (h2.mono fun j hj h => hj ▸ h)⟩
  have hF : Follows α v (direction he u) (fun k : ↥(cylinderCurrent q).support =>
      cylinderCurrent q (k : Set (ℝ × Y))) p atTop fun j y => alphaPath he u v (z j) 0 y.2 :=
    follows_of_tendstoCurve hα.isContactForm hp hps (b := fun j => b₀ j + j) (t := b₀)
      (t' := fun j => b₀ j + 2 * j)
      (by
        rw [show currentWeight (cylinderCurrent q) = cylinderWeight q from
          funext (currentWeight_cylinderCurrent q)]
        exact key id _ strictMono_id (.of_forall fun j => by simp))
      (fun j => countsZeros_alphaPath hn hn1 hα.contMDiff hα.dotProduct_self (hz' j).smooth (hτ j)
        (hcτ j)) (by simpa using tendsto_natCast_atTop_atTop)
      (tendsto_natCast_atTop_atTop.congr fun j => by ring)
      (fun θ b hθ hb _ => key θ b hθ (.of_forall hb)) fun θ b hθ _ hb => key θ b hθ
        ((hb.eventually_ge_atTop 0).mono fun j hj => by
          linarith [(θ j).cast_nonneg (α := ℝ)])
  have h1 := Follows.eventually_sub_eq_sum_turns (e := hα.orientedFrame) hα hn hn1 hT1 hL.disjoint
    hψ hψα hψT hps hp.finite_multiple hend hp.hasFamilyEnds hβ hβ' hF
  simpa only [hqm] using h1

end SeibergWitten.SpinorFlow
