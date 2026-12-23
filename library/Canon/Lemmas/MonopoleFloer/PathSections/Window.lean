/-
Sections over the slice near a section over paths.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.DecayingVariations
import Canon.Lemmas.MonopoleFloer.DimensionUnique
import Canon.Lemmas.MonopoleFloer.PathSections.ChartDimension
import Canon.Lemmas.MonopoleFloer.PathSections.CountableCharts
import Canon.Lemmas.MonopoleFloer.PathSections.LinearUnique
import Canon.Lemmas.MonopoleFloer.PathSections.Variations
import Canon.Lemmas.MonopoleFloer.PathSections.WindowFunctions
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Push.PointLimits
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.MonopoleFloer.Signs.ZeroDirection
import Canon.Lemmas.MonopoleFloer.StableManifold.Join
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.DiscFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.TrajectorySpace

/-!
# Sections over the slice near a section over paths

Let a section of the line bundle of a basepoint over the paths be transverse to zero on all moduli
spaces of trajectories.  Up to gauge the trajectories in those of dimension at most two form a
compact space as long as the rates at time zero are bounded, and they are determined by their points
at time zero.  So the section is near one over the slice at time zero, with the same zeros on these
trajectories and the same derivatives there.

## Main result

* `MonopoleFloer.exists_isNearSection_of_rate_le`: the section over the slice.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter MonopoleFloer
open SeibergWitten (direction)

noncomputable section

namespace MonopoleFloer

/-- On the trajectories in `V` that lie in moduli spaces of dimension at most two, the section `n`
over the slice is *near* the section `S` over paths, with the same derivatives at the zeros.  The
function `H` is invariant; it is at most the norm of `S` there and vanishes only at the zeros. -/
structure IsNearSection {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (p : Y)
    (S : (ℝ → BlownUp Y) → ℂ) (V : Set (ℝ → BlownUp Y)) (n : BlownUp Y → ℂ) (H : BlownUp Y → ℝ) :
    Prop where
  isBasepointSection : IsBasepointSection e (direction he u) p n
  apply_gauge {c : BlownUp Y} {g : Y → ℂ} : IsSmoothField (c.form, c.spinor) → g ∈ gaugeGroup Y →
    H (c.gauge he u g) = H c
  contDiff (k : ℕ) (F : (Fin k → ℝ) → BlownUp Y) : IsSmoothPointFamily F →
    ContDiff ℝ ∞ fun x => H (F x)
  nonneg {c : BlownUp Y} : IsConfiguration e c → 0 ≤ H c
  exists_of_eq_zero {c : BlownUp Y} : IsConfiguration e c → H c = 0 → ∃ γ T,
    IsLowWithin he u q T γ ∧ S γ = 0 ∧ ∃ g ∈ gaugeGroup Y, c = (γ 0).gauge he u g
  norm_sub_le {γ : ℝ → BlownUp Y} {T : Set (ℝ → Tangent Y)} : IsLowWithin he u q T γ → γ ∈ V →
    ‖n (γ 0) - S γ‖ ≤ ‖S γ‖ / 2
  le_norm {γ : ℝ → BlownUp Y} {T : Set (ℝ → Tangent Y)} : IsLowWithin he u q T γ → γ ∈ V →
    H (γ 0) ≤ ‖S γ‖
  sectionDeriv_eq {γ : ℝ → BlownUp Y} {T : Set (ℝ → Tangent Y)} {v : ℝ → Tangent Y} :
    IsLowWithin he u q T γ → γ ∈ V → S γ = 0 → v ∈ decayingSolutions he u q T γ →
      sectionDeriv n γ v = pathDeriv S γ v

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {U : Set (ℝ → BlownUp D.Slice)} {p : D.Slice}
  {S : (ℝ → BlownUp D.Slice) → ℂ} (hS : IsPathSection D.isLocalFrameOn D.field U p S)

/-- A window consists of trajectories. -/
theorem IsInWindow.exists_isTrajectory {R : ℝ} {γ : ℝ → BlownUp D.Slice} (hγ : D.IsInWindow R γ) :
    ∃ a b : D.BlownUpClass, IsTrajectory _ _ _ a b γ := by
  obtain ⟨⟨T, h, -⟩, -⟩ := hγ
  exact h

/-- Gauge transforms of trajectories in a window. -/
theorem IsInWindow.gauge {R : ℝ} {γ : ℝ → BlownUp D.Slice} (hγ : D.IsInWindow R γ)
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    D.IsInWindow R fun t => (γ t).gauge D.isLocalFrameOn D.field g := by
  obtain ⟨a, b, h⟩ := hγ.exists_isTrajectory
  refine ⟨hγ.1.imp fun T hT => hT.gauge D.contMDiff_field D.field_ne_zero D.isTame hg, ?_⟩
  rw [rate_gauge D.contMDiff_field D.field_ne_zero D.isTame hg (h.2.1 0).1]
  exact hγ.2

include hS in
/-- The values of a section over paths at the trajectories through the pairs of a slice. -/
private theorem exists_pairFunction {χ : (D.Slice → ℂ) → ℂ} {τ : MonopoleFloer.Field D.Slice → ℂ}
    (hτ : D.IsBasepointFactor p χ τ) :
    ∃ s : MonopoleFloer.Field D.Slice → ℂ,
      (∀ (a b : D.BlownUpClass) γ, IsTrajectory _ _ _ a b γ →
        s (γ 0).toPair = conj (τ (γ 0).toPair) * S γ) ∧
      ∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
        s (gaugeField D.isLocalFrameOn D.field g x) = χ g * s x := by
  have h (x : MonopoleFloer.Field D.Slice) : ∃ z : ℂ,
      (∀ (a b : D.BlownUpClass) γ, IsTrajectory _ _ _ a b γ → (γ 0).toPair = x →
        z = conj (τ x) * S γ) ∧
      ((∀ (a b : D.BlownUpClass) γ, IsTrajectory _ _ _ a b γ → (γ 0).toPair ≠ x) → z = 0) := by
    by_cases hx : ∃ (a b : D.BlownUpClass) (γ : ℝ → BlownUp D.Slice),
      IsTrajectory _ _ _ a b γ ∧ (γ 0).toPair = x
    · obtain ⟨a, b, γ, hγ, h1⟩ := hx
      refine ⟨conj (τ x) * S γ, fun a' b' γ' hγ' h2 => ?_, fun h => absurd h1 (h a b γ hγ)⟩
      rw [hγ.eq_of_apply_zero_eq D.contMDiff_field D.field_ne_zero D.isTame hγ' (by
        rw [← pairPoint_toPair (hγ.2.1 0), ← pairPoint_toPair (hγ'.2.1 0), h1, h2])]
    · push Not at hx
      exact ⟨0, fun a b γ hγ h => absurd h (hx a b γ hγ), fun _ => rfl⟩
  choose s hs hs0 using h
  have hgauge {a b : D.BlownUpClass} {γ} (hγ : IsTrajectory _ _ _ a b γ) {g : D.Slice → ℂ}
      (hg : g ∈ gaugeGroup D.Slice) :=
    hγ.gauge D.contMDiff_field D.field_ne_zero D.isTame hg
  refine ⟨s, fun a b γ hγ => hs _ a b γ hγ rfl, fun x hx' g hg => ?_⟩
  by_cases hx : ∃ (a b : D.BlownUpClass) (γ : ℝ → BlownUp D.Slice),
    IsTrajectory _ _ _ a b γ ∧ (γ 0).toPair = x
  · obtain ⟨a, b, γ, hγ, rfl⟩ := hx
    have h1 (x) : τ x * conj (τ x) = 1 := by simp [Complex.mul_conj', hτ.norm_eq_one]
    have h2 := hτ.apply_gaugeField hx' hg
    rw [← toPair_gauge, hs _ a b _ (hgauge hγ hg) rfl, hs _ a b γ hγ rfl, hS.apply_gauge hγ.1 hg,
      toPair_gauge]
    generalize gaugeField D.isLocalFrameOn D.field g (γ 0).toPair = y at h2
    linear_combination (conj (τ y) * conj (τ (γ 0).toPair) * S γ) * (-h2) +
      (χ g * conj (τ (γ 0).toPair) * S γ) * h1 y - conj (τ y) * g p * S γ * h1 (γ 0).toPair
  · push Not at hx
    rw [hs0 x hx, mul_zero, hs0]
    refine fun a b γ hγ h => hx a b _ (hgauge hγ (inv_mem_gaugeGroup hg)) ?_
    rw [toPair_gauge, h, gaugeField_inv_gaugeField D.field_ne_zero hg]

variable (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (hU : ∀ (a b : D.BlownUpClass) γ, IsTrajectory _ _ _ a b γ → γ ∈ U)

/-- The pairs at time zero of the trajectories in a window. -/
private abbrev WindowPair (D : SliceDatum) (R : ℝ) : Type :=
  {x : MonopoleFloer.Field D.Slice // ∃ γ, D.IsInWindow R γ ∧ (γ 0).toPair = x}

/-- The pairs of configurations are smooth, and their spinors do not vanish. -/
private theorem isSmoothField_toPair {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
    IsSmoothField c.toPair ∧ c.toPair.2 ≠ 0 :=
  ⟨hc.isSmoothField_toPair, smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc)⟩

include hS ha hU in
/-- **The pairs in a window form a compact space.** -/
private theorem exists_compactSpace_window (P : PhaseAtlas D.frame)
    {τ s : MonopoleFloer.Field D.Slice → ℂ} (hτ : D.IsBasepointFactor p P.character τ)
    (hs : ∀ (a b : D.BlownUpClass) γ, IsTrajectory _ _ _ a b γ →
      s (γ 0).toPair = conj (τ (γ 0).toPair) * S γ)
    (hsg : ∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
      s (gaugeField D.isLocalFrameOn D.field g x) = P.character g * s x) (R : ℝ) :
    ∃ t : TopologicalSpace (D.WindowPair R), @FirstCountableTopology _ t ∧ @CompactSpace _ t ∧
      @Continuous _ _ t _ (fun x : D.WindowPair R => s x) ∧
      (∀ F, D.IsEquivariantFunction (fun _ => 1) F →
        @Continuous _ _ t _ fun x : D.WindowPair R => F x) ∧
      ∀ F, D.IsEquivariantFunction P.character F →
        @Continuous _ _ t _ fun x : D.WindowPair R => F x := by
  have hC (x : MonopoleFloer.Field D.Slice) (hx : ∃ γ, D.IsInWindow R γ ∧ (γ 0).toPair = x) :
      IsSmoothField x ∧ x.2 ≠ 0 := by
    obtain ⟨γ, ⟨⟨T, ⟨a, b, h⟩, -⟩, -⟩, rfl⟩ := hx
    exact isSmoothField_toPair (h.2.1 0)
  refine (exists_compactSpace_of_subseq P
    (C := {x | ∃ γ, D.IsInWindow R γ ∧ (γ 0).toPair = x}) (S := {s}) hC
    (fun _ ⟨γ, hγ, h⟩ g hg => ⟨_, hγ.gauge hg, h ▸ toPair_gauge ..⟩) fun c hc => ?_).imp
      fun t h => ⟨h.1, h.2.1, h.2.2 1 s (fun c hc g hg => ?_) (.inl rfl), fun F hF => h.2.2 0 F
        (fun c hc g hg => ?_) (.inr fun z hz _ => hF.continuous hz), fun F hF => h.2.2 1 F
        (fun c hc g hg => ?_) (.inr fun z hz _ => hF.continuous hz)⟩
  · choose γ hγ hγc using hc
    obtain ⟨ψ, hψ, γ₀, hγ₀, g, hg, hlim, hfun, -⟩ := exists_subseq_of_isInWindow ha hγ
    obtain ⟨T, ⟨a, b, h₀⟩, -⟩ := hγ₀.1
    have hi (i : ℕ) : ∃ a b : D.BlownUpClass, IsTrajectory _ _ _ a b fun t =>
        (γ (ψ i) t).gauge D.isLocalFrameOn D.field (g i) := by
      obtain ⟨T, h, -⟩ := ((hγ (ψ i)).gauge (hg i)).1
      exact h
    have h1 (i : ℕ) : gaugeField D.isLocalFrameOn D.field (g i) (c (ψ i)) =
        ((γ (ψ i) 0).gauge D.isLocalFrameOn D.field (g i)).toPair := by rw [toPair_gauge, hγc]
    have h2 (k : ℕ) := hlim.tendsto_toPair D.isLocalFrameOn (fun i => by
      obtain ⟨a, b, h⟩ := hi i
      exact h.2.1 0) (h₀.2.1 0) k
    refine ⟨ψ, hψ, _, ⟨γ₀, hγ₀, rfl⟩, g, hg, ?_, ?_⟩
    · simpa only [h1] using h2
    · simp only [mem_singleton_iff, forall_eq]
      have h3 (i : ℕ) : s (gaugeField D.isLocalFrameOn D.field (g i) (c (ψ i))) =
          conj (τ ((γ (ψ i) 0).gauge D.isLocalFrameOn D.field (g i)).toPair) *
            S fun t => (γ (ψ i) t).gauge D.isLocalFrameOn D.field (g i) := by
        obtain ⟨a, b, h⟩ := hi i
        rw [h1, hs a b _ h]
      simp only [h3, hs a b γ₀ h₀]
      refine .mul ((Complex.continuous_conj.tendsto _).comp (tendsto_of_continuous_comp (F := τ)
        D.isLocalFrameOn (fun z hz _ => ?_) (fun i => ?_) (isSmoothField_toPair (h₀.2.1 0)).1
          (isSmoothField_toPair (h₀.2.1 0)).2 h2)) (hfun hS.toIsPathFunction (hU a b _ h₀))
      · exact (hτ.contDiff (isSmoothFamily_comp hz (contDiff_apply ℝ ℝ 0))).continuous.comp
          (continuous_pi fun _ : Fin 1 => continuous_id)
      · obtain ⟨a, b, h⟩ := hi i
        exact (isSmoothField_toPair (h.2.1 0)).1
  · rw [pow_one, hsg c (hC c hc).1 g hg]
  · rw [pow_zero, hF.apply_gaugeField (hC c hc).1 hg]
  · rw [pow_one, hF.apply_gaugeField (hC c hc).1 hg]

include ha in
/-- **A chart contains the nearby pairs**, up to gauge. -/
private theorem eventually_mem_disc {R : ℝ} [TopologicalSpace (D.WindowPair R)]
    [FirstCountableTopology (D.WindowPair R)]
    (hA : ∀ F, D.IsEquivariantFunction (fun _ => 1) F → Continuous fun x : D.WindowPair R => F x)
    {a b : D.BlownUpClass} {T : Set (ℝ → Tangent D.Slice)} {F : (Fin 2 → ℝ) → ℝ → BlownUp D.Slice}
    (hF : IsTrajectoryChart D.isLocalFrameOn D.field D.perturbation a b T F)
    {y : D.WindowPair R} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    (hy : y = gaugeField D.isLocalFrameOn D.field g (F 0 0).toPair) {V : Set (Fin 2 → ℝ)}
    (hV : V ∈ 𝓝 0) : ∀ᶠ y' : D.WindowPair R in 𝓝 y, ∃ v ∈ V, ∃ g ∈ gaugeGroup D.Slice,
      gaugeField D.isLocalFrameOn D.field g y' = (F v 0).toPair := by
  by_contra hcon
  obtain ⟨c, hc, hcV⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  choose δ hδ hδc using fun i => (c i).2
  obtain ⟨ψ, hψ, γ₀, hγ₀, k, hk, hlim, -, hun⟩ := exists_subseq_of_isInWindow ha hδ
  have hu0 := D.field_ne_zero
  have hγ := hF.isTrajectory 0
  obtain ⟨a₀, b₀, h₀⟩ := hγ₀.exists_isTrajectory
  have hx := isSmoothField_toPair (hγ.2.1 0)
  have hx₀ := isSmoothField_toPair (h₀.2.1 0)
  have hc₁ (i : ℕ) : IsConfiguration D.frame (δ (ψ i) 0) := by
    obtain ⟨a, b, h⟩ := (hδ (ψ i)).exists_isTrajectory
    exact h.2.1 0
  have hc₂ (i : ℕ) := (hc₁ i).gauge (he := D.isLocalFrameOn)
    (SeibergWitten.contMDiff_direction _ _ D.contMDiff_field hu0) (hk i) hu0
  obtain ⟨g', hg', h1⟩ := exists_eq_gaugeField_of_forall hx.1 hx₀.1 fun f hf => by
    have h1 := (((hA _ hf).tendsto y).comp hc).comp hψ.tendsto_atTop
    have h2 := tendsto_of_continuous_comp D.isLocalFrameOn (F := fun x => (f x : ℂ))
      (fun z hz _ => hf.continuous hz) (fun i => (isSmoothField_toPair (hc₂ i)).1) hx₀.1 hx₀.2
      (hlim.tendsto_toPair D.isLocalFrameOn hc₂ (h₀.2.1 0))
    refine Complex.ofReal_injective (tendsto_nhds_unique h2 ?_)
    rw [hy, hf.apply_gaugeField hx.1 hg, one_mul] at h1
    refine h1.congr fun i => ?_
    rw [toPair_gauge, hf.apply_gaugeField (isSmoothField_toPair (hc₁ i)).1 (hk i), one_mul, hδc]
    rfl
  have hγ' := hγ.gauge D.contMDiff_field hu0 D.isTame hg'
  obtain rfl := h₀.eq_of_apply_zero_eq D.contMDiff_field hu0 D.isTame hγ' (by
    rw [← pairPoint_toPair (h₀.2.1 0), h1, ← toPair_gauge, pairPoint_toPair (hγ'.2.1 0)])
  have hd := hF.hasDimensionWithin 0
  obtain ⟨a', b', h2, h3, h4⟩ := hun <| (hF.radius 0).imp
    (fun ⟨hT, h⟩ => ⟨h, (hT ▸ hd).gauge D.contMDiff_field hu0 D.isTame hg' hγ fun _ _ h => h⟩)
    fun ⟨hT, h⟩ => ⟨h, (hT ▸ hd).gauge D.contMDiff_field hu0 D.isTame hg' hγ
      fun _ v (h : v ∈ boundaryVariations) t => h t⟩
  obtain ⟨rfl, rfl⟩ := hγ'.ends_eq h2
  obtain ⟨i, v, hv, k', hk', hvk⟩ := (hF.eventually_mem_gaugeOrbit hV (fun i => ⟨(h3 i).1,
    (hF.radius 0).imp (·.1) fun h => (h3 i).2 h.2⟩)
      (h4.of_mem_gaugeOrbit hu0 ⟨g', hg', rfl⟩)).exists
  exact hcV (ψ i) ⟨v, hv, _, inv_mem_gaugeGroup hk', by
    rw [← hδc, hvk, toPair_gauge, gaugeField_inv_gaugeField hu0 hk']⟩

/-- The pairs of a smooth family of points are a smooth family. -/
private theorem isSmoothFamily_toPair_point {k : ℕ} {F : (Fin k → ℝ) → BlownUp D.Slice}
    (hF : IsSmoothPointFamily F) : IsSmoothFamily fun v => (F v).toPair :=
  ⟨hF.1.1, (contMDiff_const.add (hF.2.contMDiff.comp contMDiff_fst)).smul hF.1.2⟩

include hS ha hU in
/-- **The disc at a transverse zero.** -/
private theorem exists_isSimpleDisc {R : ℝ} [TopologicalSpace (D.WindowPair R)]
    [FirstCountableTopology (D.WindowPair R)]
    (hA : ∀ F, D.IsEquivariantFunction (fun _ => 1) F → Continuous fun x : D.WindowPair R => F x)
    {χ : (D.Slice → ℂ) → ℂ} {τ s : MonopoleFloer.Field D.Slice → ℂ}
    (hτ : D.IsBasepointFactor p χ τ) (hs : ∀ (a b : D.BlownUpClass) γ, IsTrajectory _ _ _ a b γ →
      s (γ 0).toPair = conj (τ (γ 0).toPair) * S γ)
    {γ : ℝ → BlownUp D.Slice} (hγ : D.IsInWindow R γ) (h0 : S γ = 0)
    (ht : IsTransverseFunction D.isLocalFrameOn D.field D.perturbation S γ) :
    ∃ (a b : D.BlownUpClass) (T : Set (ℝ → Tangent D.Slice))
      (Γ : (Fin 2 → ℝ) → ℝ → BlownUp D.Slice), IsTrajectoryChart _ _ _ a b T Γ ∧ Γ 0 = γ ∧
      D.IsSimpleDisc (fun x : D.WindowPair R => x.1) s ⟨_, γ, hγ, rfl⟩ (fun v => (Γ v 0).toPair) ∧
      ∀ T', IsLowWithin D.isLocalFrameOn D.field D.perturbation T' γ →
        decayingSolutions D.isLocalFrameOn D.field D.perturbation T' γ ⊆ T := by
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field hu0
  obtain ⟨a, b, h⟩ := hγ.exists_isTrajectory
  have hγU := hU a b γ h
  obtain ⟨T, hT⟩ := hγ.1
  obtain ⟨T', hT', hd, ht', hlow⟩ := hS.hasDimensionWithin_two D.contMDiff_field hu0 D.isTame h hγU
    h0 ht hT
  obtain ⟨k, Γ, hF, rfl⟩ := h.exists_isTrajectoryChart D.contMDiff_field hu0 D.isTame ha hT'
  obtain rfl := (hF.hasDimensionWithin 0).eq_of_hasDimensionWithin _ _ _ hd
  have hΓ := hF.isSmoothPathFamily
  have hZ := isSmoothFamily_toPair_point (F := fun v => Γ v 0)
    ⟨isSmoothFamily_comp hΓ.1 (contDiff_id.prodMk contDiff_const),
      hΓ.2.comp (contDiff_id.prodMk contDiff_const)⟩
  obtain ⟨L, hL⟩ := hS.exists_linearMap h.1 hγU
  have hLf {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      L (fun t => gaugeDirection D.isLocalFrameOn D.field (Γ 0 t) f) = 0 := by
    rw [hL _ (isTangentAlong_gaugeDirection hn h.1 hf).1, hS.pathDeriv_gaugeDirection hn h.1 hγU hf,
      h0, mul_zero]
  have hSL (v : Fin 2 → ℝ) : fderiv ℝ (fun v => S (Γ v)) 0 v = L (familyVelocity Γ 0 v) := by
    rw [hS.fderiv_apply hΓ hγU, hL _ (hΓ.isSmoothTangentPath_familyVelocity 0 v)]
  have hinj : Function.Injective (fderiv ℝ (fun v => S (Γ v)) 0) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ (fun v => S (Γ v)) 0).toLinearMap)).2 fun z => ?_
    obtain ⟨v, hvT, hv, hv0, hvz⟩ := ht' z
    obtain ⟨w, f, hf, hw⟩ := (hF.existsUnique 0 ⟨hvT, hv, hv0⟩).exists
    obtain rfl : v = fun t => familyVelocity Γ 0 w t + gaugeDirection _ _ (Γ 0 t) f :=
      funext fun t => sub_eq_iff_eq_add'.1 (hw t)
    refine ⟨w, (hSL w).trans ?_⟩
    rw [← hvz, ← hL _ hv.1.1]
    exact ((map_add L _ _).trans (by rw [hLf hf, add_zero])).symm
  have hsZ : HasFDerivAt (fun v => s (Γ v 0).toPair)
      (conj (τ (Γ 0 0).toPair) • fderiv ℝ (fun v => S (Γ v)) 0) 0 := by
    have h1 := ((Complex.conjCLE.contDiff.comp (hτ.contDiff hZ)).differentiable
      (by simp) 0).hasFDerivAt.mul ((hS.contDiffAt hΓ hγU).differentiableAt (by simp)).hasFDerivAt
    refine (h1.congr_of_eventuallyEq (.of_forall fun v =>
      hs a b _ (hF.isTrajectory v))).congr_fderiv ?_
    ext v
    simp [h0]
  refine ⟨a, b, T', Γ, hF, rfl, ⟨hZ, fun v => (isSmoothField_toPair ((hF.isTrajectory v).2.1 0)).2,
    rfl, ?_, ?_, fun v hv => ?_, fun hg hy U hU => eventually_mem_disc ha hA hF hg hy hU⟩,
      fun T hT v hv => hlow T hT v hv.1 hv.2.1 hv.2.2⟩
  · exact hsZ.differentiableAt
  · rw [hsZ.fderiv]
    have h1 : conj (τ (Γ 0 0).toPair) ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ.norm_eq_one])
    exact fun v w h => hinj (smul_right_injective ℂ h1 h)
  · let c : BlownUp D.Slice := ⟨(Γ 0 0).form, 1 + (Γ 0 0).radius, (Γ 0 0).spinor⟩
    have hx := isSmoothField_toPair (h.2.1 0)
    have hl : ContDiff ℝ ∞ fun r : ℝ => (r • v, (0 : ℝ)) :=
      (contDiff_id.smul contDiff_const).prodMk contDiff_const
    have h1 : timeDeriv 1 (fun r : ℝ => (Γ (r • v) 0).toPair) 0 =
        pushTangent c (familyVelocity Γ 0 v 0) := by
      have h2 := timeDeriv_toPair (γ := fun r : ℝ => Γ (r • v) 0)
        ⟨isSmoothFamily_comp hΓ.1 hl, hΓ.2.comp hl⟩ 0 rfl
      simp only [zero_smul, familyVelocity, zero_add] at h2 ⊢
      exact h2
    have h2 : IsSmoothField (timeDeriv 1 (fun r : ℝ => (Γ (r • v) 0).toPair) 0) :=
      isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv (isSmoothFamily_comp hZ
        (contDiff_id.smul contDiff_const : ContDiff ℝ ∞ fun r : ℝ => r • v)) 1) 0
    rw [h1] at h2
    have hne (f : D.Slice → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
        pushTangent c (familyVelocity Γ 0 v 0) ≠
          orbitDirection D.isLocalFrameOn D.field (Γ 0 0).toPair f := by
      refine fun heq => hv (hinj ?_)
      obtain ⟨-, hV, hV0⟩ := hF.familyVelocity_mem 0 v
      have hc : IsConfiguration D.frame c ∧ c.radius ≠ 0 := by
        have h3 : 0 < c.radius := by linarith [(h.2.1 0).2.1]
        exact ⟨⟨(h.2.1 0).1, h3.le, (h.2.1 0).2.2⟩, h3.ne'⟩
      have hlift {W : ℝ → Tangent D.Slice} (hW : IsTangentAlong D.frame (Γ 0) W) :=
        liftTangent_pushTangent D.isLocalFrameOn hc.1 hc.2 (hW.2 0).1.2.continuous (hW.2 0).2
      have h3 : familyVelocity Γ 0 v 0 = gaugeDirection D.isLocalFrameOn D.field (Γ 0 0) f := by
        have h4 := heq.trans (pushTangent_gaugeDirection c f).symm
        have h5 := congrArg (liftTangent D.frame c) h4
        rw [hlift hV.1] at h5
        exact h5.trans (hlift (isTangentAlong_gaugeDirection hn h.1 hf))
      have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (-f) := hf.neg
      have hG := IsTrajectory.isDecaying_gaugeDirection hn h hf'
      have h4 := h.eq_zero_of_apply_eq_zero D.contMDiff_field hu0 D.isTame (t₀ := 0)
        (IsDecaying.add hn h hV hG).1 (by
          rw [linearisedFlow_add D.contMDiff_field hu0 D.isTame (fun t => (h.2.1 t).1) hV.1.1
            hG.1.1, hV0, linearisedFlow_gaugeDirection D.contMDiff_field hu0 D.isTame h.1 h.2.2.1
              hf', add_zero])
        (by rw [h3, ← gaugeDirection_add _ hf hf', add_neg_cancel, gaugeDirection_zero])
      rw [hSL, map_zero]
      have h5 := congrArg L h4
      rw [map_zero] at h5
      exact (add_zero _).symm.trans ((congrArg (_ + ·) (hLf hf').symm).trans
        ((map_add L _ _).symm.trans h5))
    obtain ⟨F, hF, hFv⟩ := exists_deriv_ne_zero hx.1 h2 hx.2 hne
    refine ⟨F, hF, ?_⟩
    rwa [(fderiv_comp_of_ne_zero (fun hz _ => hF.contDiff hz) hx.1 hx.2 hZ rfl).2 v, h1]

include hS ha hU in
/-- **A section over the slice near a section over paths**, on the trajectories in a window. -/
private theorem exists_isNearSection_window
    (ht : ∀ (a b : D.BlownUpClass) γ, IsTrajectory _ _ _ a b γ →
      IsTransverseFunction D.isLocalFrameOn D.field D.perturbation S γ) (R : ℝ) :
    ∃ n H, IsNearSection D.isLocalFrameOn D.field D.perturbation p S
      {γ | |rate D.isLocalFrameOn D.field D.perturbation (γ 0)| ≤ R} n H := by
  have hu0 := D.field_ne_zero
  obtain ⟨P⟩ := nonempty_phaseAtlas D.isLocalFrameOn
  obtain ⟨τ, hτ⟩ := exists_isBasepointFactor P p
  obtain ⟨s, hs, hsg⟩ := exists_pairFunction hS hτ
  obtain ⟨t, h1, h2, hsc, hA, hN⟩ := exists_compactSpace_window hS ha hU P hτ hs hsg R
  choose γ hγ hγx using fun x : D.WindowPair R => x.2
  have hp (x : D.WindowPair R) : IsSmoothField x.1 ∧ x.1.2 ≠ 0 := by
    obtain ⟨a, b, h⟩ := (hγ x).exists_isTrajectory
    exact hγx x ▸ isSmoothField_toPair (h.2.1 0)
  have hτ0 (x) : τ x ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ.norm_eq_one])
  have hτs (a b : D.BlownUpClass) (γ) (h : IsTrajectory _ _ _ a b γ) :
      τ (γ 0).toPair * s (γ 0).toPair = S γ := by
    rw [hs a b γ h, ← mul_assoc, Complex.mul_conj', hτ.norm_eq_one]
    simp
  have hs0 (x : D.WindowPair R) : s x = 0 ↔ S (γ x) = 0 := by
    obtain ⟨a, b, h⟩ := (hγ x).exists_isTrajectory
    rw [← hγx, hs a b _ h]
    simp [hτ0]
  have hZ (x : D.WindowPair R) : ∃ (a b : D.BlownUpClass) (T : Set (ℝ → Tangent D.Slice))
      (Γ : (Fin 2 → ℝ) → ℝ → BlownUp D.Slice), s x = 0 →
        IsTrajectoryChart D.isLocalFrameOn D.field D.perturbation a b T Γ ∧ Γ 0 = γ x ∧
        D.IsSimpleDisc (fun x : D.WindowPair R => x.1) s x (fun v => (Γ v 0).toPair) ∧
        ∀ T', IsLowWithin D.isLocalFrameOn D.field D.perturbation T' (γ x) →
          decayingSolutions D.isLocalFrameOn D.field D.perturbation T' (γ x) ⊆ T := by
    obtain ⟨a, b, h⟩ := (hγ x).exists_isTrajectory
    by_cases hx : s x = 0
    · obtain ⟨a, b, T, Γ, h3, h4, h5, h6⟩ := exists_isSimpleDisc hS ha hU hA hτ hs (hγ x)
        ((hs0 x).1 hx) (ht a b _ h)
      exact ⟨a, b, T, Γ, fun _ => ⟨h3, h4,
        (Subtype.ext (hγx x) : (⟨_, γ x, hγ x, rfl⟩ : D.WindowPair R) = x) ▸ h5, h6⟩⟩
    · exact ⟨a, b, univ, fun _ => γ x, fun h => absurd h hx⟩
  choose a b T₀ Γ hΓ using hZ
  obtain ⟨H, n, hH, hn, hHn, ⟨M, hM, hMs⟩, Q, hQ, hQs, hQH⟩ := exists_near_of_isSimpleDisc P
    (p := fun x : D.WindowPair R => x.1) hp (fun {F} hF => hA F hF) (fun {F} hF => hN F hF) hsc
    (fun x hx _ g hg => hsg x hx g hg) fun x hx => (hΓ x hx).2.2.1
  have hpair {c : BlownUp D.Slice} (hc : IsSmoothField (c.form, c.spinor)) :
      IsSmoothField c.toPair :=
    ⟨hc.1, ((1 + c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  have hN' : IsBasepointSection D.frame (SeibergWitten.direction D.isLocalFrameOn D.field) p
      fun c : BlownUp D.Slice => τ c.toPair * n c.toPair := by
    refine (isBasepointSection_direction_iff D.isLocalFrameOn D.field).2
      ⟨fun c g hg hc => ?_, fun k F hF => (hτ.contDiff (isSmoothFamily_toPair_point hF)).mul
        (hn.contDiff (isSmoothFamily_toPair_point hF))⟩
    simp only [toPair_gauge]
    rw [hn.apply_gaugeField (hpair hc) hg, ← mul_assoc, hτ.apply_gaugeField (hpair hc) hg,
      mul_assoc]
  have hHc {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
      (H c.toPair).re = ‖H c.toPair‖ :=
    (congrArg Complex.re (hHn _ (isSmoothField_toPair hc).1 (isSmoothField_toPair hc).2)).trans
      (Complex.ofReal_re _)
  have hgauge {c c' : BlownUp D.Slice} (hc : IsConfiguration D.frame c)
      (hc' : IsConfiguration D.frame c') {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
      (h : c.toPair = gaugeField D.isLocalFrameOn D.field g c'.toPair) :
      c = c'.gauge D.isLocalFrameOn D.field g := by
    rw [← pairPoint_toPair hc, h, ← toPair_gauge, pairPoint_toPair (hc'.gauge
      (SeibergWitten.contMDiff_direction _ _ D.contMDiff_field hu0) hg hu0)]
  have hγc (x : D.WindowPair R) : IsConfiguration D.frame (γ x 0) := by
    obtain ⟨a, b, h⟩ := (hγ x).exists_isTrajectory
    exact h.2.1 0
  have hx {γ' : ℝ → BlownUp D.Slice} (hγ' : D.IsInWindow R γ') :
      ‖n (γ' 0).toPair - s (γ' 0).toPair‖ ≤ ‖S γ'‖ / 2 ∧ ‖H (γ' 0).toPair‖ ≤ M * ‖S γ'‖ := by
    obtain ⟨a, b, h⟩ := hγ'.exists_isTrajectory
    have h3 : ‖s (γ' 0).toPair‖ = ‖S γ'‖ := by
      rw [← hτs a b γ' h, norm_mul, hτ.norm_eq_one, one_mul]
    exact h3 ▸ (hMs ⟨_, γ', hγ', rfl⟩).symm
  refine ⟨_, fun c => (H c.toPair).re / M, hN', fun {c g} hc hg => ?_, fun k F hF =>
    (Complex.reCLM.contDiff.comp (hH.contDiff (isSmoothFamily_toPair_point hF))).div_const M,
    fun {c} hc => ?_, fun {c} hc h0 => ?_, fun {γ' T} hT hR => ?_, fun {γ' T} hT hR => ?_,
    fun {γ' T v} hT hR h0 ⟨hvT, hv, hv0⟩ => ?_⟩
  · simp only [toPair_gauge, hH.apply_gaugeField (hpair hc) hg, one_mul]
  · simp only [hHc hc]
    positivity
  · simp only [hHc hc, div_eq_zero_iff, norm_eq_zero, hM.ne', or_false] at h0
    obtain ⟨r, hr, g, hg, h⟩ := hQH _ (isSmoothField_toPair hc).1 (isSmoothField_toPair hc).2 h0
    obtain ⟨T, hT⟩ := (hγ r).1
    exact ⟨γ r, T, hT, (hs0 r).1 (hQs r hr).1, g, hg, hgauge hc (hγc r) hg (hγx r ▸ h)⟩
  · obtain ⟨a, b, h⟩ := hT.1
    rw [← hτs a b γ' h, ← mul_sub, norm_mul, hτ.norm_eq_one, one_mul, hτs a b γ' h]
    exact (hx ⟨⟨T, hT⟩, hR⟩).1
  · obtain ⟨a, b, h⟩ := hT.1
    simp only [hHc (h.2.1 0), div_le_iff₀' hM]
    exact (hx ⟨⟨T, hT⟩, hR⟩).2
  · obtain ⟨a, b, h⟩ := hT.1
    have hHx := (hx ⟨⟨T, hT⟩, hR⟩).2
    rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hHx
    obtain ⟨r, hr, g, hg, h5⟩ := hQH _ (isSmoothField_toPair (h.2.1 0)).1
      (isSmoothField_toPair (h.2.1 0)).2 hHx
    obtain ⟨a', b', h'⟩ := (hγ r).exists_isTrajectory
    have h6 := h.eq_of_apply_zero_eq D.contMDiff_field hu0 D.isTame
      (h'.gauge D.contMDiff_field hu0 D.isTame hg)
      (hgauge (h.2.1 0) (hγc r) hg (hγx r ▸ h5))
    subst h6
    obtain ⟨v, hvT', hv', hv0', rfl⟩ := exists_eq_turnTangent D.contMDiff_field hu0 D.isTame h'
      (T := T) (fun g v hv => by
        obtain rfl | ⟨rfl, -⟩ := hT.2.1
        · exact mem_univ _
        · exact fun t => hv t) hg hvT hv hv0
    have hT' := hT.gauge D.contMDiff_field hu0 D.isTame (inv_mem_gaugeGroup hg)
    simp only [gauge_inv_gauge hu0 hg] at hT'
    obtain ⟨h7, h8, h9, h10⟩ := hΓ r (hQs r hr).1
    have hF := h7.isSmoothPathFamily
    rw [← h8] at h' hT' hv' hv0' h10 ⊢
    obtain ⟨w, f, hf, hw⟩ := (h7.existsUnique 0 ⟨h10 T hT' ⟨hvT', hv', hv0'⟩, hv', hv0'⟩).exists
    obtain rfl : v = fun t => familyVelocity (Γ r) 0 w t + gaugeDirection _ _ (Γ r 0 t) f :=
      funext fun t => sub_eq_iff_eq_add'.1 (hw t)
    refine (hN'.isPathSection.pathDeriv_gauge h'.1 hg hv'.1.1).trans
      ((congrArg (g p * ·) ?_).trans (hS.pathDeriv_gauge h'.1 hg hv'.1.1).symm)
    have hd := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field hu0
    have hsr : s (Γ r 0 0).toPair = 0 := by rw [h8, hγx, (hQs r hr).1]
    have hnr : n (Γ r 0 0).toPair = 0 := by
      have h12 := (hMs r).2
      rwa [(hQs r hr).1, norm_zero, zero_div, sub_zero, norm_le_zero_iff, ← hγx, ← h8] at h12
    have hΓ' := isSmoothFamily_toPair_point (F := fun v => Γ r v 0)
      ⟨isSmoothFamily_comp hF.1 (contDiff_id.prodMk contDiff_const),
        hF.2.comp (contDiff_id.prodMk contDiff_const)⟩
    have hSr : (fun v => S (Γ r v)) = fun v => τ (Γ r v 0).toPair * s (Γ r v 0).toPair :=
      funext fun v => (hτs _ _ _ (h7.isTrajectory v)).symm
    have h13 := (hτ.contDiff hΓ').differentiable (by simp) 0
    rw [hN'.isPathSection.pathDeriv_familyVelocity_add hd hF (mem_univ _)
      (mul_eq_zero_of_right _ hnr) w hf, hS.pathDeriv_familyVelocity_add hd hF (hU _ _ _ h')
        (h8 ▸ (hs0 r).1 (hQs r hr).1) w hf, hSr, fderiv_fun_mul h13
          ((hn.contDiff hΓ').differentiable (by simp) 0), fderiv_fun_mul h13 h9.differentiableAt,
      hnr, hsr, (hQs r hr).2]

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

/-- **A section over the slice near a section over paths**, on the trajectories in moduli spaces of
dimension at most two whose rate at time zero is at most `R`. -/
theorem exists_isNearSection_of_rate_le {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) {U : Set (ℝ → BlownUp Y)} {p : Y}
    {S : (ℝ → BlownUp Y) → ℂ} (hS : IsPathSection he u U p S)
    (hU : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ U)
    (ht : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ →
      IsTransverseFunction he u q S γ) (R : ℝ) :
    ∃ n H, IsNearSection he u q p S {γ | |rate he u q (γ 0)| ≤ R} n H := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact FurtherProofs.MonopoleKnot.SliceDatum.exists_isNearSection_window
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hS ha hU ht R

end MonopoleFloer
