/-
Monopoles near a generator of a plug near an approximate solution, for a path of metrics.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathMonopoles
import Canon.Lemmas.SeibergWitten.VortexPosition.GaugedPhase
import Canon.Lemmas.SeibergWitten.VortexSurface.ContinuousPhase
import Canon.Lemmas.SeibergWitten.VortexSurface.PhaseNearby

/-!
# Gauges for a path of monopoles

We look at a path of metrics and exact fields that does not move near the lines of a generator of a
Heegaard diagram. For large perturbations the monopoles near this generator are sums of a fixed
approximate solution and slowly small variations near the lines, up to gauge. If the monopoles
change continuously, then so do the gauges.

## Main results

In `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreLines`:

* `eventually_exists_isNearbyOver`: near the lines.
* `eventually_exists_isNearbyOver_univ`: on the whole three-manifold, if nothing moves.
* `eventually_exists_continuous_isNearbyOver`: paths of monopoles.
-/

open Complex Filter HeegaardFloer MonopoleFloer Set
open FurtherProofs.MonopoleKnot (IsStationary SpinorPair)
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {δ₁ η₁ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {x : SymmetricProductSpace S g} {k : ℕ}

variable
  {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hT : R.HasTimes) (hRG : R.field = fun _ => G)
  {s₀ : M → ℍ[ℝ]} (hs₀ : F.IsLabelSection G (direction he u) x k s₀)
  (hRz : R.zeros = {p | G.field p.2 = 0 ∨ s₀ p.2 = 0})
  (hRs : R.still.surface R.ends R.surface ⊆ R.surface) (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
  (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
    (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
  (hD : IsPlugDiagram a b c T) (hBc : H.core < B)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
  (hs' : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
  (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  -- the path of metrics
  {E : ℝ → ExactField o} (hE : IsMildPath E) {l μ' : ℝ}
  (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (E s) l μ') (hEf : (E 0).frame = G.frame)
  (hEG : (E 0).field = G.field) {n : M → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
  (hu : u = fun y => (E 0).vector (n y) y)
  (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection (E 0) n x k s ∧
    R.still.IsEndSection R.unit R.length R.σ ς (E 0).field s)
  {W : ℝ → M → Fin 3 → ℝ} {τ' : ℝ → M → Fin 3 → Fin 3 → ℝ}
  (hW : ∀ s, IsVacuumData (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field (W s) (τ' s))
  -- the lines
  {ε₀ : ℝ} (hε₀ : F.IsFine ε₀) {x₁ x₂ : ℝ → MonopoleFloer.Field M}
  {z : ℝ → ℝ → MonopoleFloer.Field M} (hz : R.AreLines x x ε₀ x₁ x₂ z) (K₀ C₀ : ℝ) {τ : ℝ}
  (hτ : 0 < τ) (hτ1 : 4 * τ ≤ 1)
  -- the part of the manifold
  {O : Set M} (hO : IsOpen O) (hEO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ O,
    (∀ k, (E s).frame k y = (E 0).frame k y) ∧ (E s).field y = (E 0).field y)
  (hZO : ∀ y, (0, y) ∈ R.zeros → y ∈ O)
  (hRO : ∀ j, (R.still.chart j).toFun '' (R.still.chart j).region ⊆ O)
  (hFO : F.short.image F.short.radius ⊆ O)

include hT hRG hs₀ hRz hRs hδ₁ hη₁ hR hD hBc hH hs' hx hE hv hEf hEG hn hn1 hu h₁ hW hε₀ hz hτ hτ1

section

include hO hEO hZO hRO hFO

/-- **Monopoles near a generator for a path of metrics** are sums of an approximate solution and
slowly small variations near its lines, up to gauge. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_exists_isNearbyOver {Q : Set M}
    (hQ : IsCompact Q) (hZQ : {y | (0, y) ∈ R.zeros} ⊆ interior Q) (hQO : Q ⊆ O) :
    ∀ᶠ r in atTop, ∀ (v m : M → Fin 3 → ℝ) (A' φ : M → ℍ[ℝ]) (V : M → SpinorPair),
      IsMovingStart he u (fun _ => r • G.field) (fun _ => v) (fun _ => m) K₀ τ √r (fun _ _ => 1)
        ![] (fun _ => A') (fun _ => φ) →
      ∀ γ ∈ gaugeGroup M, IsNearbyEnd e (1 / 16) √r A' φ V (gaugeField he u γ (x₁ r)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      IsStationary (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun _ => (r • (E s).field, 0)) y →
      F.HasLabel n ε₀ x k (y.1, (√r)⁻¹ • y.2) →
      VortexLine.energy (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun y k => (E s).form y fun _ => (E s).frame k y) (W s) (y.1, (√r)⁻¹ • y.2) ≤ C₀ →
      ∃ (γ : M → ℂ) (V' : M → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ γ ∧
        (∀ p ∈ Q, ∀ᶠ q in 𝓝 p, ‖γ q‖ = 1) ∧
          IsNearbyOver he u v m (7 * τ) √r A' φ Q V' (gaugeField he u γ y) := by
  -- the frame
  obtain rfl := hEf.trans R.frame_first
  have hun : direction he u = n := hu ▸ ExactField.direction_eq hn1
  have hs₁ := hs₀.congr hEf hEG
  rw [hun] at hs₁
  obtain ⟨c₁, D, R₁, hc₁, hR₁⟩ := hs₁.exists_forall_isMonopole hD hx hE hv hn hn1
    (fun s hs y hy => hEO s hs y (hZO y (hRz ▸ .inr hy))) (B := Q)
    (fun y hy => hZQ (show (0, y) ∈ R.zeros from hRz ▸ (hEG ▸ hy))) hε₀ hW C₀
  obtain ⟨Q', hQ'O, hQ', H⟩ := exists_isNearbyOver_of_hasPhaseNear (he := he) (u := u)
    (hu ▸ (E 0).contMDiff_vector_comp hn) (hu ▸ (E 0).vector_ne_zero hn1) (max K₀ D) hc₁ hQ hO hQO
  by_contra h
  choose r hr v m A' φ V hst ζ hζ hx₁ s hs y hy hyl hyE hyn using fun i : ℕ => by
    have h1 := frequently_atTop.1 (not_eventually.1 h) i
    push Not at h1
    exact h1
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨K₁, hP⟩ := hz.exists_hasPhaseNear hT hRG hs₀ hRz hRs hδ₁ hη₁ hR hD hBc hH hs' hx hE hv hEf
    hEG hn hn1 hu h₁ hW hO hEO hZO hRO hFO hε₀ hrt hs (.of_forall fun i => ⟨hy i, hyl i, hyE i⟩)
    hQ' hQ'O
  obtain ⟨X, δ, ρ₀, hX, hδ, H⟩ := H τ hτ hτ1 K₁
  obtain ⟨i, h1, h4, h5, h6⟩ := ((hP δ X hδ hX).and ((hrt.eventually_ge_atTop R₁).and
    ((hrt.eventually_gt_atTop 0).and
      ((Real.tendsto_sqrt_atTop.comp hrt).eventually_ge_atTop ρ₀)))).exists
  have h7 := Real.sqrt_pos.2 h5
  obtain ⟨h8, h9⟩ := hR₁ (r i) h4 (s i) (hs i) (y i) (hy i) (hyl i) (hyE i)
  obtain ⟨γ, V', hγ, hγ1, hV'⟩ := H √(r i) (r i • G.field) (v i) (m i) ![] (A' i) (φ i) (V i)
    (gaugeField he u (ζ i) (x₁ (r i))) h6 ((hst i).mono (le_max_left _ _) h7) (hx₁ i)
    (E (s i)).isFrame (fun y => (E (s i)).vector (n y) y) (r i • (E (s i)).field) (y i)
    ⟨hO, fun y hy k => ((hEO _ (hs i) y hy).1 k).symm,
      fun y _ => (congrFun hun y).trans (congrFun (ExactField.direction_eq hn1) y).symm,
      fun y hy => congrArg (r i • ·) ((hEO _ (hs i) y hy).2.trans (congrFun hEG y)).symm⟩ h8
    (fun t p hp => by
      rw [Real.sq_sqrt h5.le]
      exact (h1 t p hp).gaugeField (fun y => hun ▸ hn1 y) (hζ i)) fun p hp => by
      obtain ⟨h9, h10⟩ := h9 p fun h => hp.2 (interior_subset h)
      exact ⟨h9.trans (by gcongr; exact le_max_right _ _), h10⟩
  exact hyn i γ V' hγ hγ1 hV'

end

/-- **Monopoles near a generator** are sums of an approximate solution and slowly small variations,
up to gauge transformations of the three-manifold. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_exists_isNearbyOver_univ :
    ∀ᶠ r in atTop, ∀ (v m : M → Fin 3 → ℝ) (A' φ : M → ℍ[ℝ]) (V : M → SpinorPair),
      IsMovingStart he u (fun _ => r • G.field) (fun _ => v) (fun _ => m) K₀ τ √r (fun _ _ => 1)
        ![] (fun _ => A') (fun _ => φ) →
      ∀ γ ∈ gaugeGroup M, IsNearbyEnd e (1 / 16) √r A' φ V (gaugeField he u γ (x₁ r)) → ∀ y,
      IsStationary (E 0).isFrame (fun y => (E 0).vector (n y) y)
        (fun _ => (r • (E 0).field, 0)) y →
      F.HasLabel n ε₀ x k (y.1, (√r)⁻¹ • y.2) →
      VortexLine.energy (E 0).isFrame (fun y => (E 0).vector (n y) y)
        (fun y k => (E 0).form y fun _ => (E 0).frame k y) (W 0) (y.1, (√r)⁻¹ • y.2) ≤ C₀ →
      ∃ γ ∈ gaugeGroup M, ∃ V' : M → SpinorPair,
        IsNearbyOver he u v m (7 * τ) √r A' φ univ V' (gaugeField he u γ y) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  filter_upwards [hz.eventually_exists_isNearbyOver hT hRG hs₀ hRz hRs hδ₁ hη₁ hR hD hBc hH hs' hx
    (hE.hasMildZeros 0 h0).isMildPath_const (fun _ _ => hv 0 h0) hEf hEG hn hn1 hu h₁
    (W := fun _ => W 0) (τ' := fun _ => τ' 0) (fun _ => hW 0) hε₀ K₀ C₀ hτ hτ1 isOpen_univ
    (fun _ _ _ _ => ⟨fun _ => rfl, rfl⟩) (fun _ _ => trivial) (fun _ => subset_univ _)
    (subset_univ _) isCompact_univ (by simp) subset_rfl] with r h1 v m A' φ V hs ζ hζ hV y hy hyl
      hyE
  obtain ⟨γ, V', h2, h3, h4⟩ := h1 v m A' φ V hs ζ hζ hV 0 h0 y hy hyl hyE
  exact ⟨γ, ⟨h2, fun y => (h3 y trivial).self_of_nhds⟩, V', h4⟩

include hO hEO hZO hRO hFO

/-- **A path of monopoles near a generator** is near an approximate solution in gauges that change
continuously. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_exists_continuous_isNearbyOver
    [ConnectedSpace M] {Q : Set M}
    (hQ : IsCompact Q) (hZQ : {y | (0, y) ∈ R.zeros} ⊆ interior Q) (hQO : Q ⊆ O) {τ₂ τ₁ : ℝ}
    (hτ₂ : 7 * τ ≤ τ₂) (hτ₁ : 2 * τ₂ < τ₁) (hτ₁' : τ₁ ≤ 1 / 4) :
    ∀ᶠ r in atTop, ∀ (v m : M → Fin 3 → ℝ) (A' φ : M → ℍ[ℝ]) (V : M → SpinorPair),
      IsMovingStart he u (fun _ => r • G.field) (fun _ => v) (fun _ => m) K₀ τ √r (fun _ _ => 1)
        ![] (fun _ => A') (fun _ => φ) →
      ∀ γ ∈ gaugeGroup M, IsNearbyEnd e (1 / 16) √r A' φ V (gaugeField he u γ (x₁ r)) →
      ∀ z : ℝ → MonopoleFloer.Field M,
      (∀ s ∈ Icc (0 : ℝ) 1, IsStationary (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun _ => (r • (E s).field, 0)) (z s) ∧
        F.HasLabel n ε₀ x k ((z s).1, (√r)⁻¹ • (z s).2) ∧
        VortexLine.energy (E s).isFrame (fun y => (E s).vector (n y) y)
          (fun y k => (E s).form y fun _ => (E s).frame k y) (W s) ((z s).1, (√r)⁻¹ • (z s).2) ≤
            C₀ ∧
        ∀ k, Tendsto (fun t => fieldNorm e k (z t - z s)) (𝓝[Icc 0 1] s) (𝓝 0)) →
      (∃ V₀, IsNearbyOver he u v m τ₂ √r A' φ univ V₀ (z 0)) →
      ∃ (j : ℕ) (f : Fin j → M → ℝ) (κ : Fin j → ℝ → ℝ) (V' : ℝ → M → SpinorPair),
        (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i) ∧ Continuous (κ i) ∧ κ i 0 = 0) ∧
        ContinuousOn (fun p : ℝ × M => V' p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, IsNearbyOver he u v m τ₁ √r A' φ Q (V' s)
          (gaugeField he u (fun y => exp ((∑ i, κ i s * f i y : ℝ) * I)) (z s)) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨Q', hQ', hQQ', hQ'O⟩ := exists_compact_between hQ hO hQO
  have hun : direction he u = n := by
    obtain rfl := hEf.trans R.frame_first
    exact hu ▸ ExactField.direction_eq hn1
  obtain ⟨ρ₀, H⟩ := exists_continuous_isNearbyOver he (u := u) (hun ▸ hn) (fun y => hun ▸ hn1 y) K₀
    hQ.isClosed isOpen_interior hQQ' (τ := τ₂) (τ' := τ₁) (by linarith) hτ₁ hτ₁'
  filter_upwards [hz.eventually_exists_isNearbyOver hT hRG hs₀ hRz hRs hδ₁ hη₁ hR hD hBc hH hs' hx
    hE hv hEf hEG hn hn1 hu h₁ hW hε₀ K₀ C₀ hτ hτ1 hO hEO hZO hRO hFO hQ'
    (hZQ.trans (interior_mono (hQQ'.trans interior_subset))) hQ'O,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop ρ₀, eventually_ge_atTop 1] with r h1 hr hr1 v m A'
      φ V hs ζ hζ hV z hz ⟨V₀, hV₀⟩
  have hr1' : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  refine H √r τ (r • G.field) v m (fun _ _ => 1) ![] A' φ V₀ z hr hs
    (fun s hs => ⟨(hz s hs).1.smooth, (hz s hs).2.2.2⟩)
    (hV₀.mono hr1' le_rfl (subset_univ _)) fun s hs' => ?_
  obtain ⟨h2, h3, h4, -⟩ := hz s hs'
  obtain ⟨γ, V', h5, h6, h7⟩ := h1 v m A' φ V hs ζ hζ hV s hs' _ h2 h3 h4
  exact ⟨γ, V', fun y hy => ⟨h5 y, (h6 y (interior_subset hy)).self_of_nhds⟩,
    h7.mono hr1' hτ₂ interior_subset⟩

end SeibergWitten.HeegaardPlug
