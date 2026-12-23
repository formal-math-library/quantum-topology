/-
The zeros of exact lines that follow a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LateSheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCurrents
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLimit

/-!
# The zeros of exact lines that follow a disc

Solutions for larger and larger multiples of a moving field follow the disc of this field, and have
the same clocks as solutions whose zeros tend to the surface of the disc. Then their own zeros tend
to this surface, too: the limit currents vanish off the surface, also if the solutions are moved in
the time.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_hasZeroLimit`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
include hD hF hw hA hd hd1 hqT ht hpos hshort

/-- **Exact lines that follow a disc have their zeros on its surface**, if they have the same clocks
as lines with this property. -/
theorem exists_forall_hasZeroLimit {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : J} {m : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (D : RegularDisc p a b (c.symm 0) (q x) (q y) u m)
    {Cl : Fin m → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hCl : D.AreClocks Cl)
    (h0 : ∀ j, Nonempty (RegularDisc p a b (c.symm 0) (q j) (q j) (.const _ (q j)) 0)) {κ ℓ : ℝ}
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun η N =>
        ∀ (K : ℝ) (v : (y : M) → TangentSpace (𝓡 3) y) (G : Fin 2 → ExactField o) (k : Fin 2 → ℕ)
          (δ' η' : ℝ)
          (R : N.RigidSurface K κ ℓ C₁ η (fun ζ => stripForm u (ζ.re, ζ.im)) v (G 0) (G 1) (q x)
            (k 0) (k 1) m δ' η'), R.HasClocks Cl → direction N.isFrame v = d →
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
            (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, D.isWhitneyDisk⟩) ((k 1 : ℤ) - k 0) →
          ∀ (r : ℕ → ℝ) (z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M),
          (∀ j, R.IsFollowedBy ε₀ c₀ D₀ q C₀ V u (x, k 0) (y, k 1) r (z j)) →
          (∀ i j,
            curvatureMean N.isFrame v (R.weight j) (R.test j) (z 0 i) =
            curvatureMean N.isFrame v (R.weight j) (R.test j) (z 1 i)) →
          (∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
            HasZeroLimit N.isFrame v D₀ r (fun i => R.perturbation (r i)) σ (z 1)) →
          ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
            HasZeroLimit N.isFrame v D₀ r (fun i => R.perturbation (r i)) σ (z 0) := by
  obtain ⟨ε₁, hε₁, h3⟩ := exists_forall_vanishesOn_surface hD hF hw hA hd hd1 hqT ht hshort D
    hCl h0 hκ hℓ C₁ C₀
  obtain ⟨ε₂, hε₂, h4⟩ := exists_forall_integral_energyDensity_le hD hF hw hA hd hd1 hqT ht hpos
    hshort D.isWhitneyDisk D.isHolomorphicDisk C₀
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ hε₀ hfine c₀ D₀ hc => ?_⟩
  obtain ⟨V₂, hV₂, h4⟩ := h4 ε₀ (hε₀.trans_le (min_le_right _ _)) hfine c₀ D₀ hc
  have h5 : HoldsForFineFields F w A P ν ε δ fun {n _ _ μ _} _ _ =>
      μ ∈ Ioo 0 (2 * ℓ) ∧ ε n ∈ Ioo 0 (1 / 2) :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ =>
      (hA.tendsto.eventually_lt_const one_half_pos).mono fun n hn => .of_forall fun _ _ _ _ =>
        .of_forall fun _ => .of_forall fun _ => by
          filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 * ℓ by positivity)] with μ hμ N hN
            using ⟨hμ, hA.pos_left n, hn⟩⟩
  filter_upwards [h3 ε₀ (hε₀.trans_le (min_le_left _ _)) hfine c₀ D₀ hc, h4,
    h5.and (hA.holds_runsForward hF hD hw hshort)] with ρ h3 h4 h5
  filter_upwards [h3, h4, h5] with δ₁ ⟨V₁, hV₁, h3⟩ h4 h5
  refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, ((h3.and h4).and h5).mono fun {n _ _ μ _} η N _ h => ?_⟩
  obtain ⟨⟨h3, h4⟩, ⟨hμ, hε⟩, hrun⟩ := h
  intro K v G k δ' η' R hR hv hk r z hz hmean hz1 σ hσ hσ0
  obtain ⟨C', hC'⟩ := hrun R.isGuided R.isMovingField
  obtain ⟨D', hD'⟩ := R.isMovingField.exists_isMeanField (R.isGuided.frame_eq 0)
  have h6 := h3 K v G k δ' η' R hR hv hk r z (fun j => (hz j).mono inter_subset_left) hmean hz1
  obtain ⟨E, Q, hE, rfl, hQ⟩ := (hz 0).exists_followDisc
  obtain ⟨C, hC⟩ := h4 N.isFrame hC' hv _ _ hk E Q (hv ▸ hE.mono inter_subset_right) (z 0) 0 _ D'
    (fun i => hD' (Real.log (Q.strength i) ^ 2) (sq_nonneg _)) (fun i => by simp [hQ])
    (hz 0).isFlowOn (hz 0).integral_le
  refine R.isMovingField.hasZeroLimit ((R.isMovingField.frame_eq 0).symm.trans
    (R.isGuided.frame_eq 0)) (by rwa [hv]) (by rwa [hv]) Q.tendsto_strength (hz 0).isFlowOn hC
    (hz 0).integral_le (fun s φ F₀ hφ hs => ?_) hσ hσ0
  rcases hs with ⟨rfl, rfl⟩ | hs
  · obtain ⟨ψ, hψ, h8⟩ := h6 0 φ _ _ hφ (.inl ⟨rfl, rfl, rfl⟩)
    exact ⟨ψ, R.zeros, hψ, fun p hp => ⟨fun _ => p, tendsto_const_nhds, .of_forall fun i => by
      simpa using hp⟩, h8⟩
  -- lines that are moved to early or to late times
  obtain ⟨i, hsi, rfl⟩ : ∃ i : Fin 2, Tendsto s atTop (![atBot, atTop] i) ∧
      F₀ = fun _ => (G i).field := by
    rcases hs with hs | hs
    exacts [⟨0, hs⟩, ⟨1, hs⟩]
  obtain ⟨x', hx'⟩ := R.exists_isStill
  obtain ⟨ψ, hψ, h8⟩ := h6 s φ _ _ hφ (.inr ⟨i, hsi, rfl, x' i, (hx' i).2, rfl⟩)
  have hsψ := hsi.comp hψ.tendsto_atTop
  refine ⟨ψ, _, hψ, fun p hp => ?_, h8⟩
  rcases hp with hp | hp | ⟨hk1, t, ht⟩
  · have hcurve : R.curve = fun j => (N.guide j (R.edge j)).curve := funext R.curve_eq
    obtain ⟨p', hp', h9⟩ := N.exists_tendsto_surface D.isWhitneyDisk hA.pos hA.isSqueeze R.isEdge
      hμ hε (hA.pos_right n) hκ (l := ![atBot, atTop] i)
      (by fin_cases i <;> simp) (hx' i).2 hsψ hp
    exact ⟨p', hp', h9.mono fun n hn => .inl (hcurve ▸ hn)⟩
  · exact ⟨fun _ => p, tendsto_const_nhds, .of_forall fun n => .inr (.inl hp)⟩
  · by_cases hk0 : k 0 = 0
    · obtain rfl : i = 1 := by
        fin_cases i
        exacts [absurd hk0 hk1, rfl]
      obtain ⟨p', hp', h9⟩ := R.exists_tendsto_short hk0 hk1 hsψ p.1 t
      exact ⟨p', by rwa [ht] at hp', h9.mono fun n hn => .inl hn⟩
    · exact ⟨fun _ => p, tendsto_const_nhds, .of_forall fun n => .inr (.inr ⟨hk0, t, ht⟩)⟩

end SeibergWitten.HeegaardPlug
