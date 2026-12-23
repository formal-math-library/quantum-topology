/-
The clocks of exact lines that pass a page outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassingLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneTimes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZerosOfLimit

/-!
# The clocks of lines that pass a page

We compare two families of exact lines for larger and larger multiples of a field that does not
move, which pass a page outside the plug. The means of their curvature over a clock outside the plug
differ like the integrals over the pages.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_exists_planes`: the pages and clocks of two families.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

omit [T2Space M] in
/-- Large sequences for static fields. -/
private theorem isLargeSequence_const {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {v : (x : M) → TangentSpace (𝓡 3) x} {G : M → Fin 3 → ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ G) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ i, IsFlowOn he v (fun _ _ => (r i • G, 0)) univ (z i))
    (hE : ∃ E, ∀ᶠ i in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he v
      (fun _ => r i • G) (z i) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤ E * r i) :
    IsLargeSequence he v (fun _ _ => G) (fun _ => G) r z := by
  have h1 : HasBoundedDerivs e fun _ => G := (IsSteady.const he hG).toHasBoundedDerivs
  obtain ⟨C₁, h2⟩ := h1.exists_derivSize_le he 1
  obtain ⟨C₃, h3⟩ := h1.exists_derivSize_le he 3
  exact ⟨hr, fun _ => h1.1, h1.1, hz, fun _ _ => tendsto_const_nhds, ⟨max C₁ C₃,
    fun t y => (h2 t y).trans (le_max_left _ _), fun _ => .of_forall fun _ t _ y =>
      (h3 t y).trans (le_max_right _ _)⟩, hE.imp fun _ h s => h.mono fun _ h => h s⟩

omit [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] in
/-- The pages outside the plug do not meet the lines of a generator, and there the fields do not
vanish. -/
private theorem IsAligning.holds_notMem_surface (hA : IsAligning F w A P ν ε δ δ₀)
    (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (C : ℝ) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o), (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C) →
        N.IsStill η x' G → ∀ σ : ℂ, σ.im ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ p ∈ (F n).plane σ,
          N.field p.2 ≠ 0 ∧
            p ∉ N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) := by
  have hT := hD.lt
  have h1 : HoldsForFineFields F w A P ν ε δ fun {n _ H μ B} _ _ =>
      (∀ y ∈ A n, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
        (F n).winding y = exp (2 * π / T * (t * I))) ∧ ε n ∈ Ioo 0 (1 / 2) ∧ 0 < μ ∧
          H.radius 0 < B := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    filter_upwards [hA.eventually_time (1 / 8) (by norm_num),
      hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n h1 h2
    refine .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
      .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ N hN
      using ⟨by simpa only [hF.winding_eq n] using h1, ⟨hA.pos_left n, h2⟩, hμ, hB⟩
  refine (h1.and (hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => |C|)
    fun _ => abs_nonneg C)).mono fun {n _ _ _ _} η N _ h x' G hx' hG σ hσ p hp => ?_
  obtain ⟨⟨hAt, hε, hμ, hB⟩, K, hK⟩ := h
  obtain ⟨-, -, hG'⟩ := hK x x' G hx (fun j => ⟨(hx' j).1, (hx' j).2.trans (le_abs_self C)⟩) hG
  have h2 := PlugField.mem_slice_of_mem_plane hp
  have h3 := (F n).notMem_of_mem_slice (by linarith) hAt hσ h2
  refine ⟨fun h0 => ?_, fun h => hG'.notMem_slice hμ hε hB hAt (by linarith) hσ h h2⟩
  have h4 := N.field_eq_of_notMem (hA.isClosed n) hB h3
  rw [← h4.1, h0] at h4
  simpa using h4.2

/-- **Two families of exact lines that pass a page** have pages, after the choice of a subsequence,
and all their clocks differ like the integrals over the pages. If the zeros of a family are known to
tend to the lines of the generator and a page, this is its page. -/
theorem exists_forall_exists_planes (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {x : SymmetricProductSpace S g}
    (D : RegularDisc p a b (c.symm 0) x x (.const _ x) 0) {k : ℕ} (hk : (k + 1 : ℕ) < T)
    (hu : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x u),
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) 0 → ∀ w, u w = x) (C : ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ D₀ R₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        ∀ (v : (y : M) → TangentSpace (𝓡 3) y) (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o),
          direction N.isFrame v = d → (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C) → N.IsStill η x' G →
        ∀ (r : ℕ → ℝ) (z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M) (Q : Fin 2 → PathSequence o),
          (∀ j, (Q j).PassesPage (F n) (A n) d ε₀ D₀ R₀ x k ∧ (Q j).strength = r ∧
            (∀ i, (Q j).path i = scaledPath (r i) (z j i)) ∧
            (∀ i, IsFlowOn N.isFrame v (fun _ _ => (r i • G.field, 0)) univ (z j i)) ∧
            ∀ i s t, s ≤ t →
              ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z j i) t) ^ 2 ≤ D₀ * r i) →
        ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (σ₀ : Fin 2 → ℂ),
          (∀ j, (σ₀ j).im ∈ Icc (11 / 4) (13 / 4)) ∧
          (∀ j, IsFieldSequence (F n) ((F n).inner (ε n))ᶜ (ε n) D₀ ((Q j).comp hφ)) ∧
          (∀ (j : Fin 2) (q : ℂ × ℂ), (σ₀ j + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
            ((Q j).comp hφ).TendstoAt ((F n).planeMap (σ₀ j)) (fun _ z => if z = 0 then 1 else 0)
              q) ∧
          (∀ (j : Fin 2) (σ : ℝ → M → ℍ[ℝ]), HasBoundedDerivs N.frame σ →
            (∀ p ∈ N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) ∪
              (F n).plane (σ₀ j) ∪ {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2},
              σ p.1 p.2 = 0) →
            HasZeroLimit N.isFrame v D₀ (r ∘ φ) (fun i _ => r (φ i) • G.field) σ (z j ∘ φ)) ∧
          (∀ (j : Fin 2) (σ₁ : ℂ), σ₁.im ∈ Icc (11 / 4) (13 / 4) →
            (∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ →
              (∀ p ∈ N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) ∪
                (F n).plane σ₁ ∪ {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, (F n).short (t, 0) = p.2},
                σ p.1 p.2 = 0) →
              HasZeroLimit N.isFrame v D₀ r (fun i _ => r i • G.field) σ (z j)) → σ₀ j = σ₁) ∧
          ∀ (w₁ : ℝ → ℝ) (θ : M → Fin 3 → ℝ), ContDiff ℝ ∞ w₁ → HasCompactSupport w₁ →
            ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ →
            tsupport θ ⊆ (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} →
            let V := (F n).planeIntegral N.isFrame (fun t y => w₁ t • θ y, 0)
            Tendsto (fun i => curvatureMean N.isFrame v w₁ θ (z 0 (φ i)) -
              curvatureMean N.isFrame v w₁ θ (z 1 (φ i))) atTop
                (𝓝 (4 * π * (V (σ₀ 1) - V (σ₀ 0)))) := by
  have hx := (FloerAnalysis.mem_inter_of_isWhitneyDisk D.isWhitneyDisk).1
  have hT := hD.lt
  have hI : Icc (11 / 4 : ℝ) (13 / 4) ⊆ Ioo (5 / 2) (T + 1 / 2) :=
    Icc_subset_Ioo (by norm_num) (by linarith)
  obtain ⟨ε₁, hε₁, h1⟩ :=
    exists_forall_exists_plane hD hF hw hA hd hd1 ht hpos hshort D hk hu C
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine D₀ R₀ => ?_⟩
  refine (((h1 ε₀ hε₀ hfine D₀ R₀).and (hA.exists_integral_energyDensity_le_page hD hF hw hd hd1 ht
    hpos hshort hx k hfine C D₀ R₀)).and (hA.holds_notMem_surface hD hF hw hx C)).mono ?_
  rintro n _ _ _ _ η N - ⟨⟨h1, h2⟩, h3⟩ v x' G hv hx' hG r z Q hQ
  have hr (j : Fin 2) : (Q j).strength = r := (hQ j).2.1
  have hz (j : Fin 2) (i : ℕ) : (Q j).path i = scaledPath ((Q j).strength i) (z j i) :=
    hr j ▸ (hQ j).2.2.1 i
  have hflow (j : Fin 2) (i : ℕ) :
      IsFlowOn N.isFrame v (fun _ _ => ((Q j).strength i • G.field, 0)) univ (z j i) :=
    hr j ▸ (hQ j).2.2.2.1 i
  have hD₀ (j : Fin 2) (i : ℕ) (s t : ℝ) (hst : s ≤ t) :
      ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z j i) t) ^ 2 ≤ D₀ * (Q j).strength i :=
    hr j ▸ (hQ j).2.2.2.2 i s t hst
  -- both families have planes
  obtain ⟨φ, hφ, σ0, h0, hT0, hZ0⟩ := h1 v x' G hv hx' hG (z 0) (Q 0) (hQ 0).1 (hz 0) (hflow 0)
    (hD₀ 0)
  obtain ⟨ψ, hψ, σ1, h1, hT1, hZ1⟩ := h1 v x' G hv hx' hG (z 1 ∘ φ) ((Q 1).comp hφ)
    ((hQ 1).1.comp hφ) (fun i => hz 1 (φ i)) (fun i => hflow 1 (φ i)) (fun i => hD₀ 1 (φ i))
  -- late members
  choose hAi hsame hi₀ hE using fun j => h2 hv hx' hG (hQ j).1 (hz j) (hflow j) (hD₀ j)
  choose i₀ hi₀ using hi₀
  have hθ' : StrictMono fun i => i + (i₀ 0 + i₀ 1) := strictMono_id.add_const _
  have hψθ := hψ.comp hθ'
  have hχ := hφ.comp hψθ
  set χ := φ ∘ ψ ∘ fun i => i + (i₀ 0 + i₀ 1)
  have hi (j : Fin 2) : i₀ j ≤ χ 0 := by
    have h5 : 0 + (i₀ 0 + i₀ 1) ≤ χ 0 := (hφ.comp hψ).le_apply
    revert j
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hzero {j : Fin 2} {ζ : ℕ → ℕ} {σ : ℝ → M → ℍ[ℝ]} (h : HasZeroLimit N.isFrame v D₀
      ((Q j).strength ∘ ζ) (fun i _ => (Q j).strength (ζ i) • G.field) σ (z j ∘ ζ)) {ξ : ℕ → ℕ}
      (hξ : StrictMono ξ) : HasZeroLimit N.isFrame v D₀ (r ∘ ζ ∘ ξ)
        (fun i _ => r (ζ (ξ i)) • G.field) σ (z j ∘ ζ ∘ ξ) := by
    rw [hr] at h
    have h6 := hξ.tendsto_atTop
    exact ⟨h6.eventually h.eventually_flow, h6.eventually h.eventually_integral_le, fun δ hδ =>
      h6.eventually (h.eventually_isVacuumOff δ hδ)⟩
  have hτ : ∀ j, (![σ0, σ1] j).im ∈ Icc (11 / 4) (13 / 4) := Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hτT : ∀ (j : Fin 2) (q : ℂ × ℂ), (![σ0, σ1] j + q.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
      ((Q j).comp hχ).TendstoAt ((F n).planeMap (![σ0, σ1] j))
        (fun _ z => if z = 0 then 1 else 0) q :=
    Fin.forall_fin_two.2 ⟨fun q hq => (hT0 q hq).comp_of_strictMono hψθ,
      fun q hq => (hT1 q hq).comp_of_strictMono hθ'⟩
  have hR (j : Fin 2) := PathSequence.shift_zero ((Q j).comp hχ) ▸ hi₀ j χ hχ 0 fun i =>
    (hi j).trans (hχ.monotone i.zero_le)
  refine ⟨χ, hχ, ![σ0, σ1], hτ, hR, hτT, Fin.forall_fin_two.2 ⟨fun σ hσ hσ0 =>
    hzero (hZ0 σ hσ hσ0) hψθ, fun σ hσ hσ0 => hzero (hZ1 σ hσ hσ0) hθ'⟩, fun j σ₁ hσ₁ hZ => ?_,
      fun w₁ θ hw₁ hwc hθ hθs => ?_⟩
  · set τ := ![σ0, σ1] j
    by_contra hne
    have hq := hI (hτ j)
    have hq' : (τ + (0 : ℂ)).im ∈ Ioo (5 / 2) (T + 1 / 2) := by rwa [add_zero]
    have hsrc {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (5 / 2) (T + 1 / 2)) : q ∈ (F n).back.source := by
      rw [(F n).back_source]
      exact ⟨⟨by linarith [hq.1], hq.2⟩, fun h => absurd h (not_le.2 hq.1)⟩
    have hp : (F n).planeMap τ (0, 0) = (τ.re - (F n).backHeight 0, (F n).back (0, τ.im)) := by
      rw [(F n).planeMap_eq, add_zero]
    have hpA : ((F n).planeMap τ (0, 0)).2 ∉ ((F n).inner (ε n))ᶜ := by
      rw [hp]
      exact fun h => (hR j).disjoint.notMem_of_mem_left h (.inl ((F n).back.map_source (hsrc hq)))
    have hpσ : (F n).planeMap τ (0, 0) ∉ (F n).plane σ₁ := fun h => hne <| by
      have h5 : (F n).planeMap τ (0, 0) ∈ (F n).plane τ := by
        rw [PlugField.plane_eq_range hT hq]
        exact ⟨0, ((F n).planeMap_zero 0).symm⟩
      refine injOn_exp_div (T := T) (a := 11 / 4) (b := 7 / 2) (by linarith) (by linarith)
        ⟨(hτ j).1, by linarith [(hτ j).2]⟩ ⟨hσ₁.1, by linarith [hσ₁.2]⟩ ?_
      simpa only [mul_div_right_comm] using h5.symm.trans h
    have h5 := (hR j).eventually_notMem_smallSet (he := N.isFrame) (u := v) (E := D₀) (r := r)
      (W := fun i _ => r i • G.field) (z := z j) hχ (fun i => ⟨congrFun (hr j) _, (hQ j).2.2.1 _⟩)
      (fun i t x hx => congrArg (r i • ·) ((hsame j).field_eq x fun h => hx (hAi j h)))
      (Z := {q | q.2 ∈ (F n).back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} ∧ q ∉ (F n).plane σ₁}ᶜ)
      (IsOpen.isClosed_compl (.inter (((F n).back.isOpen_image_of_subset_source
        (isOpen_Ioo.preimage continuous_snd) fun q hq => hsrc hq).preimage continuous_snd)
          PlugField.isClosed_plane.isOpen_compl))
      (fun σ hσ hσZ => hZ σ hσ fun p hp => hσZ p fun h => ?_)
      (p := (F n).planeMap τ (0, 0)) (fun h => h ⟨⟨(0, τ.im), hq, by rw [hp]⟩, hpσ⟩) hpA
    · have h6 := (hτT j (0, 0) hq').eq_zero_iff ((hR j).isSteadyAt hpA)
        ((F n).isBox_planeMap.map_nhds (F n).isComplexChart_planeMap.isOpen
          ((F n).mem_back_source_of_mem hq' hT 0))
      simpa using h6.2 h5
    · obtain ⟨⟨q, hq, hqp⟩, hp'⟩ := h
      let s : ℂ := ⟨p.1 + (F n).backHeight q.1, q.2⟩
      have hs : s.im ∈ Ioo (5 / 2) (T + 1 / 2) := hq
      have h6 : p ∈ (F n).plane s := by
        rw [PlugField.plane_eq_range hT hs]
        exact ⟨q.1, ((F n).backMap_eq _ _).trans (Prod.ext (add_sub_cancel_right _ _) hqp)⟩
      obtain ⟨h7, h8⟩ := h3 x' G hx' hG s hs p h6
      exact hp.elim (fun h => h.elim h8 hp') fun h => h.elim h7 fun ⟨_, t, ht⟩ =>
        PlugField.ne_short_of_mem_plane h6 t ht.symm
  have hQr (j : Fin 2) : Tendsto (r ∘ χ) atTop atTop :=
    (hr j ▸ (Q j).tendsto_strength).comp hχ.tendsto_atTop
  refine tendsto_curvatureMean_sub (u := v) (Q := fun j => (Q j).comp hχ) (z := fun j => z j ∘ χ)
    (r := r ∘ χ) (hv ▸ hd) (hv ▸ hd1) (fun j => isLargeSequence_const G.contMDiff (hQr j)
      (fun i => hr j ▸ hflow j (χ i)) ?_) hR (hA.isClosed n)
    ((hA.handles_subset n).trans interior_subset) (hAi 0) (fun j => ?_) (fun j i => ?_) hw₁ hwc hθ
    hT hθs (fun j => ?_) ?_
  · obtain ⟨E, hE⟩ := hE j
    exact ⟨E, (hχ.tendsto_atTop.eventually hE).mono fun i hi => hr j ▸ hi⟩
  · exact hsame j
  · exact (hz j (χ i)).trans (hr j ▸ rfl)
  · exact hI (hτ j)
  · exact hτT

end SeibergWitten.HeegaardPlug
