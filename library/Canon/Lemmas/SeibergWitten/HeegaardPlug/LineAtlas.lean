/-
The wide strips of lines near the surfaces of holomorphic discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscStripParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSection

/-!
# The wide strip of a line

A line near the surface of a holomorphic disc comes with a normal section of this surface. So it is
a setting of the disc, and its pages and sheets are a wide strip.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_lineStrip`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Manifold MeasureTheory Metric FurtherProofs.InstantonKnot
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {H : Handle w d} {l a₀ a₁ b₁ : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ : ℝ}

/-- **A line near the surface of a disc has a wide strip.** The pages and the sheets of the disc are
an atlas of the section of the line; its walls are slow, they are constant behind the ends, and they
are barriers if the edges of the handle are raised. -/
theorem IsDiscPlan.exists_lineStrip (hD : IsPlugDiagram a b c T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S}
    {x y : SymmetricProductSpace S g} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {n : ℕ} (R₀ : RegularDisc p a b s x y f n)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X) {ℓ' : ℝ}
    (hℓ' : 0 < ℓ') (hℓ : ℓ' ≤ ℓ / 4) {G₀ : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : IsWideFrame R₀ P ν X ℓ' G₀) {Ax : Fin g ⊕ Fin g → EdgeAxis w d}
    (hA : ∀ j, (Ax j).IsCommon o ι a b c T L H a₀ a₁ b₁ j) {τ : Fin g ⊕ Fin g → ℝ}
    (hτ : ∀ j, (Ax j).point (τ j) = a₁) :
    ∃ K₀ t₀ : ℝ, 0 < K₀ ∧ 0 < t₀ ∧ ∀ K₁ ≥ K₀, ∀ t ≤ t₀,
      -- the fixed field
      ∀ {A : Set M} {H' : Handle w d} {μ B : ℝ} {N : AlignedField F A H' P ν ε δ μ B},
      H.IsRaised H' a₁ b₁ → t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x → 0 < μ → μ ≤ t → μ ≤ ε →
      H.radius (d + 1) + 1 ≤ B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
        F.winding y = exp (2 * Real.pi / T * (t * I))) →
      (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
      -- the places where the disc is not embedded
      ∀ {Z₁ : Set ℂ}, (∀ z ∈ Z₁, z.re ∈ Icc (ℓ' / 2) (1 - ℓ' / 2)) →
      (∀ z : ℂ, discPlace ε μ z ∈ verticalStrip 0 1 →
        ¬((points (stripForm f ((discPlace ε μ z).re, (discPlace ε μ z).im))).Nodup ∧
          c.symm 0 ∉ points (stripForm f ((discPlace ε μ z).re, (discPlace ε μ z).im))) →
        z ∈ interior Z₁) →
      ∃ (r₁ : ℝ) (E : Set ℂ), 0 < r₁ ∧
      (∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior Z₁ → discPlace ε μ z ∈ E) ∧
      -- the surface
      ∀ {C : ℕ → ℝ} {η : ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
        {x' : SymmetricProductSpace S g} {k m n' : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ}
        (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x' k m n' δ₁ η₁
          σ₀),
      0 < η →
      (∀ j s, ∀ t ∈ Ioc (-ℓ) 0,
        R.curve j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) →
      ∀ {W : Set M}, IsOpen W → R.still.carrier ⊆ W →
      (∀ p ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) R.curve, p.2 ∈ W →
        ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) →
      -- the normal section of the line
      ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (l' r c' d' : ℝ) (σ P' B' : ℝ → M → ℍ[ℝ])
        (foot : ℝ × M → ℝ × M) (R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), 0 < l' → 0 < r → r ≤ r₀ →
      let G := simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) fun _ => m
      let Ω := G (S + l') r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}
      let Ω' := Ω ∩ {p | ∀ ζ ∈ σ₀, p ∉ F.plane ζ}
      let Z := {p | p ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) R.curve ∧ p.2 ∉ W ∧
        p ∈ G S (2 * r) (2 / 3)}
      IsCurveSetting N.isFrame u R.unit Ω σ P' B' d' foot R' → IsPositiveMultiple Ω c' R.σ σ →
      -- the potential
      let k₀ : ℝ := (1 - 2 * ε + 2 * μ) / (1 - 2 * ε)
      let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
      let x (r : ℝ) := N.axisPlace fun j => τ j + (r - a₁)
      ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep R₀.chart (complexStructurePath _) (CR.rep R₀.curve)) G₀
          (-μ / (1 - 2 * ε)) k₀ (q.1 + q.2 * I)) →
      -- the pages, the sheets and the walls
      ∃ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X t)
        (π : ℝ × M → ℂ) (N₁ N₁' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ])
        (F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M) (E' k₁ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
        (n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ) (S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ)
        (B : Fin g ⊕ Fin g → Set ℝ) (m₁ c₁ : Fin g ⊕ Fin g → ℂ → ℝ) (B₁ : Fin g → Set ℝ)
        (W₁ W₁' V₁ V₁' : Fin g → ℝ × ℝ →ᵇ ℝ),
      R.IsSetting Ω' Z σ P' B' d' foot R' D ∧ D.IsOverPages (8 * μ) r₁ E ∧
      D.IsMotionMap R₀.chart R₀.curve E π N₁ N₁' ∧
      (∀ j, D.IsEdgeSheet (Ax j) j (K₁ / 2) (x b₁ j) (x a₁ j) (F₁ j) (E' j) (k₁ j) (n₁ j) (n₂ j)
        (S₀ j) (B j) (m₁ j) (c₁ j)) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo (x a₁ (.inr i) - 4 * μ) 0 →
        W₁ i (z.re, z.im) = m₁ (.inr i) z ∧ V₁ i (z.re, z.im) = c₁ (.inr i) z) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (1 - x a₁ (.inl i) + 4 * μ) →
        W₁ i (z.re, z.im) = -m₁ (.inl i) z ∧ V₁ i (z.re, z.im) = c₁ (.inl i) z) ∧
      (∀ i s t, let s' := max (x a₁ (.inr i) - 4 * μ) (min s (1 - x a₁ (.inl i) + 4 * μ))
        W₁ i (s, t) = W₁ i (s', t) ∧ V₁ i (s, t) = V₁ i (s', t)) ∧
      let X₁ := D.edgeSheets F₁ E' k₁ n₂ S₀
      let π₀ (p : ℝ × M) := (-μ / (1 - 2 * ε) : ℝ) + k₀ * π p
      X₁.IsAtlas N.isFrame u R.unit Ω σ P' B' d' foot K₁ (4 * μ) (ℓ' / 2) Z₁
        (edgePlaces (N.axisPlace 0)) (edgePlaces (x a₁)) π₀
        (fun p => (N₁ p).comp ((G₀ ((π p).re, (π p).im)).comp e))
        (fun p => (N₁' p).comp ((G₀ ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e))) S₁ W₁ V₁ ∧
      (∀ O : Set M,
        (∀ p ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) R.curve, p.2 ∉ O) →
        (∀ y, (∀ i, y ∉ N.handle i '' closedBall 0 b₁) → ∀ j, R.cutoff j y = 0) →
        R.still.HasStripParts R.cutoff (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
          (fun _ => m) O W S r σ (4 * μ) (ℓ' / 2) Z₁ (edgePlaces (x b₁)) (edgePlaces (x a₁)) π₀
          X₁) ∧
      (∀ α β : ℝ, (∀ j, α ≤ x a₁ j - 4 * μ ∧ 1 - x a₁ j + 4 * μ ≤ β) →
        (∀ i, IsSlowWall K₁ (3 * (K₁ / 2)) (4 * μ) α β (B₁ i) (W₁ i) (W₁' i) (V₁ i) (V₁' i)) ∧
        ∀ h : ℝ, (K₁ / 2) ^ 2 + |Real.log δ| + d + 2 ≤ h → 2 * h ≤ ∫ x in a₁..b₁, H'.rate x →
          HasBarriers (4 * μ) α β h W₁ V₁ (edgePlaces (N.axisPlace 0)) (edgePlaces (x b₁))
            (edgePlaces (x a₁)) ∧
          ∀ i, IsHighWall (4 * μ) α β (B₁ i) (W₁ i) (edgePlaces (x b₁) i) (edgePlaces (x a₁) i)) ∧
      -- the rays
      (∀ r ≤ H.tubeLength - 1 / 2, (∀ s ≤ r, H.rate s = 1) → ∀ (i : Fin g) (s t : ℝ),
        (s ∈ Icc (edgePlaces (x a₁) i false) (edgePlaces (x r) i false) →
          W₁ i (s, t) = W₁ i (s, 0) ∧ (4 * μ)⁻¹ ≤ W₁ i (s, t) ∧ V₁ i (s, t) = 0) ∧
        (s ∈ Icc (edgePlaces (x r) i true) (edgePlaces (x a₁) i true) →
          W₁ i (s, t) = W₁ i (s, 0) ∧ (4 * μ)⁻¹ ≤ -W₁ i (s, t) ∧ V₁ i (s, t) = 0)) ∧
      ∀ {r₁ r₂ r₃ : ℝ} {S₂ : Set M} {ψ θ θ₀ : M → ℝ}, r₁ ∈ Icc a₁ (H.tubeLength - 1 / 2) →
        r₂ < H.tubeLength - 1 / 2 →
        (∀ j, ∀ r : ℝ, |r - a₁| ≤ 4 → N.handle j (spacePoint (r, 0)) ∈ S₂) →
        (∀ y ∈ W, ψ y = 0 ∧ θ y = 0) →
        (∀ y, ψ y ≠ 0 → ∃ j, ∃ p ∈ closedBall 0 (H.radius 0), p 0 ∈ Icc (a₁ + 4) (r₂ - 4) ∧
          N.handle j p = y) →
        (∀ y, θ y ≠ 0 → θ₀ y ≠ 0) → N.IsEdgeFunction ((1 - 2 * ε) * (ℓ' / 16)) r₁ r₃ θ₀ →
        X₁.HasRays N.isFrame u R.unit σ P' B' d' foot 4 (4 * μ) (ℓ' / 2) (1 - 2 * ε)
          (edgePlaces (x r₁)) (edgePlaces (x r₂)) (edgePlaces (x a₁)) S₂ ψ θ := by
  obtain ⟨K₀, t₁, hK₀, ht₁, h1⟩ := hP.exists_wideStrip hD R₀ hℓ' hℓ hG hA hτ
  have hT : 0 < T := by linarith [hD.lt]
  have hℓ0 := hP.edge_mem_Ioc
  refine ⟨K₀, min t₁ (ℓ / 4), hK₀, lt_min ht₁ (by linarith [hℓ0.1]), ?_⟩
  intro K₁ hK₁ t ht A H' μ B N hH hH' hμ hμt hμε hB hAF hA' hN Z₁ hZ₁ hZb
  obtain ⟨ht₁', ht'⟩ := le_min_iff.1 ht
  have hμℓ := hμt.trans ht'
  obtain ⟨r₁, E, hr₁, hE, h1⟩ := h1 K₁ hK₁ μ ⟨hμ, hμt.trans ht₁'⟩ hZ₁ hZb
  refine ⟨r₁, E, hr₁, hE, fun {C η u G₁ G₂ x' k m n' δ₁ η₁ σ₀} R hη hξ {W} hW hStW hξW => ?_⟩
  obtain ⟨S₀, h2⟩ :=
    R.exists_isSetting hD hF hP hH hH' hμ hμt hμε hη hB hAF hA' hN hξ hW hStW hξW hr₁
  refine ⟨S₀, fun S' hS' => ?_⟩
  obtain ⟨r₀, hr₀, h2⟩ := h2 S' hS'
  refine ⟨min r₀ F.short.radius, lt_min hr₀ F.short.radius_pos, ?_⟩
  intro l' r c' d' σ P' B' foot R' hl' hr hr' G Ω Ω' Z hσ hσσ k₀ e x S₁ hS₁
  obtain ⟨hr₀', hrF⟩ := le_min_iff.1 hr'
  have hB' : H.radius 0 < B := by
    linarith [H.strictMono_radius (show 0 < d + 1 by linarith [hP.two_lt])]
  have hx (r : ℝ) : (fun j => N.axisPlace (fun j => τ j + (a₁ - a₁)) j +
      μ / (1 - 2 * ε) * (r - a₁)) = N.axisPlace fun j => τ j + (r - a₁) := by
    ext j
    simp only [AlignedField.axisPlace]
    ring
  obtain ⟨D, hDs, hDr⟩ := h2 l' r c' d' σ P' B' foot R' hl' hr hr₀' hσ hσσ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := id hDs
  obtain ⟨π, N₁, N₁', F₁, E', k₁, n₁, n₂, S₀, B₀, m₁, c₁, B₁, W₁, W₁', V₁, V₁', hE', hm, hS, hw,
    hw', hend, hat, hwall⟩ := h1 _ ht₁' rfl hDr hS₁
  refine ⟨_, π, N₁, N₁', F₁, E', k₁, n₁, n₂, S₀, B₀, m₁, c₁, B₁, W₁, W₁', V₁, V₁', hDs, hE', hm,
    hS, hw, hw', hend, hat.of_le inter_subset_left (hK₀.trans_le hK₁) le_rfl, fun O hO hχ => ?_,
    hwall, ?_, ?_⟩
  · exact DiscSetting.hasStripParts hP (by linarith) hE' hm hE hS (by linarith) hW hStW
      (fun p hp _ _ => ⟨hp.2.2, hp.2.1, hO p hp.1⟩) hχ
  · intro r hr hr' i s t
    simpa only [x, hx] using DiscSetting.wall_eq hP hS hw hw' hr hr' i s t
  · intro r₁ r₂ r₃ S₂ ψ θ θ₀ hr₁ hr₂ hS₂ hW' hψ hθ hθ₀
    have h3 := DiscSetting.hasRays hP hS (ℓ' := ℓ' / 2) ⟨by linarith, by linarith⟩ hμℓ hr₁ hr₂ hS₂
      (fun t y h0 hy => ?_) hψ hθ (by convert hθ₀ using 1; ring)
    · simpa only [x, hx] using h3
    by_cases hyA : y ∈ W
    · obtain ⟨h4, h5⟩ := hW' y hyA
      exact (hy.elim (· h4) (· h5)).elim
    have h4 : 1 / 2 < ‖F.winding y‖ ∧ ∀ ζ ∈ σ₀, (t, y) ∉ F.plane ζ := by
      by_cases h5 : θ y = 0
      · obtain ⟨j, p, hp, -, rfl⟩ := hψ y (hy.resolve_right (not_not.2 h5))
        have h6 : N.handle j p ∈ (N.handle j).target := (N.handle j).map_source <| by
          rw [(N.isScaled j).source_eq]
          exact closedBall_subset_ball hB' hp
        exact ⟨hN j _ h6, fun ζ hζ h7 => F.notMem_of_mem_slice hT hA' (R.im_mem ζ hζ)
          (PlugField.mem_slice_of_mem_plane h7) (N.handle_subset j h6)⟩
      · exact ⟨not_le.1 fun h6 => hθ y h5 (hθ₀.short_eq h6), fun ζ hζ h7 => hθ y h5 (hθ₀.back_eq
          (mem_biUnion (Ioo_subset_Icc_self (R.im_mem ζ hζ))
            (PlugField.mem_slice_of_mem_plane h7)))⟩
    have h5 {r : ℝ} (hr : r ≤ F.short.radius) : y ∉ F.short.image r := fun h6 =>
      (hF y (image_mono (fun _ h => lt_of_lt_of_le h hr) h6)).not_gt h4.1
    have hR : 1 / 2 * R.tube.radius ≤ F.short.radius := by
      have h6 : R.tube.radius ≤ F.short.radius := R.radius_le
      linarith [R.tube.radius_pos]
    have h6 : (t, y) ∈ Ω := ⟨fun _ => ⟨fun _ => h5 hrF, fun _ _ => h5 hR, fun _ _ => h5 hR⟩,
      fun h6 => hyA (hStW (interior_subset h6))⟩
    have h7 := (R.eq_zero_iff h6.2).1 ((hσσ.eq_zero_iff h6).1 h0)
    obtain h7 := h7.resolve_right fun h8 => by
      have := h4.1
      rw [h8.2, norm_zero] at this
      linarith
    obtain _ | ζ := σ₀
    exacts [h7, h7.resolve_right (h4.2 ζ rfl)]

end SeibergWitten.HeegaardPlug
