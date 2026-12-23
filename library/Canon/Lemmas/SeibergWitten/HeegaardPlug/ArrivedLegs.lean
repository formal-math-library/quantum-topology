/-
The ends of legs at rest arrive at their stops.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedSpinors
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.RefootedCurves

/-!
# The ends of legs at rest

On some parts of a closed path of fields nothing moves near the curve of a static end. The monopoles
near this curve move along the path, and at the next stop they are still near the same curve, now in
the frame of the last field. So they arrive there with a static curve.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.exists_isArrivedEnd`
-/

open ContinuousLinearMap Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)} {G : ExactField (-o)} {e : StopEnd E}
  {X : EndCurve Y (E.genus + 1 - 1)} {k : ℕ}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Two exact fields which are the same near a set. -/
private theorem isSameOn_interior {G G' : ExactField (-o)} {B₀ : Set Y}
    (hG : ∀ᶠ y in 𝓝ˢ B₀, (∀ i, G.frame i y = G'.frame i y) ∧ G.field y = G'.field y) :
    IsSameOn G'.isFrame G.isFrame (fun y => G'.vector (m y) y) (fun y => G.vector (m y) y)
      G'.field G.field (interior B₀) :=
  have h (y : Y) (hy : y ∈ interior B₀) := hG.self_of_nhdsSet y (interior_subset hy)
  ⟨isOpen_interior, fun y hy i => ((h y hy).1 i).symm, fun y _ => by
    rw [ExactField.direction_vector, ExactField.direction_vector], fun y hy => (h y hy).2.symm⟩

/-- The pair near which the monopole at the end of the leg lies. -/
private theorem exists_pair (hX : N.IsEndCurve Ω s k m e X)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {Λ : N.PlugLine s Z vortexProfile e.1.isFrame fun y => e.1.vector (m y) y} (hΛ : Λ.IsStill)
    (hΛn : IsNearExplicit e.1.isFrame (fun y => e.1.vector (m y) y) X.form (Λ.start.A · 0)
      (Λ.start.φ · 0) fun ρ => X.monopole (ρ ^ 2)) {B₀ U : Set Y} (hU : closure U ⊆ interior B₀)
    (hE : ∀ (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (p : EuclideanSpace ℝ (Fin 3)),
      s.roomPart p = 1 → N.handle j p ∈ U)
    (hG : ∀ᶠ y in 𝓝ˢ B₀, (∀ i, G.frame i y = e.1.frame i y) ∧ G.field y = e.1.field y) {δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) : ∀ᶠ r in atTop, ∀ {n n' : Y → Fin 3 → ℝ} {V : Y → SpinorPair}
      {y : MonopoleFloer.Field Y},
      IsStationary G.isFrame (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0)) y →
      IsNearbyOver e.1.isFrame (fun y => e.1.vector (m y) y) n n' (1 / 128) √r (Λ.start.A √r 0)
        (Λ.start.φ √r 0) B₀ V y →
      ∃ (A' φ' : Y → ℍ[ℝ]) (V' : Y → SpinorPair), IsNearbyMean G.frame (1 / 64) δ₁ √r A' φ' V' y ∧
        (∀ X₁ : WideCurve Y (E.genus + 1 - 1), X₁.v = Λ.curve.v → X₁.σ = Λ.curve.σ →
          X₁.P = Λ.curve.P → X₁.B = Λ.curve.B → X₁.μ = Λ.curve.μ →
          X₁.Ω ⊆ Λ.curve.Ω ∩ univ ×ˢ U → X₁.IsNear G.isFrame (fun y => G.vector (m y) y) (1 / 2)
            vortexProfile δ₁ √r (fun _ => A') fun _ => φ') ∧
        ∀ (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (p : EuclideanSpace ℝ (Fin 3)),
          s.roomPart p = 1 → (A' (N.handle j p), φ' (N.handle j p)) =
            N.exchangePair s vortexProfile j.isLeft (m (N.handle j 0)) √r p := by
  obtain ⟨K, hK, hKB, h1⟩ := Λ.exists_isNearbyMean (G' := G) hm1 hΛ (hG.mono fun y h => h.1) hU hE
    (τ := 1 / 128) (τ' := 1 / 64) (by norm_num) hδ₁
  have h2 := ExactField.eventually_norm_snd_le hm hm1 (hX.form_eq ▸ hΛn) hX.isStationary
    (isSameOn_interior hG) hK hKB (τ := 1 / 128) (by norm_num) hδ₁
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually h1, h2] with r hr h3 h4 n n' V y hy hV
  exact h3 hV hy.smooth (h4 hy (hV.mono hr le_rfl interior_subset))

omit [ConnectedSpace Y] in
/-- The curve of the static end in the frame of the last field. -/
private theorem exists_curve (hX : X.curve.IsWide e.1.isFrame (fun y => e.1.vector (m y) y) Z.K Z.κ
      Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.curve.IsStatic Z.c) (h0 : X.curve.Z = ∅)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {B₀ K : Set Y}
    (hσ : closure {y | X.curve.σ 0 y = 0 ∧ X.curve.IsOverStrip Z (0, y)} ⊆ interior B₀)
    (hK : IsClosed K) (hKB : K ⊆ interior B₀)
    (hG : ∀ᶠ y in 𝓝ˢ B₀, (∀ i, G.frame i y = e.1.frame i y) ∧ G.field y = e.1.field y) :
    ∃ (U : Set Y) (d₁ : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (π : ℝ × Y → ℂ) (w₁ : ℝ → Y → ℝ), K ⊆ U ∧ closure U ⊆ interior B₀ ∧
      let X₁ := { X.curve with
        Ω := X.curve.Ω ∩ univ ×ˢ U, d := d₁, foot := foot, R := R, π := π, w := w₁ }
      0 < d₁ ∧ 2 * d₁ ≤ X.curve.d ∧ X₁.IsWide G.isFrame (fun y => G.vector (m y) y) Z.K Z.κ Z.A Z.r
        Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' ∧ X₁.IsStatic Z.c ∧
      (∀ y, X.curve.σ 0 y = 0 → X.curve.IsOverStrip Z (0, y) →
        π (0, y) = X.curve.π (0, y) ∧ G.field y = e.1.field y) ∧
      (∀ p j, π p ∈ stripPart Z.r ∅ Z.q' j → π p = X.curve.π p) ∧
      ∀ (κ : ℝ) (f : ℂ → ℝ) (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin (E.genus + 1 - 1))),
        (∀ j, IsPlaneTest (stripPart Z.r ∅ Z.q' j) fun z => a z j) →
          X₁.mode G.isFrame (fun y => G.vector (m y) y) κ f ρ a = WideCurve.mode e.1.isFrame
            (fun y => e.1.vector (m y) y) κ f ρ { X.curve with d := d₁ } a ∧
          X₁.comode G.isFrame (fun y => G.vector (m y) y) κ f ρ a = WideCurve.comode e.1.isFrame
            (fun y => e.1.vector (m y) y) κ f ρ { X.curve with d := d₁ } a ∧
          tsupport (fun p : ℝ × Y => X₁.mode G.isFrame (fun y => G.vector (m y) y) κ f ρ a p.1
            p.2) ⊆ univ ×ˢ U ∧
          tsupport (fun p : ℝ × Y => X₁.comode G.isFrame (fun y => G.vector (m y) y) κ f ρ a p.1
            p.2) ⊆ univ ×ˢ U := by
  have hGB (y : Y) (hy : y ∈ interior B₀) := hG.self_of_nhdsSet y (interior_subset hy)
  obtain ⟨U, hUo, hσU, hUB⟩ := normal_exists_closure_subset (isClosed_closure.union hK)
    isOpen_interior (union_subset hσ hKB)
  have hn (y : Y) : direction G.isFrame (fun y => G.vector (m y) y) y =
      direction e.1.isFrame (fun y => e.1.vector (m y) y) y := by
    rw [ExactField.direction_vector, ExactField.direction_vector]
  have h1 : IsSameOn e.1.isFrame G.isFrame (fun y => e.1.vector (m y) y) (fun y => G.vector (m y) y)
      0 0 U := ⟨hUo, fun y hy i => ((hGB y (hUB (subset_closure hy))).1 i).symm,
    fun y _ => (hn y).symm, fun _ _ => rfl⟩
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, G.vector (m y) y⟩ : TangentBundle (𝓡 3) Y) :=
    .sum_section fun i _ => (contMDiff_pi_space.1 hm i).smul_section
      (contMDiffOn_univ.1 (G.isFrame.contMDiffOn i))
  have hu0 (y : Y) : G.vector (m y) y ≠ 0 := fun h => by
    have h2 := G.coord_vector y (m y)
    rw [h, map_zero] at h2
    simpa [← h2] using hm1 y
  obtain ⟨d₁, foot, R, π, w₁, hd, hdX, hX₁, hs₁, hπ, hπ', hmode⟩ := hX.exists_refooted Z.r_pos hs h0
    h1 hn hu hu0 (subset_union_left.trans hσU)
  exact ⟨U, d₁, foot, R, π, w₁, subset_union_right.trans hσU, hUB, hd, hdX, hX₁, hs₁, fun y h0 h =>
    ⟨hπ 0 y h0 h, (hGB y (hσ (subset_closure ⟨h0, h⟩))).2⟩, hπ', hmode⟩

/-- **The end of a leg at rest arrives at its stop.** The leg begins at the static end `e` with the
curve `X`, and nothing moves near the set `B₀`, which contains the curve over the wide strip. The
monopole `y` at the end of the leg has the field `G`. -/
theorem AlignedField.PlugLine.exists_isArrivedEnd (hX : N.IsEndCurve Ω s k m e X) (hB : 1 / 10 < B)
    (hsB : s.right + s.room ≤ B) (hH : H.core < B) (hZ : N.IsStripSize s Z)
    (hk : Z.toStripBounds.IsAtLeast k) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {Λ : N.PlugLine s Z vortexProfile e.1.isFrame fun y => e.1.vector (m y) y} (hΛ : Λ.IsStill)
    (hΛX : Λ.curve = X.curve)
    (hΛn : IsNearExplicit e.1.isFrame (fun y => e.1.vector (m y) y) X.form (Λ.start.A · 0)
      (Λ.start.φ · 0) fun ρ => X.monopole (ρ ^ 2))
    (hG0 : ∀ y, G.field y = 0 → N.field y = 0)
    (hGN : ∀ y, 0 < 1 + N.exchangeUnit (N.inFrame G).field y ⬝ᵥ N.exchangeUnit G.field y)
    {B₀ : Set Y}
    (hσ : closure {y | X.curve.σ 0 y = 0 ∧ X.curve.IsOverStrip Z (0, y)} ⊆ interior B₀)
    (hE : closure (N.exchangeRoom s) ⊆ interior B₀)
    (hG : ∀ᶠ y in 𝓝ˢ B₀, (∀ i, G.frame i y = e.1.frame i y) ∧ G.field y = e.1.field y) (C₀ : ℝ) :
    ∃ (Ω₁ : Set (ℝ × Y)) (d₁ : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (π : ℝ × Y → ℂ) (w₁ : ℝ → Y → ℝ),
      let X₁ := { X.curve with Ω := Ω₁, d := d₁, foot := foot, R := R, π := π, w := w₁ }
      X₁.IsWide G.isFrame (fun y => G.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' ∧
      X₁.IsStatic Z.c ∧ X₁.Z = ∅ ∧
      (∀ y, X.curve.σ 0 y = 0 → X.curve.IsOverStrip Z (0, y) →
        π (0, y) = X.curve.π (0, y) ∧ G.field y = e.1.field y) ∧
      (∀ p j, π p ∈ stripPart Z.r ∅ Z.q' j → π p = X.curve.π p) ∧
      ∃ C : ℝ, ∀ δ₁ > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {Q : DataPath Y V} {v₀ v : V} {β₀ : (Q.datum v₀).ZeroTerm} {β : (Q.datum v).ZeroTerm}
        {y : MonopoleFloer.Field Y} {x : (Q.datum v).Limit}
        {a₀ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection (Q.datum v₀).pairs))}
        {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection (Q.datum v).pairs))}
        {n n' : Y → Fin 3 → ℝ} {V' : Y → SpinorPair}, Q.direction = m →
        (Q.frame v₀ = fun k y => -e.1.frame k y) → ((Q.datum v).line (.const ℝ β)).IsInvertible →
        ‖(Q.sliceChange v₀ v).toContinuousLinearMap‖ ≤ C₀ →
        -- the end where the leg begins
        X.curve.IsStaticEnd e.1.isFrame (fun y => e.1.vector (m y) y) Z vortexProfile Z.cutoff √r
          (fun y => imQ ((X.monopole r).1 y)) (X.monopole r).2
          (fun V => (Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit e.1.field)
            (N.exchangeUnit (N.inFrame e.1).field) 1 V)) (oppositeOperator ((Q.datum v₀).green β₀))
          a₀.toCoupledEnd →
        -- the end where it ends
        N.IsOwnEnd m r G β y x a → a.β₁ = a₀.β₁ →
        a.n = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n →
        a.n' = (Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n' →
        IsStationary G.isFrame (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0)) y →
        IsNearbyOver e.1.isFrame (fun y => e.1.vector (m y) y) n n' (1 / 128) √r (Λ.start.A √r 0)
          (Λ.start.φ √r 0) B₀ V' y →
        N.IsArrivedEnd s m r C δ₁ G Z β X₁ y x a := by
  have h0 : X.curve.Z = ∅ := hΛX ▸ hΛ.region_eq
  obtain ⟨U, d₁, foot, R, π, w₁, hEU, hUB, hd, hdX, hX₁, hs₁, hπ, hπ', hmode⟩ := exists_curve
    (hΛX ▸ Λ.hasLine.isWide) (hΛX ▸ hΛ.isStatic) h0 hm hm1 hσ isClosed_closure hE hG
  obtain ⟨C, hC⟩ := hX.exists_isStaticEnd_sliceChange hB hH hZ hk hη hm1 hG0 hGN
    (fun y hy => hG.self_of_nhdsSet y (interior_subset (hUB (subset_closure hy)))) hd hdX hX₁ hs₁ h0
    (fun _ => rfl) (hmode _ _) C₀
  refine ⟨_, d₁, foot, R, π, w₁, hX₁, hs₁, h0, hπ, hπ', C, fun δ₁ hδ₁ => ?_⟩
  filter_upwards [hC, exists_pair hX hm hm1 hΛ hΛn hUB (fun j p hp => hEU
    (N.mem_closure_exchangeRoom s hsB j hp)) hG hδ₁] with r h6 h7 V _ _ Q v₀ v β₀ β y x a₀ a n n'
      V' hQ hQ₀ hβ hC₀ ha₀ ha hβ₁ han han' hy hV
  obtain ⟨A', φ', V₁, h9, h10, h11⟩ := h7 hy hV
  have h8 := ha.isPairOperator 1
  rw [a.terms.target] at h8
  obtain ⟨s₁, h12, h13, h14, h15, h16⟩ := h6 hQ hQ₀ ha.frame_eq hβ hC₀ ha₀ hy.smooth h8
  refine ⟨ha, 1, ⟨contMDiff_const, fun _ => norm_one⟩, fun _ _ => rfl, y, gaugeField_one y,
    ⟨A', φ', V₁, h9, h10 _ (hΛX ▸ rfl) (hΛX ▸ rfl) (hΛX ▸ rfl) (hΛX ▸ rfl) (hΛX ▸ rfl)
      (hΛX ▸ subset_rfl), h11⟩, s₁, h12.trans hβ₁.symm, h13, h14, ?_, ?_⟩
  · rw [han]
    exact h15
  · rw [han']
    exact h16

end SeibergWitten.HeegaardPlug
