/-
The labels and the curvature of the ends of solutions along a solvable surface.
-/
import Canon.Lemmas.MonopoleFloer.SameDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumIntegrable
import Canon.Lemmas.SeibergWitten.VortexEnd.EndMass
import Canon.Lemmas.SeibergWitten.VortexEnd.EndPhase
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceEstimate

/-!
# The ends of solutions along a solvable surface

The solutions of the Seiberg-Witten equations along a solvable surface, as that of a holomorphic
disc, run from a monopole to a monopole. These are near the generators at the ends of the surface,
and the means of their curvature are bounded.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_hasLabel`
-/

open Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Approximate solutions whose potentials are nearer to those of the sheets. -/
private theorem IsSurfaceStart.mono_potential {Y J ι : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
    {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
    {κ ρ S l r δ ε ε₁ ε₂ K : ℝ} {f : ℂ → ℝ} {σ P B A φ : ℝ → Y → ℍ[ℝ]}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (h : IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε₁ K f σ P B a a' A φ) (hε : ε₁ ≤ ε₂) :
    IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε₂ K f σ P B a a' A φ :=
  { h with
    exists_left := fun i hi => (h.exists_left i hi).imp fun _ h => h.imp_left (·.mono hε)
    exists_right := fun i hi => (h.exists_right i hi).imp fun _ h => h.imp_left (·.mono hε) }

end SeibergWitten.VortexEnd

namespace SeibergWitten.HeegaardPlug

section Direction

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y}

/-- The curvature depends on `u` only through its direction. -/
private theorem starCurvature_congr (h : direction he u = direction he u') :
    starCurvature he u = starCurvature he u' := by
  funext a y k
  simp only [starCurvature, curvature, h]

/-- The equations depend on `u` only through its direction. -/
theorem gradient_congr_direction (h : direction he u = direction he u') :
    MonopoleFloer.gradient he u = MonopoleFloer.gradient he u' := by
  funext q x
  simp only [MonopoleFloer.gradient, starCurvature_congr h, diracOperator, dirac,
    SeibergWitten.spinorDeriv, h]

private theorem pathError_congr (h : direction he u = direction he u') :
    pathError he u = pathError he u' := by
  funext w A φ t y
  simp only [pathError, VortexSurface.pathCurvature, pathDirac, dirac, SeibergWitten.spinorDeriv,
    starCurvature_eq_of_direction_eq h, h]

end Direction

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {G : ExactField o} {u : (y : M) → TangentSpace (𝓡 3) y}
  {z : SymmetricProductSpace S g} {j : ℕ} {s : M → ℍ[ℝ]}

/-- **Monopoles near a start** whose spinor has the phase of the section of a generator are near it,
and their curvature is bounded in the mean. -/
private theorem PlugField.IsVariant.exists_hasLabel_and_integral_le
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {E μ ε : ℝ} {Q : Set M}
    {f : M → ℝ} (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ) (hGe : G.frame = e)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) (hε : F.IsFine ε)
    (hz : z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hs : F.IsLabelSection G (direction he u) z j s) (hQ : IsClosed Q)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, G.field x = 0 → G.gradient f x = 0)
    (hfQ : ∀ x ∈ Q, G.field x ≠ 0 → 0 < G.gradient f x ⬝ᵥ G.field x) :
    ∃ δ > 0, ∀ (p : ℝ) (B φ : ℝ → M → ℍ[ℝ]) (V : ℝ → M → SpinorPair)
      (x : ℝ → MonopoleFloer.Field M), p ≤ 1 / 8 →
      (∀ᶠ ρ in atTop,
        FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (ρ ^ 2 • G.field, 0)) (x ρ) ∧
          IsNearbyEnd e p ρ (B ρ) (φ ρ) (V ρ) (x ρ) ∧
          windowMean e (pathError he u (fun _ => ρ ^ 2 • G.field) (fun _ => B ρ) fun _ => φ ρ) 0 ≤
            1) →
      (∀ᶠ ρ in atTop, ∃ q ∈ gaugeGroup M, ∀ y ∈ F.screen, δ ≤ ‖s y‖ →
        ‖spinorSMul (direction he u y) (q y) (φ ρ y) - (ρ / ‖s y‖) • s y‖ ≤ ρ / 64) →
      (∀ η > 0, ∀ᶠ ρ in atTop, ∀ y, η ≤ ‖s y‖ →
        ρ ^ 2 * √(G.field y ⬝ᵥ G.field y) ≤ ‖φ ρ y‖ ^ 2 + η * ρ ^ 2) →
      (∀ D, IsCompact D → Disjoint D Q → ∃ C, ∀ᶠ ρ in atTop,
        ∫ y in D, ‖spinorVector (direction he u y) (φ ρ y) - ρ ^ 2 • G.field y‖ ∂frameVolume e ≤
          C) →
      (∀ᶠ ρ in atTop, F.HasLabel (direction he u) ε z j ((x ρ).1, ρ⁻¹ • (x ρ).2)) ∧
        ∃ C, ∀ᶠ ρ in atTop, ∫ y, ‖starCurvature he u (x ρ).1 y‖ ∂frameVolume e ≤ C := by
  subst hGe
  generalize hd : direction he u = n at hn hn1 hs
  have hd' : direction he u = direction he fun y => G.vector (n y) y :=
    hd.trans (ExactField.direction_eq hn1).symm
  have hn0 (x : M) : n x ≠ 0 := fun h => by simpa [h] using hn1 x
  obtain ⟨W, τ, hW, -⟩ := G.exists_isVacuumData (n := fun _ => n)
    (LargeField.isSmoothFunctionFamily_const hn) fun _ => hn0
  have hWi := h.hasMildZeros.integrable hn hn1 (hW 0)
  obtain ⟨δ, hδ, h1⟩ := h.exists_hasLabel_of_isNearbyEnd hD hn hn1 (hW 0) hWi hε hz hs
    h.hasMildZeros hQ hf hf0 hfQ
  refine ⟨δ, hδ, fun p B φ V x hp h2 h3 h4 h5 => ?_⟩
  have hr := Real.tendsto_sqrt_atTop
  have hm {q : MonopoleFloer.Field M → MonopoleFloer.Field M} {x : MonopoleFloer.Field M}
      (h : FurtherProofs.MonopoleKnot.IsMonopole he u q x) :
      FurtherProofs.MonopoleKnot.IsMonopole he (fun y => G.vector (n y) y) q x :=
    ⟨⟨h.smooth, by rw [← gradient_congr_direction hd']; exact h.gradient_eq_zero⟩, h.spinor_ne_zero⟩
  obtain ⟨h6, h7⟩ := h1 p (fun r => B √r) (fun r => φ √r) (fun r => V √r) (fun r => x √r) hp
    (by
      filter_upwards [hr.eventually h2, hr.eventually h3, eventually_ge_atTop 0]
        with r ⟨h6, h7, h8⟩ h9 hr0
      rw [Real.sq_sqrt hr0] at h6 h8
      rw [pathError_congr hd'] at h8
      exact ⟨hm h6, h7, h8, h9⟩)
    (fun η hη => by
      filter_upwards [hr.eventually (h4 η hη), eventually_ge_atTop 0] with r h6 hr0 y _ hy
      simpa only [Real.sq_sqrt hr0] using h6 y hy)
    (fun D hD hDQ => by
      obtain ⟨C, hC⟩ := h5 D hD hDQ
      refine ⟨C, ?_⟩
      filter_upwards [hr.eventually hC, eventually_ge_atTop 0] with r h6 hr0
      simpa only [Real.sq_sqrt hr0] using h6)
  have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  refine ⟨?_, ?_⟩
  · filter_upwards [hsq.eventually h6, eventually_ge_atTop 0] with ρ h8 hρ
    simpa only [Real.sqrt_sq hρ] using h8
  obtain ⟨C, hC⟩ := h.hasMildZeros.exists_integral_le hn hn1 hWi (F.action z + j + (g * μ + 1))
  refine ⟨C, ?_⟩
  filter_upwards [hsq.eventually (h7 1 one_pos), h2, eventually_ge_atTop 1] with ρ h8 ⟨h9, _⟩ hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  rw [Real.sqrt_sq hρ0.le] at h8
  have h10 : IsPath he (fun y => G.vector (n y) y) G.field 0 (ρ ^ 2)
      fun _ => ((x ρ).1, ρ⁻¹ • (x ρ).2) := by
    rw [isPath_const_iff_gradient (by positivity), Real.sqrt_sq hρ0.le, smul_inv_smul₀ hρ0.ne']
    refine ⟨⟨h9.smooth.1, ((ρ⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h9.smooth.2)⟩, ?_⟩
    convert (hm h9).gradient_eq_zero using 2
    exact funext fun _ => Prod.ext (funext₂ fun z j => by simp [perturbation]) rfl
  refine le_trans (le_of_eq ?_) (hC _ hρ2 _ h10 (sub_le_iff_le_add'.1 (abs_le.1 h8).2))
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h11 : starCurvature he u (x ρ).1 y = ρ ^ 2 •
      (spinorVector (n y) (ρ⁻¹ • (x ρ).2 y) - G.field y) := by
    funext k
    rw [starCurvature_eq_of_direction_eq hd']
    simpa [← hd', hd] using (isPath_const_iff.1 h10).2.1 y k
  change ‖starCurvature he u (x ρ).1 y‖ = _
  rw [h11, norm_smul, Real.norm_of_nonneg (by positivity)]
  rfl

variable {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {G₁ G₂ : ExactField o}
  {k m n : ℕ} {δ₁ η₁ ς : ℝ}

/-- **The ends of the solutions along a solvable surface** are near its generators, and their
curvature is bounded in the mean. -/
theorem AlignedField.SolvableSurface.exists_hasLabel (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hμ : 0 < μ) (hB : H.core < B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hGN : G.frame = e) {E μ' ε₀ : ℝ} (hG : F.IsVariant A G E μ') (hε₀ : F.IsFine ε₀)
    (hz : z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hς : ς = 1 ∨ ς = -1)
    (hs : F.IsLabelSection G (direction he u) z j s)
    (hR : R.still.IsEndSection R.unit R.length R.σ ς G.field s) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ ε' ∈ Ioc (0 : ℝ) 1, ∃ S₀ : ℝ, ∀ {S l r ε₁ K' : ℝ} {σ P B : ℝ → M → ℍ[ℝ]},
      let Ω := simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
        (S + l) r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}
      S₀ ≤ S → 0 < l → 2 * r ≤ R.radius → IsTransverseSection he u R.unit σ →
      IsSteady e σ → IsNormalSection he u R.unit Ω σ P B →
      IsPositiveMultiple Ω ε' R.σ σ → ∀ {τ τ' C' : ℝ} {A φ : ℝ → ℝ → M → ℍ[ℝ]}
        {V : ℝ → M → SpinorPair} {x : ℝ → MonopoleFloer.Field M}, 0 < τ → τ' ≤ 1 / 8 →
        (∀ᶠ ρ in atTop, IsSurfaceStart R.still R.unit R.length (fun _ : Unit => R.tube)
            (fun _ => k) (fun _ => k) (fun _ => m) (fun _ => F.short.rotation 0) (1 / 2) ρ S l r
            (C' / ρ) ε₁ ε' K' f σ P B (fun _ _ _ => 0) (fun _ => R.sheet) (A ρ) (φ ρ) ∧
          FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (ρ ^ 2 • G.field, 0))
            (x ρ) ∧
          IsNearbyEnd e τ' ρ (A ρ (ς * ρ ^ τ)) (φ ρ (ς * ρ ^ τ)) (V ρ) (x ρ) ∧
          windowMean e (pathError he u (fun _ => ρ ^ 2 • G.field)
            (fun _ => A ρ (ς * ρ ^ τ)) fun _ => φ ρ (ς * ρ ^ τ)) 0 ≤ 1) →
        (∀ᶠ ρ in atTop, F.HasLabel (direction he u) ε₀ z j ((x ρ).1, ρ⁻¹ • (x ρ).2)) ∧
          ∃ D, ∀ᶠ ρ in atTop,
            ∫ y, ‖starCurvature he u (x ρ).1 y‖ ∂frameVolume e ≤ D := by
  -- the regions at the zeros of the field
  let Q : Set M := ⋃ j, (R.still.chart j).toFun '' closure (R.still.chart j).region
  have hQ : IsCompact Q := isCompact_iUnion fun j =>
    (R.still.chart j).isCompact_closure.image_of_continuousOn
      ((R.still.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono
        (R.still.chart j).closure_subset)
  have hQN : Q ⊆ ⋃ j, N.handle j '' ball 0 B := iUnion_mono fun j => by
    rw [← (N.isScaled j).source_eq, (N.handle j).image_source_eq_target]
    exact fun y hy => (R.eq_of_mem_chart j y hy).1
  obtain ⟨h, hh, hh0, hhQ⟩ := N.exists_gradient_pos hw hμ hB hQ hQN
  have hQe (x : M) (hx : x ∈ Q) : R.still.field x = N.field x ∧ ∀ i, e i x = N.frame i x :=
    let ⟨j, hj⟩ := mem_iUnion.1 hx
    (R.eq_of_mem_chart j x hj).2
  have hQG (x : M) (hx : x ∈ Q) : G.field x = N.field x :=
    (hR.field_eq x (.inr hx)).symm.trans (hQe x hx).1
  have hG0 (x : M) (hx : G.field x = 0) : N.field x = 0 := by
    have h0 (j) : N.field (N.handle j 0) = 0 := by
      rw [(N.isScaled j).field_apply 0 (mem_ball_self (H.core_pos.trans hB)), H.field_zero,
        smul_zero]
    obtain ⟨i, rfl | rfl⟩ := hG.eq_of_field_eq_zero x hx
    · simpa using (congrArg N.field (N.handle_zero (.inl i))).symm.trans (h0 _)
    · simpa using (congrArg N.field (N.handle_zero (.inr i))).symm.trans (h0 _)
  obtain ⟨δ, hδ, h1⟩ := hG.exists_hasLabel_and_integral_le hD hGN hn hn1 hε₀ hz hs hQ.isClosed hh
    (fun x hx => dotProduct_eq_zero _ fun v => by
      rw [G.gradient_dotProduct, ← N.vector_coord x (G.vector v x), ← N.gradient_dotProduct,
        hh0 x (hG0 x hx), zero_dotProduct])
    fun x hx h0 => by
      have h1 : G.gradient h x = N.gradient h x := funext fun i => by
        rw [ExactField.gradient, ExactField.gradient, hGN, frameDeriv, frameDeriv, (hQe x hx).2 i]
      rw [h1, hQG x hx]
      exact hhQ x hx (hQG x hx ▸ h0)
  obtain ⟨ε₂, hε₂, S₁, h2⟩ := hR.exists_norm_spinorSMul_sub_le hς hn hn1 R.hasSurface hf
    (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨S₂, h3⟩ := hR.exists_le_norm_sq hς hn hn1 R.hasSurface hf
  refine ⟨min ε₂ 1, ⟨lt_min hε₂ one_pos, min_le_right _ _⟩, max S₁ S₂, ?_⟩
  intro S l r ε₁ K' σ P B Ω hS hl hr hσ hσs hσn hσp τ τ' C' A φ V x hτ hτ' h4
  have hr' (_ : Unit) : 2 * r ≤ R.tube.radius := hr
  have hτt : Tendsto (fun ρ : ℝ => ρ ^ τ) atTop atTop := tendsto_rpow_atTop hτ
  have hC' : ∀ᶠ ρ : ℝ in atTop, C' / ρ ≤ 1 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const one_pos
  refine h1 τ' (fun ρ => A ρ (ς * ρ ^ τ)) (fun ρ => φ ρ (ς * ρ ^ τ)) V x hτ'
    (h4.mono fun ρ h => h.2) ?_ ?_ ?_
  · obtain ⟨S₃, ρ₀, h5⟩ := h2 (ε₀ := ε₁) (K := K') ((le_max_left _ _).trans hS) hl hr' hσn
      (hσp.mono subset_rfl (min_le_left _ _) fun _ _ => rfl)
    filter_upwards [h4, hC', eventually_ge_atTop ρ₀, eventually_ge_atTop 0,
      hτt.eventually_ge_atTop S₃] with ρ h6 h7 h8 hρ h9
    obtain ⟨q, hq, h10⟩ := h5 ρ h8 _ _ ((h6.1.mono h7).mono_potential (min_le_left _ _)) _ h9
    refine ⟨q, hq, fun z hz hz' => ?_⟩
    have h11 := (hG.eventually_eq (F.screen_subset_middle hD.lt hz)).self_of_nhds.2.2.2
    have h12 := h10 z ((min_le_left _ _).trans hz')
    rw [h11, Real.sqrt_one, Real.sqrt_one, mul_one] at h12
    refine h12.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hρ).trans_eq ?_)
    ring
  · intro η' hη'
    obtain ⟨S₃, ρ₀, h5⟩ := h3 (ε₀ := ε₁) (K := K') ((le_max_right _ _).trans hS) hl hr' hσn hσp
      (min_le_right ε₂ 1) η' hη'
    filter_upwards [h4, hC', eventually_ge_atTop ρ₀, hτt.eventually_ge_atTop S₃] with ρ h6 h7 h8 h9
    exact h5 ρ h8 _ _ (h6.1.mono h7) _ h9
  · intro D _ hDQ
    obtain ⟨C₁, ρ₀, h5⟩ := hR.exists_integral_norm_le hς hn hn1 R.hasSurface hf (ε₀ := ε₁)
      (ε := min ε₂ 1) (K := K') hr' hσ hσs hσn hτ C'
    refine ⟨C₁, ?_⟩
    filter_upwards [h4, eventually_ge_atTop ρ₀] with ρ h6 h7
    refine (setIntegral_mono_set ?_ (.of_forall fun _ => norm_nonneg _)
      (LE.le.eventuallyLE ?_)).trans (h5 ρ h7 _ _ h6.1 _ le_rfl)
    · have := isFiniteMeasure_frameVolume he
      refine (Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)).integrableOn
      refine ((continuous_pi fun i => ?_).sub (G.contMDiff.continuous.const_smul (ρ ^ 2))).norm
      exact ((isSmoothFunctionFamily_spinorVector hn h6.1.contMDiff_spinor i).contMDiff
        _).continuous
    · exact fun y hy hy' => disjoint_left.1 hDQ hy
        (iUnion_mono (fun j => image_mono subset_closure) hy')

end SeibergWitten.HeegaardPlug
