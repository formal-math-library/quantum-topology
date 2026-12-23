/-
Monopoles near solvable surfaces that do not move, with given sections and pairs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStarts
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticSections

/-!
# Monopoles near given pairs

Near a solvable surface that does not move there are monopoles for all large multiples of the field.
They are near explicit pairs that do not move. The normal section of the surface and the pairs may
be given.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_isStatic_of_areStarts`: monopoles
  near given pairs.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_isStatic_of_changes`: the pairs
  along the surface may be changed.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The norm in mean square of a constant path is the same on all intervals of unit length. -/
private theorem windowMean_const_eq {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [NormedAddCommGroup E]
    (V : Y → E) (s : ℝ) : windowMean e (fun _ => V) s = windowMean e (fun _ => V) 0 := by
  have := isFiniteMeasure_frameVolume he
  have h (s : ℝ) := setIntegral_prod_mul (μ := volume) (ν := frameVolume e) (fun _ : ℝ => (1 : ℝ))
    (fun y => ‖V y‖ ^ 2) (Icc s (s + 1)) univ
  simp only [one_mul] at h
  rw [windowMean, windowMean, h, h]
  simp

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Monopoles near given pairs** along a solvable surface that does not move. For all large `l`,
small `ε'`, large `S` and small `r` the normal section with its retraction and the pairs may be
given, if they do not move. The monopoles have the label of the surface, and the integrals of their
curvature are bounded. -/
theorem AlignedField.SolvableSurface.exists_isStatic_of_areStarts (hD : IsPlugDiagram a b c T)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
      {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G G' : ExactField o} {x : SymmetricProductSpace S g}
      {k : ℕ} {δ₁ η₁ ε₀ : ℝ} (R : N.SolvableSurface he u G G k k 0 δ₁ η₁), δ₁ ≤ 1 → η₁ ≤ η₀ →
      (R.field = fun _ => G) → 0 < w → 0 < μ → H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G'.frame = e → G'.field = G.field → (∃ E μ', F.IsVariant A G' E μ') →
      x ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) →
      (∃ s, F.IsLabelSection G' (direction he u) x k s ∧
        R.still.IsEndSection R.unit R.length R.σ 1 G'.field s) →
      ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
        ∀ {σ P B : M → ℍ[ℝ]} {d : ℝ} {foot : M → M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
          R.IsSection l ε' S r (fun _ => σ) (fun _ => P) (fun _ => B) d (fun p => (p.1, foot p.2))
            R' →
          IsNormalSection he u R.unit (univ ×ˢ {y | y ∉ interior R.still.carrier ∧
            ∀ _ : Unit, 1 < k → y ∉ R.tube.image r}) (fun _ => σ) (fun _ => P) (fun _ => B) →
          ∀ K₀ : ℝ, ∃ K N' : ℝ, 1 ≤ N' ∧ ∀ᶠ τ in 𝓝[>] 0, ∀ {ε τ₀ C : ℝ} {A φ : ℝ → M → ℍ[ℝ]},
            ε ≤ pairBound M g f → R.AreStarts f ε l ε' S r K₀ τ₀ C (fun _ => σ) (fun _ => P)
              (fun _ => B) (fun ρ _ => A ρ) (fun ρ _ => φ ρ) →
            ∃ x₁ D, (∀ᶠ r in atTop,
                FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (r • G.field, 0)) (x₁ r) ∧
                F.HasLabel (direction he u) ε₀ x k ((x₁ r).1, (√r)⁻¹ • (x₁ r).2) ∧
                ∫ q, ‖starCurvature he u (x₁ r).1 q‖ ∂frameVolume e ≤ D) ∧
              ∃ s : R.LineStart f ε x₁ x₁ fun r _ => x₁ r, s.IsStatic ∧
                (s.l = l ∧ s.ε' = ε' ∧ s.S = S ∧ s.r = r ∧ s.K = K ∧ s.τ = τ ∧ s.τ' = N' * τ) ∧
                ((s.σ = fun _ => σ) ∧ (s.P = fun _ => P) ∧ (s.B = fun _ => B) ∧ s.d = d ∧
                  (s.foot = fun p => (p.1, foot p.2)) ∧ s.R = R') ∧
                (s.A = fun ρ _ => A ρ) ∧ s.φ = fun ρ _ => φ ρ := by
  obtain ⟨η₀, -, hη₀, H⟩ :=
    (StillSet.HasSurface.exists_isStatic_of_isSurfaceStart (Y := M) hf).choose_spec
  refine ⟨η₀ / (Nat.card (Fin g ⊕ Fin g) + 1), by positivity, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N e he u G G' x k δ₁ η₁ ε₀ R hδ₁ hη₁ hRG hw hμ hB hu0 hu hε₀
    hGe hG ⟨E, μ₁, hG'⟩ hx ⟨s₁, hs₁, hR₁⟩
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : M) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨ε₃, hε₃, S₁, L1⟩ := R.exists_hasLabel hD hw hμ hB hn hn1 hGe hG' hε₀ hx (.inl rfl) hs₁ hR₁
    hf
  obtain ⟨hirr, S₃, hS₃⟩ := R.irrational_and_isNonresonant hD.irrational
  have hpert (r t : ℝ) : R.perturbation r t = r • G.field := funext fun y =>
    congrArg (r • ·) (R.isMovingField.stoppedField_mem (K := {G.field y}) (convex_singleton _)
      isClosed_singleton (fun t => by rw [hRG]; rfl) (sq_nonneg (Real.log r)) t)
  obtain ⟨D, hD'⟩ := R.isMovingField.exists_isPerturbation_derivSize_le R.frame_first (N := R.still)
    (v := R.unit) (μ := R.length) (fun t y hy => (R.isFilled t).field_eq y fun h =>
      hy (R.hasSurface.subset_interior h)) fun t y hy => R.field_eq t y (.inr hy)
  have hpert' : ∀ᶠ ρ in atTop, R.still.IsPerturbation R.unit R.length (1 / 2) ρ ρ⁻¹ 0
      (R.perturbation (ρ ^ 2)) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (R.perturbation (ρ ^ 2) 0) ∧
      IsTame he u (fun _ => (R.perturbation (ρ ^ 2) 0, 0)) ∧ ∀ y,
        ‖R.perturbation (ρ ^ 2) 0 y‖ ≤ D * ρ ^ 2 ∧ ∀ i,
          ‖VortexSurface.pathDeriv e (R.perturbation (ρ ^ 2)) 0 y (VortexSurface.unit i)‖ ≤
            D * ρ ^ 2 := by
    filter_upwards [hD' 1 one_pos] with ρ ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, fun y => (h4 0 y).2⟩
    · rw [hpert]
      exact (ρ ^ 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp G.contMDiff
    · have h5 := (h3 1 (by simp)).1
      change IsTame he u fun _ => (R.perturbation (ρ ^ 2) _, 0) at h5
      rwa [hpert, ← hpert _ 0] at h5
  filter_upwards [H hu0 hu R.hasSurface (R.isSlow.mono hδ₁) (R.areCutoffs.mono hη₁)
    (fun _ _ => hirr) ⟨S₃, fun _ hk => ⟨hS₃.1 hk, hS₃.2 hk⟩⟩ R.isInvertible] with l H
  filter_upwards [H, Ioc_mem_nhdsGT hε₃.1] with ε' H hε'
  filter_upwards [H, eventually_ge_atTop S₁] with S H hS
  filter_upwards [H, Ioc_mem_nhdsGT (half_pos R.radius_pos)] with r H hr
  intro σ P B d foot R' h2 h3 K₀
  obtain ⟨K, N', hN', H⟩ := H h2.isCurveSetting h3 h2.isTransverseSection h2.isPositiveMultiple
    h2.isJoined K₀ D
  refine ⟨K, N', hN', ?_⟩
  filter_upwards [H] with τ H ε τ₀ C A φ hε h7
  obtain ⟨x₁, s, hs, h8, h9, -, h10⟩ := H (w := R.perturbation)
    (hε.trans (pairBound_le_static M g hf)) (fun r t => by rw [hpert, hpert])
    (by
      filter_upwards [hpert', h7] with ρ ⟨k1, k2, k3, k4⟩ ⟨_, h1, h2, h3⟩
      exact ⟨k1, k2, k3, k4, h1, h2 0, h3 0⟩)
  have hτ := s.τ_pos
  have hτ' := s.τ_le
  have hτ₀ := s.τ'_le
  have hε'' : s.ε' ≤ ε₃ := h8.2.1 ▸ hε'.2
  obtain ⟨h1, D', h2⟩ := L1 (h8.2.2.1 ▸ hS) s.l_pos (by linarith [hr.2, h8.2.2.2.1])
    s.isTransverseSection (s.isSteady 0) s.isCurveSetting.isNormalSection
    (s.isPositiveMultiple.mono subset_rfl hε'' fun _ _ => rfl)
    (A := s.A) (φ := s.φ) (V := s.X₂) (x := fun ρ => x₁ (ρ ^ 2)) (C' := s.C) (ε₁ := ε)
    (K' := s.K) (τ' := s.τ') hτ (by linarith) (by
      filter_upwards [s.eventually_isStart, s.eventually_isNearbyEnd, eventually_ge_atTop 1]
        with ρ ⟨_, h1, _⟩ h2 hρ
      obtain ⟨h3, h4, h5⟩ := h2 _ (.inr rfl)
      have h6 := (h4.windowMean_le 0).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith))
      rw [hpert, ← hG] at h3 h6
      rw [one_mul]
      exact ⟨h1.of_le le_rfl hε'' le_rfl, h3, h5, h6⟩)
  refine ⟨x₁, D', ?_, s, hs, h8, h9, h10⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (h1.and (h2.and s.eventually_isNearbyEnd)),
    eventually_ge_atTop 0] with r ⟨h1, h2, h3⟩ hr
  obtain ⟨h3, -⟩ := h3 _ (.inr rfl)
  rw [hpert] at h3
  simp only [Real.sq_sqrt hr] at h1 h2 h3
  exact ⟨h3, h1, h2⟩

/-- **Monopoles near a solvable surface that does not move** exist for all large multiples of the
field, with a normal section that has the property `Q` and pairs that have the property `W`, if the
pairs along the surface can be changed to such pairs. Nothing moves. The monopoles have the label of
the surface, and the integrals of their curvature are bounded. The sizes of the pairs have the
property `p`, if all sizes have it that are large or small enough. -/
theorem AlignedField.SolvableSurface.exists_isStatic_of_changes (hD : IsPlugDiagram a b c T)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ δ₀ > 0, ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L}
      {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
      {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G G' : ExactField o} {x : SymmetricProductSpace S g}
      {k : ℕ} {δ₁ η₁ ε₀ : ℝ} (R : N.SolvableSurface he u G G k k 0 δ₁ η₁), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      (R.field = fun _ => G) →
      (∀ t, R.unit t = R.unit 0 ∧ R.length t = R.length 0 ∧ R.σ t = R.σ 0) → 0 < w → 0 < μ →
      H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G'.frame = e → G'.field = G.field → (∃ E μ', F.IsVariant A G' E μ') →
      x ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) →
      (∃ s, F.IsLabelSection G' (direction he u) x k s ∧
        R.still.IsEndSection R.unit R.length R.σ 1 G'.field s) →
      ∀ {Q : (σ P B : ℝ → M → ℍ[ℝ]) → (d : ℝ) → (foot : ℝ × M → ℝ × M) →
        (R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → Prop}, R.still.HasStaticSections (R.unit 0) (R.length 0)
          (fun _ : Unit => R.tube) (fun _ => k) R.ends (R.σ 0) Q →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∀ {W : (A φ : ℝ → ℝ → M → ℍ[ℝ]) → Prop},
        (∀ {l ε' S r K K' τ C d : ℝ} {σ P B : ℝ → M → ℍ[ℝ]} {foot : ℝ × M → ℝ × M}
          {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {A φ : ℝ → ℝ → M → ℍ[ℝ]}, p l ε' S r K τ → 0 < τ →
          R.IsSection l ε' S r σ P B d foot R' → Q σ P B d foot R' →
          R.AreStarts f (pairBound M g f) l ε' S r K' τ C σ P B A φ →
          (∀ ρ t, A ρ t = A ρ 0 ∧ φ ρ t = φ ρ 0) →
          ∃ (C' : ℝ) (A' φ' : ℝ → ℝ → M → ℍ[ℝ]), W A' φ' ∧
            R.AreStarts f (pairBound M g f) l ε' S r K' τ C' σ P B A' φ' ∧
            ∀ ρ t, A' ρ t = A' ρ 0 ∧ φ' ρ t = φ' ρ 0) →
      ∃ x₁ D, (∀ᶠ r in atTop,
          FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (r • G.field, 0)) (x₁ r) ∧
          F.HasLabel (direction he u) ε₀ x k ((x₁ r).1, (√r)⁻¹ • (x₁ r).2) ∧
          ∫ q, ‖starCurvature he u (x₁ r).1 q‖ ∂frameVolume e ≤ D) ∧
        ∃ s : R.LineStart f (pairBound M g f) x₁ x₁ fun r _ => x₁ r, s.IsStatic ∧
          (Q s.σ s.P s.B s.d s.foot s.R ∧ W s.A s.φ) ∧ p s.l s.ε' s.S s.r s.K s.τ ∧
            p s.l s.ε' s.S s.r s.K s.τ' := by
  obtain ⟨η₀, hη₀, H⟩ := exists_isStatic_of_areStarts (M := M) (o := o) (ι := ι) (L := L) hD hf
  obtain ⟨δ, hδ, Ht⟩ := StillSet.exists_isSurfaceStart_of_hasStaticSections (Y := M) hf
    (pairBound_pos M g hf)
  refine ⟨min δ 1, by positivity, η₀, hη₀, ?_⟩
  intro thin w d F A Hd P ν ε δ' μ B N e he u G G' x k δ₁ η₁ ε₀ R hδ₁ hη₁ hRG hst hw hμ hB hu0 hu
    hε₀ hGe hG hG' hx hs₁ Q hQ p hp W hW
  obtain ⟨hv, hm, hσ₀⟩ : (R.unit = fun _ => R.unit 0) ∧ (R.length = fun _ => R.length 0) ∧
      R.σ = fun _ => R.σ 0 :=
    ⟨funext fun t => (hst t).1, funext fun t => (hst t).2.1, funext fun t => (hst t).2.2⟩
  have hpert (r t : ℝ) : R.perturbation r t = r • G.field := funext fun y =>
    congrArg (r • ·) (R.isMovingField.stoppedField_mem (K := {G.field y}) (convex_singleton _)
      isClosed_singleton (fun t => by rw [hRG]; rfl) (sq_nonneg (Real.log r)) t)
  have hsurf := R.hasSurface
  rw [hv, hm, hσ₀] at hsurf
  obtain ⟨S₀, Ht⟩ := Ht hu0 hu hsurf hQ (R.isSlow.mono (hδ₁.trans (min_le_left _ _)))
  -- the sizes
  obtain ⟨l, H, hp⟩ := ((H R (hδ₁.trans (min_le_right _ _)) hη₁ hRG hw hμ hB hu0 hu hε₀ hGe hG hG'
    hx hs₁).and hp).exists
  obtain ⟨ε', H, hp, hε'⟩ := (H.and (hp.and eventually_mem_nhdsWithin)).exists
  obtain ⟨S, H, hp, hS⟩ := (H.and (hp.and (eventually_ge_atTop S₀))).exists
  obtain ⟨r, H, hp, hr, hrT⟩ := (H.and (hp.and (Ioc_mem_nhdsGT
    (div_pos R.tube.radius_pos three_pos)))).exists
  replace hε' : 0 < ε' := hε'
  obtain ⟨σ, P, B, d, K₀, foot, R', h1, h2, h3, h4, hQ, Ht⟩ := Ht hε' hr (fun _ => hrT) hε'
  have hΩ : simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => k) (S + l) r
      (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} ⊆ univ ×ˢ {y | y ∉ interior R.still.carrier ∧
        ∀ _ : Unit, 1 < k → y ∉ R.tube.image r} :=
    fun p hp => ⟨trivial, hp.2, fun i => (hp.1 i).1⟩
  have hs (j : Fin 3) : IsSteady e (![fun _ => σ, fun _ => P, fun _ => B] j) := by
    have h1 {f : ℝ → M → ℍ[ℝ]}
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => f p.1 p.2) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f 0) :=
      hf.comp (f := fun y : M => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
    fin_cases j
    exacts [.const he (h1 (f := fun _ => σ) h2.isNormalSection.contMDiff),
      .const he (h1 (f := fun _ => P) h2.isNormalSection.contMDiff_form),
      .const he (h1 (f := fun _ => B) h2.isNormalSection.contMDiff_spinor)]
  rw [← hv] at h1 h2 h4
  rw [← hm] at h4
  rw [← hσ₀] at h3
  have h5 : R.IsSection l ε' S r (fun _ => σ) (fun _ => P) (fun _ => B) d (fun p => (p.1, foot p.2))
      R' := ⟨{ h2 with isNormalSection := h2.isNormalSection.mono hΩ }, h1, hs,
        h3.mono hΩ le_rfl fun _ _ => rfl, h4⟩
  obtain ⟨K, N', hN', H⟩ := H h5 h2.isNormalSection K₀
  obtain ⟨C, ρ₀, Ht⟩ := Ht 1
  obtain ⟨D, hD'⟩ := R.isMovingField.exists_isPerturbation_derivSize_le R.frame_first (N := R.still)
    (v := R.unit) (μ := R.length) (fun t y hy => (R.isFilled t).field_eq y fun h =>
      hy (R.hasSurface.subset_interior h)) fun t y hy => R.field_eq t y (.inr hy)
  obtain ⟨ρ₁, hρ₁⟩ := eventually_atTop.1 ((hD' 1 one_pos).and (eventually_ge_atTop ρ₀))
  have hG₁ (ρ : ℝ) (hρ : ρ₁ ≤ ρ) : R.still.IsPerturbation (fun _ => R.unit 0) (fun _ => R.length 0)
      (1 / 2) ρ (1 / ρ) 0 fun _ => ρ ^ 2 • G.field := by
    have h6 := (hρ₁ ρ hρ).1.1
    change R.still.IsPerturbation _ _ _ _ _ _ (R.perturbation (ρ ^ 2)) at h6
    rwa [hv, hm, funext (hpert (ρ ^ 2)), ← one_div] at h6
  choose! A₀ φ₀ hA₁ hA₂ using fun ρ hρ => Ht ρ (hρ₁ ρ hρ).2 _ (hG₁ ρ hρ)
  have h6 (τ : ℝ) : R.AreStarts f (pairBound M g f) l ε' S r K₀ τ C (fun _ => σ) (fun _ => P)
      (fun _ => B) (fun ρ _ => A₀ ρ) (fun ρ _ => φ₀ ρ) := by
    filter_upwards [eventually_ge_atTop ρ₁] with ρ hρ
    have h7 := hA₁ ρ hρ S l hS
    obtain ⟨h8, h9⟩ := hA₂ ρ hρ
    have h10 : pathError he u (R.perturbation (ρ ^ 2)) (fun _ => A₀ ρ) (fun _ => φ₀ ρ) = fun _ =>
        pathError he u (fun _ => ρ ^ 2 • G.field) (fun _ => A₀ ρ) (fun _ => φ₀ ρ) 0 := by
      rw [funext (hpert (ρ ^ 2))]
      exact funext pathError_const_apply
    rw [← hv, ← hm] at h7
    rw [funext pathError_const_apply] at h9
    refine ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, h7, fun t y => ?_, fun s => ?_⟩
    · rw [h10]
      exact h8 y
    · rw [h10, windowMean_const_eq he]
      exact h9
  have hN₀ : 0 < N' := one_pos.trans_le hN'
  have hNτ : Tendsto (fun τ => N' * τ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_const_mul N').tendsto' 0 0 (mul_zero N')).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) => show 0 < N' * τ by positivity⟩
  obtain ⟨τ, H, hpτ, hpτ', hτ⟩ := (H.and ((hp K).and ((hNτ.eventually (hp K)).and
    eventually_mem_nhdsWithin))).exists
  obtain ⟨C', A', φ', hWA, h7, h8⟩ := hW hpτ hτ h5 hQ (h6 τ) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨A', rfl⟩ : ∃ A'' : ℝ → M → ℍ[ℝ], A' = fun ρ _ => A'' ρ :=
    ⟨fun ρ => A' ρ 0, funext₂ fun ρ t => (h8 ρ t).1⟩
  obtain ⟨φ', rfl⟩ : ∃ φ'' : ℝ → M → ℍ[ℝ], φ' = fun ρ _ => φ'' ρ :=
    ⟨fun ρ => φ' ρ 0, funext₂ fun ρ t => (h8 ρ t).2⟩
  obtain ⟨x₁, D', h9, s, hs, ⟨k1, k2, k3, k4, k5, k6, k7⟩, ⟨m1, m2, m3, m4, m5, m6⟩, m7, m8⟩ :=
    H le_rfl h7
  refine ⟨x₁, D', h9, s, hs, ⟨?_, ?_⟩, ?_, ?_⟩
  · rwa [m1, m2, m3, m4, m5, m6]
  · rwa [m7, m8]
  · rwa [k1, k2, k3, k4, k5, k6]
  · rwa [k1, k2, k3, k4, k5, k7]

end SeibergWitten.HeegaardPlug
