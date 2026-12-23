/-
Existence of exact solutions of the Seiberg-Witten equations near solvable surfaces.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenLines

/-!
# Existence of exact solutions near surfaces

The linearised equation can be solved along a surface of a moving field. For large multiples of the
field the Seiberg-Witten equations have solutions near this surface, which join the generators at
its ends. The surface of a holomorphic disc is an example.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_lineStart`: solvable surfaces,
  with the explicit pairs near the solutions.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_areLines`: only the solutions, and
  the pairs at early times.
* `SeibergWitten.HeegaardPlug.exists_lineStart`, `SeibergWitten.HeegaardPlug.exists_areLines`: the
  surfaces of holomorphic discs.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Surface

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
  (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)

/-- The parts of the rays on which the field has the direction of the ray belong to the surface. -/
theorem AlignedField.RigidSurface.surface_subset (hμ : 0 < μ) :
    R.still.surface R.ends (N.surfaceWith q R.curve σ₀) ⊆ N.surfaceWith q R.curve σ₀ := by
  obtain ⟨l, hl, h⟩ := R.exists_isRayChart
  rintro p (⟨hp, -⟩ | ⟨j, t, ht, ht0, htp⟩)
  · exact hp
  · rw [(h j).length_eq] at ht0
    rw [(h j).region_eq] at ht
    rw [(h j).toFun_eq] at htp
    have h1 : 0 < zeroSign j * t / μ := by
      by_contra! h1
      rcases h1.lt_or_eq with h1 | h1
      · have h2 := H.isRayProfile.pos _ (neg_pos.2 h1)
        rw [H.isRayProfile.odd] at h2
        linarith
      · have h2 := H.isRayProfile.odd 0
        rw [neg_zero] at h2
        rw [h1] at ht0
        linarith
    refine N.surface_subset_surfaceWith (.inr ⟨j, zeroSign j * t / μ,
      ⟨h1.le, (div_le_iff₀' hμ).2 (ht.1.2.le.trans ?_)⟩, ?_⟩)
    · gcongr
      exact hl.2.le
    · rw [← htp]
      congr 2
      simp

/-- The surface is not empty. -/
private theorem nonempty_surface (hμ : 0 < μ) (hg : 0 < g) :
    (R.still.surface R.ends (N.surfaceWith q R.curve σ₀)).Nonempty := by
  obtain ⟨l, hl, h⟩ := R.exists_isRayChart
  let j : Fin g ⊕ Fin g := .inl ⟨0, hg⟩
  obtain ⟨t, h1, h2, -⟩ := (h j).exists_toFun_eq (zeroSign_eq j) hμ (by norm_num)
    (r := l / 2) ⟨(half_pos hl.1).le, half_lt_self hl.1⟩
  exact ⟨(0, _), .inr ⟨j, t, h1, h2 ▸ H.isRayProfile.pos _ (half_pos hl.1), rfl⟩⟩

end Surface

section Solvable

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)

/-- In the tube no sheet tends to the short orbit at early times. -/
theorem AlignedField.SolvableSurface.irrational_and_isNonresonant (hT : Irrational T) :
    Irrational (F.short.rotation 0 * R.tube.period / (2 * Real.pi)) ∧ ∃ S,
      (1 < k → IsNonresonant R.tube.period (-F.short.rotation 0 * R.tube.period) S
        fun _ : Fin k => 0) ∧
      (1 < m → IsNonresonant R.tube.period (F.short.rotation 0 * R.tube.period) S R.sheet) := by
  have h1 : Irrational (F.short.rotation 0 * R.tube.period / (2 * Real.pi)) := by
    obtain ⟨j, hj⟩ := F.short_rotation
    have h1 : F.short.rotation 0 * R.tube.period / (2 * Real.pi) = T⁻¹ + j := by
      change F.short.rotation 0 * F.short.period / (2 * Real.pi) = T⁻¹ + j
      rw [hj, F.short_period]
      field_simp
    rw [h1]
    exact hT.inv.add_intCast j
  obtain ⟨S, hS⟩ := R.exists_isNonresonant
  refine ⟨h1, S, fun _ => ⟨1, 0, one_pos, ⟨∅, 0, rfl, fun _ _ _ _ => rfl, by simp⟩,
    fun i _ x _ j hj => h1.ne_rational j (i + 1) ?_⟩, fun _ => hS⟩
  simp only [Nat.min_zero, Nat.cast_zero, zero_mul, mul_zero] at hj
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination hj

end Solvable

section Field

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J}

omit [T2Space M] [CompactSpace M] in
/-- Functions that cut off more slowly. -/
theorem _root_.SeibergWitten.VortexEnd.StillSet.AreCutoffs.mono {η η' : ℝ} {χ : J → M → ℝ}
    (h : N.AreCutoffs η χ) (hη : η ≤ η') : N.AreCutoffs η' χ :=
  { h with
    exists_slow := fun j => by
      obtain ⟨Λ, hΛ, c, hc, h1⟩ := h.exists_slow j
      exact ⟨Λ, hΛ, c, hc, fun p hp hpj => ⟨(h1 p hp hpj).1, fun h2 h3 i =>
        ((h1 p hp hpj).2 h2 h3 i).trans (by gcongr)⟩⟩ }

variable [MeasurableSpace M] [BorelSpace M]

/-- Large multiples of a stopped field are perturbations for which there are solutions. -/
theorem IsMovingField.exists_isPerturbation_derivSize_le {o : Manifold.Orientation (𝓡 3) M}
    {G G' : ExactField o} {E : ℝ → ExactField o} {Q : Set M} (hE : IsMovingField E Q G G')
    (hG : G.frame = e) {v : ℝ → M → Fin 3 → ℝ} {μ : ℝ → M → ℝ}
    (hv : ∀ t, ∀ x ∉ interior N.carrier, (E t).field x = μ t x • v t x)
    (hN : ∀ t, ∀ x ∈ N.domain, (E t).field x = N.field x) : ∃ D : ℝ, ∀ τ : ℝ, 0 < τ →
    ∀ᶠ ρ in atTop, let F := stoppedField E G G' (Real.log (ρ ^ 2) ^ 2)
      let w (t : ℝ) : M → Fin 3 → ℝ := ρ ^ 2 • F t
      N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 w ∧ IsSmoothFunctionFamily F ∧
        (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u (fun _ => (w (s * ρ ^ τ), 0)) ∧
          ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ)) ∧
        ∀ t y, MovingPath.derivSize e 3 F t y ≤ D ∧ ‖w t y‖ ≤ D * ρ ^ 2 ∧
          ∀ i, ‖pathDeriv e w t y (unit i)‖ ≤ D * ρ ^ 2 := by
  subst hG
  obtain ⟨D₁, h1⟩ := hE.exists_isPerturbation (u := u) hv hN
  obtain ⟨D₂, h2⟩ := hE.exists_derivSize_stoppedField_le 3
  refine ⟨max D₁ D₂, fun τ hτ => (h1 τ hτ).mono fun ρ ⟨h3, _, h4, h5⟩ => ⟨h3, (h2 _).1, h4,
    fun t y => ⟨((h2 _).2 t y).trans (le_max_right _ _), (h5 t y).1.trans ?_,
      fun i => ((h5 t y).2 i).trans ?_⟩⟩⟩ <;> gcongr <;> exact le_max_left _ _

end Field

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Exact solutions near a solvable surface** exist for all large multiples of the moving field.
Near the limits of this field lie its generators, which may be described by other one-forms for
it. The solutions are near explicit pairs whose sizes have the property `p`, if all sizes have it
that are large or small enough. -/
theorem AlignedField.SolvableSurface.exists_lineStart (hD : IsPlugDiagram a b c T) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε₂ ∈ Ioc 0 ε₁, ∃ δ₀ > 0, ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G₁' G₂' : ExactField o}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ ε₀ : ℝ}
      (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      (R.still.surface R.ends R.surface).Nonempty → R.still.surface R.ends R.surface ⊆ R.surface →
      0 < w → 0 < μ → H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = e ∧ G₁'.field = G₁.field → G₂'.frame = e ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction he u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x₁ x₂ z, R.AreLines x y ε₀ x₁ x₂ z ∧
        ∃ s : R.LineStart f ε₂ x₁ x₂ z, p s.l s.ε' s.S s.r s.K s.τ ∧
          p s.l s.ε' s.S s.r s.K s.τ' := by
  obtain ⟨ε₂, hε₂, η₀, hη₀, δ₀, hδ₀, H⟩ := StillSet.HasSurface.exists_areLines (Y := M) hf hε₁
  refine ⟨ε₂, hε₂, δ₀, hδ₀, η₀ / (Nat.card (Fin g ⊕ Fin g) + 1), by positivity, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N e he u G₁ G₂ G₁' G₂' x y k m n δ₁ η₁ ε₀ R hδ₁ hη₁ hne hsub hw
    hμ hB hu0 hu hε₀ hN₁ hN₂ hend p hp
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : M) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨⟨E₁, μ₁, hG₁⟩, hx, s₁, hs₁, hR₁⟩ := hend _ (.inl rfl)
  obtain ⟨⟨E₂, μ₂, hG₂⟩, hy, s₂, hs₂, hR₂⟩ := hend _ (.inr rfl)
  obtain ⟨ε₃, hε₃, S₁, L1⟩ := R.exists_hasLabel hD hw hμ hB hn hn1 hN₁.1 hG₁ hε₀ hx
    (.inr rfl) hs₁ hR₁ hf
  obtain ⟨ε₄, hε₄, S₂, L2⟩ := R.exists_hasLabel hD hw hμ hB hn hn1 hN₂.1 hG₂ hε₀ hy
    (.inl rfl) hs₂ hR₂ hf
  obtain ⟨hirr, S₃, hS₃⟩ := R.irrational_and_isNonresonant hD.irrational
  obtain ⟨D, hD'⟩ := R.isMovingField.exists_isPerturbation_derivSize_le R.frame_first (N := R.still)
    (v := R.unit) (μ := R.length) (fun t y hy => (R.isFilled t).field_eq y fun h =>
      hy (R.hasSurface.subset_interior h)) fun t y hy => R.field_eq t y (.inr hy)
  obtain ⟨x₁, x₂, z, s, ⟨hps, hε', hS', hr'⟩, ⟨hps', -⟩, H⟩ := H hu0 hu R.hasSurface hne
    (R.isSlow.mono hδ₁) (R.areCutoffs.mono hη₁) (fun _ _ => hirr) ⟨S₃, fun _ => hS₃⟩
    R.isInvertible
    (fun i => ⟨R.contDiff_weight i, R.hasCompactSupport_weight i, R.contMDiff_test i,
      disjoint_left.2 fun y hy => (R.notMem_tsupport i y hy).1,
      fun _ s hs => (R.notMem_tsupport i _ hs).2 s rfl, R.clockField_ne_zero i⟩)
    (F := fun r => stoppedField R.field G₁ G₂ (Real.log r ^ 2)) hD'
    (p := fun l ε' S r K τ => p l ε' S r K τ ∧ ε' ≤ min ε₃ ε₄ ∧ max S₁ S₂ ≤ S ∧ r ≤ R.radius / 2)
    (by
      filter_upwards [hp] with l hp
      filter_upwards [hp, Ioc_mem_nhdsGT (lt_min hε₃.1 hε₄.1)] with ε' hp hε'
      filter_upwards [hp, eventually_ge_atTop (max S₁ S₂)] with S hp hS
      filter_upwards [hp, Ioc_mem_nhdsGT (half_pos R.radius_pos)] with r hp hr K
      exact (hp K).mono fun τ hp => ⟨hp, hε'.2, hS, hr.2⟩)
  have hrR : 2 * s.r ≤ R.radius := by linarith
  have hτ := s.τ_pos
  have hτ' := s.τ_le
  have hτ₀ := s.τ'_le
  have hex := s.eventually_isStart.and (s.eventually_isNearbyLine.and (s.eventually_isNearbyEnd.and
    (eventually_ge_atTop 1)))
  have hmean {ρ : ℝ} (hρ : 1 ≤ ρ) {t : ℝ} (h : IsMovingStart he u
      (fun _ => R.perturbation (ρ ^ 2) t) (fun _ => s.unit ρ t) (fun _ => s.plane ρ t) s.K s.τ ρ
      (fun _ _ => 1) ![] (fun _ => s.A ρ t) fun _ => s.φ ρ t) :=
    (h.windowMean_le 0).trans (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith))
  -- the ends
  have hw' := R.eventually_perturbation_eq hτ
  rw [← hN₁.2, ← hN₂.2] at hw'
  obtain ⟨hL₁, D₁, hD₁⟩ := L1 ((le_max_left _ _).trans hS') s.l_pos hrR s.isTransverseSection
    (s.isSteady 0) s.isCurveSetting.isNormalSection
    (s.isPositiveMultiple.mono subset_rfl (hε'.trans (min_le_left _ _)) fun _ _ => rfl)
    (A := s.A) (φ := s.φ) (V := s.X₁) (x := fun ρ => x₁ (ρ ^ 2)) (C' := s.C) (ε₁ := ε₂)
    (K' := s.K) (τ' := s.τ') hτ (by linarith) (by
      filter_upwards [hex, hw'] with ρ ⟨⟨_, h1, _⟩, _, h2, hρ⟩ ⟨h3, _⟩
      obtain ⟨h4, h5, h6⟩ := h2 _ (.inl rfl)
      have h7 := hmean hρ h5
      rw [neg_one_mul, ← h3]
      exact ⟨h1.of_le le_rfl (hε'.trans (min_le_left _ _)) le_rfl, h4, h6, h7⟩)
  obtain ⟨hL₂, D₂, hD₂⟩ := L2 ((le_max_right _ _).trans hS') s.l_pos hrR s.isTransverseSection
    (s.isSteady 0) s.isCurveSetting.isNormalSection
    (s.isPositiveMultiple.mono subset_rfl (hε'.trans (min_le_right _ _)) fun _ _ => rfl)
    (A := s.A) (φ := s.φ) (V := s.X₂) (x := fun ρ => x₂ (ρ ^ 2)) (C' := s.C) (ε₁ := ε₂)
    (K' := s.K) (τ' := s.τ') hτ (by linarith) (by
      filter_upwards [hex, hw'] with ρ ⟨⟨_, h1, _⟩, _, h2, hρ⟩ ⟨_, h3⟩
      obtain ⟨h4, h5, h6⟩ := h2 _ (.inr rfl)
      have h7 := hmean hρ h5
      rw [one_mul, ← h3]
      exact ⟨h1.of_le le_rfl (hε'.trans (min_le_right _ _)) le_rfl, h4, h6, h7⟩)
  -- the energy
  obtain ⟨E, hE⟩ := R.exists_integral_norm_timeDeriv_le hu hu0 hf (ε₁ := ε₂) (ε' := s.ε')
    (K₁ := s.K) hrR s.isCurveSetting s.isTransverseSection (max s.K (max D₁ D₂)) hτ.le
    (hτ.le.trans hτ') (by linarith)
  have hsq : Tendsto (fun r : ℝ => √r) atTop atTop := Real.tendsto_sqrt_atTop
  refine ⟨x₁, x₂, z, {
    toAreLines := H E R.zeros ?_ (fun p hp => .inl (hsub hp)) fun t y h =>
      .inr (h.imp (fun h => R.field_eq_zero hn1 h.1 h.2) fun ⟨_, t, hk, ht⟩ => ⟨hk, t, ht⟩)
    eventually_hasLabel := ?_
    exists_integral_le := ⟨max D₁ D₂, ?_⟩ }, s, hps, hps'⟩
  · filter_upwards [hex, hE, hD₁, hD₂,
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun ρ : ℝ => s.C / ρ) atTop
        _).eventually_le_const one_pos] with ρ ⟨⟨h1, h2, _⟩, ⟨h3, h4, h5⟩, _, hρ⟩ hE hD₁ hD₂ hC'
    refine hE _ _ _ _ _ _ _ _ _ _ (h2.mono hC') (h1.mono (le_max_left _ _) (by linarith)) h5 h3 h4
      ?_
    rintro p (rfl | rfl)
    · exact hD₁.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hD₂.trans ((le_max_right _ _).trans (le_max_right _ _))
  · filter_upwards [hsq.eventually hL₁, hsq.eventually hL₂, eventually_ge_atTop 0] with r h1 h2 hr
    rw [Real.sq_sqrt hr] at h1 h2
    exact ⟨h1, h2⟩
  · filter_upwards [hsq.eventually hD₁, hsq.eventually hD₂, eventually_ge_atTop 0] with r h1 h2 hr
    rw [Real.sq_sqrt hr] at h1 h2
    rintro p (rfl | rfl)
    · exact h1.trans (le_max_left _ _)
    · exact h2.trans (le_max_right _ _)

/-- **Exact solutions near a solvable surface** exist for all large multiples of the moving field,
with explicit pairs near the generators at early times. -/
theorem AlignedField.SolvableSurface.exists_areLines (hD : IsPlugDiagram a b c T) :
    ∃ δ₀ η₀ : ℝ, 0 < δ₀ ∧ 0 < η₀ ∧ ∀ {thin : Set (S × ℝ)} {w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G₁' G₂' : ExactField o}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ ε₀ : ℝ}
      (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      (R.still.surface R.ends R.surface).Nonempty → R.still.surface R.ends R.surface ⊆ R.surface →
      0 < w → 0 < μ → H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = e ∧ G₁'.field = G₁.field → G₂'.frame = e ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction he u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∀ τ₀ : ℝ → ℝ, (∀ K, 0 < τ₀ K) → ∃ x₁ x₂ z, R.AreLines x y ε₀ x₁ x₂ z ∧
        ∃ K₀ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ K₀ ∧ ∀ᶠ r in atTop, ∃ (v n' : M → Fin 3 → ℝ) (A' φ : M → ℍ[ℝ])
          (V : M → SpinorPair), IsMovingStart he u (fun _ => r • G₁.field) (fun _ => v)
            (fun _ => n') K₀ τ √r (fun _ _ => 1) ![] (fun _ => A') (fun _ => φ) ∧
            IsNearbyEnd e (1 / 16) √r A' φ V (x₁ r) := by
  obtain ⟨f, hf⟩ := exists_isProfile one_half_pos
  obtain ⟨ε₂, -, δ₀, hδ₀, η₀, hη₀, h⟩ := exists_lineStart (L := L) (ι := ι) (o := o) hD hf one_pos
  refine ⟨δ₀, η₀, hδ₀, hη₀, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N e he u G₁ G₂ G₁' G₂' x y k m n δ₁ η₁ ε₀ R hδ₁ hη₁ hne hsub hw
    hμ hB hu0 hu hε₀ hN₁ hN₂ hend τ₀ hτ₀
  obtain ⟨x₁, x₂, z, h, s, hs, -⟩ := h R hδ₁ hη₁ hne hsub hw hμ hB hu0 hu hε₀ hN₁ hN₂ hend
    (p := fun _ _ _ _ K τ => τ ≤ τ₀ K) (.of_forall fun _ => .of_forall fun _ => .of_forall fun _ =>
      .of_forall fun _ K => (eventually_le_nhds (hτ₀ K)).filter_mono nhdsWithin_le_nhds)
  exact ⟨x₁, x₂, z, h, s.K, s.τ, s.τ_pos, hs, eventually_exists_isMovingStart s⟩

/-- **Exact solutions near a rigid surface** exist for all large multiples of the moving field. Near
the limits of this field lie its generators; they may be described by other one-forms for it. The
solutions are near explicit pairs whose sizes have the property `p`, if all sizes have it that are
large or small enough. -/
theorem exists_lineStart (hD : IsPlugDiagram a b c T) (hg : 0 < g) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε₂ ∈ Ioc 0 ε₁, ∃ δ₀ > 0, ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
      {G₁ G₂ G₁' G₂' : ExactField o} {q : ℂ → SymmetricProductSpace S g}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
      (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      0 < w → 0 < μ → H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = N.frame ∧ G₁'.field = G₁.field → G₂'.frame = N.frame ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction N.isFrame u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z ∧
        ∃ s : R.toSolvable.LineStart f ε₂ x₁ x₂ z, p s.l s.ε' s.S s.r s.K s.τ ∧
          p s.l s.ε' s.S s.r s.K s.τ' := by
  obtain ⟨ε₂, hε₂, δ₀, hδ₀, η₀, hη₀, h⟩ := AlignedField.SolvableSurface.exists_lineStart (L := L)
    (ι := ι) (o := o) hD hf hε₁
  refine ⟨ε₂, hε₂, δ₀, hδ₀, η₀, hη₀, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N K κ ℓ η δ₁ η₁ ε₀ C u G₁ G₂ G₁' G₂' q x y k m n σ₀ R hδ₁ hη₁ hw
    hμ hB hu0 hu hε₀ hN₁ hN₂ he p hp
  obtain ⟨x₁, x₂, z, h, s⟩ := h R.toSolvable hδ₁ hη₁ (nonempty_surface R hμ hg)
    (R.surface_subset hμ) hw hμ hB hu0 hu hε₀ hN₁ hN₂ he hp
  exact ⟨x₁, x₂, z, ⟨h.toAreLines, h.eventually_hasLabel, h.exists_integral_le⟩, s⟩

/-- **Exact solutions near a rigid surface** exist for all large multiples of the moving field. -/
theorem exists_areLines (hD : IsPlugDiagram a b c T) (hg : 0 < g) :
    ∃ δ₀ η₀ : ℝ, 0 < δ₀ ∧ 0 < η₀ ∧ ∀ {thin : Set (S × ℝ)} {w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
      {G₁ G₂ G₁' G₂' : ExactField o} {q : ℂ → SymmetricProductSpace S g}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
      (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      0 < w → 0 < μ → H.core < B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = N.frame ∧ G₁'.field = G₁.field → G₂'.frame = N.frame ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction N.isFrame u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∃ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z := by
  obtain ⟨f, hf⟩ := exists_isProfile one_half_pos
  obtain ⟨ε₂, -, δ₀, hδ₀, η₀, hη₀, h⟩ :=
    exists_lineStart (L := L) (ι := ι) (o := o) hD hg hf one_pos
  refine ⟨δ₀, η₀, hδ₀, hη₀, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N K κ ℓ η δ₁ η₁ ε₀ C u G₁ G₂ G₁' G₂' q x y k m n σ₀ R hδ₁ hη₁ hw
    hμ hB hu0 hu hε₀ hN₁ hN₂ he
  obtain ⟨x₁, x₂, z, h, -⟩ := h R hδ₁ hη₁ hw hμ hB hu0 hu hε₀ hN₁ hN₂ he
    (p := fun _ _ _ _ _ _ => True) (by simp)
  exact ⟨x₁, x₂, z, h⟩

end SeibergWitten.HeegaardPlug
