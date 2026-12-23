/-
Solutions of the Seiberg-Witten equations near explicit pairs join generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines

/-!
# Solutions near given explicit pairs

Near a solvable surface of a moving field there are solutions of the Seiberg-Witten equations for
all large multiples of the field. They are near explicit pairs. All solutions near such pairs join
the generators at the ends of the surface.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_forall_areLines`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G₁' G₂' : ExactField o}
  {x y : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ ε₀ : ℝ} {f : ℂ → ℝ}

/-- **Solutions near explicit pairs** along a solvable surface join the generators at its ends. -/
theorem AlignedField.SolvableSurface.exists_forall_areLines
    (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) (hD : IsPlugDiagram a b c T)
    (hf : IsProfile (1 / 2) f) (hsub : R.still.surface R.ends R.surface ⊆ R.surface) (hw : 0 < w)
    (hμ : 0 < μ) (hB : H.core < B) (hu0 : ∀ y, u y ≠ 0)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hε₀ : F.IsFine ε₀)
    (hN₁ : G₁'.frame = e ∧ G₁'.field = G₁.field) (hN₂ : G₂'.frame = e ∧ G₂'.field = G₂.field)
    (hend : ∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
        Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
      (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
      p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
      ∃ s, F.IsLabelSection p.2.1 (direction he u) p.2.2.1 p.2.2.2 s ∧
        R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) :
    ∃ ε₃ > 0, ∃ S₀ : ℝ, ∀ {ε₂ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
      {z : ℝ → ℝ → MonopoleFloer.Field M} (s : R.LineStart f ε₂ x₁ x₂ z), s.ε' ≤ ε₃ → S₀ ≤ s.S →
      2 * s.r ≤ R.radius → (∀ (E : ℝ) (Z₀ : Set (ℝ × M)), (∀ᶠ ρ in atTop, ∀ s, ∫ t in (-s)..s, ∫ q,
          ‖extendedSection ((0, timeDeriv 1 (z (ρ ^ 2)) t) : Extended M) q‖ ^ 2 ∂frameVolume e ≤
            E * ρ ^ 2) → R.still.surface R.ends R.surface ⊆ Z₀ →
        (∀ t y, (y ∈ R.still.domain ∧ R.still.field y = 0 ∨
          ∃ (_ : Unit) (s : ℝ), k ≠ 0 ∧ R.tube (s, 0) = y) → (t, y) ∈ Z₀) →
        R.still.AreLines R.unit (fun _ : Unit => R.tube) R.ends R.surface Z₀ R.weight R.test
          R.perturbation x₁ x₂ z) →
      R.AreLines x y ε₀ x₁ x₂ z := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : M) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨⟨E₁, μ₁, hG₁⟩, hx, s₁, hs₁, hR₁⟩ := hend _ (.inl rfl)
  obtain ⟨⟨E₂, μ₂, hG₂⟩, hy, s₂, hs₂, hR₂⟩ := hend _ (.inr rfl)
  obtain ⟨ε₃, hε₃, S₁, L1⟩ := R.exists_hasLabel hD hw hμ hB hn hn1 hN₁.1 hG₁ hε₀ hx
    (.inr rfl) hs₁ hR₁ hf
  obtain ⟨ε₄, hε₄, S₂, L2⟩ := R.exists_hasLabel hD hw hμ hB hn hn1 hN₂.1 hG₂ hε₀ hy
    (.inl rfl) hs₂ hR₂ hf
  refine ⟨min ε₃ ε₄, lt_min hε₃.1 hε₄.1, max S₁ S₂, fun {ε₂ x₁ x₂ z} s hε' hS' hrR H => ?_⟩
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
  refine {
    toAreLines := H E R.zeros ?_ (fun p hp => .inl (hsub hp)) fun t y h =>
      .inr (h.imp (fun h => R.field_eq_zero hn1 h.1 h.2) fun ⟨_, t, hk, ht⟩ => ⟨hk, t, ht⟩)
    eventually_hasLabel := ?_
    exists_integral_le := ⟨max D₁ D₂, ?_⟩ }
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

end SeibergWitten.HeegaardPlug
