/-
Monopoles near a generator of a plug off its lines, for a path of metrics.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathMassive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathPhases

/-!
# Monopoles near a generator along a path of metrics

For large perturbations along a path of exact fields the stationary pairs near a generator are
monopoles, and their spinors are large off any neighbourhood of the lines of the generator, if these
lines do not move.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsLabelSection.exists_forall_isMonopole`
-/

open Filter HeegaardFloer MonopoleFloer Set
open FurtherProofs.MonopoleKnot (IsStationary)
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {x : SymmetricProductSpace S g} {k : ℕ} {s₀ : M → ℍ[ℝ]} {E : ℝ → ExactField o}
  {l μ : ℝ} {n : M → Fin 3 → ℝ}

/-- **Monopoles near a generator** are irreducible, and their spinors are large off its lines. -/
theorem PlugField.IsLabelSection.exists_forall_isMonopole (hs₀ : F.IsLabelSection (E 0) n x k s₀)
    (hD : IsPlugDiagram a b c T)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hE : IsMildPath E)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (E s) l μ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hEO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, s₀ y = 0 →
      (∀ k, (E s).frame k y = (E 0).frame k y) ∧ (E s).field y = (E 0).field y)
    {B : Set M} (hB : {y | (E 0).field y = 0 ∨ s₀ y = 0} ⊆ interior B) {ε₀ : ℝ} (hε₀ : F.IsFine ε₀)
    {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field (W s) (τ s))
    (C₀ : ℝ) : ∃ c D R : ℝ, 0 < c ∧ ∀ r ≥ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      IsStationary (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun _ => (r • (E s).field, 0)) y →
      F.HasLabel n ε₀ x k (y.1, (√r)⁻¹ • y.2) →
      VortexLine.energy (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun y k => (E s).form y fun _ => (E s).frame k y) (W s) (y.1, (√r)⁻¹ • y.2) ≤ C₀ →
      FurtherProofs.MonopoleKnot.IsMonopole (E s).isFrame (fun y => (E s).vector (n y) y)
        (fun _ => (r • (E s).field, 0)) y ∧ ∀ p ∉ interior B, ‖y.2 p‖ ≤ D * √r ∧
          c * √r ^ 2 + ∑ k, ‖VortexSurface.spinorDeriv (E s).isFrame
            (fun y => (E s).vector (n y) y) (fun _ p => imQ (y.1 p)) (fun _ => y.2) 0 p
              (VortexSurface.unit k)‖ ≤ ‖y.2 p‖ ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the lines of the generator
  have hZ := hs₀.isClosed_setOf_mem (Z := {p | (E 0).field p.2 = 0 ∨ s₀ p.2 = 0}) rfl
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ¬((E 0).field z₀ = 0 ∨ s₀ z₀ = 0) := by
    obtain ⟨f, hf, hf0, h1⟩ := hs₀.exists_short
    have h2 : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < F.short.radius / 2 :=
      continuous_norm.continuousAt.eventually_lt_const (by simpa using F.short.radius_pos)
    obtain ⟨w, ⟨h1, h2, h3⟩, hw⟩ := (((h1.and (h2.and (hf.eventually_ne hf0))).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] (0 : ℂ), _).exists
    refine ⟨F.short (0, w), fun h => ?_⟩
    obtain h | h := h
    · have h4 : F.short (0, w) ∉ A := (hv 0 h0).disjoint.notMem_of_mem_right
        (.inr ⟨(0, w), h2.le, rfl⟩)
      have h5 := F.dotProduct_self _ fun h => h4 ((hv 0 h0).handles_subset h)
      rw [← (hv 0 h0).field_eq h4, h] at h5
      simp at h5
    · have h4 := h1.symm.trans h
      rw [← norm_eq_zero, Cylinder.norm_spinorSMul_eq (by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 (F.short (0, w))), norm_pow] at h4
      simp_all
  have hK : IsClosed ({z₀} ∪ (interior B)ᶜ) :=
    isClosed_singleton.union isOpen_interior.isClosed_compl
  obtain ⟨σ, hσ0, hσ1, -⟩ := exists_continuous_zero_one_of_isClosed hZ hK
    (disjoint_left.2 fun p hp h => h.elim (fun h => hz₀ (mem_singleton_iff.1 h ▸ hp))
      fun h => h (hB hp))
  have hσE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (γ : ℝ → M) (hγ : (E s).IsTrajectory γ)
      (h : (∃ p ∈ points x, F.page (p, 3 / 2) ∈ range γ) ∨ k ≠ 0 ∧ F.winding (γ 0) = 0) :
      (σ (γ 0) : ℍ[ℝ]) = 0 := by
    have h1 := hσ0 (show (E 0).field (γ 0) = 0 ∨ s₀ (γ 0) = 0 from
      .inr (hs₀.eq_zero_of_isTrajectory (hEO s hs) hγ h))
    simp [h1]
  have hσK (p : M) (hp : p ∈ ({z₀} ∪ (interior B)ᶜ : Set M)) :
      (σ p : ℍ[ℝ]) ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (E s).field p ≠ 0 := by
    refine ⟨by simp [hσ1 hp], fun s hs h => ?_⟩
    have h1 : (E 0).field p = 0 := by
      obtain ⟨i, rfl | rfl⟩ := (hv s hs).eq_of_field_eq_zero p h
      exacts [((hv 0 h0).isSimpleZero_lower i).1, ((hv 0 h0).isSimpleZero_upper i).1]
    exact one_ne_zero ((hσ1 hp).symm.trans (hσ0 (.inl h1)))
  -- the spinor is large off the lines
  obtain ⟨c₁, D, R₁, hc₁, hR₁⟩ := PlugField.exists_add_norm_spinorDeriv_le_of_isMildPath (C := C₀)
    hD hE hv hn hn1 hW hε₀ hx (Quaternion.continuous_coe.comp σ.continuous) hσE hK.isCompact hσK
  refine ⟨c₁, D, max R₁ 1, hc₁, fun r hr s hs y hy hyl hyE => ?_⟩
  obtain ⟨hr₁, hr1⟩ := max_le_iff.1 hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have h9 := Real.sqrt_pos.2 hr0
  have h10 (p : M) (hp : p ∈ ({z₀} ∪ (interior B)ᶜ : Set M)) : ‖y.2 p‖ ≤ D * √r ∧
      c₁ * √r ^ 2 + ∑ k, ‖VortexSurface.spinorDeriv (E s).isFrame
        (fun y => (E s).vector (n y) y) (fun _ p => imQ (y.1 p)) (fun _ => y.2) 0 p
          (VortexSurface.unit k)‖ ≤ ‖y.2 p‖ ^ 2 := by
    obtain ⟨h10, h11⟩ := hR₁ s hs r hr₁ _ ((E s).isPath_const_of_isStationary hr0 hy) hyE hyl p hp
    have h12 : ‖((√r)⁻¹ • y.2) p‖ = ‖y.2 p‖ / √r := by
      rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg h9.le, inv_mul_eq_div]
    rw [smul_inv_smul₀ h9.ne', h12, div_pow, Real.sq_sqrt hr0.le, mul_div_cancel₀ _ hr0.ne'] at h11
    rw [h12, div_le_iff₀ h9] at h10
    exact ⟨h10, (Real.sq_sqrt hr0.le).symm ▸ h11⟩
  refine ⟨⟨hy, fun h => ?_⟩, fun p hp => h10 p (.inr hp)⟩
  have h11 := (h10 z₀ (.inl rfl)).2
  rw [h, Pi.zero_apply, norm_zero, zero_pow two_ne_zero] at h11
  have : 0 < c₁ * √r ^ 2 := by positivity
  exact (add_pos_of_pos_of_nonneg this (Finset.sum_nonneg fun _ _ => norm_nonneg _)).not_ge h11

end SeibergWitten.HeegaardPlug
