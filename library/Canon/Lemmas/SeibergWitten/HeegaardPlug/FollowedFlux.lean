/-
The flux of the curvature of lines that stay at a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedEnergy
import Canon.Lemmas.SeibergWitten.MovingPath.BoundedFlux

/-!
# The flux of lines that stay at a generator

We consider solutions for larger and larger multiples of a moving field which follow a constant
disc. Their energies in unit intervals of time are at most a multiple of the strength. So the flux
of their curvature through one-forms that live for a unit of time is at most a multiple of the size
of these, if the field is not small where they are supported.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_abs_curvatureFlux_le`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric FurtherProofs.MonopoleKnot
open Set SymmetricProductSpace Uniformity
open SeibergWitten.MovingPath (scaledPath)
open SeibergWitten.VortexSurface (curvatureFlux)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T : ℝ}

/-- A constant disc does not meet the short orbit. -/
private theorem hasClassMultiplicity_const (hD : IsPlugDiagram a b c T)
    {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x
      (.const _ x)) :
    HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
      (c.symm 0) (Quot.mk _ ⟨_, hu⟩) 0 := by
  refine ⟨_, hu, rfl, ∅, 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty _), by simp, by simp⟩
  rintro ⟨p, hp, k, hk⟩
  rw [diskExtension, dif_pos hz, ContinuousMap.const_apply] at hp
  subst hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points hx (mem_points_mk.2 ⟨k, hk⟩)).1
  exact (hD.disjoint_lower j).notMem_of_mem_left hj ⟨0, by simp, rfl⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {L : ℝ} [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Lines that stay at a generator** have a flux of at most a multiple of the size of the
one-forms. -/
theorem exists_forall_abs_curvatureFlux_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (x : J)
    (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N =>
        ∀ ⦃e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y⦄
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) ⦃K : Set M⦄
          ⦃G : ℝ → ExactField o⦄ ⦃v : (y : M) → TangentSpace (𝓡 3) y⦄,
          N.RunsForward e K G → direction he v = d →
          ∀ (k : ℕ) E Q,
            (F n).FollowDisc (A n) d ε₀ c₀ D₀ E q C₀ V (.const _ (q x)) (x, k) (x, k) Q →
          ∀ (z : ℕ → ℝ → MonopoleFloer.Field M) (s : ℕ → ℝ) (G' : ℕ → ℝ → M → Fin 3 → ℝ) (D : ℝ),
          (∀ i, IsMeanField e D G (G' i)) →
          (∀ i, Q.path i = scaledPath (Q.strength i) fun t => z i (t + s i)) →
          (∀ i, IsFlowOn he v (fun t _ => (Q.strength i • G' i t, 0)) univ (z i)) →
          (∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z i) t) ^ 2 ≤
            D₀ * Q.strength i) →
          ∀ {Z Z' : Set M} {c₁ : ℝ}, IsCompact Z → IsCompact Z' → Z ⊆ interior Z' → 0 < c₁ →
          (∀ i t, ∀ y ∈ Z', c₁ ≤ G' i t y ⬝ᵥ G' i t y) →
          ∃ C : ℝ, ∀ᶠ i in atTop, ∀ (W : ℝ → M → Fin 3 → ℝ) (t₀ η : ℝ), (∀ t y, ‖W t y‖ ≤ η) →
            (∀ t y, W t y ≠ 0 → t ∈ Icc t₀ (t₀ + 1) ∧ y ∈ Z) →
              |curvatureFlux he v W (z i)| ≤ C * η := by
  have hx := hqT x
  have hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (q x) (q x)
      (.const _ (q x)) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have : Nonempty M := ⟨ι (Classical.arbitrary S)⟩
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_integral_energyDensity_le hD hF hw hA hd hd1 hqT ht hpos
    hshort hu (PlaneModel.isHolomorphicDisk_constDisk _ _) C₀
  refine ⟨ε₁, hε₁, fun ε₀ h0 hfine c₀ D₀ hc => ?_⟩
  obtain ⟨V, hV, h1⟩ := h1 ε₀ h0 hfine c₀ D₀ hc
  refine ⟨V, hV, h1.mono fun {n _ _ _ _} _ N _ h1 => ?_⟩
  intro e he K G v hG hv k E Q hQ z s G' D hG' hQz hz hzE Z Z' c₁ hZ hZ' hZZ' hc₁ hc₁'
  obtain ⟨C₁, h2⟩ := h1 he hG hv k k (by simpa using hasClassMultiplicity_const hD hx hu) E Q hQ z s
    G' D hG' hQz hz hzE
  obtain ⟨C, -, h3⟩ := MovingPath.exists_forall_abs_curvatureFlux_le (he := he) (u := v)
    (by rwa [hv]) (by rwa [hv]) D (max C₁ D₀) hZ hZ' hZZ' hc₁
  refine ⟨C, ?_⟩
  filter_upwards [h2, Q.tendsto_strength.eventually_ge_atTop C,
    Q.tendsto_strength.eventually_ge_atTop 0] with i h2 h4 h5 W t₀ η
  exact h3 h4 (hG' i).1 (fun t y => ⟨(hG' i).2 t y, hc₁' i t y⟩) (hz i)
    (fun a b h => (hzE i a b h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h5))
    fun t => (h2 t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h5)

end SeibergWitten.HeegaardPlug
