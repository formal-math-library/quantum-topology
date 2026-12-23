/-
The official solution of a surface without clocks is the only one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReversedUnique

/-!
# The official solution of a surface without clocks

If a solvable surface has no clocks, there is one solution of the Seiberg-Witten equations near it
for each large perturbation. Read backwards, it is a rigid official solution. All official solutions
of bounded energy between the same monopoles are gauge transforms of it.

## Main results

* `AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField_datum`, in
  `SeibergWitten.HeegaardPlug`.
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {δ₁ η₁ : ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {x y : SymmetricProductSpace S g} {k m : ℕ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **The only official solution** of a surface without clocks, in any frame: each official solution
of bounded energy with the same ends is a gauge transform of it, if the zeros of sequences of such
solutions tend to the surface. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField_datum
    {R : N.SolvableSurface he u G₁ G₂ k m 0 δ₁ η₁} (hT : R.HasTimes) (hδ₁ : δ₁ ≤ 1 / 10)
    (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
      z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G₁' G₂' : ExactField o}
    {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁) (hG₂ : F.IsVariant A G₂' E₂ μ₂)
    (h₁ : ∃ s, F.IsLabelSection G₁' (direction he u) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
    (h₂ : ∃ s, F.IsLabelSection G₂' (direction he u) y m s ∧
      R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s) {ε₀ : ℝ} (hε₀ : F.IsFine ε₀)
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hz : R.AreLines x y ε₀ x₁ x₂ z) {E : ℝ}
    (hlim : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
      ∀ (r : ℕ → ℝ) (y₁ y₂ : ℕ → MonopoleFloer.Field M) (z' : ℕ → ℝ → MonopoleFloer.Field M),
      Tendsto r atTop atTop → (∀ i, IsMovingLine he u (R.perturbation (r i)) (y₁ i) (y₂ i) (z' i) ∧
        F.HasLabel (direction he u) ε₀ x k ((y₁ i).1, (√(r i))⁻¹ • (y₁ i).2) ∧
        F.HasLabel (direction he u) ε₀ y m ((y₂ i).1, (√(r i))⁻¹ • (y₂ i).2) ∧
        ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z' i) t) ^ 2 ≤ E * r i) →
        ∃ (φ : ℕ → ℕ) (E : ℝ), StrictMono φ ∧
          HasZeroLimit he u E (r ∘ φ) (fun i => R.perturbation (r (φ i))) σ (z' ∘ φ))
    -- the data
    {Q : DataPath M} {G₀ : ExactField o} (hQ : IsFieldPath Q G₀) (hG₀ : G₀.frame = e)
    (hQu : direction he u = Q.direction) :
    ∀ᶠ r in atTop, let B := Q.opposite.datum r
      ∀ z' left right left' right',
        IsMovingLine B.isLocalFrameOn B.field (fun t => R.perturbation r (-t)) left right
          (reverseField (z r)) →
        IsMovingLine B.isLocalFrameOn B.field (fun t => R.perturbation r (-t)) left' right' z' →
        (∃ γ ∈ gaugeGroup M, gaugeField B.isLocalFrameOn B.field γ left' = left) →
        (∃ γ ∈ gaugeGroup M, gaugeField B.isLocalFrameOn B.field γ right' = right) →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z' t) ^ 2 ≤ E * r) →
          ∃ γ ∈ gaugeGroup M, ∀ t,
            gaugeField B.isLocalFrameOn B.field γ (z' t) = reverseField (z r) t := by
  borelize M
  obtain ⟨f, hfe⟩ : ∃ f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y, ∀ k y, f k y = -e k y :=
    ⟨_, fun _ _ => rfl⟩
  have hf (r : ℝ) : f = Q.opposite.frame r := funext fun k => funext fun y => by
    show _ = -Q.frame r k y
    rw [hfe, hQ.frame_eq, hG₀]
  have h0 : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ :=
    hf 0 ▸ Q.opposite.isLocalFrameOn 0
  filter_upwards [hz.eventually_forall_exists_gaugeField_reverse hT hδ₁ hη₁ hR hu hu0 hD hB hH hs
    hxy hG₁ hG₂ h₁ h₂ hε₀ hlim (hf := h0) hfe hQu rfl] with r hr
  obtain rfl := hf r
  exact hr

end SeibergWitten.HeegaardPlug
