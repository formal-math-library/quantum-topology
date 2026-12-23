/-
The direction of a static field along the lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedHandle

/-!
# The direction of a static field

Off the first parts of the rays of the handles a static field has length one along the lines of a
generator. So it has a direction near these lines.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_stillDirection`
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- Each vector is a positive multiple of a unit vector, or zero. -/
private theorem exists_unit (x : Fin 3 → ℝ) :
    ∃ y : Fin 3 → ℝ, y ⬝ᵥ y = 1 ∧ (x ≠ 0 → ∃ k : ℝ, 0 < k ∧ x = k • y) := by
  by_cases hx : x = 0
  · exact ⟨![1, 0, 0], by simp, fun h => absurd hx h⟩
  have h1 : 0 < x ⬝ᵥ x := (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)).lt_of_ne'
    (mt dotProduct_self_eq_zero.1 hx)
  have h2 := Real.sqrt_pos.2 h1
  refine ⟨(√(x ⬝ᵥ x))⁻¹ • x, ?_, fun _ => ⟨√(x ⬝ᵥ x), h2, (smul_inv_smul₀ h2.ne' x).symm⟩⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']

/-- **Near the lines of a generator** a static field has a direction, off the first parts of the
rays. -/
theorem AlignedField.IsGuided.exists_stillDirection (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {K κ ℓ η : ℝ} {G : ExactField o}
    {x' : Fin g ⊕ Fin g → ℝ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G)
      (fun j => (N.guide j fun _ => x' j).curve) V) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B) {a₀ : ℝ}
    (hH : ∀ r ≥ a₀, H.speed r = 1) :
    ∃ v : M → Fin 3 → ℝ, (∀ q, v q ⬝ᵥ v q = 1) ∧ ∀ p ∈ N.stillLines x x',
      (∀ i, p ∉ N.handle i '' closedBall 0 a₀) →
        ∀ᶠ q in 𝓝 p, ∃ k : ℝ, 0 < k ∧ G.field q = k • v q := by
  choose v h1 h2 using exists_unit
  refine ⟨fun q => v (G.field q), fun q => h1 _, fun p hp hpa => ?_⟩
  have h3 : G.field p ⬝ᵥ G.field p = 1 :=
    (h.isMovingCurve_const hD hA hF hx hℓ hμ hε hd hB).dotProduct_self (0, p)
      ⟨hp, fun j r hr hr1 h => by
        refine hpa j ⟨_, ?_, h⟩
        have h1 : r < a₀ := not_le.1 fun h => hr1.ne (hH r h)
        have h2 := norm_spacePoint_sq ((r : ℂ), 0)
        simp at h2
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0))]⟩
  have h4 : G.field p ≠ 0 := fun h => by simp [h] at h3
  filter_upwards [G.contMDiff.continuous.continuousAt.eventually_ne h4] with q hq using h2 _ hq

end SeibergWitten.HeegaardPlug
