/-
What the lines near the surface of a disc need to be exchanged with others.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideCurveRegion

/-!
# The lines of discs in an exchange

The lines near two surfaces in a plug are exchanged in the handles. There the weight of the surface
should be one near the rays of the handles, and the wide curves should stay away from the set where
nothing moves. We prove this for the surfaces of holomorphic discs.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsEdgeFunction.exists_eventually_eq_one`: the weight.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsSetting.notMem_carrier`: the wide curve.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves Metric SeibergWitten.VortexSurface Set
open Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- **Edge functions that are one near the axes** of the handles. -/
theorem IsEdgeFunction.exists_eventually_eq_one {x r₁ r₂ : ℝ} {θ : M → ℝ}
    (h : N.IsEdgeFunction x r₁ r₂ θ) : ∃ θ', N.IsEdgeFunction x r₁ r₂ θ' ∧
      ∀ j, ∀ r ∈ Ico r₂ B, ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), θ' y = 1 := by
  have h0 : Real.smoothTransition (2 * 0) = 0 := by simp
  have h1 : Real.smoothTransition (2 * 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨fun y => Real.smoothTransition (2 * θ y), ⟨?_, fun y => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun hp ht => ?_, fun hr => ?_, fun hp => ?_, fun hy => ?_,
    fun hy => ?_, fun hy => ?_⟩, fun j r hr => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
      h.contMDiff
  · simp only [h.line_eq hp ht, h1]
  · simp only [h.axis_eq hr, h1]
  · simp only [h.ball_eq hp, h0]
  · simp only [h.page_eq hy, h0]
  · simp only [h.back_eq hy, h0]
  · simp only [h.short_eq hy, h0]
  · filter_upwards [h.contMDiff.continuous.continuousAt.eventually_const_lt
      (show 1 / 2 < θ (N.handle j (spacePoint (r, 0))) by rw [h.axis_eq hr]; norm_num)] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The points of the axes are on the surface of each disc. So a function that is a given one near
the surface is one near the axes, too. -/
theorem eventually_eq_one_of_eqOn {q : ℂ → SymmetricProductSpace S g}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {θ θ' : M → ℝ} {O : Set M} (hO : IsOpen O) (h : EqOn θ' θ O)
    (hq : closure (Prod.snd '' N.surface q ξ) ⊆ O) {j : Fin g ⊕ Fin g} {r : ℝ}
    (hr : r ∈ Icc 0 (H.radius 0))
    (hθ : ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), θ y = 1) :
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), θ' y = 1 := by
  filter_upwards [hθ, hO.mem_nhds (hq (subset_closure
    ⟨(0, N.handle j (spacePoint (r, 0))), .inr ⟨j, r, hr, rfl⟩, rfl⟩))] with y h1 h2
  rw [h h2, h1]

variable [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] [Nonempty S] {H' : Handle w d}
  {K κ ℓ K' κ' ℓ' η a₀ a₁ b₁ t δ₁ η₁ : ℝ} {C : ℕ → ℝ}
  {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
  {k m n : ℕ} {σ₀ : Option ℂ}

/-- **The wide curve is off the set in which nothing moves**, if this is known for the region of the
disc. -/
theorem RigidSurface.IsSetting.notMem_carrier
    {R : N.RigidSurface K' κ' ℓ' C η (fun ζ => stripForm q (ζ.re, ζ.im)) u G₁ G₂ x k m n δ₁ η₁ σ₀}
    {Ω Z' : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M}
    {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {D : DiscSetting F H' P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm q (ζ.re, ζ.im)) X₀ t}
    (hD : R.IsSetting Ω Z' σ P' B' d' foot R' D)
    (h : ∀ τ y, ‖σ τ y‖ < d' → foot (τ, y) ∈ Z' → y ∉ R.still.carrier)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x₁ x₂ : SymmetricProductSpace S g} {n₀ : ℕ}
    {D' : RegularDisc p a b s x₁ x₂ q n₀} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {A' : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ₁ : ℝ} {y₀ y₁ : Fin g ⊕ Fin g → ℝ} {X : WideCurve M g}
    (hX : D.IsWideCurve D' G A' K₁ ℓ₁ y₀ y₁ X) (hℓ : ℓ₁ ≤ ℓ / 4) {Z : StripSize g} {τ : ℝ} {y : M}
    (hσ : ‖X.σ τ y‖ < X.d) (hy : X.IsOverStrip Z (X.foot (τ, y))) : y ∉ R.still.carrier := by
  have h1 := hX.mem_region hℓ hy
  obtain ⟨-, h2, -, -, h3, h4⟩ := hX.setting_eq
  rw [h2, h3] at hσ
  rw [h4] at h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hD
  exact h τ y hσ h1

end SeibergWitten.HeegaardPlug.AlignedField
