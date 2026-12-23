/-
For large perturbations the monopoles near a generator of a Heegaard diagram are nondegenerate.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OppositeMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniqueMonopole

/-!
# Monopoles near a generator are nondegenerate

There is one monopole near each generator, up to gauge transforms, and it is nondegenerate. So all
solutions with the label of the generator are nondegenerate.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isNondegenerate_of_isStill`
-/

open FloerAnalysis Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

/-- **Monopoles near a generator are nondegenerate** for large multiples of a still field. -/
theorem exists_holds_isNondegenerate_of_isStill (hE : IsGenericDiagram E)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {w : ℝ} (hw : 0 < w) {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (x : E.spinGenerators s) (x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x' j) ∈ SymmetricProductSpace.points x.1.1) →
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ : ExactField (-o)) Q,
      N.IsStill η x' G → G₀.frame = N.frame → G₀.form = (F n).form → IsFieldPath Q G₀ →
      N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop, ∀ k : ℕ, k < T →
        ∀ z, IsStationary G.isFrame (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0)) z →
          (F n).HasLabel m ε₁ x.1.1 k (z.1, (√r)⁻¹ • z.2) →
          MonopoleFloer.IsNondegenerate G.isFrame (fun y => G.vector (m y) y)
            (fun _ => (r • G.field, 0)) (blowUp G.frame z) := by
  obtain ⟨ε₀, hε₀, h⟩ :=
    exists_holds_exists_monopole_of_isStill (s := s) hE hD hz hF hcl ht hv hwind hm hm1 hw hA
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine x x' hx' => (h ε₁ hε₁ hfine x x' hx').mono ?_⟩
  rintro n d H μ B η N - h G G₀ Q hG hG₀ hG₀' hQ hfit rfl hs
  filter_upwards [h G G₀ Q hG hG₀ hG₀' hQ hfit rfl hs] with r h k hk z hz hzl
  obtain ⟨z₀, -, ⟨h0, h1⟩, h2⟩ := h k hk
  have hf : Q.opposite.frame r = fun k y => -G.frame k y := funext₂ fun i y => by
    change -Q.frame r i y = _
    rw [hQ.frame_eq, hG₀, hG.frame_eq]
  have h3 := (ExactField.areOpposite_smul hf Q.direction r).symm.isStationary G.isFrame
    (Q.opposite.isLocalFrameOn r) hz
  obtain ⟨γ, hγ, h4⟩ := h2 (oppositeField z) ⟨(z.1, (√r)⁻¹ • z.2), ⟨hz.smooth.1,
    ((√r)⁻¹ • ContinuousLinearMap.id ℝ _).contMDiff.comp hz.smooth.2⟩, hzl, fun y => by
      simp [oppositeField]⟩ h3
  exact ((ExactField.exists_isNondegenerate_iff hf).1
    ⟨h0, h4 ▸ SliceDatum.IsNondegenerate.gaugeField (D := (Q.opposite.datum r).perturb h0) h1 hγ⟩).2

end SeibergWitten.HeegaardPlug
