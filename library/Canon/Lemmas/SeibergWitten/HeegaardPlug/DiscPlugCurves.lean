/-
The wide curves of the lines near discs in an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugBuilder

/-!
# The wide curves of discs in an exchange

The lines near the surface of a holomorphic disc in a plug have wide curves. They are fit for an
exchange with other lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsSetting.isPlugCurve`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Metric
open FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd SeibergWitten.VortexSurface Set
open Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {s : FineScale w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ K' κ' ℓ' η l a₀ t δ₁ η₁ : ℝ} {C : ℕ → ℝ}
  {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
  {k m n : ℕ} {σ₀ : Option ℂ}

/-- **The wide curve of a line near a disc is fit for an exchange.** The weight `θ'` is the edge
function `θ` near the surface, and `θ` is one near the axes of the handles. -/
theorem RigidSurface.IsSetting.isPlugCurve
    {R : N.RigidSurface K' κ' ℓ' C η (fun ζ => stripForm q (ζ.re, ζ.im)) u G₁ G₂ x k m n δ₁ η₁ σ₀}
    {f : ℂ → ℝ} {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    {Λ : R.toSolvable.LineStart f ε₁ x₁ x₂ z} {Ω Z' : Set (ℝ × M)} {d₁ : ℝ}
    {D : DiscSetting F s.handle P ν ε δ K κ ℓ a₀ s.strip s.right
      (fun ζ => stripForm q (ζ.re, ζ.im)) X₀ t}
    (hD : R.IsSetting Ω Z' Λ.σ Λ.P Λ.B d₁ Λ.foot Λ.R D) (hd₁ : d₁ ∈ Ioc 0 Λ.d)
    (hcar : ∀ τ y, ‖Λ.σ τ y‖ < d₁ → Λ.foot (τ, y) ∈ Z' → y ∉ R.still.carrier)
    (hP : IsDiscPlan F s.handle P ν ε δ K κ ℓ l a₀ s.strip s.right
      (fun ζ => stripForm q (ζ.re, ζ.im)) X₀) (hs : 156 ≤ s.room)
    (hH : s.handle.IsRaised H s.left s.right) (hB : H.radius 0 < B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s₀ : S}
    {x₁' x₂' : SymmetricProductSpace S g} {n₀ : ℕ} {D' : RegularDisc p a b s₀ x₁' x₂' q n₀}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {r : ℝ} (hG : IsWideFrame D' P ν X₀ r G)
    {Z : StripSize g} (hZ : N.IsStripSize s Z) (hℓ : 32 * Z.ℓ ≤ ℓ) (hK : 4 * Z.K ≤ Z.exchange)
    {X : WideCurve M g} (hX : D.IsWideCurve D' G (s.axis o ι a b c T L) Z.K (4 * Z.ℓ)
      (N.rayPlace s s.right) (N.rayPlace s s.strip) X) (hS : ∀ q ∈ HeegaardFloer.strip, X.S q =
        widePotential (Transverse.chartRep D'.chart (complexStructurePath _) (CR.rep D'.curve)) G
          (-μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) (q.1 + q.2 * I))
    (hX' : X.IsWide N.isFrame u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {θ θ' : M → ℝ} {O : Set M} (hO : IsOpen O) (hθO : EqOn θ' θ O)
    (hOs : closure (Prod.snd '' N.surface (fun ζ => stripForm q (ζ.re, ζ.im)) R.curve) ⊆ O)
    (hθ : ∀ j, ∀ r ∈ Ico (s.right + s.room / 4 + 1) B,
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), θ y = 1)
    (hlin : ∀ ε₁ : ℝ, WideCurve.IsLinearClass N.isFrame u (Z.exchange / (8 * Z.r))
      (fun y => Real.sin (N.exchangeAngle s y)) (fun t => N.exchangeUnit (R.field t).field)
      (fun _ => θ') (Λ.IsStart ε₁)) :
    R.toSolvable.IsPlugCurve s Z Λ θ' X := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hD.isRayCurve hP hs hG hZ hℓ hK hX hS hX'
  refine ⟨⟨h1, h2, h3, h4, h6, h5 ▸ hd₁⟩, fun hσ h => hD.notMem_carrier hcar hX
    (by linarith [Z.ℓ_pos]) hσ h,
    h7, fun j r hr => ?_, hlin⟩
  have hL := s.hasLongRay.add_le_tubeLength
  have hr' : r < H.radius 0 := (show r < H.tubeLength by
    rw [hH.tubeLength_eq]; linarith [hr.2]).trans_le
      (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl))
  have hr0 : 0 ≤ r := by
    linarith [hr.1, s.hasLongRay.one_le, s.hasLongRay.add_le, s.hasLongRay.lt]
  exact eventually_eq_one_of_eqOn hO hθO hOs ⟨hr0, hr'.le⟩
    (hθ j r ⟨by linarith [hr.1], hr'.trans hB⟩)

end SeibergWitten.HeegaardPlug.AlignedField
