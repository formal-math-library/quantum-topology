/-
The ends of slides consist of lines at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OwnSlideEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideStillCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripRayCurve

/-!
# The ends of slides are lines at rest

A line slides in a neck and comes to rest. The static curve at this end of the slide consists of
lines at rest, and over the rays of the handles it is that of all discs. So the ends of slides can
be compared with those of discs.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.exists_isEnd_isStillCurve`:
  **the ends of slides consist of lines at rest**.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SeibergWitten.DiscSurface SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G₃ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d} {K κ h : ℝ}
  {τ : Fin g ≃ Fin g} {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {B₁ : Fin g → Set ℝ} {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {Z : StripSize g} {K₁ : ℝ} {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {π₀ : ℝ × M → ℂ} {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n₁' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {X : WideCurve M g} {f : ℂ → ℝ} {ε₁ ς : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
  {z : ℝ → ℝ → MonopoleFloer.Field M} {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ l : Fin g ⊕ Fin g → ℝ → ℝ} {J : Set ℝ}

/-- **The ends of slides consist of lines at rest.** At late times in `J` neither the strips nor the
field `G₃` move. Then the end of the curve `X` of the lines is a curve of lines at rest. Over the
rays of the handles it is that of all discs. -/
theorem HasStrips.exists_isEnd_isStillCurve
    (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hroom : R.HasRoom s)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) (hD : IsPlugDiagram a b c T)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j))
    -- the numbers
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hB : H.radius 0 < B) (hμ : μ ∈ Ioc 0 (1 / 4)) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hK₁ : 1 ≤ K₁) (hZ : N.IsStripSize s Z) (hℓ : Z.ℓ ≤ 1 / 8)
    (hKK : 4 * K₁ ^ 2 * K ^ 6 ≤ Z.K) (hκκ : 3 * κ ≤ Z.κ) (hh : Z.h ≤ h) (hKe : 8 * K ≤ Z.exchange)
    -- the tuple, and its motions
    (hx : ∀ p, p ∈ points x ↔ ∃ i, P (.inl i) (x' (.inl i)) = p)
    (hv : ∀ i, IsCorner P ν x' i (τ i) (v i))
    (hG : IsPageFrame τ (fun i => conj (v i) / v i) (4 * Z.ℓ) K₁
      (fun i s => if s then (v i)⁻¹ else 1) G)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (X.S (s, t) b) = -(I • deriv G s b))
    (hW : ∀ i, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → x ∈ onePoint φ c r g → P (.inl i) (x' (.inl i)) ∈ φ.source →
      ‖φ (P (.inl i) (x' (.inl i))) - c‖ < r → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ b : EuclideanSpace ℂ (Fin g), let k := Sum.inr (α := Fin g) (τ i)
        fderiv ℝ (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) x).symm v))
            (extChartAt 𝓘(ℝ, Fin g → ℂ) x x) (W (discPlace ε μ s).re b) =
          fderiv ℝ (fun y => φ (P k y)) (x' k) (collarFrame (ν k) (x' k) (G s b i)))
    -- the curve
    (Λ : R.LineStart f ε₁ x₁ x₂ z) (hr : 2 * Λ.r ≤ R.radius) (hXv : X.v = R.unit) (hXσ : X.σ = Λ.σ)
    (hXP : X.P = Λ.P) (hXB : X.B = Λ.B) (hXμ : X.μ = R.length)
    (hXΩ : X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
      (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}) (hXZ : X.Z = ∅)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXs : IsStripCurve he u Z.K Z.r (4 * Z.ℓ) τ (fun i s => if s then (v i)⁻¹ else 1) G Z.p Z.q' F₁
      E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n₁ n₁' S₂ X)
    -- the end
    (hς : ς = 1 ∨ ς = -1) (hJ : ∀ᶠ t in atTop, ς * t ∈ J ∧ (R.field (ς * t)).field = G₃.field)
    (hrest : N.FollowLines e τ v x' (N.rayPlace s s.strip) ξ l F₁ E m₁ c₁ A₁ A₁' Q J) :
    ∃ X₀ : WideCurve M g, X.IsEnd he u Z ς X₀ ∧ N.IsRayCurve s Z he u X₀ ∧ X₀.S = X.S ∧
      N.IsStillCurve s G₃ x W ξ l X₀ := by
  have hε' : ε ∈ Ico 0 (1 / 2) := ⟨hε.1.le, by linarith [hε.2]⟩
  obtain ⟨r, X₀, π₁, L₁, L₁', k₁', n₂, n₂', S₁, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hR.exists_isEnd hroom hF hK hκ hμ.2 hε' hK₁ hG hS hZ hℓ hKK hκκ hh Λ hr hXv hXσ hXP hXB hXμ hXΩ
      hXZ hX hXs hς hJ hrest
  refine ⟨X₀, h3, (hR.endAtRays.freeze r).isRayCurve hs hw hd hε' hμ.1 hB (s.isRaised_strip hH).1 hZ
    (by linarith) hKe h7 (fun _ => ⟨rfl, rfl⟩) h6 h3.isWide hG (h4 ▸ hS), h4,
    hR.isStillCurve_freeze hroom hrest h1 hZ (by rw [hZ.c_eq]; exact h7) h5 ?_ ?_ h2 hx hv hD hP
      hG.contDiff.continuous hW hs hw hd hH hB hμ.1 hδ hε ⟨by linarith [Z.ℓ_pos], by linarith⟩⟩
  · exact h3.isWide.isCurveSetting.isNormalSection.contMDiff
  · exact h3.isStatic.section_eq

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
