/-
The wide curve of a constant disc does not see the time.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticSheets

/-!
# The wide curve of a constant disc

The field that follows a constant disc does not move. The pages of its surface and the sheets behind
the edges are products with the line, and so is the curve on the wide strip which is joined from
them.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsAtRest.isStatic`: **the wide curve is static**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x : SymmetricProductSpace S g}

/-- **The wide curve of a constant disc is static**, if the frame on the strip is. -/
theorem DiscSetting.IsAtRest.isStatic (hT : IsPlugDiagram a b c T)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) X t} (hD : D.IsAtRest)
    (hε : ε ∈ Ioc 0 (1 / 4)) {R : RegularDisc p a b s x x (.const _ x) 0}
    -- the pages
    {r : ℝ} {E : Set ℂ} {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}
    (hE : D.IsOverPages (8 * D.μ) r E) (hm : D.IsMotionMap R.chart R.curve E π N N')
    (hE' : ∀ z : ℂ, z.re ∈ Ioo 0 1 → discPlace ε D.μ z ∈ E)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (hG : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv R.chart (q, CR.rep R.curve q) (G q v) = W q.1 v)
    -- the sheets behind the edges
    {A : Fin g ⊕ Fin g → EdgeAxis w d} {C ℓ' : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
    {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M} {E' k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ} {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {B : Fin g ⊕ Fin g → Set ℝ} {m c' : Fin g ⊕ Fin g → ℂ → ℝ} (hℓ : ℓ' ≤ ℓ / 4)
    (hS : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E' j) (k j) (n₁ j) (n₂ j) (S₀ j) (B j)
      (m j) (c' j))
    -- the curve
    {Q : WideCurve M g} (hv : Q.v = D.v) (hσ : Q.σ = D.σ) (hd : Q.d = D.radius)
    (hf : Q.foot = D.foot) :
    let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
    (D.edgeSheets F₁ E' k n₂ S₀).IsJoined (4 * D.μ) ℓ' (edgePlaces x₁)
      (fun p => (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p)
      (fun p => (N p).comp ((G ((π p).re, (π p).im)).comp e))
      (fun p => (N' p).comp ((G ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e))) Q.π Q.L Q.L' →
    Q.IsStatic (1 - 2 * ε) := by
  intro k₀ e h
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  refine h.isStatic hc.ne' (by rw [hv]; exact hD.field_eq) (by rw [hσ]; exact hD.section_eq)
    (by rw [hσ, hd, hf]; exact hD.foot_eq) (fun r y hr r' => ?_) fun i s z hz => ?_
  · obtain ⟨h1, h2, h3⟩ := hm.eq_of_static hT hD.section_eq hε hE hE' hG r y hr r'
    refine ⟨h1, ?_, ContinuousLinearMap.ext fun v => ?_⟩
    · rw [← ContinuousLinearMap.comp_assoc, h2, ContinuousLinearMap.comp_assoc]
    · have h4 : (k₀ * I : ℂ) • e v = k₀ • I • e v := by rw [mul_smul]; rfl
      change N' _ (G _ ((k₀ * I : ℂ) • e v)) = N' _ (G _ ((k₀ * I : ℂ) • e v))
      simp only [h4, map_smul, h3]
  · have hz' : z ∈ edgePart (edgeHandle i s) (x₁ (edgeHandle i s) - 8 * D.μ) (ℓ / 4) := by
      have h1 := mem_sheetPart_edgePlaces.1 hz
      exact ⟨by linarith [h1.1, D.pos], h1.2.trans_le hℓ⟩
    obtain ⟨h1, h2, h3⟩ := (hS (edgeHandle i s)).eq_of_isAtRest hD hc hz'
    have h4 : D.σ = fun _ => D.σ 0 := funext hD.section_eq
    refine ⟨h1, ContinuousLinearMap.ext fun b => ?_, h3⟩
    change derivMap _ _ (F₁ _ z) (E' _ z b) = derivMap _ _ (F₁ _ z.re) (E' _ z.re b)
    rw [derivMap_apply, derivMap_apply, h4, h2, (congrArg Prod.snd h1 : (F₁ _ z).2 = _)]
    simp [pathDeriv]

end SeibergWitten.HeegaardPlug
