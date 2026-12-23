/-
The linearised equation of the surface of a regular holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscMotion

/-!
# Regular discs have regular surfaces

At a regular holomorphic disc the values of the linearised equation are dense. The same holds for
the linearised equation of its surface, if the surface is long enough behind the edges of the pages.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.hasDenseValues`: right sides in the pages are nearly values
  of the linearised equation of the surface.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric SeibergWitten.DiscSurface Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Matrix Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **Density at a regular disc**: right sides in the pages are nearly values of the linearised
equation of the surface of the disc, on normal fields of bounded norm. -/
theorem PlugField.hasDenseValues (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    -- the disc
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    (hs : Function.Surjective (linearisation Φ (complexStructurePath _) ξ))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    -- its edges
    {w d K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d) (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁)
    (hb₁ : b₁ + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1)
    (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {C : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(f j (z.im, z.re)).im| ≤ δ / 2 ∧
        ‖fderiv ℝ (fun z : ℂ => f j (z.im, z.re)) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r))) :
    HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im))
      (fun j z => f j (z.im, z.re)) := by
  intro N₀ G₀ J₀ f₀ hG hf₀ hfG δ' hδ'
  obtain ⟨Y, hY, hYc, hYs⟩ := exists_rightSide_pageMotion F hε hF h hsm hhol hξ hG hf₀
    fun z hz => ⟨(hfG z hz).1, (hfG z hz).2.1⟩
  obtain ⟨Z, K₀, hZ, key⟩ := F.exists_isMotionField hD hε hF hu h hΦ hhol hsm hends hξ hz hw hd hK
    hκ hℓ hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1 hP hf hfq (ν := ν)
  obtain ⟨X, hX, hXc, hXr, hXZ, hXle⟩ := exists_integral_linearExpr_sub_le hp hp'
    isAlmostComplexPath_complexStructurePath h hΦ hsm hends hξ hs hZ hY hYc
      (ε := δ' ^ 2 / (2 * (g + 1) * (K₀ ^ 2 + 1))) (by positivity)
  have hSc : IsCompact ((fun z => (G₀ (z, 0)).1) '' tsupport f₀) :=
    hf₀.hasCompactSupport.isCompact.image_of_continuousOn (continuous_fst.comp_continuousOn
      (hG.contMDiffOn.continuousOn.comp (by fun_prop) hf₀.tsupport_subset))
  obtain ⟨K', t, ht, key⟩ := key X Y _ hX hXc hXr hXZ hY hYc hSc (forall_mem_image.2 hfG)
    (δ' ^ 2 / 2) (by positivity)
  -- the distance from the edges
  obtain ⟨ρ₀, hρ₀, hSρ⟩ := hSc.exists_forall_le' (f := fun ζ => min ζ.re (1 - ζ.re)) (a := 0)
    (by fun_prop) (forall_mem_image.2 fun z hz =>
      lt_min (hfG z hz).1.1 (sub_pos.2 (hfG z hz).1.2))
  refine ⟨K', min t (min (ε / 2) (ρ₀ / 4)), lt_min ht (lt_min (half_pos hε.1) (by positivity)),
    fun D s hs => ?_⟩
  obtain ⟨hμt, hμε, hμρ⟩ : D.μ ≤ t ∧ D.μ ≤ ε / 2 ∧ D.μ ≤ ρ₀ / 4 := by simpa using D.le
  obtain ⟨η, w, h1, h2⟩ := key (D.ofLE (min_le_left _ _)) s
    { isTestField := hs.isTestField
      exists_eq := fun t y h0 hy => by
        obtain ⟨z, hz, h1⟩ := hs.exists_eq t y h0 hy
        exact ⟨_, ⟨z, hz, rfl⟩, _, hG.mem_points z (hf₀.tsupport_subset hz), h1⟩
      mul_eq := hYs ⟨D.pos, hμε⟩ D.isDiscSection.isCurveSetting (D.isPageSection (by linarith) hε hF
        (by linarith [H.tubeLength_le_core, H.le_radius (d + 1) (by linarith), D.radius_le])).1
        hs.exists_eq hs.mul_eq fun z hz => by
          obtain ⟨h1, h2⟩ := le_min_iff.1 (hSρ _ ⟨z, hz, rfl⟩)
          refine ⟨?_, fun h => (hfG z hz).2.2 (h ▸ hG.mem_points z (hf₀.tsupport_subset hz))⟩
          have h3 : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
          have h4 := mul_le_mul h3 h1 hρ₀.le (by linarith)
          have h5 := mul_le_mul h3 h2 hρ₀.le (by linarith)
          change ε - D.μ + (1 - 2 * ε + 2 * D.μ) * (G₀ (z, 0)).1.re ∈ Ioo ε (1 - ε)
          constructor <;> linarith }
  refine ⟨η, w, h1.isTestField, h1.isTestField_spread, h1.imQ_mul, h1.isTestField_equation,
    h1.eq_curveOperator, h1.curveIntegral_le, h2.trans ?_⟩
  have h3 : g * (K₀ ^ 2 * (δ' ^ 2 / (2 * (g + 1) * (K₀ ^ 2 + 1)))) ≤ δ' ^ 2 / 2 := by
    rw [show g * (K₀ ^ 2 * (δ' ^ 2 / (2 * (g + 1) * (K₀ ^ 2 + 1)))) =
      δ' ^ 2 / 2 * (g / (g + 1) * (K₀ ^ 2 / (K₀ ^ 2 + 1))) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (div_le_one_of_le₀ (by linarith)
      (by positivity)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
  calc _ ≤ g * (K₀ ^ 2 * (δ' ^ 2 / (2 * (g + 1) * (K₀ ^ 2 + 1)))) + δ' ^ 2 / 2 := by gcongr
    _ ≤ _ := by linarith

end SeibergWitten.HeegaardPlug
