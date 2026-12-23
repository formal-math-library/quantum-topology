/-
Conormal spinors along the surface of a holomorphic disc, with bounds.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageConormal
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleFormBound
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalProduct

/-!
# Conormal spinors in the pages

A form on the motions of the tuples of a holomorphic disc, with support in the pages, is a conormal
spinor along the surface of the disc. Its norm is bounded by a constant that does not depend on the
surface behind the pages.

## Main result

* `SeibergWitten.HeegaardPlug.exists_pageConormal_le`: conormal spinors of bounded norm.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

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

/-- **Conormal spinors in the pages** for a form on the motions of the tuples, with a bound. -/
theorem exists_pageConormal_le (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {k : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) {A' : Set ℂ}
    {μ₂ : ℝ} (hμ₂ : ∀ μ ∈ Icc 0 μ₂, μ ∈ Icc 0 (ε / 2) ∧ ∀ ζ ∈ A',
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hA' : ∀ ζ ∈ A', ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)))
    (hkA : {ζ : ℂ | (ζ.re, ζ.im) ∈ tsupport k} ⊆ interior A') :
    ∃ C : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
      {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ Ioc 0 μ₂ →
      IsCurveSetting he τ v Ω σ P B d foot R' → IsPageSection F ε μ u e v Ω σ →
      (∀ ζ ∈ A', ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
      ∃ W' N : ℝ → M → ℍ[ℝ], IsTestField univ W' ∧ IsConormal he τ v σ W' ∧ IsTestField univ N ∧
        (∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he τ y)) ∧
        (∀ t y, σ t y = 0 → (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport k →
          ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) ≠ (t, y)) →
            W' t y = 0 ∧ N t y = 0) ∧
        curveIntegral e σ foot (fun t y => ‖W' t y‖ ^ 2) ≤ C ^ 2 ∧
        (∀ Z : Set (ℝ × M), IsClosed Z → Z ⊆ Ω →
          IsDualValue he τ v σ P B d foot (curveRegion σ d foot Z) W' N 0) ∧
        ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
          (∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
            s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
          F.IsTupleForm ε μ e σ Ψ u ζ (k (ζ.re, ζ.im)) fun p h => h * W' p.1 p.2 := by
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hF ha hb hu h hhol hξ hca hz
  obtain ⟨K₁, hK₁⟩ := F.exists_norm_le_of_isTupleForm hD hε hF h hhol hξ
  obtain ⟨C, hC⟩ := exists_curveIntegral_norm_sq_le F hε hF ha hb hu h hhol hξ hca hz hk.continuous
    hkc hμ₂ hA' hkA K₁
  refine ⟨C, ?_⟩
  intro μ e he v τ Ω σ P B d foot R' hμ hS hσ hΩ
  have hμ' : μ ∈ Ioc 0 (ε / 2) := ⟨hμ.1, (hμ₂ μ ⟨hμ.1.le, hμ.2⟩).1.2⟩
  have hA₂ (ζ : ℂ) (hζ : ζ ∈ A') := (hμ₂ μ ⟨hμ.1.le, hμ.2⟩).2 ζ hζ
  have hA₃ (ζ : ℂ) (hζ : ζ ∈ A') (s : S) (hs : s ∈ points (stripForm u (ζ.re, ζ.im))) :
      s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω :=
    ⟨fun h => (hA' ζ hζ).2.2 (h ▸ hs), hΩ ζ hζ s hs⟩
  obtain ⟨W', N, h1, h2, h3, h4, h5, -, h7, h8⟩ := F.exists_pageConormal hε hF ha hb hu h hsm hhol
    hξ hca hz hμ' hS hσ hk hkc fun ζ hζ => ⟨hA₂ ζ (interior_subset (hkA hζ)),
      (hA' ζ (interior_subset (hkA hζ))).2.1, hA₃ ζ (interior_subset (hkA hζ))⟩
  refine ⟨W', N, h1, h2, h3, h4, h5, hC hμ hS hσ hΩ h1 (fun t y h0 hy => (h5 t y h0 hy).1) ?_, h7,
    h8⟩
  intro ζ hζ φ hφ c' r hc hq s p h0 hp
  obtain ⟨-, h', k1, k2, k3⟩ := hK₀ hμ' hS hσ (hA₂ ζ hζ) φ hφ c' r hc hq h0 hp
  obtain ⟨k4, k5⟩ := eventually_page F hε hF' hμ.1 (hA₂ ζ hζ) hφ hc hq isOpen_interior h0 hp
  have k6 := hK₁ hμ' hS ζ (hA₂ ζ hζ) _ _ (h8 ζ (hA₂ ζ hζ) (hA₃ ζ hζ)) φ hφ c' r hc hq h0 hp
    (k5.mono fun ζ' ⟨l1, _, l2, l3, l4⟩ => (hσ ζ' l1 _ l2 l3 l4).1) ?_ h' k2 ?_
  · rw [norm_mul] at k6
    exact le_of_mul_le_mul_left (k6.trans_eq (mul_left_comm _ _ _)) (norm_pos_iff.2 k1)
  · exact (hσ ζ (hA₂ ζ hζ) _ k5.self_of_nhds.2.2.1 h0 hp).2
  · exact h2.mul_mem_lineSpace (contMDiff_direction he τ hS.contMDiff_field hS.field_ne_zero)
      (fun y => dotProduct_direction_self he τ (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
      hS.isNormalSection (hσ ζ (hA₂ ζ hζ) _ k5.self_of_nhds.2.2.1 h0 hp).1 (interior_subset hp) k3

end SeibergWitten.HeegaardPlug
