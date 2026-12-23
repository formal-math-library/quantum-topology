/-
Indices and multiplicities of the images of triangles on a nearby surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.CarriedIndex
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.NearbyOrientation

/-!
# Images of triangles on nearby surfaces

The image of a class of triangles on a nearby surface has the same index, and at the image of each
point off the circles the same multiplicity.

## Main results

* `RefinedNotions.SignedNaturality.isTriangleIndex_triangleImage_iff`: the indices.
* `RefinedNotions.SignedNaturality.isTriangleMultiplicity_triangleImage_iff`: the multiplicities.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {r : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)
  (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) {i j l : Fin N}
  {x y v : SymmetricProductSpace D.Surface D.d} {x' y' v' : SymmetricProductSpace (T a) D.d}
  (hx : Φ a x = x') (hy : Φ a y = y') (hv : Φ a v = v') (ψ : TriangleClass
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v)

/-- **The index of the image of a class of triangles.** -/
theorem isTriangleIndex_triangleImage_iff (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (μ : ℤ) :
    IsTriangleIndex (range ∘ (diagramAt hF (hr ha)).curve i)
        (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l)
        (triangleImage (Φ a).toHomeomorph (image_torus_curve hF (hr ha) hWV i)
          (image_torus_curve hF (hr ha) hWV j) (image_torus_curve hF (hr ha) hWV l) hx hy hv ψ) μ ↔
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  subst hx hy hv
  exact isTriangleIndex_comp_iff hF hWV hr ha hk hij hjl hil hu _ μ

/-- **The multiplicities of the image of a class of triangles.** -/
theorem isTriangleMultiplicity_triangleImage_iff {q : D.Surface}
    (hq : q ∉ ⋃ c, familySet D.curve c) (m : ℤ) :
    IsTriangleMultiplicity (h a q) (triangleImage (Φ a).toHomeomorph
        (image_torus_curve hF (hr ha) hWV i) (image_torus_curve hF (hr ha) hWV j)
        (image_torus_curve hF (hr ha) hWV l) hx hy hv ψ) m ↔ IsTriangleMultiplicity q ψ m := by
  subst hx hy hv
  have hpush : ∀ m, IsTriangleMultiplicity q ψ m → IsTriangleMultiplicity (h a q)
      (triangleImage (Φ a).toHomeomorph (image_torus_curve hF (hr ha) hWV i)
        (image_torus_curve hF (hr ha) hWV j) (image_torus_curve hF (hr ha) hWV l) rfl rfl rfl ψ)
        m := by
    rintro m ⟨w, hw, rfl, hm⟩
    have H := homotopicWith_comp hF hWV hr ha (ContinuousMap.HomotopicWith.refl w hw)
    have hw' : IsWhitneyTriangle (torus (range ∘ (diagramAt hF (hr ha)).curve i))
        (torus (range ∘ (diagramAt hF (hr ha)).curve j))
        (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v)
        ((SymFamily.symmetricMap (h a)).comp w) := by simpa using H.some.prop 0
    exact ⟨_, hw', Quot.sound H, SymFamily.hasMultiplicity_symmetricMap (h a)
      (hF.isOrientationPreservingOn (hr ha) Δ.data_conditions.2.2.2) hm⟩
  have hoff := (diagramAt hF (hr ha)).notMem_circle (image_notMem_familySet hF (hr ha) hq)
  obtain ⟨m₀, hm₀, -⟩ := existsUnique_isTriangleMultiplicity (D.notMem_circle hq i)
    (D.notMem_circle hq j) (D.notMem_circle hq l) ψ
  refine ⟨fun hm => ?_, hpush m⟩
  rwa [(existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) _).unique hm
    (hpush m₀ hm₀)]

end RefinedNotions.SignedNaturality
