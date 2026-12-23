/-
Characters of the images of triangles on a nearby surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.ImageTriangles

/-!
# Characters on nearby surfaces

A map of the surface to the circle is carried to the nearby surfaces.  Its character takes the same
value at a class of triangles and at the image of this class.

## Main results

* `RefinedNotions.SignedNaturality.triangle_classTwist_triangleImage`: the values.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality

namespace RefinedNotions.SignedNaturality

/-- The product of the values at the points of a carried tuple. -/
theorem productMap_symmetricMap {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] {d : ℕ} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (V : C(S, Circle)) (q : SymmetricProductSpace S d) :
    ClassExistence.productMap (V.comp (e.toHomeomorph.symm : C(S', S)))
        (SymFamily.symmetricMap e q) = ClassExistence.productMap V q := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective q
  rw [SymFamily.symmetricMap_mk, ClassExistence.productMap_mk, ClassExistence.productMap_mk]
  exact Finset.prod_congr rfl fun k _ => congrArg V (e.symm_apply_apply (p k))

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
  (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) {i j l : Fin N} {x : D.Generator i j}
  {y : D.Generator j l} {v : D.Generator i l} {x' : (diagramAt hF (hr ha)).Generator i j}
  {y' : (diagramAt hF (hr ha)).Generator j l} {v' : (diagramAt hF (hr ha)).Generator i l}
  (hx : Φ a x.1 = x'.1) (hy : Φ a y.1 = y'.1) (hv : Φ a v.1 = v'.1)
  {A : Set (Fin D.d → Circle → D.Surface)} {A' : Set (Fin D.d → Circle → T a)}

/-- **The character of the image of a class of triangles.** -/
theorem triangle_classTwist_triangleImage (V : C(D.Surface, Circle))
    (hi : D.curve i ∈ A ↔ (diagramAt hF (hr ha)).curve i ∈ A')
    (hj : D.curve j ∈ A ↔ (diagramAt hF (hr ha)).curve j ∈ A')
    (hl : D.curve l ∈ A ↔ (diagramAt hF (hr ha)).curve l ∈ A') (ψ : D.TriClass x y v) :
    (classTwist (V.comp ((h a).toHomeomorph.symm : C(T a, D.Surface))) A').triangle (x := x')
        (y := y') (v := v') (triangleImage (Φ a).toHomeomorph
          (image_torus_curve hF (hr ha) hWV i) (image_torus_curve hF (hr ha) hWV j)
          (image_torus_curve hF (hr ha) hWV l) hx hy hv ψ) =
      (classTwist V A).triangle ψ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨x', hx'⟩ := x'
  obtain ⟨y', hy'⟩ := y'
  obtain ⟨v', hv'⟩ := v'
  dsimp only at hx hy hv
  subst hx hy hv
  have H := homotopicWith_comp hF hWV hr ha (ContinuousMap.HomotopicWith.refl u hu)
  have hw : IsWhitneyTriangle (torus (range ∘ (diagramAt hF (hr ha)).curve i))
      (torus (range ∘ (diagramAt hF (hr ha)).curve j))
      (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v)
      ((SymFamily.symmetricMap (h a)).comp u) := by simpa using H.some.prop 0
  exact Eq.trans (congrArg (classTwist _ A').triangle (Quot.sound H).symm)
    (triangle_classTwist_comp (F := SymFamily.symmetricMap (h a)) (productMap_symmetricMap (h a) V)
      hi hj hl hu hw)

end RefinedNotions.SignedNaturality
