/-
Smooth classification of the closed oriented surfaces.
-/
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Surface.ClosedBordism
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Smooth classification of the closed oriented surfaces

Two closed connected oriented smooth surfaces of the same genus are diffeomorphic by an
orientation-preserving diffeomorphism.  Here a closed surface of genus `g` is a space with
`Surface.IsOfType S g 0 0`, that is, one homeomorphic to the standard surface of genus `g`: the
theorem upgrades a homeomorphism with the model to an orientation-preserving diffeomorphism, for
every smooth structure and every orientation.

The proof reads both surfaces as bordisms from the empty manifold to itself
(`Surface.exists_closedBordism_of_isOfType`) and applies the classification of the connected
bordisms with empty incoming end by their genus (`BordismB.equiv_of_genus_eq`), which rests on a
Morse function and on the normal form of the classes of the bordism category.

## Main results

* `Surface.exists_diffeomorph_of_isOfType`: closed oriented surfaces of the same genus are
  diffeomorphic by an orientation-preserving diffeomorphism.
* `Surface.exists_diffeomorph_standard_of_isOfType`: a closed oriented surface of genus `g` is
  diffeomorphic to the standard surface of genus `g` with its standard orientation, by an
  orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff

universe u v

namespace Surface

/-- **Smooth classification of the closed oriented surfaces.**  Two closed oriented smooth
surfaces of the same genus are diffeomorphic by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isOfType {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {S' : Type v} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (o : Manifold.Orientation (𝓡 2) S) (o' : Manifold.Orientation (𝓡 2) S') {g : ℕ}
    (h : IsOfType S g 0 0) (h' : IsOfType S' g 0 0) :
    ∃ e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S', o.Preserves o' e := by
  obtain ⟨W, e, hc, hg, he⟩ := exists_closedBordism_of_isOfType o h
  obtain ⟨W', e', hc', hg', he'⟩ := exists_closedBordism_of_isOfType o' h'
  obtain ⟨ψ, hψ, -, -⟩ :=
    BordismB.equiv_of_genus_eq W W' fun c c' => (hg c).trans (hg' c').symm
  exact ⟨(e.trans ψ).trans e'.symm,
    (he.diffeomorph_trans hψ).diffeomorph_trans he'.diffeomorph_symm⟩

/-- A closed oriented smooth surface of genus `g` is diffeomorphic to the standard surface of
genus `g`, by a diffeomorphism that carries its orientation to the standard one. -/
theorem exists_diffeomorph_standard_of_isOfType {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (h : IsOfType S g 0 0) (o : Manifold.Orientation (𝓡 2) S) :
    ∃ e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ standard g, o.Preserves (standardOrientation g) e :=
  exists_diffeomorph_of_isOfType o (standardOrientation g) h
    (isOfType_of_homeomorph_standard (Homeomorph.refl _))

end Surface
