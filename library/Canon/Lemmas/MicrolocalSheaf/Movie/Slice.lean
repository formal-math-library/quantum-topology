import Canon.Lemmas.MicrolocalSheaf.Movie.Fragments
import Canon.Lemmas.MicrolocalSheaf.Movie.Isotopy

/-!
# The slices of the movie of an isotopy

## Main statements

* `MicrolocalSheaf.isEquivalenceOn_movieSlice`: the slice at any time of the movie of a set of
  covectors over a compact set is an equivalence.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

namespace MicrolocalSheaf

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SecondCountableTopology M] (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {J : Set ℝ}
  {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}

/-- The slice at a time of the movie of an isotopy is an equivalence from the objects with
micro-support in the movie of a set of covectors over a compact set to the objects with
micro-support in the moved set. -/
theorem isEquivalenceOn_movieSlice (hJ : IsOpen J)
    (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {T : Opens ℝ} {a b : ℝ}
    (hT : (T : Set ℝ) = Ioo a b) (hab : Icc a b ⊆ J) (c : T) {C : Set M} (hC : IsCompact C)
    {B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)} (hB : B ⊆ puncturedCotangent 𝓘(ℝ, E))
    (hBC : ∀ q ∈ B, q.proj ∈ C) :
    (derivedPullback k (movieSlice M c)).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (movie (fun z => Φ z.1 z.2) T B))
      (microClass 𝓘(ℝ, E) (Φ c '' B)) := by
  have hTab : (T : Set ℝ) ⊆ Icc a b := hT.trans_subset Ioo_subset_Icc_self
  obtain ⟨l, hl0, hl⟩ := hΦ.exists_movie_eq hJ hTab hab c hC hB hBC
  rw [hl]
  exact isEquivalenceOn_movieSlice_composeFragments k hT c l hl0
    (image_subset_iff.2 fun q hq => hΦ.mapsTo c (hab (hTab c.2)) (hB hq))

end MicrolocalSheaf
