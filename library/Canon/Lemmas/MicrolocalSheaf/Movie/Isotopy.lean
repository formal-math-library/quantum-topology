import Canon.Lemmas.MicrolocalSheaf.Assembly.TimeChange
import Canon.Lemmas.MicrolocalSheaf.Geometry.HamiltonianFragmentation
import Canon.Lemmas.MicrolocalSheaf.Movie.Basic
import Canon.Lemmas.MicrolocalSheaf.Movie.Shift

/-!
# The movie of an isotopy by fragments

Over a compact set of the manifold and a compact interval of times an isotopy `Φ` is `Φ c`
followed by a composition of fragments that are trivial at the time `c`.

## Main statements

* `MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy.exists_movie_eq`.
-/

open Filter Topology TopologicalSpace Set Bundle
open scoped Manifold ContDiff

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {J : Set ℝ}
  {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}

/-- An isotopy at a given time moves the non-zero covectors over a compact set to covectors over a
compact set. -/
theorem IsHomogeneousHamiltonianIsotopy.exists_isCompact_proj
    (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {c : ℝ} (hc : c ∈ J) {C : Set M}
    (hC : IsCompact C) :
    ∃ C' : Set M, IsCompact C' ∧
      ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ C → (Φ c q).proj ∈ C' := by
  obtain ⟨Q, hQ, hQne, hQray⟩ := exists_compact_covectors (E := E) hC
  refine ⟨(fun q => (Φ c q).proj) '' Q, hQ.image_of_continuousOn
    ((FiberBundle.continuous_proj _ _).comp_continuousOn (hΦ.contMDiffOn.continuousOn.comp
      (by fun_prop : Continuous fun q => (c, q)).continuousOn fun q hq => ⟨hc, hQne hq⟩)),
    fun q hq hqC => ?_⟩
  obtain ⟨s, hs, r, hr, rfl⟩ := hQray q hq hqC
  rw [hΦ.homogeneous c hc s hs r (hQne hr)]
  exact ⟨r, hr, rfl⟩

variable [T2Space M]

/-- The movie of a set of covectors over a compact set by an isotopy is the movie of the moved set
at a given time by a composition of fragments that are trivial at that time. -/
theorem IsHomogeneousHamiltonianIsotopy.exists_movie_eq (hJ : IsOpen J)
    (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {T : Opens ℝ} {a b : ℝ}
    (hT : (T : Set ℝ) ⊆ Icc a b) (hab : Icc a b ⊆ J) (c : T) {C : Set M} (hC : IsCompact C)
    {B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)} (hB : B ⊆ puncturedCotangent 𝓘(ℝ, E))
    (hBC : ∀ q ∈ B, q.proj ∈ C) :
    ∃ l : List (ChartFragment ℝ E M), (∀ f ∈ l, ∀ x w, f.profile ((c : ℝ), x, w) = 0) ∧
      movie (fun z => Φ z.1 z.2) T B = movie (composeFragments l) T (Φ c '' B) := by
  have hc := hT c.2
  obtain ⟨C', hC', hCC'⟩ := hΦ.exists_isCompact_proj (hab hc) hC
  obtain ⟨l, hl0, hl⟩ := (hΦ.shift hJ (hab hc)).exists_composeFragments_eqOn
    (hJ.preimage (by fun_prop)) (a := a - c) (b := b - c) (by linarith [hc.1])
    (by linarith [hc.2]) (fun s hs => hab ⟨by linarith [hs.1], by linarith [hs.2]⟩) hC'
  have hφ : ContDiff ℝ ∞ fun t : ℝ => t - c := contDiff_id.sub contDiff_const
  have key : ∀ q ∈ B, ∀ t : T,
      composeFragments (l.map (ChartFragment.changeTime hφ)) (t, Φ c q) = Φ t q := by
    intro q hq t
    have ht := hT t.2
    have hq' := hΦ.mapsTo c (hab hc) (hB hq)
    rw [composeFragments_changeTime hφ l hq',
      hl _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hq' (hCC' q (hB hq) (hBC q hq))]
    simp only [transition, hΦ.isotopyInverse_apply (hab hc) (hB hq), add_sub_cancel]
  have key' : ∀ q ∈ B, ∀ t : T,
      timeCovariable (composeFragments (l.map (ChartFragment.changeTime hφ))) (t, Φ c q) =
        timeCovariable (fun z => Φ z.1 z.2) (t, q) := fun q hq t =>
    timeCovariable_congr (A := fun z =>
      composeFragments (l.map (ChartFragment.changeTime hφ)) (z.1, Φ c z.2)) (by
        filter_upwards [T.isOpen.mem_nhds t.2] with s hs using key q hq ⟨s, hs⟩)
  refine ⟨l.map (ChartFragment.changeTime hφ), fun f hf x w => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    change g.profile ((c : ℝ) - c, x, w) = 0
    rw [sub_self, hl0 g hg]
  · ext Q
    simp only [movie, mem_ofPred_eq, exists_mem_image]
    refine exists_congr fun q => and_congr_right fun hq => exists_congr fun t => ?_
    rw [key q hq t, key' q hq t]

end MicrolocalSheaf
