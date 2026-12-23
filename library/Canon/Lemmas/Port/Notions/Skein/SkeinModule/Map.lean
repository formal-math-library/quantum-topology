import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Canon.Lemmas.Port.Manifold.Open.Immersion

/-!
# Maps of skein modules induced by embeddings

An injective smooth orientation preserving map of manifolds induces a linear map of Kauffman
bracket skein modules. More generally it may be combined with a fixed link outside its range,
and two such maps with disjoint ranges combine into a bilinear map.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {f : M → N}

namespace Skein

/-- A map that is smooth, injective and orientation preserving along the range of a positive
embedding of space carries it to a positive embedding of space. -/
lemma IsPositiveEmbedding.comp_of_forall {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (hf : ∀ p, ContMDiffAt I J ∞ f (φ p))
    (hinj : Set.InjOn f (Set.range φ))
    (ho : ∀ p, PreservesOrientation (differential I J f (φ p)).toLinearMap (o.orient (φ p))
      (o'.orient (f (φ p)))) : IsPositiveEmbedding o' (f ∘ φ) := by
  obtain ⟨hemb, hsmooth, h, hpos⟩ := hφ
  have hg : ContMDiff (𝓡 3) J ∞ (f ∘ φ) := fun p => (hf p).comp p (hsmooth p)
  have hframe : ∀ p, ∃ h' : finrank ℝ E' = 3, IsPositiveFrame (o'.orient (f (φ p)))
      fun i => differential (𝓡 3) J (f ∘ φ) p (EuclideanSpace.single (Fin.cast h' i) (1 : ℝ)) := by
    intro p
    obtain ⟨h', hA⟩ := ho p
    have hd : differential (𝓡 3) J (f ∘ φ) p =
        (differential I J f (φ p)).comp (differential (𝓡 3) I φ p) :=
      mfderiv_comp p ((hf p).mdifferentiableAt (by simp)) (hsmooth.mdifferentiableAt (by simp))
    refine ⟨h'.trans h, ?_⟩
    rw [hd]
    exact (hA _).1 (hpos p)
  obtain ⟨h', -⟩ := hframe 0
  refine ⟨.of_continuous_injective_isOpenMap hg.continuous
    (fun p q e => hemb.injective (hinj (Set.mem_range_self p) (Set.mem_range_self q) e))
    (isOpenMap_of_bijective_mfderiv (hg.of_le (by simp)) fun p => ?_), hg, h', fun p => ?_⟩
  · obtain ⟨_, g, hg₀, -, hgv⟩ := hframe p
    have hli : LinearIndependent ℝ fun i : Fin (finrank ℝ E') =>
        differential (𝓡 3) J (f ∘ φ) p (EuclideanSpace.single (Fin.cast h' i) (1 : ℝ)) := by
      by_contra hn
      exact (g.map_linearDependent _ hn ▸ hgv).false
    set D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E' :=
      (differential (𝓡 3) J (f ∘ φ) p).toLinearMap
    have hsurj : Function.Surjective D := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hli.span_eq_top_of_card_eq_finrank' (by simp),
        Submodule.span_le, Set.range_subset_iff]
      exact fun i => ⟨_, rfl⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
      (by rw [finrank_euclideanSpace_fin, h'])).2 hsurj, hsurj⟩
  · exact (hframe p).2

/-- An orientation preserving injective smooth map sends positive embeddings of space to positive
embeddings of space. -/
lemma IsPositiveEmbedding.comp {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) : IsPositiveEmbedding o' (f ∘ φ) :=
  hφ.comp_of_forall (fun _ => hf.contMDiffAt) hinj.injOn fun _ => ho _

end Skein

end Port
