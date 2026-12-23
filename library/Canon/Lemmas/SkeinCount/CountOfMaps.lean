/-
The skein-valued count depends on the holomorphic maps and their weights alone.
-/
import Canon.Lemmas.SkeinCount.CountUnique
import Canon.Lemmas.SkeinCount.Invariance.Linking
import Canon.Lemmas.SkeinCount.SchemeData

/-!
# The count depends on the maps and their weights alone

A perturbation scheme comes with a space of all stable maps, with its topology and a map chosen for
each of its points.  The skein-valued count depends on none of these choices: two schemes with the
same holomorphic maps, up to isomorphism, and the same weights have the same count.

## Main results

* `SkeinsOnBranes.PerturbationScheme.HasCoefficients.eq_of_isomorphic`: the coefficients agree.
* `SkeinsOnBranes.PerturbationScheme.IsSkeinCount.eq_of_isomorphic`: the counts agree.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  {S S' : PerturbationScheme B.toBraneFamily A} {l : S.Param} {l' : S'.Param}

/-- **The coefficients of the count depend on the holomorphic maps and their weights alone**, for
weights in any ring. -/
theorem HasCoefficients.eq_of_isomorphic [T2Space M] {R : Type*} [Ring R]
    {w : S.Param → S.Point → R} {w' : S'.Param → S'.Point → R} {f f' : ℤ →
      Skein.OrientedLinkClass IM M →₀ AddMonoidAlgebra R (ConnectedComponents M →₀ ℤ)}
    (hf : S.HasCoefficients w l f) (hf' : S'.HasCoefficients w' l' f') (ht : S.time l = S'.time l')
    (h : ∀ c c', (S.curve c).Isomorphic (S'.curve c') →
      (c ∈ S.moduli l ↔ c' ∈ S'.moduli l') ∧ w l c = w' l' c') : f = f' := by
  obtain ⟨L, hL, hf⟩ := hf
  obtain ⟨L', hL', hf'⟩ := hf'
  obtain ⟨φ, hφ, -⟩ := existsUnique_equiv_point S S'
  refine funext fun n => ?_
  rw [hf, hf']
  refine finsum_mem_eq_of_bijOn φ ⟨fun c hc => ?_, φ.injective.injOn, fun c' hc' => ?_⟩
    fun c hc => ?_
  · exact ⟨(h c _ (hφ c).symm).1.1 hc.1, (hφ c).smoothedEuler_eq.trans hc.2⟩
  · have h1 := hφ (φ.symm c')
    rw [φ.apply_symm_apply] at h1
    exact ⟨φ.symm c', ⟨(h _ _ h1.symm).1.2 hc'.1, h1.smoothedEuler_eq.symm.trans hc'.2⟩,
      φ.apply_symm_apply c'⟩
  · obtain ⟨h1, h2⟩ := h c _ (hφ c).symm
    obtain ⟨k, b, hb, h3, h4⟩ := hL c hc.1
    obtain ⟨k', b', hb', h5, h6⟩ := hL' _ (h1.1 hc.1)
    rw [h4, h6, h2, (hφ c).linkingNumber_eq, ht,
      ((hφ c).symm.isBoundaryBand h3).linkClass_eq (ht ▸ h5)]

/-- **The count depends on the holomorphic maps and their weights alone**: if the `l`-holomorphic
maps of one scheme and the `l'`-holomorphic maps of another are the same up to isomorphism, with the
same weights, then the two counts are equal.  So the space of all stable maps, its topology and the
maps that represent its points are immaterial. -/
theorem IsSkeinCount.eq_of_isomorphic [T2Space M] {P : Set S.Param} {P' : Set S'.Param}
    {w : S.IntegralWeights} {w' : S'.IntegralWeights} {x y : CompletedSkein B.orientation}
    (hx : S.IsSkeinCount P w l x) (hy : S'.IsSkeinCount P' w' l' y) (ht : S.time l = S'.time l')
    (h : ∀ c c', (S.curve c).Isomorphic (S'.curve c') →
      (c ∈ S.moduli l ↔ c' ∈ S'.moduli l') ∧ w l c = w' l' c') : x = y := by
  obtain ⟨-, -, -, f, hf, rfl⟩ := hx
  obtain ⟨-, -, -, g, hg, rfl⟩ := hy
  exact congrArg _ (SeriesSpace.ext fun n => congrFun (hf.eq_of_isomorphic hg ht h) n)

end SkeinsOnBranes.PerturbationScheme
