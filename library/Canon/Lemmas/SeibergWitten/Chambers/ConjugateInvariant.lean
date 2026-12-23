import Canon.Lemmas.SeibergWitten.Chambers.Conjugate
import Canon.Lemmas.SeibergWitten.Conjugate.Invariant

/-!
# The chamber invariants of opposite structures

Charge conjugation negates the field and the perturbation and exchanges the two chambers, so the
invariant of `S` in the chamber of `t` is that of the opposite structure in the chamber of `-t`.

* `SeibergWitten.IsChamberInvariant.conjugate`: the symmetry.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace SeibergWitten

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **The chamber invariant of the opposite structure in the opposite chamber.** -/
theorem IsChamberInvariant.conjugate {S : SmoothEulerStructure (𝓡∂ 3) M}
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {n : ℤ}
    (h : IsChamberInvariant o S t n) : IsChamberInvariant o S.conj (-t) n := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ 3) M
  obtain ⟨hc, ⟨hb, ht⟩, η, g, e, he, v, hv, hg, ho, hvs, rfl, hp, hη, hn⟩ := h
  have ht' : ¬ IsOfFinAddOrder (-t) := fun h' => ht (by simpa using h'.neg)
  refine ⟨hc, ⟨hb, ht'⟩, -η, g, e, he, -v, hv.neg, hg, ho, hvs.neg_section,
    (SmoothEulerStructure.conj_mk_eq_mk_neg hv).symm, fun k => ?_,
    fun k => (isSuitable_neg_field_iff k η).2 (hη k), (isMonopoleCount_neg_field_iff η n).2 hn⟩
  refine (Chambers.neg_mem_positiveChamber_neg_field_iff hb ht' o ho hvs (hη 0).2.2.2.2).2 ?_
  rw [neg_neg]
  exact hp k

end SeibergWitten
