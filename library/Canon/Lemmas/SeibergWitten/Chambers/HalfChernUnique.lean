/-
A structure has at most one half Chern class, in any universe.
-/
import Canon.Lemmas.Manifold.CircleLattice.Cover
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.SeibergWitten.TuraevClass

/-!
# The half Chern class is unique

On a manifold of any universe the classes of smooth maps to the circle separate the homology
classes modulo torsion, so a smooth Euler structure has at most one half Chern class.  If the
first homology is infinite cyclic with generator `t`, the multiple of `t` is then determined.

## Main results

* `SeibergWitten.IsHalfChernClass.eq`: uniqueness modulo torsion.
* `SeibergWitten.IsHalfChernClass.eq_of_zsmul`: the multiple of a class of infinite order.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace SeibergWitten

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {S : SmoothEulerStructure (𝓡∂ 3) M}

/-- A structure has at most one half Chern class. -/
theorem IsHalfChernClass.eq
    {c c' : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
    (h : IsHalfChernClass o S c) (h' : IsHalfChernClass o S c') : c = c' := by
  obtain ⟨e, he, u, hu, g, rfl, ⟨hc, hb, ho, hus, hu0, hval⟩, rfl⟩ := h
  obtain ⟨e', he', u', hu', g', hS, ⟨-, -, ho', hus', hu0', hval'⟩, rfl⟩ := h'
  have : LocallyConnectedSpace M :=
    CircleLattice.locallyConnectedSpace_of_boundaryless (I := 𝓡∂ 3)
  have h1 : Manifold.IsPeriodDual (𝓡∂ 3) o (IsHalfChernClass.halfChernForm he u) 1 g :=
    ⟨hc, hb, finrank_euclideanSpace_fin.symm, fun F α hF _ hα => by
      rw [one_mul]
      exact hval F α hF hα⟩
  obtain ⟨-, -, -, h2⟩ := isPeriodDual_halfChernForm_of_homologous o he ho he' ho' hus hu0 hus'
    hu0' (Quotient.exact hS.symm) h1
  refine QuotientAddGroup.eq.2 ((AddCommGroup.mem_torsion _).2 ?_)
  by_contra hne
  obtain ⟨F, α, hF, hα, hα0⟩ := Manifold.exists_isWindingHom_apply_ne_zero (𝓡∂ 3) hne
  have h3 : (α g' : ℝ) = α g := by
    rw [← hval' F α hF hα, ← one_mul (α g : ℝ)]
    exact h2 F α hF hα.2.1 hα
  exact hα0 (by rw [map_add, map_neg, Int.cast_inj.1 h3, neg_add_cancel])

/-- The multiple of a class of infinite order which is a half Chern class is determined. -/
theorem IsHalfChernClass.eq_of_zsmul
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (ht : ¬ IsOfFinAddOrder t) {j k : ℤ}
    (h : IsHalfChernClass o S (QuotientAddGroup.mk (j • t)))
    (h' : IsHalfChernClass o S (QuotientAddGroup.mk (k • t))) : j = k := by
  by_contra hjk
  refine ht ?_
  have hmem := (AddCommGroup.mem_torsion _).1 (QuotientAddGroup.eq.1 (h.eq h'))
  rw [← neg_zsmul, ← add_zsmul] at hmem
  obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hmem
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨(n : ℤ) * (-j + k), ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hn.ne') (by omega)
  · rw [mul_zsmul]
    exact_mod_cast hn0

end SeibergWitten
