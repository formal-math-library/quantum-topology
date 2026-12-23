/-
The framed points of relative framed links as sets of intervals.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Intervals
import Canon.Lemmas.FurtherNotions.TransverseEnds.Renumbering
import Canon.Skein.FramedPoint

/-!
# Families of framed points as sets of intervals

A framed point on the boundary of a manifold is an interval in the boundary.  The framed points of a
relative framed link are given in the library with parametrisations and in an order
(`Skein.IsFramedPoints`).  Neither is seen by the relative framed links.

## Main results

* `Skein.exists_isFramedPoints_iff`: sets are the intervals of a family of framed points exactly
  when they are pairwise disjoint intervals in the boundary.
* `Skein.isRelLink_congr`: families of framed points with the same intervals, in any order, have the
  same relative framed links.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k k' : ℕ} {ξ : Fin k → ℝ → W} {ξ' : Fin k' → ℝ → W} {L : Set W}

/-- **Framed points are disjoint intervals in the boundary.**  The sets `P i` are the intervals of a
family of framed points `ξ` exactly when each of them is a framed point, an interval in the boundary
of `N`, and they are pairwise disjoint. -/
theorem exists_isFramedPoints_iff {P : Fin k → Set W} :
    (∃ ξ : Fin k → ℝ → W, IsFramedPoints I N ξ ∧ ∀ i, ξ i '' Icc (-1) 1 = P i) ↔
      (∀ i, IsFramedPoint I N (P i)) ∧ Pairwise (Disjoint on P) := by
  constructor
  · rintro ⟨ξ, hξ, hP⟩
    refine ⟨fun i => ⟨ξ i, ⟨fun _ => hξ.1 i, fun _ => hξ.2.1 i, fun _ _ t ht t' ht' e =>
      ⟨Subsingleton.elim _ _, (hξ.2.2.1 i i t ht t' ht' e).2⟩, fun _ => hξ.2.2.2 i⟩, hP i⟩,
      fun i j hij => ?_⟩
    rw [onFun, ← hP, ← hP, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
    exact hij (hξ.2.2.1 j i t' ht' t ht e).1.symm
  · rintro ⟨h, hd⟩
    choose ξ hξ hP using h
    refine ⟨ξ, ⟨fun i => (hξ i).1 0, fun i => (hξ i).2.1 0, fun i j t ht t' ht' e => ?_,
      fun i => (hξ i).2.2.2 0⟩, hP⟩
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (hP i ▸ mem_image_of_mem _ ht)
        (hP j ▸ e ▸ mem_image_of_mem _ ht')
    exact ⟨rfl, ((hξ i).2.2.1 0 0 t ht t' ht' e).2⟩

/-- Different framed points of a family are different intervals. -/
theorem IsFramedPoints.injective_image (hξ : IsFramedPoints I N ξ) :
    Injective fun i => ξ i '' Icc (-1) 1 := fun i j hij => by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨t, ht, e⟩ := hij.subset (mem_image_of_mem (ξ i) h0)
  exact (hξ.2.2.1 j i t ht 0 h0 e).1.symm

/-- **The relative framed links depend on the set of intervals only.**  Two families of framed
points with the same intervals, in any order and with any parametrisations, have the same relative
framed links. -/
theorem isRelLink_congr [FiniteDimensional ℝ E] (hξ : IsFramedPoints I N ξ)
    (hξ' : IsFramedPoints I N ξ')
    (h : (range fun i => ξ i '' Icc (-1) 1) = range fun i => ξ' i '' Icc (-1) 1) :
    IsRelLink I N ξ L ↔ IsRelLink I N ξ' L := by
  let π : Fin k' ≃ Fin k := (Equiv.ofInjective _ hξ'.injective_image).trans
    ((Equiv.setCongr h.symm).trans (Equiv.ofInjective _ hξ.injective_image).symm)
  have hξπ : IsFramedPoints I N fun i => ξ (π i) := ⟨fun _ => hξ.1 _, fun _ => hξ.2.1 _,
    fun _ _ t ht t' ht' e => (hξ.2.2.1 _ _ t ht t' ht' e).imp_left fun h => π.injective h,
    fun _ => hξ.2.2.2 _⟩
  refine Iff.trans ⟨?_, ?_⟩ (isRelLink_iff_of_image_eq hξπ hξ' fun i =>
    Equiv.apply_ofInjective_symm hξ.injective_image
      (Equiv.setCongr h.symm (Equiv.ofInjective _ hξ'.injective_image i)))
  · rintro ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, hL⟩
    exact ⟨n, m, b, a, ⟨⟨fun i => δ (π i), fun i => hδ _, hp.reindex π fun _ _ _ => rfl⟩, ht⟩, hL⟩
  · rintro ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, hL⟩
    exact ⟨n, m, b, a, ⟨⟨fun i => δ (π.symm i), fun i => hδ _, hp.reindex π.symm fun i _ _ => by
      beta_reduce
      rw [π.apply_symm_apply]⟩, ht⟩, hL⟩

end Skein
