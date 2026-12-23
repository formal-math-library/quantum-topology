/-
The sign of a disjoint union of framed links for a function without zeros.
-/
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.Functoriality

/-!
# The sign of a disjoint union of framed links

For a complex function `u` on a Hausdorff manifold, the sign of a framed link is `(-1) ^ k`,
where `k` is the number of its components along which `u` has no continuous square root.  The
sign of the union of two disjoint framed links is the product of their signs.

## Main results

* `Skein.FramedLink.sqrtSign_union`: the sign of a disjoint union.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- The sign of the union of two disjoint framed links is the product of their signs. -/
theorem FramedLink.sqrtSign_union [IsManifold I ∞ M] (u : M → ℂ) {L L' : FramedLink I M}
    (h : Disjoint (L : Set M) (L' : Set M)) :
    (L.union L').sqrtSign u = L.sqrtSign u * L'.sqrtSign u := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  obtain ⟨m, c, hc, hLc⟩ := L'.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hLc : (L' : Set M) = bandSet c := hLc
  rw [L.sqrtSign_eq_prod_band hb hLb, L'.sqrtSign_eq_prod_band hc hLc,
    (L.union L').sqrtSign_eq_prod_band (hb.append hc (by rw [← hLb, ← hLc]; exact h))
      (by rw [FramedLink.coe_union h, bandSet_append, hLb, hLc]), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold band
    rw [Fin.append_left]
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold band
    rw [Fin.append_right]

end Skein
