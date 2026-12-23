/-
Products over compatible collections, with the bracelets of the loops.
-/
import Canon.MarkedSurface.BandGraph.Collection.Multiplicity
import Canon.Skein.Bracelet.Quantum

/-!
# Products over compatible collections

The product over a compatible collection with Chebyshev polynomials of the loops is the product of
the powers of the elements of the arcs and of the bracelets of the elements of the loops.

## Main results

* `MarkedSurface.CompatibleCollection.braceletProd_one`
-/

open scoped Manifold

namespace MarkedSurface.CompatibleCollection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}
  {A : Type*} [CommRing A]

/-- **The product over a compatible collection**: an arc enters as often as it occurs, and a loop
by the bracelet of its multiplicity. -/
theorem braceletProd_one (a : Arc I M → A) (u : EssentialLoop I M → A)
    (C : CompatibleCollection I M) :
    C.braceletProd a u 1 = (∏ᶠ γ : Arc I M, a γ ^ C (Sum.inl γ)) *
      ∏ᶠ (ℓ) (_ : C (Sum.inr ℓ) ≠ 0), Kauffman.quantumBracelet (u ℓ) (C (Sum.inr ℓ)) := by
  rw [braceletProd, Finsupp.prod, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight,
    finprod_eq_prod_of_mulSupport_subset (s := C.1.support.toLeft) _ fun γ h => ?_,
    finprod_cond_eq_prod_of_cond_iff (t := C.1.support.toRight) _ fun _ => ?_]
  · refine congrArg _ (Finset.prod_congr rfl fun ℓ _ => ?_)
    rw [Kauffman.quantumBracelet, Polynomial.aeval_def, ← Polynomial.eval_map,
      algebraMap_int_eq, Polynomial.Chebyshev.map_C, ← Polynomial.dickson_one_one_eq_chebyshev_C]
    rfl
  · exact (Finset.mem_toRight.trans Finsupp.mem_support_iff).symm
  · refine Finset.mem_coe.2 (Finset.mem_toLeft.2 (Finsupp.mem_support_iff.2 fun h0 => h ?_))
    exact (congrArg (a γ ^ ·) h0).trans (pow_zero _)

end MarkedSurface.CompatibleCollection
