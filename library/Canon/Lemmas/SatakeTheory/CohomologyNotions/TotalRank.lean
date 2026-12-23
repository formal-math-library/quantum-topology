import Canon.LanglandsStatement.TotalPushforward

/-!
# The rank of the total pushforward to the point

The part of degree `e` of the total pushforward to the point has the rank of `H^e(X, M)`, and the
whole has the sum of these ranks when only finitely many degrees occur.

## Main results

* `SatakeTheory.finrank_part`: one degree.
* `SatakeTheory.finrank_totalPointPushforward`: all degrees.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open scoped DirectSum

namespace SatakeTheory

/-- The rank of a direct sum with finitely many terms that are not zero. -/
theorem finrank_directSum_of_subsingleton {k ι : Type*} [Field k] [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (s : Finset ι)
    (hs : ∀ i ∉ s, Subsingleton (V i)) (hfin : ∀ i ∈ s, FiniteDimensional k (V i)) :
    Module.finrank k (⨁ i, V i) = ∑ i ∈ s, Module.finrank k (V i) := by
  let φ : (⨁ i, V i) →ₗ[k] ∀ i : s, V i := LinearMap.pi fun i => DirectSum.component k ι V i
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => DFinsupp.ext fun i => ?_, fun y => ?_⟩
    · by_cases hi : i ∈ s
      · exact congrFun h ⟨i, hi⟩
      · exact (hs i hi).elim _ _
    · refine ⟨DFinsupp.mk s fun i => y i, funext fun i => ?_⟩
      exact DFinsupp.mk_of_mem i.2
  have : ∀ i : s, FiniteDimensional k (V i) := fun i => hfin i i.2
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort s fun i => Module.finrank k (V i)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The rank of one degree. -/
theorem finrank_part (e : ℤ) : Module.finrank k ((totalPointPushforwardGrading X).part M e) =
    Module.finrank k ((pointPushforward X e).obj M) :=
  (LinearEquiv.ofInjective (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e)
    (DirectSum.of_injective e)).finrank_eq.symm

/-- **The rank of the total pushforward** is the sum of the ranks of the degrees. -/
theorem finrank_totalPointPushforward (s : Finset ℤ)
    (hs : ∀ e ∉ s, Subsingleton ((pointPushforward X e).obj M))
    (hfin : ∀ e ∈ s, FiniteDimensional k ((pointPushforward X e).obj M)) :
    Module.finrank k ((totalPointPushforward X).obj M) =
      ∑ e ∈ s, Module.finrank k ((pointPushforward X e).obj M) :=
  finrank_directSum_of_subsingleton (fun e => ((pointPushforward X e).obj M : Type u)) s hs hfin

end SatakeTheory

end
