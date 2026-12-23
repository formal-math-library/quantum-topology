import Canon.Lemmas.MainEquivalence.ParabolicComodules.Induction

/-!
# Representations of an attractor at several points

Representations of an attractor come from twisted restrictions of representations of the group with
the same upper bound on the weights.  For representations at several points this holds at one point
after the other, with a bound on the sum of the weights.

## Main results

* `MainEquivalence.IsCellFunction.prop_of_sum_le`
-/

universe u

open CategoryTheory HopfAlgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CharZero k] [CommRing H] [IsDomain H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)} {m : ℤ}
  (hm : parabolicCocharacter φ l g = AddMonoidAlgebra.single m 1)

include hm in
/-- Representations at several points with a bound on the sum of the weights. -/
theorem IsCellFunction.prop_of_sum_le (hd : IsCellFunction φ l d g) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Z : (ι → Comod.{u, u, u} k (ParabolicFunctions φ l)) → Prop}
    (hZ : ∀ N i, IsKernelClass.{u} fun M => Z (Function.update N i M)) {W : ℤ}
    (h : ∀ (w : ι → ℤ) (V : ι → Comod.{u, u, u} k H) (b : ι → ℕ), ∑ i, w i ≤ W →
      (∀ i, Module.Finite k (V i)) →
      (∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (w i + b i * m) (V i)) →
        Z fun i => twistedRestriction (V i) (g ^ (-b i : ℤ)))
    {w : ι → ℤ} (hw : ∑ i, w i ≤ W) (N : ι → Comod.{u, u, u} k (ParabolicFunctions φ l))
    (hN₀ : ∀ i, Module.rank k (N i) ≤ Cardinal.aleph0)
    (hN : ∀ i, HasWeightsLE (parabolicCocharacter φ l) (w i) (N i)) : Z N := by
  suffices ∀ (s : Finset ι) (N : ι → Comod.{u, u, u} k (ParabolicFunctions φ l)),
      (∀ i ∈ s, Module.rank k (N i) ≤ Cardinal.aleph0 ∧
        HasWeightsLE (parabolicCocharacter φ l) (w i) (N i)) →
      (∀ i ∉ s, ∃ (V : Comod.{u, u, u} k H) (b : ℕ), Module.Finite k V ∧
        HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) (w i + b * m) V ∧
          N i = twistedRestriction V (g ^ (-b : ℤ))) → Z N from
    this Finset.univ N (fun i _ => ⟨hN₀ i, hN i⟩) fun i hi => absurd (Finset.mem_univ i) hi
  clear hN hN₀ N
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro N _ hN
    choose V b hV hV' hN using fun i => hN i (Finset.notMem_empty i)
    exact funext hN ▸ h w V b hw hV hV'
  | insert j s hj ih =>
    intro N hs hN
    rw [← Function.update_eq_self j N]
    refine IsCellFunction.prop_of_hasWeightsLE hm (hZ N j) hd (fun V b hV hV' => ih _ ?_ ?_) (N j)
      (hs j (Finset.mem_insert_self j s)).1 (hs j (Finset.mem_insert_self j s)).2
    · intro i hi
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
      exact hs i (Finset.mem_insert_of_mem hi)
    · intro i hi
      rcases eq_or_ne i j with rfl | hij
      · exact ⟨V, b, hV, hV', Function.update_self ..⟩
      · rw [Function.update_of_ne hij]
        exact hN i (by simp [hi, hij])

end MainEquivalence
