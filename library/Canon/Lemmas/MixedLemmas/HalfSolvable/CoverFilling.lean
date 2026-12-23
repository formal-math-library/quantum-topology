/-
Cycles of an infinite cyclic covering which bound off the translates of given cocycles.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.Descent

/-!
# Filling cycles off the translates of cocycles

Let `α i` be cochains of bounded height on an infinite cyclic covering.  A cycle on which every
primitive of a sum of translates of the `α i` vanishes has a nonzero multiple which bounds a chain
on which all translates of the `α i` vanish.

## Main definitions

* `MixedLemmas.HalfSolvable.IsTranslatePrimitive`: primitives of sums of translates.

## Main results

* `MixedLemmas.HalfSolvable.IsTurnHeight.exists_filling`.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {n m : ℕ}

/-- The cochain `ξ` is a primitive of a sum of translates of the `α i`. -/
def IsTranslatePrimitive (α : Fin m → singularCochain E ℚ (n + 1)) (ξ : singularCochain E ℚ n) :
    Prop :=
  ∃ c : Fin m → ℤ → ℚ, singularCoboundary ℚ E ℚ n ξ = ∑ i, translateSum hp (c i) (α i)

/-- The sum of translates is linear in the coefficients: the opposite sum. -/
theorem translateSum_neg (c : ℤ → ℚ) (φ : singularCochain E ℚ n) :
    translateSum hp (-c) φ = -translateSum hp c φ :=
  funext fun σ => by
    rw [Pi.neg_apply, translateSum, translateSum, ← finsum_neg_distrib]
    exact finsum_congr fun k => by rw [Pi.neg_apply, neg_mul]

/-- If all translates of a cochain vanish on a chain, their combinations vanish on its
translates. -/
theorem IsTurnHeight.linearCombination_translateSum_deck_eq_zero {θ : C(E, ℝ)}
    (hθ : IsTurnHeight θ) {K : Set E} (hK : Bornology.IsBounded (θ '' K))
    {φ : singularCochain E ℚ n} (hφ : IsVanishingOn φ Kᶜ) {A : singularChain E n}
    (hA : ∀ k, Finsupp.linearCombination ℤ φ (singularChainPush n (deck hp k) A) = 0) (c : ℤ → ℚ)
    (k : ℤ) :
    Finsupp.linearCombination ℤ (translateSum hp c φ) (singularChainPush n (deck hp k) A) = 0 := by
  refine hθ.linearCombination_translateSum_eq_zero hp hK hφ (fun j => ?_) c
  rw [← singularChainPush_comp, ← hA (j + k)]
  congr 3
  exact ContinuousMap.ext fun x => (add_vadd j k x).symm

/-- **Filling.**  A cycle on which the primitives of the sums of translates vanish bounds
rationally off the translates. -/
theorem IsTurnHeight.exists_filling {θ : C(E, ℝ)} (hθ : IsTurnHeight θ) {K : Set E}
    (hK : Bornology.IsBounded (θ '' K)) {α : Fin m → singularCochain E ℚ (n + 1)}
    (hα : ∀ i, IsVanishingOn (α i) Kᶜ) {x : singularChain E n}
    (h : ∀ ξ, IsTranslatePrimitive hp α ξ → Finsupp.linearCombination ℤ ξ x = 0) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ A : singularChain E (n + 1), singularChainBoundary E (n + 1) A = N • x ∧
      ∀ i k,
        Finsupp.linearCombination ℤ (α i) (singularChainPush (n + 1) (deck hp k) A) = 0 := by
  choose v hv hv' using fun i => hθ.exists_values hp hK (hα i)
  let B : singularChain E (n + 1) →ₗ[ℤ] singularChain E n × (Fin m → ℤ →₀ ℚ) :=
    (singularChainBoundary E (n + 1)).prod (LinearMap.pi v)
  by_contra hno
  have hinj : ∀ N : ℤ, N • (LinearMap.range B).mkQ (x, 0) = 0 → N = 0 := fun N hN => by
    by_contra h0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hN
    obtain ⟨A, hA⟩ := hN
    refine hno ⟨N, h0, A, congrArg Prod.fst hA, fun i k => ?_⟩
    rw [← hv]
    have h1 := congrFun (congrArg Prod.snd hA) i
    exact (DFunLike.congr_fun h1 k).trans (smul_zero N)
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℚ)
    (LinearMap.toSpanSingleton ℤ _ ((LinearMap.range B).mkQ (x, 0)))
    (LinearMap.toSpanSingleton ℤ ℚ 1) fun N hN => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hN
      rw [hinj N hN]
      exact Submodule.zero_mem _
  have he1 := LinearMap.congr_fun he 1
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul] at he1
  -- the two parts of the functional
  let e' := e.comp (LinearMap.range B).mkQ
  obtain ⟨c, hc⟩ := exists_eq_sum_linearCombination (e'.comp (LinearMap.inr ℤ _ _))
  refine one_ne_zero (he1.symm.trans ?_)
  refine (linearCombination_cochainOfLinearMap (e'.comp (LinearMap.inl ℤ _ _)) x).symm.trans
    (h _ ⟨-c, funext fun σ => ?_⟩)
  have h0 : e' (B (Finsupp.single σ 1)) = 0 := by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self B _), map_zero]
  let y : singularChain E n := singularChainBoundary E (n + 1) (Finsupp.single σ 1)
  have h1 : B (Finsupp.single σ 1) = (y, 0) + (0, fun i => v i (Finsupp.single σ 1)) :=
    Prod.ext (add_zero y).symm (zero_add _).symm
  rw [h1, map_add, add_eq_zero_iff_eq_neg] at h0
  refine (singularCoboundary_cochainOfLinearMap_apply _ σ).trans (h0.trans ?_)
  rw [Finset.sum_apply]
  refine (congrArg Neg.neg (hc _)).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => (congrArg Neg.neg (hv' i (c i) _).symm).trans ?_
  rw [Finsupp.linearCombination_single, one_smul, Pi.neg_apply, translateSum_neg, Pi.neg_apply]

end MixedLemmas.HalfSolvable
