/-
Singular chains of a covering by the orbits of a free cyclic group of homeomorphisms.
-/
import Canon.Lemmas.Algebra.FinsuppCyclic
import Canon.Lemmas.SingularHomology.ChainTower
import Canon.Lemmas.SingularHomology.PointClass
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Singular chains of a covering by the orbits of a free cyclic group

Let `π : X → Y` be a surjective covering map whose fibres are the orbits of a homeomorphism `T`
of `X` with `T ^ p = 1` and without fixed points for `T ^ i`, `0 < i < p`.  Singular simplices of
`Y` lift to `X`, uniquely up to the powers of `T`.  Hence, on integral singular chains, with
`N = 1 + T + ⋯ + T ^ (p - 1)`:

* `π` is onto (`AlgebraicTopology.chainPush_surjective_of_isCoveringMap`);
* the kernel of `π` consists of the chains `T x - x`
  (`AlgebraicTopology.exists_eq_chainAct_sub_of_chainPush_eq_zero`);
* the kernel of `N` consists of the chains `T x - x`
  (`AlgebraicTopology.exists_eq_chainAct_sub_of_norm_eq_zero`);
* the chains fixed by `T` are the chains `N x`
  (`AlgebraicTopology.exists_eq_norm_of_chainAct_eq`).

As a consequence (`AlgebraicTopology.IsTowerClass.not_exists_eq_nsmul`), if the powers of `T` act
trivially on the third homology of `X` and the third homology of `Y` has no `p`-torsion, the
tower classes of `T` are not divisible by `p`, for `p ≠ 1`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The integral singular `n`-chains of a space, as the finitely supported integer functions on
the continuous maps from the standard `n`-simplex to the space. -/
def chainEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularChainComplexB ℤ X).X n ≃ₗ[ℤ] (C(stdSimplex ℝ (Fin (n + 1)), X) →₀ ℤ) :=
  (singularChainLinearEquivFinsupp ℤ X n).trans
    (Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)))

/-- The chain of a singular simplex corresponds to the function with the single value `1` at
that simplex. -/
theorem chainEquiv_ofSimplex (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    chainEquiv X n (singularChainComplexB.ofSimplex ℤ n s) = Finsupp.single s 1 := by
  rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain]
  unfold chainEquiv
  rw [LinearEquiv.trans_apply, singularChainLinearEquivFinsupp_singularSimplexChain,
    Finsupp.domLCongr_single, Equiv.apply_symm_apply]

/-- In terms of functions on simplices, the map induced on chains by a continuous map `f` is the
push-forward along `s ↦ f ∘ s`. -/
theorem chainEquiv_chainPush (f : C(X, Y)) (n : ℕ) (c : (singularChainComplexB ℤ X).X n) :
    chainEquiv Y n (chainPush f n c) =
      Finsupp.mapDomain (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => f.comp s)
        (chainEquiv X n c) := by
  have h : (chainEquiv Y n).toLinearMap ∘ₗ ((singularChainMap ℤ f).f n).hom =
      Finsupp.lmapDomain ℤ ℤ (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => f.comp s) ∘ₗ
        (chainEquiv X n).toLinearMap := by
    refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      singularChainComplexB.map_ofSimplex, chainEquiv_ofSimplex, chainEquiv_ofSimplex,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun g => g c) h

section Cyclic

variable (T : X ≃ₜ X)

/-- Iterating the composition with a homeomorphism `T` is the composition with a power
of `T`. -/
theorem iterate_comp_left (n i : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => (T : C(X, X)).comp s)^[i] s =
      ((T ^ i : X ≃ₜ X) : C(X, X)).comp s := by
  induction i with
  | zero =>
    ext t
    rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    ext t
    rfl

/-- In terms of functions on simplices, the action of a power of a homeomorphism `T` on chains
is the push-forward along the iterated composition with `T`. -/
theorem chainEquiv_chainAct_pow (n i : ℕ) (c : (singularChainComplexB ℤ X).X n) :
    chainEquiv X n ((chainAct X n T ^ i) c) =
      Finsupp.mapDomain (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => (T : C(X, X)).comp s)^[i]
        (chainEquiv X n c) := by
  induction i generalizing c with
  | zero =>
    rw [pow_zero, Function.iterate_zero, Finsupp.mapDomain_id]
    rfl
  | succ i ih =>
    rw [pow_succ, CyclicTower.mul_apply, ih, Function.iterate_succ, Finsupp.mapDomain_comp]
    exact congrArg _ (chainEquiv_chainPush (T : C(X, X)) n c)

/-- In terms of functions on simplices, the norm `1 + T + ⋯ + T ^ (p - 1)` on chains is the sum
of the push-forwards along the iterated compositions with `T`. -/
theorem chainEquiv_norm (p n : ℕ) (c : (singularChainComplexB ℤ X).X n) :
    chainEquiv X n (CyclicTower.norm (fun n => chainAct X n T) p n c) =
      ∑ i ∈ Finset.range p, Finsupp.mapDomain
        (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => (T : C(X, X)).comp s)^[i]
        (chainEquiv X n c) := by
  rw [CyclicTower.norm, CyclicTower.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => chainEquiv_chainAct_pow T n i c

variable {π : C(X, Y)}

/-- Every singular simplex of the base of a surjective covering map is the image of a singular
simplex of the total space. -/
theorem surjective_comp_left_of_isCoveringMap (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (n : ℕ) :
    Function.Surjective (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => π.comp s) := by
  intro s'
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hsurj (s' (stdSimplex.vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hπ.existsUnique_continuousMap_lifts s' (stdSimplex.vertex 0) e₀ he₀
  exact ⟨F, ContinuousMap.ext fun t => congrFun hF t⟩

/-- A covering map that is invariant under a homeomorphism `T` is invariant under the powers
of `T`. -/
theorem apply_pow_apply_of_apply_apply (hπT : ∀ x, π (T x) = π x) (i : ℕ) (x : X) :
    π ((T ^ i) x) = π x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    exact (ih (T x)).trans (hπT x)

/-- Two singular simplices of the total space of a covering map, whose fibres are contained in
the orbits of a homeomorphism `T`, with the same image in the base differ by a power of `T`. -/
theorem exists_eq_iterate_of_comp_eq (hπ : IsCoveringMap π) (hπT : ∀ x, π (T x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (T ^ i) x) (n : ℕ)
    (s s' : C(stdSimplex ℝ (Fin (n + 1)), X)) (h : π.comp s = π.comp s') :
    ∃ i : ℕ, s' = (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => (T : C(X, X)).comp s)^[i] s := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨i, hi⟩ := hfib (s (stdSimplex.vertex 0)) (s' (stdSimplex.vertex 0))
    (congrArg (fun g : C(stdSimplex ℝ (Fin (n + 1)), Y) => g (stdSimplex.vertex 0)) h)
  refine ⟨i, ?_⟩
  rw [iterate_comp_left]
  refine DFunLike.coe_injective (hπ.eq_of_comp_eq s'.continuous
    (((T ^ i : X ≃ₜ X) : C(X, X)).comp s).continuous ?_ (stdSimplex.vertex 0) hi)
  funext t
  exact ((congrArg (fun g : C(stdSimplex ℝ (Fin (n + 1)), Y) => g t) h).symm).trans
    (apply_pow_apply_of_apply_apply T hπT i (s t)).symm

/-- **The chains of a surjective covering map are onto.** -/
theorem chainPush_surjective_of_isCoveringMap (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (n : ℕ) : Function.Surjective (chainPush π n) := by
  intro c
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (M := ℤ)
    (surjective_comp_left_of_isCoveringMap hπ hsurj n) (chainEquiv Y n c)
  refine ⟨(chainEquiv X n).symm x, (chainEquiv Y n).injective ?_⟩
  rw [chainEquiv_chainPush, LinearEquiv.apply_symm_apply, hx]

/-- **The kernel of a covering map on chains.**  For a surjective covering map whose fibres are
the orbits of a homeomorphism `T`, a chain with vanishing image is of the form `T x - x`. -/
theorem exists_eq_chainAct_sub_of_chainPush_eq_zero (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (hπT : ∀ x, π (T x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (T ^ i) x) (n : ℕ)
    (c : (singularChainComplexB ℤ X).X n) (hc : chainPush π n c = 0) :
    ∃ x, c = chainAct X n T x - x := by
  obtain ⟨x, hx⟩ := Finsupp.exists_eq_mapDomain_sub_of_mapDomain_eq_zero
    (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => (T : C(X, X)).comp s)
    (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => π.comp s)
    (surjective_comp_left_of_isCoveringMap hπ hsurj n)
    (fun s s' h => exists_eq_iterate_of_comp_eq T hπ hπT hfib n s s' h) (chainEquiv X n c)
    (by rw [← chainEquiv_chainPush, hc, map_zero])
  refine ⟨(chainEquiv X n).symm x, (chainEquiv X n).injective ?_⟩
  rw [map_sub, LinearEquiv.apply_symm_apply, hx]
  exact congrArg (· - x) ((congrArg _ ((chainEquiv X n).apply_symm_apply x).symm).trans
    (chainEquiv_chainPush (T : C(X, X)) n ((chainEquiv X n).symm x)).symm)

/-- **The kernel of the norm on chains.**  For a surjective covering map whose fibres are the
orbits of a homeomorphism `T`, a chain `c` with `(1 + T + ⋯ + T ^ (p - 1)) c = 0`, `p ≠ 0`, is
of the form `T x - x`. -/
theorem exists_eq_chainAct_sub_of_norm_eq_zero (hπ : IsCoveringMap π)
    (hsurj : Function.Surjective π) (hπT : ∀ x, π (T x) = π x)
    (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (T ^ i) x) {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    (c : (singularChainComplexB ℤ X).X n)
    (hc : CyclicTower.norm (fun n => chainAct X n T) p n c = 0) :
    ∃ x, c = chainAct X n T x - x := by
  obtain ⟨x, hx⟩ := Finsupp.exists_eq_mapDomain_sub_of_sum_mapDomain_iterate_eq_zero
    (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => (T : C(X, X)).comp s)
    (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => π.comp s) p hp
    (surjective_comp_left_of_isCoveringMap hπ hsurj n)
    (fun s => ContinuousMap.ext fun t => hπT (s t))
    (fun s s' h => exists_eq_iterate_of_comp_eq T hπ hπT hfib n s s' h) (chainEquiv X n c)
    (by rw [← chainEquiv_norm, hc, map_zero])
  refine ⟨(chainEquiv X n).symm x, (chainEquiv X n).injective ?_⟩
  rw [map_sub, LinearEquiv.apply_symm_apply, hx]
  exact congrArg (· - x) ((congrArg _ ((chainEquiv X n).apply_symm_apply x).symm).trans
    (chainEquiv_chainPush (T : C(X, X)) n ((chainEquiv X n).symm x)).symm)

/-- **The invariant chains.**  For a homeomorphism `T` with `T ^ p = 1`, `p ≠ 0`, whose powers
`T ^ i`, `0 < i < p`, have no fixed points, a chain fixed by `T` is of the form
`(1 + T + ⋯ + T ^ (p - 1)) x`. -/
theorem exists_eq_norm_of_chainAct_eq {p : ℕ} (hp : p ≠ 0) (hT : T ^ p = 1)
    (hfree : ∀ x i, 0 < i → i < p → (T ^ i) x ≠ x) (n : ℕ)
    (c : (singularChainComplexB ℤ X).X n) (hc : chainAct X n T c = c) :
    ∃ x, c = CyclicTower.norm (fun n => chainAct X n T) p n x := by
  obtain ⟨x, hx⟩ := Finsupp.exists_eq_sum_mapDomain_iterate_of_mapDomain_eq
    (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => (T : C(X, X)).comp s) p hp
    (fun s => by
      rw [iterate_comp_left, hT]
      ext t
      rfl)
    (fun s i hi hip h => by
      rw [iterate_comp_left] at h
      exact hfree (s (stdSimplex.vertex 0)) i hi hip
        (congrArg (fun g : C(stdSimplex ℝ (Fin (n + 1)), X) => g (stdSimplex.vertex 0)) h))
    (chainEquiv X n c)
    ((chainEquiv_chainPush (T : C(X, X)) n c).symm.trans (congrArg _ hc))
  refine ⟨(chainEquiv X n).symm x, (chainEquiv X n).injective ?_⟩
  rw [chainEquiv_norm, LinearEquiv.apply_symm_apply]
  exact hx

/-- **Tower classes of a free cyclic covering are not divisible by `p`.**  Let `π : X → Y` be a
surjective covering map whose fibres are the orbits of a homeomorphism `T` with `T ^ p = 1`,
`p ≠ 0, 1`, such that the powers `T ^ i`, `0 < i < p`, have no fixed points.  If the powers of `T`
act trivially on the third homology of `X` and the third homology of `Y` has no `p`-torsion, then
no tower class of `T` is `p` times a class. -/
theorem IsTowerClass.not_exists_eq_nsmul (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hπT : ∀ x, π (T x) = π x) (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (T ^ i) x) {p : ℕ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hT : T ^ p = 1) (hfree : ∀ x i, 0 < i → i < p → (T ^ i) x ≠ x)
    (hT3 : ∀ (i : ℕ) (a : (singularChainComplexB ℤ X).homology 3),
      (HomologicalComplex.homologyMap (singularChainMap ℤ ((T ^ i : X ≃ₜ X) : C(X, X))) 3).hom a
        = a)
    (htors : ∀ c : (singularChainComplexB ℤ Y).homology 3, p • c = 0 → c = 0)
    {a : (singularChainComplexB ℤ X).homology 3} (ha : IsTowerClass T p a) :
    ¬ ∃ b : (singularChainComplexB ℤ X).homology 3, a = p • b := by
  obtain ⟨x, e₁, e₂, e₃, h, rfl⟩ := ha
  rintro ⟨b, hb⟩
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass ℤ 3 b
  have hdt := fun n x => chainD_chainAct T n x
  have hz' : chainD X 2 z = 0 := (isCycle_succ_iff ℤ 2 z).1 hz
  -- replacing `e₃` by `e₃ - z` gives a tower whose cycle is a boundary
  have h' : CyclicTower.IsTower (chainD X) (fun n => chainAct X n T) p
      (singularChainComplexB.ofSimplex ℤ 0 (ContinuousMap.const _ x)) e₁ e₂ (e₃ - z) :=
    ⟨h.d_one, h.d_two, by rw [map_sub, hz', sub_zero]; exact h.d_three⟩
  have hN : ∃ e₄, chainD X 3 e₄ = CyclicTower.norm (fun n => chainAct X n T) p 3 (e₃ - z) := by
    rw [map_sub]
    exact (cycleClass_eq_cycleClass_iff ℤ 3 _ _ (isCycle_norm hT h) (cycleClass_norm hT3 hz).1).1
      (hb.trans (cycleClass_norm hT3 hz).2.symm)
  -- the augmentation
  have hεd : ∀ c : (singularChainComplexB ℤ X).X 1,
      (zeroChainFunctional ℤ (fun _ : X => (1 : ℤ))).toAddMonoidHom (chainD X 0 c) = 0 := fun c =>
    congrArg (fun g => g.hom c)
      (d_comp_zeroChainFunctional ℤ (fun _ : X => (1 : ℤ)) fun _ _ _ => rfl)
  have hεt : ∀ c : (singularChainComplexB ℤ X).X 0,
      (zeroChainFunctional ℤ (fun _ : X => (1 : ℤ))).toAddMonoidHom (chainAct X 0 T c) =
        (zeroChainFunctional ℤ (fun _ : X => (1 : ℤ))).toAddMonoidHom c := by
    have key : zeroChainFunctional ℤ (fun _ : X => (1 : ℤ)) ∘ₗ
        ((singularChainMap ℤ (T : C(X, X))).f 0).hom =
          zeroChainFunctional ℤ (fun _ : X => (1 : ℤ)) := by
      refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
      rw [LinearMap.comp_apply, singularChainComplexB.map_ofSimplex,
        zeroChainFunctional_ofSimplex, zeroChainFunctional_ofSimplex]
    exact fun c => congrArg (fun g => g c) key
  -- the third homology of the base has no `p`-torsion, in terms of chains
  have htors' : ∀ c : (singularChainComplexB ℤ Y).X 3, chainD Y 2 c = 0 →
      (∃ y, chainD Y 3 y = p • c) → ∃ y, chainD Y 3 y = c := by
    rintro c hc ⟨y, hy⟩
    have hcc : IsCycle ℤ (singularChainComplexB ℤ Y) 3 c := (isCycle_succ_iff ℤ 2 c).2 hc
    have h3 := cycleClass_smul ℤ 3 (p : ℤ) c hcc
    rw [Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ] at h3
    have hcp : IsCycle ℤ (singularChainComplexB ℤ Y) 3 (p • c) := by
      have h4 := hcc.smul ℤ 3 (p : ℤ)
      rwa [Nat.cast_smul_eq_nsmul ℤ] at h4
    have h0 : cycleClass ℤ (singularChainComplexB ℤ Y) 3 (p • c) = 0 :=
      (cycleClass_eq_zero_iff ℤ 3 _ hcp).2 ⟨y, hy⟩
    exact (cycleClass_eq_zero_iff ℤ 3 c hcc).1 (htors _ (h3.symm.trans h0))
  refine CyclicTower.IsTower.not_exists_d_eq_norm (fun n => chainPush π n) hp1
    (fun n c => chainD_chainD n c) hdt (fun n c => chainPush_chainD π n c) (fun n c => ?_)
    (chainPush_surjective_of_isCoveringMap hπ hsurj 4)
    (exists_eq_chainAct_sub_of_chainPush_eq_zero T hπ hsurj hπT hfib 3)
    (exists_eq_norm_of_chainAct_eq T hp0 hT hfree 2)
    (exists_eq_chainAct_sub_of_norm_eq_zero T hπ hsurj hπT hfib hp0 1)
    (exists_eq_norm_of_chainAct_eq T hp0 hT hfree 0)
    (zeroChainFunctional ℤ (fun _ : X => (1 : ℤ))).toAddMonoidHom hεd hεt htors' h'
    (zeroChainFunctional_ofSimplex ℤ (fun _ : X => (1 : ℤ)) (ContinuousMap.const _ x)) hN
  change chainPush π n (chainPush (T : C(X, X)) n c) = chainPush π n c
  rw [← chainPush_comp]
  congr 2
  ext y
  exact hπT y

end Cyclic

end AlgebraicTopology
