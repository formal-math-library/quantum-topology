import Canon.Lemmas.SingularHomology.CyclicCovering
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# The deck transformation of an infinite cyclic covering on homology

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`, and let `t` be
the deck transformation `y ↦ 1 +ᵥ y`.  If the `k`-th integral singular homology of `Y` vanishes,
then `t - 1` is onto on the `k`-th integral singular homology of `E`
(`CyclicCovering.exists_vadd_sub_eq_of_subsingleton`).  This is the part of the Wang sequence
`H_k(E) → H_k(E) → H_k(Y)` of the covering that is used to compute the homology of infinite
cyclic coverings.

The proof works with singular chains, seen as finitely supported integer functions on singular
simplices (`CyclicCovering.chainFinsupp`).  Singular simplices of `Y` lift to `E`
(`CyclicCovering.surjective_proj_comp`), two lifts of a simplex differ by a deck transformation
(`CyclicCovering.exists_deck_comp_eq_of_proj_comp_eq`), and no deck transformation other than
the identity fixes a simplex (`CyclicCovering.eq_zero_of_deck_comp_eq`).  Hence, on chains,

* `p` is onto (`CyclicCovering.surjective_singularChainMap_proj`);
* the kernel of `p` consists of the chains `t u - u`
  (`CyclicCovering.exists_eq_deck_sub_of_singularChainMap_proj_eq_zero`);
* `t - 1` is injective (`CyclicCovering.eq_zero_of_singularChainMap_deck_eq`).

Given a cycle `ζ` of `E`, its image in `Y` is a boundary `∂ w`; for a lift `ŵ` of `w` the chain
`ζ - ∂ ŵ` is of the form `t u - u`, and `u` is a cycle because `t - 1` is injective, so the class
of `ζ` is `t [u] - [u]`.

The two facts on finitely supported functions that are used are
`Finsupp.exists_eq_mapDomain_act_sub_of_mapDomain_eq_zero` and
`Finsupp.eq_zero_of_mapDomain_act_eq`.
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite

namespace Finsupp

variable {α β : Type*}

/-- Let the integers act on `α` by `act`, and let `π : α → β` be a surjection whose fibres are
contained in the orbits.  A finitely supported integer function `c` on `α` whose push-forward
along `π` vanishes is of the form `t x - x`, where `t` is the push-forward along `act 1`. -/
theorem exists_eq_mapDomain_act_sub_of_mapDomain_eq_zero (act : ℤ → α → α)
    (hadd : ∀ i j a, act (i + j) a = act i (act j a)) (h0 : ∀ a, act 0 a = a) {π : α → β}
    (hπ : Function.Surjective π) (hfib : ∀ a b, π a = π b → ∃ j : ℤ, b = act j a)
    (c : α →₀ ℤ) (hc : mapDomain π c = 0) : ∃ x : α →₀ ℤ, c = mapDomain (act 1) x - x := by
  classical
  -- the subgroup of the functions `t x - x`
  let I : AddSubgroup (α →₀ ℤ) :=
    (mapDomain.addMonoidHom (act 1) - AddMonoidHom.id (α →₀ ℤ)).range
  have hI : ∀ (j : ℕ) (a : α) (n : ℤ), single (act j a) n - single a n ∈ I := by
    intro j
    induction j with
    | zero =>
      intro a n
      rw [Nat.cast_zero, h0, sub_self]
      exact I.zero_mem
    | succ j ih =>
      intro a n
      have h1 : single (act (j + 1 : ℕ) a) n - single (act j a) n ∈ I := by
        refine ⟨single (act j a) n, ?_⟩
        rw [AddMonoidHom.sub_apply, mapDomain.addMonoidHom_apply, mapDomain_single,
          AddMonoidHom.id_apply, ← hadd, add_comm, Nat.cast_succ]
      have h2 := I.add_mem h1 (ih a n)
      rwa [sub_add_sub_cancel] at h2
  have hI' : ∀ (j : ℤ) (a : α) (n : ℤ), single (act j a) n - single a n ∈ I := by
    intro j a n
    obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
    · exact hI m a n
    · have h1 := I.neg_mem (hI m (act (-(m : ℤ)) a) n)
      rwa [← hadd, add_neg_cancel, h0, neg_sub] at h1
  -- a section of `π`
  have key : ∀ c : α →₀ ℤ, c - mapDomain (Function.surjInv hπ ∘ π) c ∈ I := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero =>
      rw [mapDomain_zero, sub_zero]
      exact I.zero_mem
    | add f g hf hg =>
      rw [mapDomain_add, add_sub_add_comm]
      exact I.add_mem hf hg
    | single a n =>
      rw [mapDomain_single]
      obtain ⟨j, hj⟩ := hfib (Function.surjInv hπ (π a)) a (Function.surjInv_eq hπ (π a))
      have h1 := hI' j (Function.surjInv hπ (π a)) n
      rwa [← hj] at h1
  have h1 := key c
  rw [mapDomain_comp, hc, mapDomain_zero, sub_zero] at h1
  obtain ⟨x, hx⟩ := h1
  exact ⟨x, hx.symm⟩

/-- Let the integers act freely on `α` by `act`.  A finitely supported integer function on `α`
that is invariant under the push-forward along `act 1` vanishes. -/
theorem eq_zero_of_mapDomain_act_eq (act : ℤ → α → α)
    (hadd : ∀ i j a, act (i + j) a = act i (act j a)) (h0 : ∀ a, act 0 a = a)
    (hfree : ∀ j a, act j a = a → j = 0) (u : α →₀ ℤ) (hu : mapDomain (act 1) u = u) :
    u = 0 := by
  by_contra h
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 h
  have hinj1 : Function.Injective (act 1) := by
    intro a b hab
    have := congrArg (act (-1)) hab
    rwa [← hadd, ← hadd, neg_add_cancel, h0, h0] at this
  have hinv : ∀ b, u (act 1 b) = u b := fun b => by
    conv_lhs => rw [← hu]
    exact mapDomain_apply hinj1 u b
  have hmem : ∀ n : ℕ, act n a ∈ u.support := by
    intro n
    induction n with
    | zero => rwa [Nat.cast_zero, h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_comm, hadd, mem_support_iff, hinv]
      exact mem_support_iff.1 ih
  have hinj : Function.Injective fun n : ℕ => (⟨act n a, hmem n⟩ : u.support) := by
    intro m n hmn
    have hmn' : act m a = act n a := congrArg Subtype.val hmn
    have h1 := congrArg (act (-(m : ℤ))) hmn'
    rw [← hadd, ← hadd, neg_add_cancel, h0] at h1
    have h2 := hfree _ _ h1.symm
    omega
  exact not_injective_infinite_finite _ hinj

end Finsupp

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- The deck transformation `y ↦ j +ᵥ y` of a quotient covering map, as a continuous map. -/
def deck (hp : IsAddQuotientCoveringMap p ℤ) (j : ℤ) : C(E, E) :=
  ⟨fun y => j +ᵥ y, hp.continuous_const_vadd j⟩

/-- A quotient covering map, as a continuous map. -/
def proj (hp : IsAddQuotientCoveringMap p ℤ) : C(E, Y) := ⟨p, hp.continuous⟩

variable (hp : IsAddQuotientCoveringMap p ℤ)

include hp in
/-- The deck transformations act freely. -/
theorem eq_zero_of_vadd_eq {j : ℤ} {y : E} (h : j +ᵥ y = y) : j = 0 := by
  obtain ⟨U, hU, hU'⟩ := hp.disjoint y
  exact hU' j ⟨y, ⟨y, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩

section Simplices

variable (n : ℕ)

/-- Every singular simplex of the base of a quotient covering map lifts to the covering
space. -/
theorem surjective_proj_comp :
    Function.Surjective fun σ : C(stdSimplex ℝ (Fin (n + 1)), E) => (proj hp).comp σ := by
  intro σ
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hp.surjective (σ (stdSimplex.vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts σ (stdSimplex.vertex 0) e₀ he₀
  exact ⟨F, ContinuousMap.ext fun t => congrFun hF t⟩

/-- Two singular simplices of the covering space with the same image in the base differ by a
deck transformation. -/
theorem exists_deck_comp_eq_of_proj_comp_eq (σ σ' : C(stdSimplex ℝ (Fin (n + 1)), E))
    (h : (proj hp).comp σ = (proj hp).comp σ') : ∃ j : ℤ, σ' = (deck hp j).comp σ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h0 : p (σ' (stdSimplex.vertex 0)) = p (σ (stdSimplex.vertex 0)) :=
    (congrArg (fun g : C(stdSimplex ℝ (Fin (n + 1)), Y) => g (stdSimplex.vertex 0)) h).symm
  obtain ⟨j, hj⟩ := hp.apply_eq_iff_mem_orbit.1 h0
  refine ⟨j, DFunLike.coe_injective (hp.isCoveringMap.eq_of_comp_eq σ'.continuous
    ((deck hp j).comp σ).continuous ?_ (stdSimplex.vertex 0) hj.symm)⟩
  funext t
  exact ((congrArg (fun g : C(stdSimplex ℝ (Fin (n + 1)), Y) => g t) h).symm).trans
    (hp.map_vadd j).symm

/-- A deck transformation that fixes a singular simplex is the identity. -/
theorem eq_zero_of_deck_comp_eq (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) (j : ℤ)
    (h : (deck hp j).comp σ = σ) : j = 0 :=
  eq_zero_of_vadd_eq hp
    (congrArg (fun g : C(stdSimplex ℝ (Fin (n + 1)), E) => g (stdSimplex.vertex 0)) h)

end Simplices

section Chains

/-- The integral singular `n`-chains of a space, as the finitely supported integer functions on
the continuous maps from the standard `n`-simplex to the space. -/
noncomputable def chainFinsupp (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularChainComplexB ℤ X).X n ≃ₗ[ℤ] (C(stdSimplex ℝ (Fin (n + 1)), X) →₀ ℤ) :=
  (singularChainLinearEquivFinsupp ℤ X n).trans
    (Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)))

/-- The chain of a singular simplex corresponds to the function with the single value `1` at
that simplex. -/
theorem chainFinsupp_ofSimplex {X : Type} [TopologicalSpace X] (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    chainFinsupp X n (singularChainComplexB.ofSimplex ℤ n s) = Finsupp.single s 1 := by
  rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain]
  unfold chainFinsupp
  rw [LinearEquiv.trans_apply, singularChainLinearEquivFinsupp_singularSimplexChain,
    Finsupp.domLCongr_single, Equiv.apply_symm_apply]

/-- In terms of functions on simplices, the map induced on chains by a continuous map `f` is the
push-forward along `s ↦ f ∘ s`. -/
theorem chainFinsupp_map {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X, X'))
    (n : ℕ) (c : (singularChainComplexB ℤ X).X n) :
    chainFinsupp X' n (((singularChainMap ℤ f).f n).hom c) =
      Finsupp.mapDomain (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => f.comp s)
        (chainFinsupp X n c) := by
  have h : (chainFinsupp X' n).toLinearMap ∘ₗ ((singularChainMap ℤ f).f n).hom =
      Finsupp.lmapDomain ℤ ℤ (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) => f.comp s) ∘ₗ
        (chainFinsupp X n).toLinearMap := by
    refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      singularChainComplexB.map_ofSimplex, chainFinsupp_ofSimplex, chainFinsupp_ofSimplex,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun g => g c) h

variable (n : ℕ)

/-- A quotient covering map is onto on singular chains. -/
theorem surjective_singularChainMap_proj :
    Function.Surjective ((singularChainMap ℤ (proj hp)).f n).hom := by
  intro c
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (M := ℤ) (surjective_proj_comp hp n)
    (chainFinsupp Y n c)
  refine ⟨(chainFinsupp E n).symm x, (chainFinsupp Y n).injective ?_⟩
  rw [chainFinsupp_map, LinearEquiv.apply_symm_apply, hx]

/-- A singular chain of the covering space whose image in the base vanishes is of the form
`t u - u`, for the deck transformation `t`. -/
theorem exists_eq_deck_sub_of_singularChainMap_proj_eq_zero
    (c : (singularChainComplexB ℤ E).X n) (hc : ((singularChainMap ℤ (proj hp)).f n).hom c = 0) :
    ∃ u, c = ((singularChainMap ℤ (deck hp 1)).f n).hom u - u := by
  have h1 : Finsupp.mapDomain (fun s : C(stdSimplex ℝ (Fin (n + 1)), E) => (proj hp).comp s)
      (chainFinsupp E n c) = 0 := by
    rw [← chainFinsupp_map, hc, map_zero]
  obtain ⟨x, hx⟩ := Finsupp.exists_eq_mapDomain_act_sub_of_mapDomain_eq_zero
    (fun j (s : C(stdSimplex ℝ (Fin (n + 1)), E)) => (deck hp j).comp s)
    (fun i j s => ContinuousMap.ext fun x => add_vadd i j (s x))
    (fun s => ContinuousMap.ext fun x => zero_vadd ℤ (s x)) (surjective_proj_comp hp n)
    (fun a b hab => exists_deck_comp_eq_of_proj_comp_eq hp n a b hab) _ h1
  refine ⟨(chainFinsupp E n).symm x, (chainFinsupp E n).injective ?_⟩
  rw [map_sub, chainFinsupp_map, LinearEquiv.apply_symm_apply, hx]

/-- The deck transformation fixes no singular chain of the covering space other than `0`. -/
theorem eq_zero_of_singularChainMap_deck_eq (u : (singularChainComplexB ℤ E).X n)
    (hu : ((singularChainMap ℤ (deck hp 1)).f n).hom u = u) : u = 0 := by
  apply (chainFinsupp E n).injective
  rw [map_zero]
  refine Finsupp.eq_zero_of_mapDomain_act_eq
    (fun j (s : C(stdSimplex ℝ (Fin (n + 1)), E)) => (deck hp j).comp s)
    (fun i j s => ContinuousMap.ext fun x => add_vadd i j (s x))
    (fun s => ContinuousMap.ext fun x => zero_vadd ℤ (s x))
    (fun j s h => eq_zero_of_deck_comp_eq hp n s j h) _ ?_
  rw [← chainFinsupp_map, hu]

end Chains

/-- If the `k`-th integral homology of the base of an infinite cyclic covering vanishes, then
every class in the `k`-th homology of the covering space is of the form `t z' - z'`, for the
deck transformation `t`. -/
theorem exists_homologyMap_deck_sub_eq (k : ℕ)
    (hY : Subsingleton ((singularChainComplexB ℤ Y).homology k))
    (z : (singularChainComplexB ℤ E).homology k) :
    ∃ z', (HomologicalComplex.homologyMap (singularChainMap ℤ (deck hp 1)) k).hom z' - z' =
      z := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_cycleClass ℤ k z
  -- the image of `ζ` in the base is a boundary `∂ w`, and `w` lifts to `ŵ`
  have h1 : cycleClass ℤ _ k (((singularChainMap ℤ (proj hp)).f k).hom ζ) = 0 := by
    rw [← homologyMap_cycleClass ℤ _ k ζ hζ]
    exact Subsingleton.elim _ _
  obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k _ (isCycle_map ℤ _ k ζ hζ) h1
  obtain ⟨ŵ, rfl⟩ := surjective_singularChainMap_proj hp (k + 1) w
  -- so `ζ - ∂ ŵ` dies in the base, and is `t u - u`
  have h2 : ((singularChainMap ℤ (proj hp)).f k).hom
      (ζ - ((singularChainComplexB ℤ E).d (k + 1) k).hom ŵ) = 0 := by
    rw [map_sub, ← hw, sub_eq_zero]
    exact congrArg (fun g => g.hom ŵ) ((singularChainMap ℤ (proj hp)).comm (k + 1) k)
  obtain ⟨u, hu⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hp k _ h2
  -- `u` is a cycle, since `t - 1` is injective on chains
  have hu' : IsCycle ℤ _ k u := by
    apply eq_zero_of_singularChainMap_deck_eq hp
    change ((singularChainMap ℤ (deck hp 1)).f ((ComplexShape.down ℕ).next k)).hom
        (((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom u) =
      ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom u
    have h3 := congrArg ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom hu
    have h4 : ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom ζ = 0 := hζ
    have h5 : ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom
        (((singularChainComplexB ℤ E).d (k + 1) k).hom ŵ) = 0 := isCycle_d ℤ k ŵ
    rw [map_sub, map_sub, h4, h5, sub_zero] at h3
    have h6 := congrArg (fun g => g.hom u)
      ((singularChainMap ℤ (deck hp 1)).comm k ((ComplexShape.down ℕ).next k))
    exact h6.symm.trans (sub_eq_zero.1 h3.symm)
  refine ⟨cycleClass ℤ _ k u, ?_⟩
  rw [homologyMap_cycleClass ℤ _ k u hu',
    ← cycleClass_sub ℤ k _ _ (isCycle_map ℤ _ k u hu') hu', ← hu,
    cycleClass_sub ℤ k _ _ hζ (isCycle_d ℤ k ŵ), cycleClass_d, sub_zero]

include hp in
/-- **The deck transformation of an infinite cyclic covering on homology.**  If the `k`-th
singular homology of the base vanishes, then every class `z` in the `k`-th singular homology of
the covering space is of the form `t z' - z'`, where `t` is induced by the deck transformation
`y ↦ 1 +ᵥ y`. -/
theorem exists_vadd_sub_eq_of_subsingleton (k : ℕ)
    (hY : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)))
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :
    ∃ z', (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom
          ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom z' - z' = z := by
  -- change the coefficient module `ℤ` to the isomorphic module used for singular chains
  let e : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso
  let η := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso e
  have hY' : Subsingleton ((singularChainComplexB ℤ Y).homology k) :=
    ((η.app (TopCat.of Y)).toLinearEquiv.symm.injective).subsingleton
  obtain ⟨w, hw⟩ := exists_homologyMap_deck_sub_eq hp k hY' ((η.hom.app (TopCat.of E)).hom z)
  refine ⟨(η.inv.app (TopCat.of E)).hom w, ?_⟩
  apply (η.app (TopCat.of E)).toLinearEquiv.injective
  have h1 := congrArg (fun g => g.hom ((η.inv.app (TopCat.of E)).hom w))
    (η.hom.naturality (TopCat.ofHom (deck hp 1)))
  have h2 : (η.hom.app (TopCat.of E)).hom ((η.inv.app (TopCat.of E)).hom w) = w :=
    congrArg (fun g => g.hom w) (η.inv_hom_id_app (TopCat.of E))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [h2] at h1
  change (η.hom.app (TopCat.of E)).hom _ = (η.hom.app (TopCat.of E)).hom z
  rw [map_sub, h2, ← hw]
  exact congrArg (· - w) h1

end CyclicCovering
