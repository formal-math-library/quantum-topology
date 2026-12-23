/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Changes
import Canon.Lemmas.Surface.StandardGenerators.BoundaryLoopsUnique

/-!
# Generators of a surface group round given circles

The boundary circles of a compact oriented surface may be parametrised and numbered as one likes:
its fundamental group has generators with the one relation `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1` in which `cⱼ` goes
round the `j`-th of these circles.

## Main results

* `Surface.exists_isConj_of_perm`: the factors of a product in another order.
* `Surface.CompactOriented.exists_isPresentedBySurfaceRelation_circles`: generators round given
  circles.
* `Surface.IsPositiveBoundaryCircle.restrictOpens`: boundary circles of open subsets.
-/

open scoped Manifold ContDiff
open FundamentalGroup (Concat)
open Path.Homotopic (Quotient)

namespace Surface

/-- The factors of a product can be put in any order if they may be conjugated. -/
theorem exists_isConj_of_perm {π : Type*} [Group π] {r : ℕ} (s : Equiv.Perm (Fin r))
    (c : Fin r → π) : ∃ d : Fin r → π, (∀ j, IsConj (c (s j)) (d j)) ∧
      (List.ofFn d).prod = (List.ofFn c).prod ∧
        Set.range c ⊆ Subgroup.closure (Set.range d) := by
  cases r with
  | zero => exact ⟨c, fun j => j.elim0, rfl, Subgroup.subset_closure⟩
  | succ n =>
    have hs : s ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hs using Submonoid.closure_induction generalizing c with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
      let d : Fin (n + 1) → π := fun j => if j = i.castSucc then c i.succ else
        if j = i.succ then (c i.succ)⁻¹ * c i.castSucc * c i.succ else c j
      have h1 : d i.castSucc = c i.succ := if_pos rfl
      have h2 : d i.succ = (c i.succ)⁻¹ * c i.castSucc * c i.succ :=
        (if_neg hne.symm).trans (if_pos rfl)
      have h3 : ∀ k, k ≠ i.castSucc → k ≠ i.succ → d k = c k := fun k hk hk' =>
        (if_neg hk).trans (if_neg hk')
      have hm : ∀ k, d k ∈ Subgroup.closure (Set.range d) := fun k =>
        Subgroup.subset_closure (Set.mem_range_self k)
      refine ⟨d, fun j => ?_, QuantisationTheory.SurfacePresentation.prod_ofFn_eq_of_neighbours c d i
        (by rw [h1, h2]; group) h3, ?_⟩
      · rcases eq_or_ne j i.castSucc with rfl | hj
        · rw [h1, Equiv.swap_apply_left]
        rcases eq_or_ne j i.succ with rfl | hj'
        · rw [h2, Equiv.swap_apply_right]
          exact isConj_iff.2 ⟨(c i.succ)⁻¹, by rw [inv_inv]⟩
        · rw [h3 j hj hj', Equiv.swap_apply_of_ne_of_ne hj hj']
      · rintro - ⟨j, rfl⟩
        rcases eq_or_ne j i.castSucc with rfl | hj
        · rw [show c i.castSucc = d i.castSucc * d i.succ * (d i.castSucc)⁻¹ by
            rw [h1, h2]; group]
          exact mul_mem (mul_mem (hm _) (hm _)) (inv_mem (hm _))
        rcases eq_or_ne j i.succ with rfl | hj'
        · exact h1 ▸ hm _
        · exact h3 j hj hj' ▸ hm j
    | one => exact ⟨c, fun j => IsConj.refl _, rfl, Subgroup.subset_closure⟩
    | mul x y _ _ hx hy =>
      obtain ⟨d, hd, hp, hc⟩ := hx c
      obtain ⟨e, he, hq, hc'⟩ := hy d
      exact ⟨e, fun j => (hd (y j)).trans (he j), hq.trans hp,
        hc.trans ((Subgroup.closure_le _).2 hc')⟩

/-- **Generators round given circles.**  Let the boundary circles of a compact oriented surface be
parametrised in the direction of the boundary orientation and numbered in any way.  Its fundamental
group is presented by elements `aᵢ`, `bᵢ` and by loops that go to the circles, once round them and
back, with the one relation `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`. -/
theorem CompactOriented.exists_isPresentedBySurfaceRelation_circles {S ι : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g r : ℕ}
    (σ : CompactOriented S g r) (ε : Fin r ≃ ι) (x : S) {γ : ι → ℝ → S}
    (hγ : ∀ i, IsPositiveBoundaryCircle σ.orientation (γ i))
    (hd : Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j)))
    (hU : (⋃ i, Set.range (γ i)) = (𝓡∂ 2).boundary S) (l : ∀ i, Path (γ i 0) (γ i 0))
    (hl : ∀ i (t : unitInterval), l i t = γ i t) :
    ∃ (a b : Fin g → Concat S x) (p : ∀ i, Path x (γ i 0)), IsPresentedBySurfaceRelation a b
      fun j => Concat.mk ((p (ε j)).trans ((l (ε j)).trans (p (ε j)).symm)) := by
  have := σ.isOfType.t2Space
  have : PathConnectedSpace S := σ.isOfType.pathConnectedSpace
  obtain ⟨a, b, c, h⟩ := σ.exists_isStandardGeneratorSystem x
  let p₀ : ∀ i, Path x (γ i 0) := fun i => PathConnectedSpace.somePath _ _
  let m : ι → Concat S x := fun i => Concat.mk ((p₀ i).trans ((l i).trans (p₀ i).symm))
  obtain ⟨s, hs⟩ := h.exists_perm_isConj_boundary (m := fun j => m (ε j))
    ⟨fun j => γ (ε j), fun j => hγ _, fun i j hij => hd (ε.injective.ne hij),
      (ε.surjective.iUnion_comp fun i => Set.range (γ i)).trans hU,
      fun j => ⟨p₀ (ε j), l (ε j), hl _, rfl⟩⟩
  obtain ⟨d, hcd, hprod, hgen⟩ := exists_isConj_of_perm s c
  have hp : ∀ i, ∃ p : Path x (γ i 0),
      Concat.mk (p.trans ((l i).trans p.symm)) = d (ε.symm i) := fun i => by
    have hi := (hs (ε.symm i)).trans (hcd (ε.symm i))
    rw [ε.apply_symm_apply] at hi
    obtain ⟨v, hv⟩ := isConj_iff.1 hi
    obtain ⟨w, hw⟩ := Quotient.mk_surjective (FundamentalGroup.toPath v.unop)
    refine ⟨w.trans (p₀ i), ?_⟩
    rw [← hv, show v = Concat.mk w from congrArg MulOpposite.op hw.symm]
    simp only [m, Concat.mk_mul_mk, Concat.inv_mk]
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    simp only [Path.trans_symm, Quotient.mk_trans, Quotient.trans_assoc]
  choose p hp using hp
  refine ⟨a, b, p, ?_⟩
  simp only [hp, ε.symm_apply_apply]
  refine h.isPresentedBySurfaceRelation.of_closure_eq_top ?_ ?_
  · rw [eq_top_iff, ← h.1.2.1, Subgroup.closure_le]
    rintro z (hz | hz)
    · exact Subgroup.subset_closure (.inl hz)
    · exact Subgroup.closure_mono Set.subset_union_right (hgen hz)
  · rw [hprod]
    exact h.1.2.2

/-- A positive boundary circle in an open subset is one of this subset. -/
theorem IsPositiveBoundaryCircle.restrictOpens {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S} (h : IsPositiveBoundaryCircle o γ)
    (U : TopologicalSpace.Opens S) (hU : ∀ t, γ t ∈ U) :
    IsPositiveBoundaryCircle (o.restrictOpens U) fun t => (⟨γ t, hU t⟩ : U) := by
  have hs : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t => (⟨γ t, hU t⟩ : U) := fun t =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U (fun t => (⟨γ t, hU t⟩ : U)) _ t).1 (h.1 t)
  have hb : ∀ p : U, p ∈ (𝓡∂ 2).boundary U ↔ (p : S) ∈ (𝓡∂ 2).boundary S := fun p =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
  have hd : ∀ t, mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => (⟨γ t, hU t⟩ : U)) t = mfderiv 𝓘(ℝ) (𝓡∂ 2) γ t :=
    fun t => by
      have := mfderiv_comp (I' := 𝓡∂ 2) t (g := (Subtype.val : U → S))
        (f := fun t => (⟨γ t, hU t⟩ : U))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
        (hs.mdifferentiable (by simp) t)
      rw [Manifold.mfderiv_opens_subtype_val] at this
      exact (this.trans (ContinuousLinearMap.id_comp _)).symm
  refine ⟨hs, fun t => Subtype.ext (h.2.1 t),
    fun s hs t ht e => h.2.2.1 hs ht (congrArg Subtype.val e), (hb _).2 h.2.2.2.1, ?_, fun t => ?_⟩
  · have hbd : ∀ t, γ t ∈ (𝓡∂ 2).boundary S := fun t =>
      connectedComponentIn_subset _ _ (h.2.2.2.2.1.subset (Set.mem_range_self t))
    refine Set.Subset.antisymm ((isPreconnected_range hs.continuous).subset_connectedComponentIn
      (Set.mem_range_self 0) (Set.range_subset_iff.2 fun t => (hb _).2 (hbd t))) fun z hz => ?_
    have hz' : (z : S) ∈ Set.range γ := by
      rw [h.2.2.2.2.1]
      refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn ((hb ⟨γ 0, hU 0⟩).2 (hbd 0)), rfl⟩ ?_
        (Set.mem_image_of_mem _ hz)
      rintro - ⟨y, hy, rfl⟩
      exact (hb y).1 (connectedComponentIn_subset _ _ hy)
    obtain ⟨t, ht⟩ := hz'
    exact ⟨t, Subtype.ext ht⟩
  · obtain ⟨e, he0, he1, heo⟩ := h.2.2.2.2.2 t
    refine ⟨e, ?_, he1.trans (DFunLike.congr_fun (hd t) (1 : ℝ)).symm, heo⟩
    unfold Manifold.IsOutwardPointing at he0 ⊢
    rwa [ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val, Manifold.extChartAt_opens_apply]

end Surface
