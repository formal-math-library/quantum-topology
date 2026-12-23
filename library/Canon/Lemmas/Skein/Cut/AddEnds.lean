/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Relations

/-!
# The lifts of a tangle with two more wall ends

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  The lifts of a
stated tangle transverse to the wall are the labellings of its wall ends, the points of the
tangle over the wall.  Here two transverse tangles `T` and `T'` with the same states are
compared, the wall ends of `T'` being those of `T` and two more connected pieces `U` and `V`: a
labelling of the wall ends of `T'` is a labelling of the wall ends of `T` and a state for each of
`U` and `V`.  So every lift of `T` gives four lifts of `T'`, the lifts of `T'` arise in this way
exactly once, and a sum over the lifts of `T'` is a sum over the lifts of `T` and the pairs of
states.  This is how a cap at the wall enters the state sum of a cut.

## Main results

* `Skein.IsWallLabelling.addEnds`, `Skein.IsWallLabelling.exists_eq_addEnds`,
  `Skein.IsWallLabelling.eq_of_addEnds_eq`: the labellings of `A ∪ U ∪ V` are the labellings of
  `A` with a state for `U` and a state for `V`, each once.
* `Skein.IsCutMap.isClosed_wallEnds`: the wall ends of a transverse tangle form a closed set.
* `Skein.IsCutMap.exists_lifts_addEnds`: the lifts of a tangle with two more wall ends, their
  states, and the sum over them.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

/-! ### Labellings of a set with two more pieces -/

section Labellings

variable {S : Type*} [TopologicalSpace S] {A U V : Set (S × ℝ)} {Λ : ℤˣ → Set (S × ℝ)}

/-- **Two more labelled sets.**  A labelling of `A`, together with a state for each of two closed
sets `U` and `V` disjoint from `A` and from each other, is a labelling of `A ∪ U ∪ V`. -/
theorem IsWallLabelling.addEnds (hΛ : IsWallLabelling A Λ) (hUc : IsClosed U) (hVc : IsClosed V)
    (hUV : Disjoint U V) (hUA : Disjoint U A) (hVA : Disjoint V A) (μ ν : ℤˣ) :
    IsWallLabelling (A ∪ U ∪ V) (addEnds Λ U V μ ν) := by
  have hU : ∀ p ∈ U, p ∉ A ∧ p ∉ V := fun p hp =>
    ⟨Set.disjoint_left.1 hUA hp, Set.disjoint_left.1 hUV hp⟩
  have hV : ∀ p ∈ V, p ∉ A ∧ p ∉ U := fun p hp =>
    ⟨Set.disjoint_left.1 hVA hp, Set.disjoint_right.1 hUV hp⟩
  refine ⟨fun l p hp => ?_, fun p hp => ?_, fun l => ?_⟩
  · rcases hp with (hp | hp) | hp
    · exact Or.inl (Or.inl (hΛ.1 l hp))
    · exact Or.inl (Or.inr hp.1)
    · exact Or.inr hp.1
  · rcases hp with (hp | hp) | hp
    · obtain ⟨l, hl, hl'⟩ := hΛ.2.1 p hp
      refine ⟨l, Or.inl (Or.inl hl), fun l' h' => ?_⟩
      rcases h' with (h' | h') | h'
      · exact hl' l' h'
      · exact absurd hp (hU p h'.1).1
      · exact absurd hp (hV p h'.1).1
    · refine ⟨μ, Or.inl (Or.inr ⟨hp, rfl⟩), fun l' h' => ?_⟩
      rcases h' with (h' | h') | h'
      · exact absurd (hΛ.1 l' h') (hU p hp).1
      · exact h'.2.symm
      · exact absurd h'.1 (hU p hp).2
    · refine ⟨ν, Or.inr ⟨hp, rfl⟩, fun l' h' => ?_⟩
      rcases h' with (h' | h') | h'
      · exact absurd (hΛ.1 l' h') (hV p hp).1
      · exact absurd h'.1 (hV p hp).2
      · exact h'.2.symm
  · refine ((hΛ.2.2 l).union ?_).union ?_
    · by_cases h : μ = l
      · simpa [h] using hUc
      · simp [h]
    · by_cases h : ν = l
      · simpa [h] using hVc
      · simp [h]

/-- The labelling of `A` and the two states are determined by the labelling of `A ∪ U ∪ V`
made of them, the sets `U` and `V` being nonempty and disjoint from `A` and from each other. -/
theorem IsWallLabelling.eq_of_addEnds_eq {Λ' : ℤˣ → Set (S × ℝ)} (hΛ : IsWallLabelling A Λ)
    (hΛ' : IsWallLabelling A Λ') (hU0 : U.Nonempty) (hV0 : V.Nonempty) (hUV : Disjoint U V)
    (hUA : Disjoint U A) (hVA : Disjoint V A) {μ ν μ' ν' : ℤˣ}
    (h : Skein.addEnds Λ U V μ ν = Skein.addEnds Λ' U V μ' ν') : Λ = Λ' ∧ μ = μ' ∧ ν = ν' := by
  have hU : ∀ p ∈ U, p ∉ A ∧ p ∉ V := fun p hp =>
    ⟨Set.disjoint_left.1 hUA hp, Set.disjoint_left.1 hUV hp⟩
  have hV : ∀ p ∈ V, p ∉ A ∧ p ∉ U := fun p hp =>
    ⟨Set.disjoint_left.1 hVA hp, Set.disjoint_right.1 hUV hp⟩
  have key : ∀ {Λ₁ Λ₂ : ℤˣ → Set (S × ℝ)} {μ₁ ν₁ μ₂ ν₂ : ℤˣ}, IsWallLabelling A Λ₁ →
      IsWallLabelling A Λ₂ → Skein.addEnds Λ₁ U V μ₁ ν₁ = Skein.addEnds Λ₂ U V μ₂ ν₂ →
      ∀ l, Λ₁ l ⊆ Λ₂ l := by
    intro Λ₁ Λ₂ μ₁ ν₁ μ₂ ν₂ h₁ h₂ h12 l p hp
    have h1 : p ∈ Skein.addEnds Λ₁ U V μ₁ ν₁ l := Or.inl (Or.inl hp)
    rw [h12] at h1
    rcases h1 with (h1 | h1) | h1
    · exact h1
    · exact absurd (h₁.1 l hp) (hU p h1.1).1
    · exact absurd (h₁.1 l hp) (hV p h1.1).1
  refine ⟨funext fun l => Subset.antisymm (key hΛ hΛ' h l) (key hΛ' hΛ h.symm l), ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hU0
    have h1 : p ∈ Skein.addEnds Λ U V μ ν μ := Or.inl (Or.inr ⟨hp, rfl⟩)
    rw [h] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd (hΛ'.1 μ h1) (hU p hp).1
    · exact h1.2.symm
    · exact absurd h1.1 (hU p hp).2
  · obtain ⟨p, hp⟩ := hV0
    have h1 : p ∈ Skein.addEnds Λ U V μ ν ν := Or.inr ⟨hp, rfl⟩
    rw [h] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd (hΛ'.1 ν h1) (hV p hp).1
    · exact absurd h1.1 (hV p hp).2
    · exact h1.2.symm

/-- **Every labelling of `A ∪ U ∪ V` is made of a labelling of `A` and two states**, for a
closed set `A` and nonempty connected sets `U` and `V`: a labelling is constant on a connected
set. -/
theorem IsWallLabelling.exists_eq_addEnds {Λ' : ℤˣ → Set (S × ℝ)}
    (hΛ' : IsWallLabelling (A ∪ U ∪ V) Λ') (hA : IsClosed A) (hU : IsPreconnected U)
    (hV : IsPreconnected V) (hU0 : U.Nonempty) (hV0 : V.Nonempty) :
    ∃ (Λ : ℤˣ → Set (S × ℝ)) (μ ν : ℤˣ), IsWallLabelling A Λ ∧
      Λ' = Skein.addEnds Λ U V μ ν := by
  have hAs : A ⊆ A ∪ U ∪ V := fun p hp => Or.inl (Or.inl hp)
  have hUs : U ⊆ A ∪ U ∪ V := fun p hp => Or.inl (Or.inr hp)
  have hVs : V ⊆ A ∪ U ∪ V := fun p hp => Or.inr hp
  have hconst : ∀ {C : Set (S × ℝ)}, IsPreconnected C → C.Nonempty → C ⊆ A ∪ U ∪ V →
      ∃ l, C ⊆ Λ' l := by
    intro C hC hC0 hCs
    obtain ⟨p, hp⟩ := hC0
    obtain ⟨l, hl, -⟩ := hΛ'.2.1 p (hCs hp)
    exact ⟨l, fun q hq => (hΛ'.mem_iff_of_isPreconnected hC hCs hp hq l).1 hl⟩
  obtain ⟨μ, hμ⟩ := hconst hU hU0 hUs
  obtain ⟨ν, hν⟩ := hconst hV hV0 hVs
  refine ⟨fun l => Λ' l ∩ A, μ, ν, ⟨fun l => inter_subset_right, fun p hp => ?_,
    fun l => (hΛ'.2.2 l).inter hA⟩, funext fun l => Subset.antisymm (fun p hp => ?_) ?_⟩
  · obtain ⟨l, hl, hl'⟩ := hΛ'.2.1 p (hAs hp)
    exact ⟨l, ⟨hl, hp⟩, fun l' h' => hl' l' h'.1⟩
  · rcases hΛ'.1 l hp with (hpA | hpU) | hpV
    · exact Or.inl (Or.inl ⟨hp, hpA⟩)
    · exact Or.inl (Or.inr ⟨hpU, (hΛ'.2.1 p (hUs hpU)).unique (hμ hpU) hp⟩)
    · exact Or.inr ⟨hpV, (hΛ'.2.1 p (hVs hpV)).unique (hν hpV) hp⟩
  · rintro p ((hp | hp) | hp)
    · exact hp.1
    · exact hp.2 ▸ hμ hp.1
    · exact hp.2 ▸ hν hp.1

end Labellings

/-! ### The lifts -/

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}

open IsSplittingHom

/-- The wall ends of a stated tangle transverse to the wall of a cut map form a closed set. -/
theorem IsCutMap.isClosed_wallEnds [T2Space S₁] (hj : IsCutMap j W)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W) : IsClosed (wallEnds W T) := by
  have := hj.t2Space
  obtain ⟨k, x, lo, hi, hW⟩ := (hj.isTangleCut hT).wallEnds_eq
  rw [hW]
  exact isClosed_iUnion_of_finite fun i => isClosed_singleton.prod isClosed_Icc

/-- **Two more wall ends.**  Let `T` and `T'` be stated tangles transverse to the wall, with the
same states, such that the wall ends of `T'` are those of `T` and two more, `U` and `V` (closed,
connected, nonempty, disjoint from each other and from the wall ends of `T`).  Then the lifts of
`T'` are the tangles `Y T₁ μ ν`, one for every lift `T₁` of `T` and every pair of states `μ`, `ν`
of the two new wall ends: the state of `Y T₁ μ ν` is that of `T₁` with the states `μ` and `ν` on
the preimages of `U` and `V`, and a sum over the lifts of `T'` is a sum over the lifts of `T` and
the pairs of states. -/
theorem IsCutMap.exists_lifts_addEnds [T2Space S₁] (hj : IsCutMap j W)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) {U V : Set (S × ℝ)} (hU : IsPreconnected U)
    (hV : IsPreconnected V) (hUc : IsClosed U) (hVc : IsClosed V) (hU0 : U.Nonempty)
    (hV0 : V.Nonempty) (hUV : Disjoint U V) (hUT : Disjoint U (wallEnds W T))
    (hVT : Disjoint V (wallEnds W T)) (he : wallEnds W T' = wallEnds W T ∪ U ∪ V)
    (hst : T.1.2 = T'.1.2) :
    ∃ Y : StatedSurfaceTangle (𝓡∂ 2) S₁ → ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S₁,
      (∀ T₁ ∈ lifts j T, ∀ μ ν, Y T₁ μ ν ∈ lifts j T' ∧
        (Y T₁ μ ν).1.2 = addEnds T₁.1.2 (Prod.map j (id : ℝ → ℝ) ⁻¹' U)
          (Prod.map j (id : ℝ → ℝ) ⁻¹' V) μ ν) ∧
      ∀ {N : Type*} [AddCommMonoid N] (g : StatedSurfaceTangle (𝓡∂ 2) S₁ → N),
        ∑ᶠ T₁' ∈ lifts j T', g T₁' = ∑ᶠ T₁ ∈ lifts j T, ∑ μ : ℤˣ, ∑ ν : ℤˣ, g (Y T₁ μ ν) := by
  -- the states over the wall of a tangle of the cut surface
  set wl : StatedSurfaceTangle (𝓡∂ 2) S₁ → ℤˣ → Set (S × ℝ) := fun T₁ =>
    wallLabels (S₀ := fun _ : Unit => S₁) (fun _ => j) W fun _ => T₁ with hwl
  have hlab : ∀ T₁ ∈ lifts j T, ∀ μ ν : ℤˣ,
      IsWallLabelling (wallEnds W T') (addEnds (wl T₁) U V μ ν) := by
    intro T₁ hT₁ μ ν
    rw [he]
    exact (hj.isWallLabelling_wallLabels hT hT₁).addEnds hUc hVc hUV hUT hVT μ ν
  have hex : ∀ T₁ ∈ lifts j T, ∀ μ ν : ℤˣ, ∃ T₁' ∈ lifts j T',
      wl T₁' = addEnds (wl T₁) U V μ ν := by
    intro T₁ hT₁ μ ν
    obtain ⟨T₁', ⟨h1, h2⟩, -⟩ := hj.existsUnique_mem_lifts hT' (hlab T₁ hT₁ μ ν)
    exact ⟨T₁', h1, h2⟩
  have : Nonempty (StatedSurfaceTangle (𝓡∂ 2) S₁) := ⟨StatedTangle.empty _ _ _⟩
  choose! Y hY using hex
  refine ⟨Y, fun T₁ hT₁ μ ν => ⟨(hY T₁ hT₁ μ ν).1, funext fun l => ?_⟩, ?_⟩
  · have h1 := congrFun (congrArg Prod.snd (hj.eq_preimage_of_mem_lifts hT'
      (hlab T₁ hT₁ μ ν) (hY T₁ hT₁ μ ν).1 (hY T₁ hT₁ μ ν).2)) l
    have h2 := congrFun (congrArg Prod.snd (hj.eq_preimage_of_mem_lifts hT
      (hj.isWallLabelling_wallLabels hT hT₁) hT₁ rfl)) l
    have h1' : ∀ p, p ∈ (Y T₁ μ ν).1.2 l ↔
        Prod.map j id p ∈ addEnds (wl T₁) U V μ ν l ∪ T'.1.2 l := fun p => by
      rw [h1]
      rfl
    have h2' : ∀ p, p ∈ T₁.1.2 l ↔ Prod.map j id p ∈ wl T₁ l ∪ T.1.2 l := fun p => by
      rw [h2]
      rfl
    ext p
    rw [h1']
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl ((h2' p).2 (Or.inl h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl ((h2' p).2 (Or.inr (hst ▸ h))))
    · rintro ((h | h) | h)
      · rcases (h2' p).1 h with h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inr (hst ▸ h)
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
  · -- the lifts of `T'` are the `Y T₁ μ ν`, each once
    set F : StatedSurfaceTangle (𝓡∂ 2) S₁ × ℤˣ × ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S₁ :=
      fun x => Y x.1 x.2.1 x.2.2 with hF
    have hbij : BijOn F (lifts j T ×ˢ (univ : Set (ℤˣ × ℤˣ))) (lifts j T') := by
      refine ⟨fun x hx => (hY x.1 hx.1 _ _).1, fun x hx y hy hxy => ?_, fun T₁' hT₁' => ?_⟩
      · have h1 : addEnds (wl x.1) U V x.2.1 x.2.2 = addEnds (wl y.1) U V y.2.1 y.2.2 := by
          rw [← (hY x.1 hx.1 _ _).2, ← (hY y.1 hy.1 _ _).2]
          exact congrArg wl hxy
        obtain ⟨h2, h3, h4⟩ := (hj.isWallLabelling_wallLabels hT hx.1).eq_of_addEnds_eq
          (hj.isWallLabelling_wallLabels hT hy.1) hU0 hV0 hUV hUT hVT h1
        exact Prod.ext (hj.eq_of_wallLabels_eq hx.1 hy.1 h2) (Prod.ext h3 h4)
      · have hΛ' := hj.isWallLabelling_wallLabels hT' hT₁'
        rw [he] at hΛ'
        obtain ⟨Λ, μ, ν, hΛ, hΛe⟩ := hΛ'.exists_eq_addEnds (hj.isClosed_wallEnds hT) hU hV hU0 hV0
        obtain ⟨T₁, ⟨hT₁, hT₁Λ⟩, -⟩ := hj.existsUnique_mem_lifts hT hΛ
        refine ⟨(T₁, μ, ν), ⟨hT₁, mem_univ _⟩, hj.eq_of_wallLabels_eq (hY T₁ hT₁ μ ν).1 hT₁' ?_⟩
        refine ((hY T₁ hT₁ μ ν).2.trans ?_).trans hΛe.symm
        rw [show wl T₁ = Λ from hT₁Λ]
    intro N _ g
    have hfin : (lifts j T).Finite := finite_lifts j T
    have hprod : ((hfin.prod (finite_univ : (univ : Set (ℤˣ × ℤˣ)).Finite)).toFinset :
        Finset (StatedSurfaceTangle (𝓡∂ 2) S₁ × ℤˣ × ℤˣ)) = hfin.toFinset ×ˢ Finset.univ := by
      ext x
      simp
    rw [← finsum_mem_eq_of_bijOn F hbij (f := fun x => g (F x)) fun _ _ => rfl,
      finsum_mem_eq_finite_toFinset_sum _ (hfin.prod finite_univ),
      finsum_mem_eq_finite_toFinset_sum _ hfin, hprod, Finset.sum_product]
    exact Finset.sum_congr rfl fun T₁ _ => Fintype.sum_prod_type _

end Skein
