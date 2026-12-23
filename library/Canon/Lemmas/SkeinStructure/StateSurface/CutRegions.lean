/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.Separation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Equiv

/-!
# The regions of a simply connected space cut along walls

A wall of a simply connected, locally path connected space `X` is the middle level of an open
embedding of `Y × ℝ` with `Y` simply connected and the middle level closed.  When finitely many
walls have disjoint collars, each region of their complement is simply connected, each wall has
two sides, and two points with the same side of every wall lie in one region.  So the regions and
the walls form a tree.

## Main results

* `SkeinStructure.StateSurface.isSimplyConnected_connectedComponentIn_compl_walls`
* `SkeinStructure.StateSurface.exists_wall_sides`
* `SkeinStructure.StateSurface.mem_connectedComponentIn_of_forall_side_eq`
-/

open Set Topology
open scoped unitInterval

universe u

namespace SkeinStructure.StateSurface

variable {X : Type u} [TopologicalSpace X]

section Half

variable {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] {W : Y × ℝ → X}

/-- The half of a collar over a convex set of levels is simply connected. -/
theorem isSimplyConnected_collar_image (hW : IsEmbedding W) {s : Set ℝ} (hs : Convex ℝ s)
    (hne : s.Nonempty) : IsSimplyConnected (W '' (univ ×ˢ s)) := by
  rw [hW.isSimplyConnected_image]
  have : ContractibleSpace s := hs.contractibleSpace hne
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit s
  exact ((Homeomorph.Set.prod univ s).trans
    ((Homeomorph.Set.univ Y).prodCongr (Homeomorph.refl s))).toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl Y).prodCongr e).trans
        (Homeomorph.prodPUnit Y).toHomotopyEquiv) |>.simplyConnectedSpace

/-- Each side of a collar, over the positive levels for `true` and over the negative ones for
`false`, is simply connected. -/
theorem isSimplyConnected_side_image (hW : IsEmbedding W) (b : Bool) :
    IsSimplyConnected (W '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0))) :=
  match b with
  | true => isSimplyConnected_collar_image hW (convex_Ioi 0) ⟨1, (one_pos : (0 : ℝ) < 1)⟩
  | false => isSimplyConnected_collar_image hW (convex_Iio 0) ⟨-1, (neg_one_lt_zero : (-1 : ℝ) < 0)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y] in
/-- A point of the collar off the middle level lies on one of the two sides. -/
theorem exists_mem_side_image (p : Y × ℝ) (hp : p.2 ≠ 0) :
    ∃ b : Bool, W p ∈ W '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)) := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact ⟨false, p, ⟨trivial, h⟩, rfl⟩
  · exact ⟨true, p, ⟨trivial, h⟩, rfl⟩

end Half

variable {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
  [∀ i, SimplyConnectedSpace (Y i)] {W : ∀ i, Y i × ℝ → X}

omit [∀ i, SimplyConnectedSpace (Y i)] in
/-- A side of a collar misses all the walls. -/
theorem side_image_subset_compl_walls (hW : ∀ i, IsOpenEmbedding (W i))
    (hd : Pairwise fun i j => Disjoint (range (W i)) (range (W j))) (s : Set ι) (i : ι)
    (b : Bool) :
    W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)) ⊆ (⋃ j ∈ s, range fun y => W j (y, 0))ᶜ := by
  rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ h
  simp only [mem_iUnion, mem_range] at h
  obtain ⟨j, -, y, hy⟩ := h
  by_cases hji : j = i
  · subst hji
    have := (hW j).injective hy
    subst this
    cases b <;> simp at hp
  · exact disjoint_left.1 (hd hji) ⟨_, hy⟩ ⟨p, rfl⟩

/-- Each side of a collar lies in the region of any of its points. -/
theorem side_image_subset_connectedComponentIn (hW : ∀ i, IsOpenEmbedding (W i))
    (hd : Pairwise fun i j => Disjoint (range (W i)) (range (W j))) (s : Set ι) (i : ι) (b : Bool)
    {x z : X} (hz : z ∈ W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)))
    (hzx : z ∈ connectedComponentIn (⋃ j ∈ s, range fun y => W j (y, 0))ᶜ x) :
    W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)) ⊆
      connectedComponentIn (⋃ j ∈ s, range fun y => W j (y, 0))ᶜ x := by
  rw [connectedComponentIn_eq hzx]
  exact ((isSimplyConnected_side_image (hW i).isEmbedding b).isPathConnected.isConnected
    ).isPreconnected.subset_connectedComponentIn hz (side_image_subset_compl_walls hW hd s i b)

/-- A loop of a set `R` which stays on the sides of the collars is null-homotopic in `R`, if `R`
contains every side that it meets. -/
theorem homotopic_refl_of_mem_sides (hW : ∀ i, IsOpenEmbedding (W i))
    (hd : Pairwise fun i j => Disjoint (range (W i)) (range (W j))) {R : Set X}
    (hsub : ∀ i b, (W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)) ∩ R).Nonempty →
      W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)) ⊆ R)
    (x : R) (p : Path x x)
    (hp : ∀ t, ∃ i b, (p t : X) ∈ W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0))) :
    p.Homotopic (Path.refl x) := by
  classical
  let S : ι × Bool → Set X := fun k => W k.1 '' (univ ×ˢ cond k.2 (Ioi (0 : ℝ)) (Iio 0))
  have hSopen : ∀ k, IsOpen (S k) := fun k => (hW k.1).isOpenMap _ (isOpen_univ.prod
    (by cases k.2 <;> simp [isOpen_Ioi, isOpen_Iio]))
  have hSd : ∀ k k', k ≠ k' → Disjoint (S k) (S k') := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hne
    by_cases hij : i = j
    · subst hij
      rw [disjoint_left]
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨q', ⟨-, hq'⟩, he⟩
      obtain rfl := (hW i).injective he
      cases b <;> cases c <;> simp_all <;> linarith
    · exact (hd hij).mono (image_subset_range _ _) (image_subset_range _ _)
  obtain ⟨i, b, h0⟩ := hp 0
  have hrange : range (fun t => (p t : X)) ⊆ S (i, b) := by
    refine (isPreconnected_range (continuous_subtype_val.comp p.continuous)
      ).subset_left_of_subset_union (hSopen _)
      (isOpen_biUnion fun k (_ : k ≠ (i, b)) => hSopen k)
      (disjoint_iUnion₂_right.2 fun k hk => hSd _ _ (Ne.symm hk)) ?_ ⟨_, ⟨0, rfl⟩, h0⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨j, c, hjc⟩ := hp t
    by_cases hk : (j, c) = (i, b)
    · exact Or.inl (hk ▸ hjc)
    · exact Or.inr (mem_biUnion hk hjc)
  obtain ⟨-, hloop⟩ := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1
    (isSimplyConnected_side_image (hW i).isEmbedding b)
  obtain ⟨F, hF⟩ := hloop _ (p.map continuous_subtype_val) fun t => hrange ⟨t, rfl⟩
  have hFR : ∀ q, F q ∈ R := fun q => hsub i b ⟨_, h0, (p 0).2⟩ (hF q)
  exact ⟨{
    toFun q := ⟨F q, hFR q⟩
    continuous_toFun := F.continuous.subtype_mk _
    map_zero_left t := Subtype.ext (F.map_zero_left t)
    map_one_left t := Subtype.ext (F.map_one_left t)
    prop' q t ht := Subtype.ext (F.prop' q t ht) }⟩

variable [LocallyPathConnectedSpace X]

omit [∀ i, TopologicalSpace (Y i)] [∀ i, SimplyConnectedSpace (Y i)]
  [LocallyPathConnectedSpace X] in
/-- The union of finitely many closed walls is closed, so its complement is open. -/
theorem isOpen_compl_walls (hcl : ∀ i, IsClosed (range fun y => W i (y, 0))) {s : Set ι}
    (hs : s.Finite) : IsOpen (⋃ j ∈ s, range fun y => W j (y, 0))ᶜ :=
  (hs.isClosed_biUnion fun i _ => hcl i).isOpen_compl

/-- **The regions are simply connected.**  In a simply connected, locally path connected space
every component of the complement of finitely many walls with disjoint collars is simply
connected. -/
theorem isSimplyConnected_connectedComponentIn_compl_walls [SimplyConnectedSpace X] [Finite ι]
    (hW : ∀ i, IsOpenEmbedding (W i))
    (hd : Pairwise fun i j => Disjoint (range (W i)) (range (W j)))
    (hcl : ∀ i, IsClosed (range fun y => W i (y, 0))) {x : X}
    (hx : x ∈ (⋃ j ∈ (univ : Set ι), range fun y => W j (y, 0))ᶜ) :
    IsSimplyConnected
      (connectedComponentIn (⋃ j ∈ (univ : Set ι), range fun y => W j (y, 0))ᶜ x) := by
  set U := (⋃ j ∈ (univ : Set ι), range fun y => W j (y, 0))ᶜ with hU
  have hUo : IsOpen U := isOpen_compl_walls hcl finite_univ
  have hR : IsOpen (connectedComponentIn U x) := hUo.connectedComponentIn
  refine Separation.simplyConnectedSpace_of_union hR
    (B := interior (connectedComponentIn U x)ᶜ ∪ ⋃ i, range (W i))
    (isOpen_interior.union (isOpen_iUnion fun i => (hW i).isOpen_range)) ?_
    (hR.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hx)) ?_
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ connectedComponentIn U x
    · exact Or.inl hz
    refine Or.inr ?_
    by_cases hzU : z ∈ U
    · refine Or.inl (mem_interior.2 ⟨connectedComponentIn U z, fun y hy hyx => hz ?_,
        hUo.connectedComponentIn, mem_connectedComponentIn hzU⟩)
      rw [connectedComponentIn_eq hyx, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hzU
    · simp only [hU, mem_compl_iff, mem_iUnion, mem_range, not_not] at hzU
      obtain ⟨i, -, y, rfl⟩ := hzU
      exact Or.inr (mem_iUnion.2 ⟨i, _, rfl⟩)
  · intro z p hp
    refine homotopic_refl_of_mem_sides hW hd (fun i b ⟨w, hw, hwx⟩ =>
      side_image_subset_connectedComponentIn hW hd univ i b hw hwx) z p fun t => ?_
    rcases hp t with h | h
    · exact absurd (p t).2 (interior_subset (s := (connectedComponentIn U x)ᶜ) h)
    · obtain ⟨i, q, hq⟩ := mem_iUnion.1 h
      obtain ⟨b, hb⟩ := exists_mem_side_image (W := W i) q fun h0 =>
        connectedComponentIn_subset U x (p t).2 (mem_biUnion (mem_univ i) ⟨q.1, by
          rw [← hq, ← h0]⟩)
      exact ⟨i, b, hq ▸ hb⟩

/-- **Every wall has two sides.**  There is a function with values `±1`, constant on the
components of the complement of the wall, which is `1` on the positive side of the collar and
`-1` on the negative side. -/
theorem exists_wall_sides [SimplyConnectedSpace X] (hW : ∀ i, IsOpenEmbedding (W i))
    (hcl : ∀ i, IsClosed (range fun y => W i (y, 0))) (i : ι) :
    ∃ f : X → ℤˣ,
      (∀ x y, y ∈ connectedComponentIn (range fun y => W i (y, 0))ᶜ x → f y = f x) ∧
      ∀ b, ∀ z ∈ W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)), f z = cond b 1 (-1) := by
  have hcont : ContinuousOn (Function.extend (W i) Prod.snd 0) (range (W i)) := by
    rintro _ ⟨q, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← (hW i).continuousAt_iff, Function.extend_comp (hW i).injective]
    exact continuousAt_snd
  obtain ⟨f, hf, hfp, hfn⟩ := Separation.exists_side_function (hcl i) (hW i).isOpen_range
    (range_subset_iff.2 fun y => ⟨_, rfl⟩)
    (isPathConnected_range (hW i).continuous) hcont (by
      rintro _ ⟨q, rfl⟩
      rw [(hW i).injective.extend_apply]
      refine ⟨fun h => ⟨q.1, ?_⟩, ?_⟩
      · rw [← h]
      · rintro ⟨y, hy⟩
        rw [← (hW i).injective hy])
  refine ⟨f, fun x y hy => ?_, fun b z hz => ?_⟩
  · by_cases hx : x ∈ (range fun y => W i (y, 0))ᶜ
    · have hd : DiscreteTopology ℤˣ := inferInstance
      exact (isPreconnected_connectedComponentIn).constant
        (fun w hw => (continuousAt_const.congr
          (Filter.EventuallyEq.symm (hf w (connectedComponentIn_subset _ _ hw)))
          ).continuousWithinAt)
        hy (mem_connectedComponentIn hx)
    · rw [connectedComponentIn_eq_empty hx] at hy
      exact hy.elim
  · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hz
    cases b
    · exact hfn _ ⟨q, rfl⟩ (by rw [(hW i).injective.extend_apply]; exact hq)
    · exact hfp _ ⟨q, rfl⟩ (by rw [(hW i).injective.extend_apply]; exact hq)

/-- When a region off the walls of `s` meets the wall of index `j`, every region off the walls of
`insert j s` inside it contains one of the sides of that wall. -/
theorem exists_side_subset_connectedComponentIn (hW : ∀ i, IsOpenEmbedding (W i))
    (hd : Pairwise fun i j => Disjoint (range (W i)) (range (W j)))
    (hcl : ∀ i, IsClosed (range fun y => W i (y, 0))) {s : Set ι} (hs : s.Finite) (j : ι) {x : X}
    (hx : x ∈ (⋃ k ∈ insert j s, range fun y => W k (y, 0))ᶜ)
    (hmeet : (connectedComponentIn (⋃ k ∈ s, range fun y => W k (y, 0))ᶜ x ∩
      range fun y => W j (y, 0)).Nonempty) :
    ∃ b, W j '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)) ⊆
      connectedComponentIn (⋃ k ∈ insert j s, range fun y => W k (y, 0))ᶜ x := by
  set U := (⋃ k ∈ s, range fun y => W k (y, 0))ᶜ with hU
  set U' := (⋃ k ∈ insert j s, range fun y => W k (y, 0))ᶜ with hU'
  have hU'o : IsOpen U' := isOpen_compl_walls hcl (hs.insert j)
  have hsub : U' ⊆ U := compl_subset_compl.2 (biUnion_subset_biUnion_left (subset_insert j s))
  set C := connectedComponentIn U' x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  obtain ⟨z, hzR, hzD⟩ := hmeet
  have hzC : z ∉ C := fun h => connectedComponentIn_subset _ _ h
    (mem_biUnion (mem_insert j s) hzD)
  obtain ⟨w, ⟨hwR, hwcl⟩, hwC⟩ :
      ∃ w, (w ∈ connectedComponentIn U x ∧ w ∈ closure C) ∧ w ∉ C := by
    by_contra h
    push Not at h
    have hcover : connectedComponentIn U x ⊆ C ∪ (closure C)ᶜ := fun w hw => by
      by_cases hwc : w ∈ closure C
      · exact Or.inl (h w ⟨hw, hwc⟩)
      · exact Or.inr hwc
    exact hzC ((isPreconnected_connectedComponentIn).subset_left_of_subset_union
      hU'o.connectedComponentIn isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcover
      ⟨x, mem_connectedComponentIn (hsub hx), hxC⟩ hzR)
  have hwU' : w ∉ U' := fun h => hwC (by
    obtain ⟨v, hv, hvC⟩ := mem_closure_iff.1 hwcl _ hU'o.connectedComponentIn
      (mem_connectedComponentIn h)
    rw [hC, connectedComponentIn_eq hvC, ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn h)
  have hwU : w ∈ U := connectedComponentIn_subset _ _ hwR
  obtain ⟨y, hy⟩ : w ∈ range fun y => W j (y, 0) := by
    simp only [hU', mem_compl_iff, mem_iUnion, not_not] at hwU'
    obtain ⟨k, hk, hwk⟩ := hwU'
    rcases hk with rfl | hk
    · exact hwk
    · exact absurd (mem_biUnion hk hwk) hwU
  obtain ⟨_, ⟨q, rfl⟩, hvC⟩ := mem_closure_iff.1 hwcl _ (hW j).isOpen_range ⟨(y, 0), hy⟩
  obtain ⟨b, hb⟩ := exists_mem_side_image (W := W j) q fun h0 =>
    connectedComponentIn_subset _ _ hvC (mem_biUnion (mem_insert j s) ⟨q.1, by rw [← h0]⟩)
  exact ⟨b, side_image_subset_connectedComponentIn hW hd _ j b hb hvC⟩

/-- **Regions are told apart by the sides.**  Two points off finitely many walls which lie on the
same side of every wall lie in one region. -/
theorem mem_connectedComponentIn_of_forall_side_eq [PreconnectedSpace X]
    (hW : ∀ i, IsOpenEmbedding (W i))
    (hd : Pairwise fun i j => Disjoint (range (W i)) (range (W j)))
    (hcl : ∀ i, IsClosed (range fun y => W i (y, 0))) {f : ι → X → ℤˣ}
    (hf : ∀ i x y, y ∈ connectedComponentIn (range fun y => W i (y, 0))ᶜ x → f i y = f i x)
    (hside : ∀ i b, ∀ z ∈ W i '' (univ ×ˢ cond b (Ioi (0 : ℝ)) (Iio 0)),
      f i z = cond b 1 (-1))
    {s : Set ι} (hs : s.Finite) {x y : X} (hx : x ∈ (⋃ j ∈ s, range fun y => W j (y, 0))ᶜ)
    (hy : y ∈ (⋃ j ∈ s, range fun y => W j (y, 0))ᶜ) (h : ∀ i ∈ s, f i x = f i y) :
    y ∈ connectedComponentIn (⋃ j ∈ s, range fun y => W j (y, 0))ᶜ x := by
  induction s, hs using Set.Finite.induction_on generalizing x y with
  | empty => simp [connectedComponentIn_univ]
  | @insert j s hj hs ih =>
    have hsub := compl_subset_compl.2 (biUnion_subset_biUnion_left
      (t := fun k => range fun y => W k (y, 0)) (subset_insert j s))
    have hxy := ih (hsub hx) (hsub hy) fun i hi => h i (mem_insert_of_mem j hi)
    rcases (connectedComponentIn (⋃ k ∈ s, range fun y => W k (y, 0))ᶜ x ∩
        range fun y => W j (y, 0)).eq_empty_or_nonempty with he | hne
    · have hsubR : connectedComponentIn (⋃ k ∈ s, range fun y => W k (y, 0))ᶜ x ⊆
          (⋃ k ∈ insert j s, range fun y => W k (y, 0))ᶜ := fun z hz hzm => ?_
      · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hsub hx)) hsubR hxy
      simp only [biUnion_insert, mem_union] at hzm
      rcases hzm with hzj | hzs
      · exact eq_empty_iff_forall_notMem.1 he z ⟨hz, hzj⟩
      · exact connectedComponentIn_subset _ _ hz hzs
    · obtain ⟨b, hb⟩ := exists_side_subset_connectedComponentIn hW hd hcl hs j hx hne
      obtain ⟨c, hc⟩ := exists_side_subset_connectedComponentIn hW hd hcl hs j hy
        (by rwa [← connectedComponentIn_eq hxy])
      have hval : ∀ {z : X} (d : Bool),
          W j '' (univ ×ˢ cond d (Ioi (0 : ℝ)) (Iio 0)) ⊆
            connectedComponentIn (⋃ k ∈ insert j s, range fun y => W k (y, 0))ᶜ z →
          f j z = cond d 1 (-1) := fun {z} d hd' => by
        obtain ⟨v, hv⟩ := (isSimplyConnected_side_image (hW j).isEmbedding d).nonempty
        rw [← hside j d v hv]
        exact (hf j z v (connectedComponentIn_mono z (compl_subset_compl.2
          (subset_biUnion_of_mem (u := fun k => range fun y => W k (y, 0)) (mem_insert j s)))
            (hd' hv))).symm
      have hbc : b = c := by
        have := (hval b hb).symm.trans ((h j (mem_insert j s)).trans (hval c hc))
        cases b <;> cases c <;> simp at this ⊢
      subst hbc
      obtain ⟨v, hv⟩ := (isSimplyConnected_side_image (hW j).isEmbedding b).nonempty
      rw [connectedComponentIn_eq (hb hv), ← connectedComponentIn_eq (hc hv)]
      exact mem_connectedComponentIn hy

end SkeinStructure.StateSurface
