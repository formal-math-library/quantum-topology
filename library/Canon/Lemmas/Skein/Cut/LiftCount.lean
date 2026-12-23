/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Skein.Cut.Commute

/-!
# The number of lifts of a tangle transverse to the wall of a cut map

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`), and let `T` be a
stated tangle of `S` that is transverse to the wall.  The points of `T` over the wall form
finitely many pairwise disjoint vertical segments, and a lift of `T` along `j` is the choice of a
state on each segment.  So `T` has exactly `2 ^ k` lifts, where `k` is the number of segments.

## Main results

* `Skein.IsCutMap.exists_ncard_lifts_eq`: the wall ends of a stated tangle transverse to the wall
  form `k` pairwise disjoint vertical segments, and the tangle has exactly `2 ^ k` lifts.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S} {T : StatedSurfaceTangle (𝓡∂ 2) S}
  [T2Space S₁]

/-- **The number of lifts.**  Let `j : S₁ → S` cut the surface `S` along the wall `W`, and let
the stated tangle `T` of `S` be transverse to the wall.  Then the points of `T` over the wall
form `k` pairwise disjoint vertical segments, each over a point of the wall, and `T` has exactly
`2 ^ k` lifts along `j`: one for every choice of a state on each segment. -/
theorem IsCutMap.exists_ncard_lifts_eq (hj : IsCutMap j W) (hT : T.IsWallTransverse W) :
    ∃ (k : ℕ) (x : Fin k → S) (lo hi : Fin k → ℝ), (∀ i, x i ∈ W ∧ lo i < hi i) ∧
      wallEnds W T = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i) ∧
      (Pairwise fun i i' =>
        Disjoint ({x i} ×ˢ Icc (lo i) (hi i)) ({x i'} ×ˢ Icc (lo i') (hi i'))) ∧
      (IsSplittingHom.lifts j T).Finite ∧ (IsSplittingHom.lifts j T).ncard = 2 ^ k := by
  have := hj.t2Space
  obtain ⟨n, m, cl, a, σ, hp, hTe, h₁, h₂, -⟩ := id hT
  have hT1 : T.1.1 = bandSystemSet cl a := congrArg Prod.fst hTe
  obtain ⟨n', m', c, A, hA, hset, -, -, -⟩ :=
    exists_isCutBandSystem hj.isClosed_wall hj.disjoint_wall_boundary hp h₁ h₂
  obtain ⟨k, x, lo, hi, hx, hseg, hdis⟩ := hA.exists_wallSegments
  have hW : wallEnds W T = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i) := by
    rw [← hseg, hset, ← hT1]
    rfl
  refine ⟨k, x, lo, hi, hx, hW, hdis, IsSplittingHom.finite_lifts j T, ?_⟩
  -- the base point of a segment, and the segments
  have hbase : ∀ i, ((x i, lo i) : S × ℝ) ∈ ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) :=
    fun i => ⟨rfl, left_mem_Icc.2 (hx i).2.le⟩
  have hsegW : ∀ i, ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) ⊆ wallEnds W T := fun i => by
    rw [hW]
    exact subset_iUnion (fun i => ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ))) i
  have hind : ∀ {i i' : Fin k} {p : S × ℝ}, p ∈ ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) →
      p ∈ ({x i'} ×ˢ Icc (lo i') (hi i') : Set (S × ℝ)) → i = i' := by
    intro i i' p hp hp'
    by_contra hne
    exact Set.disjoint_left.1 (hdis hne) hp hp'
  -- the labelling of a choice of states
  set Λ : (Fin k → ℤˣ) → ℤˣ → Set (S × ℝ) :=
    fun s l => ⋃ i ∈ {i | s i = l}, {x i} ×ˢ Icc (lo i) (hi i) with hΛdef
  have hmemΛ : ∀ (s : Fin k → ℤˣ) (l : ℤˣ) (p : S × ℝ),
      p ∈ Λ s l ↔ ∃ i, s i = l ∧ p ∈ ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) := by
    intro s l p
    simp only [hΛdef, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  have hΛ : ∀ s, IsWallLabelling (wallEnds W T) (Λ s) := by
    intro s
    refine ⟨fun l p hp => ?_, fun p hp => ?_, fun l => ?_⟩
    · obtain ⟨i, -, hi'⟩ := (hmemΛ s l p).1 hp
      exact hsegW i hi'
    · rw [hW] at hp
      obtain ⟨i, hi'⟩ := mem_iUnion.1 hp
      refine ⟨s i, (hmemΛ s _ p).2 ⟨i, rfl, hi'⟩, fun l hl => ?_⟩
      obtain ⟨i', hs, hi''⟩ := (hmemΛ s l p).1 hl
      rw [← hs, hind hi' hi'']
    · exact (Set.toFinite _).isClosed_biUnion fun i _ => isClosed_singleton.prod isClosed_Icc
  -- the lift of a choice of states
  choose L hL hLu using fun s => hj.existsUnique_mem_lifts hT (hΛ s)
  have hinj : Function.Injective L := by
    intro s s' hss
    have hΛs : Λ s = Λ s' := by rw [← (hL s).2, ← (hL s').2, hss]
    funext i
    have h1 : ((x i, lo i) : S × ℝ) ∈ Λ s' (s i) := by
      rw [← hΛs]
      exact (hmemΛ s _ _).2 ⟨i, rfl, hbase i⟩
    obtain ⟨i', hs, hi'⟩ := (hmemΛ s' _ _).1 h1
    rw [← hs, hind (hbase i) hi']
  have hrange : IsSplittingHom.lifts j T = Set.range L := by
    refine Subset.antisymm (fun T₁ hT₁ => ?_) ?_
    · have hM := hj.isWallLabelling_wallLabels hT hT₁
      set M := wallLabels (S₀ := fun _ : Unit => S₁) (fun _ => j) W fun _ => T₁ with hMdef
      choose s hs hsu using fun i => hM.2.1 (x i, lo i) (hsegW i (hbase i))
      refine ⟨s, (hLu s T₁ ⟨hT₁, ?_⟩).symm⟩
      funext l
      ext q
      have hconst : ∀ i, q ∈ ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) →
          (q ∈ M l ↔ ((x i, lo i) : S × ℝ) ∈ M l) := fun i hq =>
        hM.mem_iff_of_isPreconnected (isPreconnected_singleton.prod isPreconnected_Icc)
          (hsegW i) hq (hbase i) l
      constructor
      · intro hq
        have hqW := hM.1 l hq
        rw [hW] at hqW
        obtain ⟨i, hi'⟩ := mem_iUnion.1 hqW
        exact (hmemΛ s l q).2 ⟨i, (hsu i l ((hconst i hi').1 hq)).symm, hi'⟩
      · intro hq
        obtain ⟨i, hsi, hi'⟩ := (hmemΛ s l q).1 hq
        exact (hconst i hi').2 (hsi ▸ hs i)
    · rintro _ ⟨s, rfl⟩
      exact (hL s).1
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]
  congr 1

end Skein
