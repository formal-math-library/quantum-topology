/-
Fillings from their balls.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Filling
import Canon.NormalSurfaces.BallJoins.Proofs.Union

/-!
# Fillings from their balls

A filling is known from its balls: each part is what the ball has in the sphere.  That a part is
connected follows, since a sphere stays connected when finitely many disjoint open discs are taken
out.

## Main results

* `NormalSurfaces.isPreconnected_of_union_iUnion`: taking out the discs.
* `NormalSurfaces.exists_ballFilling_of_blocks`: the filling.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- The sphere of a ball pair matters only within the ball. -/
theorem isBallPair_congr_rim {E : Type*} [NormedAddCommGroup E] {A T T' : Set X}
    (h : IsBallPair E A T) (he : A ∩ T = A ∩ T') : IsBallPair E A T' := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun x => ⟨fun hx => (ha x).1 (he.superset ⟨x.2, hx⟩).2, fun hx => ?_⟩⟩
  exact (he.subset ⟨x.2, (ha x).2 hx⟩).2

/-- A closed set is connected if adding disjoint closed sets, each meeting it in a connected set,
makes a connected set. -/
theorem isPreconnected_of_union_iUnion {ι : Type*} [Finite ι] {A : Set X} {D : ι → Set X}
    (hA : IsClosed A) (hD : ∀ i, IsClosed (D i)) (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hC : ∀ i, IsConnected (D i ∩ A)) (h : IsPreconnected (A ∪ ⋃ i, D i)) : IsPreconnected A := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hA]
  intro u v hu hv huv huv'
  let I : Set ι := {i | D i ∩ A ⊆ u}
  have hI : ∀ i ∉ I, D i ∩ A ⊆ v := fun i hi =>
    ((isPreconnected_iff_subset_of_disjoint_closed.1 (hC i).isPreconnected u v hu hv
      (inter_subset_right.trans huv) (by rw [huv'.inter_eq, inter_empty]))).resolve_left hi
  let u' : Set X := u ∩ A ∪ ⋃ i : {i // i ∈ I}, D i
  let v' : Set X := v ∩ A ∪ ⋃ i : {i // i ∉ I}, D i
  have hu' : IsClosed u' := (hu.inter hA).union (isClosed_iUnion_of_finite fun i => hD i)
  have hv' : IsClosed v' := (hv.inter hA).union (isClosed_iUnion_of_finite fun i => hD i)
  have hcov : (A ∪ ⋃ i, D i) ⊆ u' ∪ v' := by
    rintro x (hx | hx)
    · exact (huv hx).imp (fun h => .inl ⟨h, hx⟩) fun h => .inl ⟨h, hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (em (i ∈ I)).imp (fun h => .inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩))
        fun h => .inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)
  have hdisj : Disjoint u' v' := by
    refine disjoint_left.2 ?_
    rintro x (⟨hx, hxA⟩ | hx) (⟨hx', hxA'⟩ | hx')
    · exact disjoint_left.1 huv' hx hx'
    · obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 huv' hx (hI i hi ⟨hxi, hxA⟩)
    · obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 huv' (hi ⟨hxi, hxA'⟩) hx'
    · obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 hx
      obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (hd fun (e : i = j) => hj (e ▸ hi)) hxi hxj
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h u' v' hu' hv' hcov
    (by rw [hdisj.inter_eq, inter_empty]) with hs | hs
  · refine .inl fun x hx => ?_
    rcases hs (.inl hx) with h' | h'
    · exact h'.1
    · obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 h'
      exact hi ⟨hxi, hx⟩
  · refine .inr fun x hx => ?_
    rcases hs (.inl hx) with h' | h'
    · exact h'.1
    · obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.1 h'
      exact hI i hi ⟨hxi, hx⟩

variable [T2Space X]

/-- **A filling is given by its balls.** -/
theorem exists_ballFilling_of_blocks {ι : Type} [Finite ι] {R : Set X} (hR : IsClosed R)
    {side : Bool → Set X} (colour : ι → Bool) (B : ι → Set X) (hcov : ⋃ i, B i = univ)
    (hsame : ∀ i j, i ≠ j → colour i = colour j → Disjoint (B i) (B j))
    (hball : ∀ i, IsBallPair (EuclideanSpace ℝ (Fin 3)) (B i)
      (B i ∩ R ∪ ⋃ j : {j // j ≠ i}, B i ∩ B j))
    (hcap : ∀ i j, colour i = false → colour j = true →
      Disjoint (B i) (B j) ∨ IsBallPair (EuclideanSpace ℝ (Fin 2)) (B i ∩ B j) R)
    (hside : ∀ b, side b = ⋃ i : {i // colour i = b}, B i ∩ R) :
    ∃ (F : BallFilling R side) (e : ι ≃ F.index),
      ∀ i, F.block (e i) = B i ∧ F.colour (e i) = colour i := by
  classical
  have hr2 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp [← Module.finrank_eq_rank]
  have hr3 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp [← Module.finrank_eq_rank]
  have hcap' : ∀ i j, i ≠ j → (B i ∩ B j).Nonempty →
      IsBallPair (EuclideanSpace ℝ (Fin 2)) (B i ∩ B j) R := fun i j hij hne => by
    have hd := not_disjoint_iff_nonempty_inter.2 hne
    cases hi : colour i <;> cases hj : colour j
    · exact absurd (hsame i j hij (hi.trans hj.symm)) hd
    · exact (hcap i j hi hj).resolve_left hd
    · exact inter_comm (B j) (B i) ▸ (hcap j i hj hi).resolve_left fun h => hd h.symm
    · exact absurd (hsame i j hij (hi.trans hj.symm)) hd
  have hconn : ∀ i, IsConnected (B i ∩ R) := fun i => by
    let κ := {j // j ≠ i ∧ (B i ∩ B j).Nonempty}
    have hsphere := isConnected_rim hr3 (hball i)
    have heq : B i ∩ R ∪ ⋃ j : κ, B i ∩ B j.1 =
        B i ∩ (B i ∩ R ∪ ⋃ j : {j // j ≠ i}, B i ∩ B j) := by
      rw [inter_eq_right.2 (union_subset inter_subset_left
        (iUnion_subset fun j => inter_subset_left))]
      refine congrArg _ (subset_antisymm (iUnion_subset fun j =>
        subset_iUnion_of_subset ⟨j.1, j.2.1⟩ subset_rfl) (iUnion_subset fun j x hx => ?_))
      exact mem_iUnion.2 ⟨⟨j.1, j.2, x, hx⟩, hx⟩
    have hrim : ∀ j : κ, IsConnected (B i ∩ B j.1 ∩ (B i ∩ R)) := fun j => by
      convert isConnected_rim hr2 (hcap' i j.1 (Ne.symm j.2.1) j.2.2) using 1
      ext x
      simp only [mem_inter_iff]
      tauto
    refine ⟨?_, isPreconnected_of_union_iUnion ((hball i).isClosed.inter hR)
      (fun j : κ => (hball i).isClosed.inter (hball j.1).isClosed) (fun j k hjk => ?_) hrim
      (heq ▸ hsphere.isPreconnected)⟩
    · rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j⟩⟩
      · rw [iUnion_of_empty, union_empty] at heq
        exact heq ▸ hsphere.nonempty
      · exact (hrim j).nonempty.mono inter_subset_right
    · have hc : ∀ l : κ, colour i ≠ colour l.1 := fun l hc =>
        not_disjoint_iff_nonempty_inter.2 l.2.2 (hsame i l.1 (Ne.symm l.2.1) hc)
      refine (hsame j.1 k.1 (fun e => hjk (Subtype.ext e)) ?_).mono inter_subset_right
        inter_subset_right
      have hj := hc j
      have hk := hc k
      revert hj hk
      cases colour i <;> cases colour j.1 <;> cases colour k.1 <;> simp
  have hsphere : ∀ i j, B i ∩ R ∩ (B j ∩ R) = B i ∩ B j ∩ R := fun i j => by
    rw [inter_inter_inter_comm, inter_self]
  refine ⟨{
    index := ι
    finite := inferInstance
    colour := colour
    part := fun i => B i ∩ R
    block := B
    isClosed_part := fun i => (hball i).isClosed.inter hR
    isConnected_part := hconn
    disjoint_part := fun i j h hc => (hsame i j h hc).mono inter_subset_left inter_subset_left
    iUnion_part := fun b => (hside b).symm
    block_inter := fun i => rfl
    isBallPair_block := hball
    isBallPair_cap := fun i j hij hne => isBallPair_congr_rim
      (hcap' i j hij (hne.mono (inter_subset_inter inter_subset_left inter_subset_left))) (by
        rw [hsphere, ← inter_assoc, inter_self])
    disjoint_block := fun i j hij hd => by
      by_contra hn
      obtain ⟨x, hx⟩ := (isConnected_rim hr2 (hcap' i j hij
        (not_disjoint_iff_nonempty_inter.1 hn))).nonempty
      exact disjoint_left.1 hd ⟨hx.1.1, hx.2⟩ ⟨hx.1.2, hx.2⟩
    iUnion_block := hcov }, Equiv.refl ι, fun i => ⟨rfl, rfl⟩⟩

end NormalSurfaces
