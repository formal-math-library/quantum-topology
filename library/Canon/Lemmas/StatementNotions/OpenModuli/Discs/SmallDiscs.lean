/-
Discs with at most two seams.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FewEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.PieceArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripsDiscs

/-!
# Discs with at most two seams

A surface is glued from strips and discs. If one of the discs has at most two seams, it is the only
disc in its component. So the components with such a disc are the discs with at most two ends and
the annuli.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.eq_or_next_eq`: the seams of a component
  with a disc that has at most two seams.
* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.not_exceptional`: the other components.
-/

open Set Function Topology Manifold ChainFactorization OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The cycle of an element that is fixed by the square of a permutation. -/
theorem eq_or_eq_of_sameCycle {α : Type*} [Finite α] {f : Equiv.Perm α} {x y : α}
    (h : f.SameCycle x y) (hx : f (f x) = x) : y = x ∨ y = f x := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    exacts [.inr rfl, .inl hx]

namespace SurfaceFamily.AreStripsDiscs

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ} {B : SurfaceFamily α γ n}
  {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n} {i j} (hBD : AreStripsDiscs B D)
  (h : IsComposite B D Z i j) (b : ExtendedSimplex n)

include hBD

/-- A disc with at most two seams is the only disc in its component. -/
theorem eq_or_next_eq {s t : Fin γ.numOpen} {z w : halfAnnulus}
    (hs : D.next (D.next (.inl s)) = .inl s)
    (hst : (h.seams b t).toFun w ∈ connectedComponent ((h.seams b s).toFun z)) :
    t = s ∨ D.next (.inl s) = .inl t := by
  have key : ∀ {t u}, (t = s ∨ D.next (.inl s) = .inl t) → D.next (.inl t) = .inl u →
      u = s ∨ D.next (.inl s) = .inl u := by
    rintro t u (rfl | ht) hu
    · exact .inr hu
    · rw [← ht, hs] at hu
      exact .inl (Sum.inl_injective hu).symm
  have h1 := h.reflTransGen_sameCycle (fun x => (hBD.left x).1) hBD.right b hst
  clear hst
  induction h1 with
  | refl => exact .inl rfl
  | @tail t u _ htu ih =>
    have ht : D.next (D.next (.inl t)) = .inl t := by
      rcases ih with rfl | ht
      · exact hs
      · rw [← ht, hs]
    rcases htu with htu | htu
    · rcases eq_or_eq_of_sameCycle htu (hBD.next_next _) with h2 | h2
      · exact Sum.inr_injective h2 ▸ ih
      · exact key ih (hBD.stable _ _ ht h2.symm)
    · rcases eq_or_eq_of_sameCycle htu ht with h2 | h2
      · exact Sum.inl_injective h2 ▸ ih
      · exact key ih h2.symm

/-- If one disc of a component has at least three seams, all have. -/
theorem next_next_ne {s t : Fin γ.numOpen} {z w : halfAnnulus}
    (hs : D.next (D.next (.inl s)) ≠ .inl s)
    (hst : (h.seams b t).toFun w ∈ connectedComponent ((h.seams b s).toFun z)) :
    D.next (D.next (.inl t)) ≠ .inl t := fun ht => by
  rcases hBD.eq_or_next_eq h b ht ((connectedComponent_eq hst).le mem_connectedComponent) with
    rfl | h1
  · exact hs ht
  · exact hs (by rw [← h1, ht])

end SurfaceFamily.AreStripsDiscs

/-- **Components with a disc that has at least three seams** are neither discs with at most two ends
nor annuli. -/
theorem SurfaceFamily.AreStripsDiscs.not_exceptional {L : Type u} {α β γ : OpenClosedBoundary L}
    {B : SurfaceFamily α γ 0} {D : SurfaceFamily γ β 0} {Z : SurfaceFamily α β 0} {i j}
    (hBD : AreStripsDiscs B D) (h : IsComposite B D Z i j) (b : ExtendedSimplex 0)
    (hβ : β.numOpen = 0) {s : Fin γ.numOpen} {z : halfAnnulus}
    (hs : D.next (D.next (.inl s)) ≠ .inl s) :
    ¬ (SimplyConnectedSpace (connectedComponent ((h.seams b s).toFun z)) ∧
        (Z.endsAt ((h.seams b s).toFun z)).ncard ≤ 2 ∨
      Nonempty (connectedComponent ((h.seams b s).toFun z) ≃ₜ Circle × I)) := fun hz => by
  have : LocallyConnectedSpace D.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) D.carrier
  obtain ⟨x, hx, hx2⟩ := h.exists_ncard_endsAt_le_two (fun x => (hBD.left x).2) hBD.next_ne
    hBD.isRight_next b _ hz
  have hx' := connectedComponent_eq hx
  obtain ⟨e, he⟩ : (D.endsAt x).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have h1 := h.isClopen_image_union (b := b) (U := ∅) (V := connectedComponent x) isClopen_empty
      isClopen_connectedComponent fun k z => by
        rw [← show (D.collarStrip b (.inl k)).toFun z = D.incoming k b z from rfl,
          ← mem_endsAt_iff, h0]
        rfl
    rw [image_empty, empty_union] at h1
    have h2 := h1.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩
      (hx'.le mem_connectedComponent)
    exact h0.le ((mem_endsAt_iff (e := .inl s) b z).2 ((h.right.injective b).mem_set_image.1 h2))
  rcases e with t | t
  swap
  · exact (Fin.cast hβ t).elim0
  -- the seams of this disc
  have h1 : D.next (D.next (.inl t)) = .inl t := by
    by_contra h2
    have h3 := next_mem_endsAt he
    refine hx2.not_gt ((two_lt_ncard_iff (toFinite _)).2 ⟨_, _, _, he, h3, next_mem_endsAt h3,
      fun h5 => h2 ?_, Ne.symm h2, fun h5 => h2 ?_⟩)
    · rw [← h5, ← h5]
    · rw [← D.next.injective h5, ← D.next.injective h5]
  have h3 := (h.right.isEmbeddingFamily.isOpenEmbedding b).continuous.mapsTo_connectedComponent x
    ((mem_endsAt_iff b z).1 he)
  exact hBD.next_next_ne h b hs (z := z) (w := z) (hx'.ge h3) h1

end StatementNotions.OpenModuli
