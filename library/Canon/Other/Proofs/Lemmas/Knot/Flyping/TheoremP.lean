import Canon.Other.Proofs.Lemmas.Knot.Flyping.CopySide
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipExcess
import Canon.Other.Proofs.Lemmas.Knot.Flyping.LeafExistence
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedExchange
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedHolePlanar
import Canon.Other.Proofs.Lemmas.Knot.Flyping.StateCode
import Canon.Other.Proofs.Lemmas.Knot.Flyping.UnionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Flyping.ReducedCode
import Canon.Other.Proofs.Lemmas.Knot.FlypeInvariance

/-!
# States of large excess have the code of their frame

A flip of a leaf keeps the excess and, while it is at least the number of black faces less one,
the code up to flypes. It lowers the size plus the number of open crossings, and a state without
curves in the upper sphere consists of all bands, with the code of the frame.

## Main results

* `Canon.Flyping.State.flypeEquiv_code`
-/

namespace Canon.Flyping.State

variable {C : Type} {F : Frame C} [Fintype C] {S : State F}

/-- **States of large excess have the code of their frame.** The code of a state whose excess is
at least the number of black faces less one is flype-related to that of its frame. -/
theorem flypeEquiv_code (hF : F.IsSpherical) (hp : F.code.IsPlanar) (hc : F.code.IsConnected)
    (hr : F.code.IsReduced) (hS : S.IsNonCrossing) (he : (F.numBlack : ℤ) - 1 ≤ S.excess)
    {A : Type} [Fintype A] {G : Frame A} (hG : S.toArcSystem.IsCodeFrame G) :
    G.code.FlypeEquiv F.code := by
  induction h : S.size + Nat.card {c // S.band c = false} using Nat.strong_induction_on
    generalizing S A with | _ n ih => ?_
  subst h
  cases isEmpty_or_nonempty S.TopPoint with
  | inl h0 =>
    obtain ⟨e, he⟩ := hG
    obtain ⟨e', he'⟩ := isCodeFrame_of_isEmpty (S := S)
    exact Relation.EqvGen.symm _ _ (he'.flypeEquiv he hp hc)
  | inr h0 =>
    obtain ⟨T, γ, L, hγ, hL⟩ := S.exists_leaf_region hF hS
    have he' := he.trans (Leaf.excess_le_excess_pushed (L := L) hF hS hL hγ)
    have hS' := L.isNonCrossing_pushed hS
    have hFr := F.isReduced_of_code hp hr
    obtain ⟨A', _, G', hG'⟩ := exists_isCodeFrame hF hFr hS' he'
    obtain ⟨K⟩ := L.exists_copySide hF hS he hL hγ
    have h' := ih _ L.size_pushed_add_lt hS' he' hG' rfl
    have hinv := h'.invariants
    exact (Leaf.flypeEquiv_code_pushed hF hFr hS he hS' he' K (K.isNonCrossing_union hS.1) hG hG'
      (hinv.2.2.2.1.2 hp) (h'.isConnected_iff.2 hc) (hinv.2.2.2.2.1.2 hr)).trans _ _ _ h'

end Canon.Flyping.State
