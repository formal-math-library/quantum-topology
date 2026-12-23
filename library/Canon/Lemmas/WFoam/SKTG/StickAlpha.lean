import Canon.Lemmas.WFoam.SKTG.StickFoam
import Canon.Lemmas.WFoam.SKTG.UnionShape

/-!
# The stick-on of two images of chord diagrams

Directing the arrows of a stick-on is directing those of the two diagrams, so the wiring
diagrams of the stick-on send the juxtaposition of two images of chord diagrams under `α` to the
image of the stick-on.

## Main results

* `WFoamB.StickShape.stickMap_juxt_orientSum`.
-/

namespace WFoamB

open Diagram ChordRel ArrowFlow ArrowSpace

namespace StickShape

variable {K : Type*} [Field K] {S : StickShape} {A b : Diagram Unit}

/-- **The stick-on of two sums over directions** is the sum over the directions of the
stick-on. -/
theorem stickMap_juxt_orientSum (hA : A.Valid) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) :
    S.stickMap K (ArrowSpace.juxt K true (ArrowSpace.mk K true (Orientation.orientSum K A))
        (ArrowSpace.mk K true (Orientation.orientSum K b))) =
      toOpened K (ArrowSpace.mk K true (Orientation.orientSum K
        ((S.closing (Diagram.juxt A b).vertices).finish (Diagram.juxt A b)))) := by
  have hAT : ∀ T, (A.mapMarks (SKTG.flipMark T)).boundary = S.bdA := fun T =>
    (sameEdges_mapMarks _ A).boundary_eq.trans hAb
  have hbT : ∀ T, (b.mapMarks (SKTG.flipMark T)).boundary = S.bdB := fun T =>
    (sameEdges_mapMarks _ b).boundary_eq.trans hbb
  simp only [Orientation.mk_orientSum, map_sum, LinearMap.sum_apply, Closing.chords_finish,
    show (Diagram.juxt A b).chords = A.chords ++ b.chords from rfl, List.length_append]
  rw [← Finset.sum_product']
  set n := A.chords.length with hn
  refine Finset.sum_nbij' (fun p => p.2 ∪ p.1.image (· + n))
    (fun U => ((Finset.range b.chords.length).filter (fun c => c + n ∈ U), U.filter (· < n)))
    (fun p hp => ?_) (fun U hU => ?_) (fun p hp => ?_) (fun U hU => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2 ⊢
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.1 hx with h | h
    · have := Finset.mem_range.1 (h2 h)
      omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      have := Finset.mem_range.1 (h1 hi)
      omega
  · refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.mem_powerset.2 fun x hx => ?_⟩
    exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2
    obtain ⟨p₁, p₂⟩ := p
    refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_)
    · simp only [Finset.mem_filter, Finset.mem_union, (add_left_injective n).mem_finset_image]
      exact ⟨fun ⟨_, h⟩ => h.resolve_left fun h => by
        have := Finset.mem_range.1 (h2 h)
        omega, fun h => ⟨h1 h, Or.inr h⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨h, hx⟩ => h.resolve_right fun ⟨i, _, hi⟩ => by omega, fun h => ?_⟩
      exact ⟨Or.inl h, Finset.mem_range.1 (h2 h)⟩
  · rw [Finset.mem_powerset] at hU
    refine Finset.ext fun x => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, fun hx => ?_⟩
    · rintro (⟨h, -⟩ | ⟨i, ⟨-, h⟩, rfl⟩) <;> exact h
    · have := Finset.mem_range.1 (hU hx)
      rcases Nat.lt_or_ge x n with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨x - n, ⟨by omega, by rwa [Nat.sub_add_cancel h]⟩, Nat.sub_add_cancel h⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [(S.stickMap_of (Orientation.valid_flip hA _) (hAT _) (Orientation.valid_flip hb _)
      (hbT _)).2, ← Diagram.juxt_flipMark hA (Finset.mem_powerset.1 h2),
        ChordRel.mapMarks_eq_bindMarks,
      Closing.finish_bindMarks,
      ← ChordRel.mapMarks_eq_bindMarks]
    rfl

end StickShape

end WFoamB
