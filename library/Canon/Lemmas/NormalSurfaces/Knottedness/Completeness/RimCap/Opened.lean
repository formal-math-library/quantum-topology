/-
The cut complex opened over the frontier of a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.UnglueVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Quads
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Frontier

/-!
# The cut complex opened over the frontier of a band disc

The edges of the quads over the frontier of a band disc and of their partners have no cap on the
other side, so with these regions unglued a good stage keeps lakes and caps apart and has regular
vertices.

## Main definitions

* `IsBallRim.opened`: the cut complex with the quads and their partners unglued.

## Main results

* `IsBallRim.hasSeparateCaps_opened`, `IsBallRim.hasRegularVertices_opened`.
* `IsBallRim.vertexSetoid_of_opened`: ungluing only parts vertices.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop} (h : P.IsBallRim s A)
include h

/-- The cut complex with the quads over the frontier and their partners unglued. -/
noncomputable abbrev opened : PatternedComplex :=
  (C.cut P).unglue h.isUngluable_rimRegions

/-- No cap lies across an unglued edge. -/
theorem kind_flip_rimRegions_ne_cap (v : Fin (C.cut P).size) (hv : v ∈ P.rimRegions s A) :
    (C.cut P).kind ((C.cut P).flip v) ≠ .cap := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective v
  rw [cut_flip, cut_kind]
  rcases u with x | q | r
  · intro e
    have hx : P.count x.1 = 0 := by rw [← P.count_flip]; exact P.count_eq_zero_of_cap _ e
    have hpos : ∀ p : Point P.count, 0 < P.count (P.upperGap s p).1 := fun p => by
      cases hp : s p
      · rw [upperGap_of_down hp]; exact Nat.zero_lt_of_lt p.2.2
      · rw [upperGap_of_up hp]; exact Nat.zero_lt_of_lt p.2.2
    have hseg : ∀ g, P.IsRimQuadDart s A (.seg g) → 0 < P.count g.1 := by
      intro g hg
      obtain ⟨a, -, -, b, -, -, e' | e' | e' | e'⟩ := h.exists_quad_cases hg <;> cases e'
      exacts [hpos _, hpos _]
    rcases mem_rimRegions.1 hv with hq | hq
    · exact (hseg x hq).ne' hx
    · rw [cutGlue] at hq
      split_ifs at hq
      · have := hseg _ hq
        rw [P.count_glue] at this
        exact this.ne' hx
      · exact (hseg x hq).ne' hx
  · simp [cutFlip, cutKind]
  · intro e
    have := P.count_eq_zero_of_cap _ e
    have := r.2.2
    omega

/-- The region glued across an edge stays glued. -/
theorem glue_opened {d : Fin (C.cut P).size} (hd : d ∉ P.rimRegions s A) :
    h.opened.glue d = (C.cut P).glue d :=
  (glue_unglue h.isUngluable_rimRegions d).trans (if_neg hd)

/-- The vertices after ungluing are parts of those before. -/
theorem vertexSetoid_of_opened {d e : Fin (C.cut P).size} (hde : h.opened.vertexSetoid d e) :
    (C.cut P).vertexSetoid d e := by
  induction hde with
  | rel a b e =>
    rcases e with rfl | ⟨hk, rfl⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · obtain ⟨hW, hk'⟩ := of_kind_unglue_eq hk
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨hk', ?_⟩)
      show (C.cut P).next (h.opened.glue a) = _
      rw [h.glue_opened hW]
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

variable (hG : C.IsGoodStage)
include hG

/-- **The opened complex keeps lakes and caps apart.** -/
theorem hasSeparateCaps_opened : h.opened.HasSeparateCaps :=
  h.isUngluable_rimRegions.hasSeparateCaps_unglue (hG.steady.cut P)
    (fun _ => (hG.separateCaps.cut hG.steady P).kind_flip_ne_cap) h.kind_flip_rimRegions_ne_cap

/-- **The opened complex has regular vertices.** -/
theorem hasRegularVertices_opened : h.opened.HasRegularVertices :=
  h.isUngluable_rimRegions.hasRegularVertices_unglue (hG.steady.cut P) (hG.capped.cut P)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim
