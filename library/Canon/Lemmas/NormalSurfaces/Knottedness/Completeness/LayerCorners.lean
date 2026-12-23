/-
The corners of a band disc along the chain of the quads over its frontier.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Chain

/-!
# The corners along the chain of a band disc

The quads over the frontier of a band disc are one outer chain, each named by the end of its side
that is crossed downwards. The corner of the upper copy at this end goes on to the other end of
the side of the next quad; after the last quad of an open chain it ends in a lake.

## Main results

* `PatternedComplex.Pattern.IsBallRim.rimCornerSetoid_next`: the corner from one quad to the next.
* `PatternedComplex.Pattern.IsBallRim.eq_of_rimCornerSetoid_last`: the corner at the last quad.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- A quad is left from its name along the segment above the other end. -/
theorem next_along {p : Point P.count} (hp : P.IsFrontier A p) (hd : s p = false) :
    (C.cut P).next (cutEquiv P (.along p)) = cutEquiv P (.seg (P.upperGap s (P.arc p))) := by
  obtain ⟨q, -, -, e₁, -⟩ := h.cutNext_quad hp hd
  rw [cut_next, e₁]

/-- The third dart of a quad after its name is the segment above the end of that name. -/
theorem next_next_next_along {p : Point P.count} (hp : P.IsFrontier A p) (hd : s p = false) :
    (C.cut P).next ((C.cut P).next ((C.cut P).next (cutEquiv P (.along p)))) =
      cutEquiv P (.seg (P.upperGap s p)) := by
  obtain ⟨q, -, -, e₁, e₂, e₃, -⟩ := h.cutNext_quad hp hd
  rw [cut_next, e₁, cut_next, e₂, cut_next, e₃]

/-- Two ends of a corner other than a third are the same. -/
theorem eq_of_rimCornerSetoid {x u w : Point P.count} (hx : P.IsCornerEnd A x)
    (hu : P.IsCornerEnd A u) (hw : P.IsCornerEnd A w) (hxu : P.rimCornerSetoid A x u)
    (hxw : P.rimCornerSetoid A x w) (hux : u ≠ x) (hwx : w ≠ x) : u = w := by
  obtain ⟨y, -, -, -, -, -, honly⟩ := h.exists_cornerMate hx
  rw [(honly u hu hxu).resolve_left hux, (honly w hw hxw).resolve_left hwx]

/-- The two ends of a corner are crossed oppositely. -/
theorem apply_eq_not_of_rimCornerSetoid {x u : Point P.count} (hx : P.IsCornerEnd A x)
    (hu : P.IsCornerEnd A u) (hxu : P.rimCornerSetoid A x u) (hux : u ≠ x) : s u = !s x := by
  obtain ⟨y, -, -, -, hs, -, honly⟩ := h.exists_cornerMate hx
  rwa [(honly u hu hxu).resolve_left hux]

variable {out : List (Fin (C.cut P).size)} {lakes : ℕ}
  (hchain : ((C.cut P).unglue h.isUngluable_rimRegions).IsOuterChain out (decide (lakes = 0)))
  (hout : ∀ o, o ∈ out ↔ ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p))
include hchain hout

omit h hchain in
/-- The names in the chain are frontier ends crossed downwards. -/
theorem frontier_of_getElem? {k : ℕ} {f : Point P.count}
    (hk : out[k]? = some (cutEquiv P (.along f))) : P.IsFrontier A f ∧ s f = false := by
  obtain ⟨p, hp, hd, e⟩ := (hout _).1 (List.mem_of_getElem? hk)
  cases CutDart.along.inj ((cutEquiv P).injective e)
  exact ⟨hp, hd⟩

/-- **The corner at a quad reaches the next quad.** -/
theorem rimCornerSetoid_next {k : ℕ} {f g : Point P.count}
    (hk : out[k]? = some (cutEquiv P (.along f)))
    (hl : out[(k + 1) % (out.length + lakes)]? = some (cutEquiv P (.along g))) :
    P.rimCornerSetoid A f (P.arc g) ∧ P.arc g ≠ f := by
  obtain ⟨hf, hfd⟩ := frontier_of_getElem? hout hk
  obtain ⟨hg, hgd⟩ := frontier_of_getElem? hout hl
  obtain ⟨y, hy, hne, hxy, -, hmate, -⟩ := h.exists_cornerMate (x := f) ⟨hf.1, .inr hf⟩
  suffices e : y = P.arc g from e ▸ ⟨hxy, hne⟩
  refine h.disc.apart _ _ (h.isFrontier_arc hg).isRim hy.1
    (CutDart.seg.inj ((cutEquiv P).injective ?_))
  refine (Eq.trans ?_ hmate)
  rw [← h.next_along hg hgd, ← h.next_next_next_along hf hfd]
  symm
  obtain ⟨hklt, hk'⟩ := List.getElem?_eq_some_iff.1 hk
  by_cases hk1 : k + 1 < out.length
  · rw [Nat.mod_eq_of_lt (by omega)] at hl
    obtain ⟨_, hl'⟩ := List.getElem?_eq_some_iff.1 hl
    have hmem : (cutEquiv P (.along f), cutEquiv P (.along g)) ∈ out.zip out.tail :=
      List.mem_iff_getElem.2
        ⟨k, by simp only [List.length_zip, List.length_tail]; omega, by simp [hk', hl']⟩
    exact (hchain.follows _ hmem).2
  · have hlast : k + 1 = out.length := by omega
    by_cases h0 : lakes = 0
    · simp only [h0, hlast, Nat.add_zero, Nat.mod_self] at hl
      have ha : out.head? = some (cutEquiv P (.along g)) := by rwa [List.head?_eq_getElem?]
      have hz : out.getLast? = some (cutEquiv P (.along f)) := by
        rw [List.getLast?_eq_getElem?, ← hlast]; exact hk
      have hend := hchain.ends _ ha (cutEquiv P (.along f)) hz
      rw [if_pos (decide_eq_true h0)] at hend
      exact hend.2
    · rw [hlast, Nat.mod_eq_of_lt (by omega), List.getElem?_eq_none le_rfl] at hl
      cases hl

/-- **The corner after the last quad of an open chain meets no other frontier end.** -/
theorem eq_of_rimCornerSetoid_last (hG : C.IsGoodStage) {k : ℕ} {f : Point P.count}
    (hk : out[k]? = some (cutEquiv P (.along f)))
    (hl : out.length ≤ (k + 1) % (out.length + lakes)) {w : Point P.count}
    (hw : P.IsFrontier A w) (hfw : P.rimCornerSetoid A f w) : w = f := by
  obtain ⟨hf, hfd⟩ := frontier_of_getElem? hout hk
  obtain ⟨hklt, -⟩ := List.getElem?_eq_some_iff.1 hk
  have hlast : k + 1 = out.length := by
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at hl
    omega
  have h0 : lakes ≠ 0 := fun h0 => by
    simp only [h0, hlast, Nat.add_zero, Nat.mod_self] at hl
    omega
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
    (List.isSome_head?.2 (List.ne_nil_of_mem (List.mem_of_getElem? hk)))
  have hz : out.getLast? = some (cutEquiv P (.along f)) := by
    rw [List.getLast?_eq_getElem?, ← hlast]; exact hk
  have hend := hchain.ends a ha (cutEquiv P (.along f)) hz
  rw [if_neg (by simp [h0])] at hend
  have hm : ((C.cut P).unglue h.isUngluable_rimRegions).mark
      (cutEquiv P (.seg (P.upperGap s f))) = true :=
    h.next_next_next_along hf hfd ▸ hend.2
  have hlake : C.kind (P.flipPoint f).1 = .lake := by
    rcases (h.mark_seg_upperGap hG hf.1).1 hm with hm | ⟨-, hk'⟩ | ⟨-, hk'⟩
    · have := hf.kind_eq
      simp [(hG.marksOnSeams _ hm).1] at this
    · rwa [fst_flipPoint]
    · rw [hf.kind_eq] at hk'
      cases hk'
  by_contra hne
  have := h.eq_of_rimCornerSetoid ⟨hf.1, .inr hf⟩ ⟨(h.disc.flip f).2 hf.1, .inl hlake⟩
    ⟨hw.1, .inr hw⟩ (circleSetoid_left _ _ f) hfw (P.flipPoint_ne f) hne
  rw [this, hw.kind_eq] at hlake
  cases hlake

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
