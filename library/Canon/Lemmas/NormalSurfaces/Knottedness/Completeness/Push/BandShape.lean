/-
The vertices at the ends of a band of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# Ends of bands

With steady bridges and capped corners a vertical of a product part ends, seen from the rest, in
a bridge, or at a corner with one glued region, which lies in the frontier. When the frontier is
unglued each corner at such a vertex has just one of these ends, and the vertex has one in all.

## Main definitions

* `PatternedComplex.IsBandEnd`: the ends of verticals seen from outside the product part.

## Main results

* `IsProductSet.kind_flip_frontier_ne_cap`: the frontier meets no cap.
* `IsBandEnd.cases`: the two shapes of an end.
* `IsBandEnd.exists_corner`, `IsBandEnd.endSetoid_of_vertexSetoid`: one end at a vertex.
* `IsBandEnd.mark_end`: an old mark at such a vertex goes on to the end.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

variable (C V) in
/-- An end of an edge outside the product part at which a vertical ends. -/
def IsBandEnd (d : Fin C.size) : Prop :=
  d ∉ C.productDarts V ∧ ∃ v ∈ V, C.endSetoid d v

/-- Bridges end with bridges. -/
theorem HasSteadyBridges.isBridge_iff_of_endSetoid (hs : C.HasSteadyBridges) {d e : Fin C.size}
    (h : C.endSetoid d e) : C.IsBridge d ↔ C.IsBridge e := by
  refine Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker C.IsBridge) ?_ h)
  rintro a _ ⟨hk, rfl⟩
  refine propext ⟨fun hb => SteadyLinks.isBridge_flip_glue hs hb, fun hb => ⟨hk, ?_⟩⟩
  rw [← hs a hk]
  exact hb.1

/-- An end that is no bridge has two darts at most. -/
theorem HasSteadyBridges.eq_of_endSetoid (hs : C.HasSteadyBridges) {d e : Fin C.size}
    (hd : ¬ C.IsBridge d) (h : C.endSetoid d e) :
    e = d ∨ (C.kind d = .glued ∧ e = C.flip (C.glue d)) ∨
      (C.kind (C.flip d) = .glued ∧ e = C.glue (C.flip d)) := by
  let S : Fin C.size → Prop := fun x => x = d ∨ (C.kind d = .glued ∧ x = C.flip (C.glue d)) ∨
    (C.kind (C.flip d) = .glued ∧ x = C.glue (C.flip d))
  suffices key : ∀ x, C.kind x = .glued → (S x ↔ S (C.flip (C.glue x))) from
    Iff.mp (Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker S)
      (by rintro x _ ⟨hk, rfl⟩; exact propext (key x hk)) h)) (Or.inl rfl)
  intro x hx
  constructor
  · rintro (rfl | ⟨hk, rfl⟩ | ⟨-, rfl⟩)
    · exact Or.inr (Or.inl ⟨hx, rfl⟩)
    · exact absurd ⟨hk, (hs d hk).symm.trans hx⟩ hd
    · exact Or.inl (by rw [C.glue_glue, C.flip_flip])
  · rintro (e' | ⟨-, e'⟩ | ⟨hk, e'⟩)
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [← e', C.flip_flip, C.kind_glue, hx]
      · rw [← e', C.flip_flip, C.glue_glue]
    · exact Or.inl (C.glue.injective (C.flip.injective e'))
    · exfalso
      have h' : C.kind (C.flip (C.glue (C.flip d))) = .glued := by
        rw [← e', C.flip_flip, C.kind_glue, hx]
      rw [hs _ hk, C.flip_flip] at h'
      exact hd ⟨h', hk⟩

variable {W : Finset (Fin C.size)}

namespace IsProductSet

variable (hV : C.IsProductSet V)
include hV

/-- The third dart at the tail of a vertical is at an end. -/
theorem kind_rot_rot {v : Fin C.size} (hv : v ∈ V) : C.kind (C.rot (C.rot v)) = .lake := by
  rw [kind_rot, ← next_flip, hV.kind_end _ (hV.flip_mem v hv)]

/-- The frontier meets no cap, when the verticals are no caps. -/
theorem kind_flip_frontier_ne_cap (hs : C.HasSteadyBridges) (hne : ∀ v ∈ V, C.kind v ≠ .cap)
    (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
      ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    {d : Fin C.size} (hd : d ∈ W) : C.kind (C.flip d) ≠ .cap := by
  have hP : ∀ x ∈ C.productDarts V, C.kind x ≠ .cap := fun x hx => by
    simp only [productDarts, mem_union, mem_image] at hx
    rcases hx with (hx | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · exact hne x hx
    · rw [kind_rot]
      exact hne _ (hV.flip_mem v hv)
    · rw [hV.kind_rot_rot hv]
      decide
  obtain ⟨hk, hiff⟩ := (hspec d).1 hd
  by_cases h : d ∈ C.productDarts V
  · exact hP _ ((hV.flip_mem_productDarts_iff d).2 h)
  · rw [← hs d hk]
    refine hP _ ((hV.flip_mem_productDarts_iff _).2 ?_)
    by_contra hg
    exact hiff (iff_of_false h hg)

end IsProductSet

namespace IsBandEnd

variable (hV : C.IsProductSet V) (hW : C.IsUngluable W)
  (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
    ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
  (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped)

/-- The ends of one end of the unglued complex are ends of bands together. -/
theorem iff_of_endSetoid (hV : C.IsProductSet V)
    (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
      ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    {d e : Fin C.size} (h : (C.unglue hW).endSetoid d e) :
    (C.IsBandEnd V d ↔ C.IsBandEnd V e) ∧ C.endSetoid d e := by
  suffices h' : (d ∈ C.productDarts V ↔ e ∈ C.productDarts V) ∧ C.endSetoid d e by
    refine ⟨and_congr (not_congr h'.1) (exists_congr fun v => and_congr_right fun _ => ?_), h'.2⟩
    exact ⟨fun g => Setoid.trans' _ (Setoid.symm' _ h'.2) g, fun g => Setoid.trans' _ h'.2 g⟩
  induction h with
  | rel a b hab =>
    obtain ⟨(hk : C.unglueKind W a = .glued), rfl⟩ := hab
    have haW : a ∉ W := fun h => by simp [unglueKind, h] at hk
    have hka : C.kind a = .glued := by simpa [unglueKind, haW] using hk
    rw [show (C.unglue hW).flip ((C.unglue hW).glue a) = C.flip (C.glue a) by
      rw [glue_unglue, if_neg haW]; rfl]
    refine ⟨?_, Relation.EqvGen.rel _ _ ⟨hka, rfl⟩⟩
    rw [hV.flip_mem_productDarts_iff]
    exact not_not.1 fun hne => haW ((hspec a).2 ⟨hka, hne⟩)
  | refl a => exact ⟨Iff.rfl, Setoid.refl' _ _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, Setoid.symm' _ ih.2⟩
  | trans a b c _ _ ih ih' => exact ⟨ih.1.trans ih'.1, Setoid.trans' _ ih.2 ih'.2⟩

variable {d : Fin C.size} (hd : C.IsBandEnd V d)
include hV hW hspec hs hd

/-- **An end that is no bridge is at a corner with one glued region, of the frontier.** -/
theorem cases (hb : ¬ C.IsBridge d) :
    (C.kind d = .glued ∧ d ∈ W ∧ C.kind (C.rot d) ≠ .glued ∧
        C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.flip (C.glue d) ∈ V) ∨
      (C.kind d ≠ .glued ∧ C.rot d ∈ W ∧ C.kind (C.rot (C.rot d)) ≠ .glued ∧
        C.glue (C.flip d) ∈ V) := by
  obtain ⟨hdP, v, hv, hdv⟩ := hd
  have hvP : v ∈ C.productDarts V := mem_union_left _ (mem_union_left _ hv)
  rcases hs.eq_of_endSetoid hb hdv with rfl | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · exact absurd hvP hdP
  · have hdW : d ∈ W := (hspec d).2
      ⟨hk, fun h => hdP (h.2 ((hV.flip_mem_productDarts_iff _).1 hvP))⟩
    have hr : C.kind (C.rot d) ≠ .glued := by
      rw [kind_rot]
      exact fun h => hb ⟨hk, h⟩
    refine Or.inl ⟨hk, hdW, hr, ?_, hv⟩
    rw [← hs.kind_rot_next_glue hk, next_apply, hV.kind_rot_rot hv]
    decide
  · have hfP : C.flip d ∉ C.productDarts V := fun h => hdP ((hV.flip_mem_productDarts_iff d).1 h)
    have hfW : C.flip d ∈ W := (hspec _).2 ⟨hk, fun h => hfP (h.2 hvP)⟩
    refine Or.inr ⟨fun h => hb ⟨h, hk⟩, (hW.flip_mem_iff_rot_mem d).1 hfW, ?_, hv⟩
    have e : C.next (C.glue (C.rot d)) = C.glue (C.flip d) := by
      rw [← C.next_flip d]
      exact C.next_glue_next _ hk
    rw [← hs.kind_rot_rot_next_glue (d := C.rot d) ((kind_rot d).trans hk), e,
      hV.kind_rot_rot hv]
    decide

/-- The corner of an end that is no bridge is free after ungluing. -/
theorem unglueKind_ne_of_sameCycle (hb : ¬ C.IsBridge d) {x : Fin C.size}
    (hx : C.rot.SameCycle d x) : C.unglueKind W x ≠ .glued := by
  have free : ∀ y, (y ∈ W ∨ C.kind y ≠ .glued) → C.unglueKind W y ≠ .glued := fun y hy => by
    by_cases h : y ∈ W
    · simp [unglueKind, h]
    · simpa [unglueKind, h] using hy.resolve_left h
  refine free x ?_
  rcases IsBandEnd.cases hV hW hspec hs hd hb with ⟨-, h₁, h₂, h₃, -⟩ | ⟨h₁, h₂, h₃, -⟩ <;>
    rcases sameCycle_rot_iff.1 hx with rfl | rfl | rfl
  exacts [.inl h₁, .inr h₂, .inr h₃, .inr h₁, .inl h₂, .inr h₃]

include hc

/-- The third dart at the corner of an end is free after ungluing. -/
theorem unglueKind_rot_rot_ne : C.unglueKind W (C.rot (C.rot d)) ≠ .glued := by
  by_cases hb : C.IsBridge d
  · have h := (SteadyLinks.kinds_of_isBridge hc hb).2
    simpa [unglueKind, hW.not_mem h] using h
  · exact IsBandEnd.unglueKind_ne_of_sameCycle hV hW hspec hs hd hb
      (sameCycle_rot_iff.2 (.inr (.inr rfl)))

/-- **A corner has one end at most.** -/
theorem not_isBandEnd_rot : ¬ C.IsBandEnd V (C.rot d) := fun he => by
  by_cases hb : C.IsBridge d
  · obtain ⟨hr, hrr⟩ := SteadyLinks.kinds_of_isBridge hc hb
    by_cases hb' : C.IsBridge (C.rot d)
    · exact hrr ((kind_rot _).trans hb'.2)
    · rcases IsBandEnd.cases hV hW hspec hs he hb' with ⟨-, -, -, h₃, -⟩ | ⟨h₁, -⟩
      · rw [C.rot_rot_rot] at h₃
        exact h₃ hb.1
      · exact h₁ hr
  · by_cases hb' : C.IsBridge (C.rot d)
    · rcases IsBandEnd.cases hV hW hspec hs hd hb with ⟨-, -, h₂, -⟩ | ⟨-, -, h₃, -⟩
      · exact h₂ hb'.1
      · exact h₃ ((kind_rot _).trans hb'.2)
    · rcases IsBandEnd.cases hV hW hspec hs hd hb with ⟨-, -, h₂, h₃, -⟩ | ⟨-, h₂, h₃, hv⟩ <;>
        rcases IsBandEnd.cases hV hW hspec hs he hb' with ⟨g₁, -, -, -, hr⟩ | ⟨g₁, g₂, -⟩
      · exact h₂ g₁
      · exact h₃ (hW.kind _ g₂)
      · have hk : C.kind (C.flip d) = .glued := (kind_rot d).symm.trans g₁
        have e : C.next (C.glue (C.rot d)) = C.glue (C.flip d) := by
          rw [← C.next_flip d]
          exact C.next_glue_next _ hk
        have := hV.next_not_mem _ (hV.flip_mem _ hr)
        rw [C.flip_flip, e] at this
        exact this hv
      · exact g₁ (hW.kind _ h₂)

/-- **Every corner at the vertex of an end has one of the same end.** -/
theorem exists_corner {x : Fin C.size} (hx : (C.unglue hW).vertexSetoid d x) :
    ∃ a : Fin C.size, C.rot.SameCycle x a ∧ C.IsBandEnd V a ∧
      (C.unglue hW).endSetoid d a := by
  by_cases hb : C.IsBridge d
  swap
  · refine ⟨d, ?_, hd, Setoid.refl' _ _⟩
    let S : Fin C.size → Prop := fun y => C.rot.SameCycle d y
    have key : ∀ u, S u → C.unglueKind W u ≠ .glued := fun u hu =>
      IsBandEnd.unglueKind_ne_of_sameCycle hV hW hspec hs hd hb hu
    suffices h' : (C.unglue hW).vertexSetoid ≤ Setoid.ker S from
      ((show S d = S x from h' hx).mp (Perm.SameCycle.refl _ _)).symm
    refine Setoid.eqvGen_le fun u v huv => ?_
    rcases huv with rfl | ⟨hu, rfl⟩
    · exact propext Perm.sameCycle_apply_right.symm
    · exact propext (iff_of_false (fun h => key u h hu)
        fun h => key _ h (kind_next_glue hu))
  let S : Fin C.size → Prop := fun y =>
    ∃ a : Fin C.size, C.rot.SameCycle y a ∧ C.IsBridge a ∧ (C.unglue hW).endSetoid d a
  have step : ∀ u, u ∉ W → C.kind u = .glued → S u → S (C.next (C.glue u)) := by
    intro u huW hu ⟨a, hua, hab, hda⟩
    have hg : (C.unglue hW).glue u = C.glue u := (glue_unglue hW u).trans (if_neg huW)
    obtain ⟨-, hrr⟩ := SteadyLinks.kinds_of_isBridge hc hab
    rcases sameCycle_rot_iff.1 hua.symm with h | rfl | rfl
    · subst h
      refine ⟨C.flip (C.glue u), (sameCycle_rot_iff.2 (.inr (.inl (C.next_apply _)))).symm,
        SteadyLinks.isBridge_flip_glue hs hab, Setoid.trans' _ hda (Relation.EqvGen.rel _ _
          ⟨(kind_unglue_of_not_mem hW huW).trans hu, ?_⟩)⟩
      change C.flip (C.glue u) = C.flip ((C.unglue hW).glue u)
      rw [hg]
    · have hy : C.next (C.glue (C.rot a)) ∉ W := by
        rwa [hW.next_mem_iff, hW.glue_mem_iff]
      have hk := kind_next_glue hu
      have e := flip_glue_next_glue hu
      rw [rot_inv_apply, C.rot_rot_rot] at e
      refine ⟨_, Perm.SameCycle.refl _ _, ⟨hk, ?_⟩, Setoid.trans' _ hda (Setoid.symm' _
        (Relation.EqvGen.rel _ _ ⟨(kind_unglue_of_not_mem hW hy).trans hk, ?_⟩))⟩
      · rw [← kind_rot, hs.kind_rot_next_glue hu, C.rot_rot_rot]
        exact hab.1
      · change a = C.flip ((C.unglue hW).glue (C.next (C.glue (C.rot a))))
        rw [glue_unglue, if_neg hy]
        exact e.symm
    · exact absurd hu hrr
  suffices h' : S x by
    obtain ⟨a, hxa, -, hda⟩ := h'
    exact ⟨a, hxa, (IsBandEnd.iff_of_endSetoid hW hV hspec hda).1.1 hd, hda⟩
  suffices h' : (C.unglue hW).vertexSetoid ≤ Setoid.ker S from
    (show S d = S x from h' hx).mp ⟨d, Perm.SameCycle.refl _ _, hb, Setoid.refl' _ _⟩
  refine Setoid.eqvGen_le fun (u : Fin C.size) v huv => ?_
  rcases huv with rfl | ⟨(hu : C.unglueKind W u = .glued), rfl⟩
  · refine propext ⟨fun ⟨a, ha, h⟩ => ⟨a, ?_, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ?_, h⟩⟩
    · exact Perm.sameCycle_apply_left.2 ha
    · exact Perm.sameCycle_apply_left.1 ha
  · have huW : u ∉ W := fun h => by simp [unglueKind, h] at hu
    have hk : C.kind u = .glued := by simpa [unglueKind, huW] using hu
    rw [show (C.unglue hW).next ((C.unglue hW).glue u) = C.next (C.glue u) by
      rw [glue_unglue, if_neg huW]; rfl]
    refine propext ⟨step u huW hk, fun h => ?_⟩
    have := step _ (by rwa [hW.next_mem_iff, hW.glue_mem_iff]) (kind_next_glue hk) h
    rwa [next_glue_next_glue hk] at this

/-- **A vertex has one end at most.** -/
theorem endSetoid_of_vertexSetoid {e : Fin C.size} (he : C.IsBandEnd V e)
    (h : (C.unglue hW).vertexSetoid d e) : (C.unglue hW).endSetoid d e := by
  obtain ⟨a, hea, ha, hda⟩ := IsBandEnd.exists_corner hV hW hspec hs hc hd h
  rcases sameCycle_rot_iff.1 hea with rfl | rfl | rfl
  · exact hda
  · exact absurd ha (IsBandEnd.not_isBandEnd_rot hV hW hspec hs hc he)
  · refine absurd ?_ (IsBandEnd.not_isBandEnd_rot hV hW hspec hs hc ha)
    rwa [C.rot_rot_rot]

/-- **An old mark at the vertex of an end goes on to the end, which is its corner's.** -/
theorem mark_end {x : Fin C.size} (hm : C.mark x = true) (hkx : C.kind x = .lake)
    (hkf : C.kind (C.flip x) = .lake) (hne : ¬ C.IsBandEnd V x)
    (hx : (C.unglue hW).vertexSetoid d x) :
    (C.unglue hW).mark d = true ∧ (C.unglue hW).kind d = .lake ∧
      x = if C.kind d = .glued then C.rot d else C.rot (C.rot d) := by
  have hkr : C.kind (C.rot x) = .lake := (kind_rot x).trans hkf
  obtain ⟨a, hxa, ha, hda⟩ := IsBandEnd.exists_corner hV hW hspec hs hc hd hx
  have hnb : ¬ C.IsBridge d := fun hb => by
    have hab := (hs.isBridge_iff_of_endSetoid
      (IsBandEnd.iff_of_endSetoid hW hV hspec hda).2).1 hb
    rcases sameCycle_rot_iff.1 hxa with rfl | rfl | rfl
    · simp [hab.1] at hkx
    · simp [hab.1] at hkr
    · have := (SteadyLinks.kinds_of_isBridge hc hab).1
      rw [C.rot_rot_rot, hkx] at this
      exact RegionKind.noConfusion this
  have had : a = d := by
    refine Iff.mp (Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker fun y => y = d) ?_ hda)) rfl
    rintro (y : Fin C.size) _ ⟨(hk : C.unglueKind W y = .glued), rfl⟩
    refine propext (iff_of_false (fun e => ?_) fun e => ?_)
    · exact IsBandEnd.unglueKind_ne_of_sameCycle hV hW hspec hs hd hnb (Perm.SameCycle.refl _ _)
        (e ▸ hk)
    · have hyW : y ∉ W := fun h => by simp [unglueKind, h] at hk
      have hky : C.kind y = .glued := by simpa [unglueKind, hyW] using hk
      change C.flip ((C.unglue hW).glue y) = d at e
      rw [glue_unglue, if_neg hyW] at e
      rcases IsBandEnd.cases hV hW hspec hs hd hnb with ⟨g₁, g₂, -⟩ | ⟨-, g₂, -⟩
      · exact hnb ⟨g₁, by rw [← e, C.flip_flip, C.kind_glue, hky]⟩
      · rw [← hW.flip_mem_iff_rot_mem, ← e, C.flip_flip, hW.glue_mem_iff] at g₂
        exact hyW g₂
  rw [had] at hxa
  have hcyc := sameCycle_rot_iff.1 hxa.symm
  rcases IsBandEnd.cases hV hW hspec hs hd hnb with ⟨g₁, g₂, g₃, -, -⟩ | ⟨g₁, g₂, g₃, -⟩
  · refine ⟨(mark_unglue hW d).2 ((hW.isUnglueMarked_iff hs).2 (.inr (.inl ⟨g₂, ?_⟩))),
      kind_unglue_of_mem hW g₂, ?_⟩
    · refine kind_eq_lake_of_ne (by rwa [← kind_rot]) ?_
      rcases hcyc with e | e | e
      · exact absurd (e ▸ hd) hne
      · rw [← kind_rot, ← e, hkx]
        decide
      · rw [e, C.rot_rot_rot, g₁] at hkr
        exact RegionKind.noConfusion hkr
    · rw [if_pos g₁]
      rcases hcyc with e | e | e
      · exact absurd (e ▸ hd) hne
      · exact e
      · rw [e, C.rot_rot_rot, g₁] at hkr
        exact RegionKind.noConfusion hkr
  · have hxe : x = C.rot (C.rot d) := by
      rcases hcyc with e | e | e
      · exact absurd (e ▸ hd) hne
      · rw [e, hW.kind _ g₂] at hkx
        exact RegionKind.noConfusion hkx
      · exact e
    have hkd : C.kind d = .lake := by
      rw [hxe, C.rot_rot_rot] at hkr
      exact hkr
    exact ⟨(mark_unglue hW d).2 ((hW.isUnglueMarked_iff hs).2
        (.inr (.inr ⟨(hW.flip_mem_iff_rot_mem d).2 g₂, hkd⟩))),
      (kind_unglue_of_not_mem hW (hW.not_mem g₁)).trans hkd, by rw [if_neg g₁]; exact hxe⟩

end IsBandEnd

end NormalSurfaces.Knottedness.PatternedComplex
