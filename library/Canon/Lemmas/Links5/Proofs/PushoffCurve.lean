/-
A level curve that runs beside a set of regions has the arcs of its pushoff.
-/
import Canon.Lemmas.Links5.Proofs.ComplexSpace
import Canon.Lemmas.Links5.Proofs.DrawsPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.RunSign

/-!
# Curves beside a set of regions

The surface parallel to a set of regions of a patterned complex has one point on every edge that
ends on the regions without lying on them. Inside the regions of the complex it runs from one such
edge to the next round the edges on the set. These arcs are the arcs of the pushoff.

## Main definitions

* `Links5.IsNextOff`: the next edge along a rim that does not lie on the set.
* `Links5.markPoint`: the points on edges.

## Main results

* `Links5.markPoint_mem_connectedComponentIn_iff`: the arcs.
* `Links5.RunsBeside.drawsPattern`: the surface draws the pushoff.
-/

open Equiv Set Topology NormalSurfaces
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

namespace Links5

variable {C : PatternedComplex} {S : Finset (Fin C.size)}

/-- The ends of edges where the parallel surface has a point. -/
theorem regionLevel_eq_one {d : Fin C.size} :
    (regionLevel S (d, true) = 1 ↔ IsHeadMark S d) ∧
      (regionLevel S (d, false) = 1 ↔ IsTailMark S d) := by
  constructor <;> simp only [regionLevel, IsHeadMark, IsTailMark] <;> split_ifs <;> simp_all

/-- The flag at a point of the parallel surface on an edge. -/
theorem regionLevel_markSide (h : C.IsPushable S) (z : Point (pushoff h).count) :
    regionLevel S (z.1, !markSide z) = 1 := by
  rcases eq_tailPoint_or_headPoint z with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [markSide_tailPoint]
    exact regionLevel_eq_one.2.2 hd
  · rw [markSide_headPoint]
    exact regionLevel_eq_one.1.2 hd

/-- The next edge along a rim with no region of `S` on its other side. -/
def IsNextOff (S : Finset (Fin C.size)) (d e : Fin C.size) : Prop :=
  ∃ j, (C.next ^ (j + 1)) d = e ∧ C.flip e ∉ S ∧ ∀ i < j, C.flip ((C.next ^ (i + 1)) d) ∈ S

/-- There is only one such edge. -/
theorem IsNextOff.eq {d e e' : Fin C.size} (h : IsNextOff S d e) (h' : IsNextOff S d e') :
    e = e' := by
  obtain ⟨j, rfl, hj, hi⟩ := h
  obtain ⟨j', rfl, hj', hi'⟩ := h'
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exact absurd (hi' j hlt) hj
  · rfl
  · exact absurd (hi j' hlt) hj'

/-- Beside a region of `S` the next such edge is that of the next edge. -/
theorem isNextOff_next {d : Fin C.size} (hd : C.flip (C.next d) ∈ S) :
    IsNextOff S (C.next d) = IsNextOff S d := by
  have hpow : ∀ j, (C.next ^ (j + 1)) (C.next d) = (C.next ^ (j + 1 + 1)) d := fun j => by
    rw [pow_succ (C.next) (j + 1), Perm.mul_apply]
  funext e
  refine propext ⟨?_, ?_⟩
  · rintro ⟨j, rfl, hj, hi⟩
    refine ⟨j + 1, (hpow j).symm, hj, fun i hlt => ?_⟩
    rcases i with _ | i
    · simpa using hd
    · rw [← hpow]
      exact hi i (by omega)
  · rintro ⟨j, rfl, hj, hi⟩
    rcases j with _ | j
    · exact absurd (by simpa using hd) hj
    · exact ⟨j, hpow j, hj, fun i hlt => hpow i ▸ hi (i + 1) (by omega)⟩

/-- Every point is near the tail at the next edge without regions of `S`, or joined to it. -/
theorem exists_tailPoint (h : C.IsPushable S) (z : Point (pushoff h).count) :
    ∃ e, ∃ he : IsTailMark S e, IsNextOff S (if !markSide z then z.1 else C.next⁻¹ z.1) e ∧
      (z = tailPoint he ∨ z = (pushoff h).arc (tailPoint he)) := by
  rcases eq_tailPoint_or_headPoint z with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · refine ⟨d, hd, ?_, .inl rfl⟩
    rw [markSide_tailPoint, if_neg (by decide)]
    exact ⟨0, (pow_one C.next).symm ▸ C.next.apply_symm_apply d, hd.2.1, by simp⟩
  · refine ⟨_, h.isRunMarking.tail_firstReturn hd, ?_, .inr ?_⟩
    · rw [markSide_headPoint, if_pos (by decide)]
      exact ⟨_, rfl, (firstReturn C.next (fun e => C.flip e ∉ S) ⟨d, hd.2.1⟩).2,
        fun i hi => not_not.1 (not_mem_of_le_returnTime (Nat.succ_pos i) hi)⟩
    · exact ((pushoff h).arc_arc _).symm.trans
        (congrArg (pushoff h).arc (h.isRunMarking.markArc_headPoint hd))

variable {X : Type*} {s : Fin 3 → Perm X} {l : X → ℕ}

/-- The points on edges of the surface parallel to a set of regions, where `φ` are the flags at the
ends of the edges. -/
noncomputable def markPoint (s : Fin 3 → Perm X) (φ : Fin C.size × Bool → X) (h : C.IsPushable S)
    (z : Point (pushoff h).count) : FlagSpace s :=
  .point s (φ (z.1, !markSide z)) (sideMiddle 2)

/-- A level curve in the regions of a complex beside a set `S` of regions, where `φ` are the flags
at the ends of edges. It goes from each edge to the next one, and along the edges on `S`. -/
structure RunsBeside (S : Finset (Fin C.size)) (hl : IsLevel s l) (φ : Fin C.size × Bool → X)
    (F : X → Fin C.size → Prop) : Prop where
  /-- It has points where an edge ends on `S`. -/
  level : ∀ x, regionLevel S x = 1 → l (φ x) = 1
  /-- It goes on at the next edge. -/
  next : ∀ d, curveThrough hl (φ (d, true)) = curveThrough hl (φ (C.next d, false))
  /-- It runs along the edges on `S`. -/
  edge : ∀ d, d ∉ S → C.flip d ∈ S →
    curveThrough hl (φ (d, false)) = curveThrough hl (φ (d, true))
  /-- The next edge off `S` is a function of the flags. -/
  apply_eq : ∀ x, F (φ x) = IsNextOff S (if x.2 then x.1 else C.next⁻¹ x.1)
  /-- It is kept along edges on `S`. -/
  zero : ∀ x, l x = 2 → F (s 0 x) = F x
  /-- It is kept at the corners. -/
  one : ∀ x, F (s 1 x) = F x
  /-- It is kept across edges. -/
  two : ∀ x, l x = 1 → F (s 2 x) = F x

variable {hl : IsLevel s l} {φ : Fin C.size × Bool → X} {F : X → Fin C.size → Prop}

/-- The curve runs on to the next edge off `S`. -/
theorem RunsBeside.curveThrough_eq (h : RunsBeside S hl φ F) (hS : C.IsPushable S)
    {d e : Fin C.size} (hd : d ∉ S) (he : IsNextOff S d e) :
    curveThrough hl (φ (d, true)) = curveThrough hl (φ (e, false)) := by
  obtain ⟨j, hj, he', hi⟩ := he
  induction j generalizing d with
  | zero =>
    obtain rfl : C.next d = e := by simpa using hj
    exact h.next d
  | succ j ih =>
    have hd' : C.flip (C.next d) ∈ S := by simpa using hi 0 (by omega)
    have hdS : C.next d ∉ S := fun e => hd ((hS.next_mem d).1 e)
    have hpow : ∀ j, (C.next ^ (j + 1)) (C.next d) = (C.next ^ (j + 1 + 1)) d := fun j => by
      rw [pow_succ (C.next) (j + 1), Perm.mul_apply]
    exact (h.next d).trans ((h.edge _ hdS hd').trans (ih hdS ((hpow j).trans hj) fun i hlt =>
      hpow i ▸ hi (i + 1) (by omega)))

/-- **The arcs of the parallel surface.** Two of its points on edges of a region are joined in the
region exactly when the pushoff joins them. -/
theorem markPoint_mem_connectedComponentIn_iff [Finite X] (h : RunsBeside S hl φ F)
    (hS : C.IsPushable S) {z w : Point (pushoff hS).count} :
    markPoint s φ hS w ∈ connectedComponentIn (levelCurve hl) (markPoint s φ hS z) ↔
      w = z ∨ w = (pushoff hS).arc z := by
  have hlevel : ∀ z : Point (pushoff hS).count, l (φ (z.1, !markSide z)) = 1 := fun z =>
    h.level _ (regionLevel_markSide hS z)
  have hthrough : ∀ z, connectedComponentIn (levelCurve hl) (markPoint s φ hS z) =
      curveThrough hl (φ (z.1, !markSide z)) := fun z =>
    connectedComponentIn_eq (point_mem_connectedComponentIn hl
      (by rw [hlevel]; exact initialSum_sideMiddle.2.1)
      (by rw [hlevel]; exact initialSum_sideMiddle.1))
  have hmem : ∀ z, markPoint s φ hS z ∈
      connectedComponentIn (levelCurve hl) (markPoint s φ hS z) := fun z =>
    have e : initialSum (l (φ (z.1, !markSide z))) (sideMiddle 2) = 1 / 2 := by
      rw [hlevel]
      exact initialSum_sideMiddle.2.1
    point_mem_connectedComponentIn hl e e
  constructor
  · intro hw
    have key := apply_eq_of_mem_connectedComponentIn hl h.zero h.one h.two hw
    rw [h.apply_eq, h.apply_eq] at key
    obtain ⟨e, he, hz, hor⟩ := exists_tailPoint hS z
    obtain ⟨e', he', hw', hor'⟩ := exists_tailPoint hS w
    obtain rfl : e = e' := hz.eq (key ▸ hw')
    rcases hor with rfl | rfl <;> rcases hor' with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr ((pushoff hS).arc_arc _).symm
    · exact .inl rfl
  · rintro (rfl | rfl)
    · exact hmem w
    · suffices e : connectedComponentIn (levelCurve hl) (markPoint s φ hS ((pushoff hS).arc z)) =
          connectedComponentIn (levelCurve hl) (markPoint s φ hS z) from e ▸ hmem _
      rw [hthrough, hthrough]
      have key : ∀ (z : Point (pushoff hS).count) {d} (hd : IsHeadMark S d), z = headPoint hd →
          curveThrough hl (φ (((pushoff hS).arc z).1, !markSide ((pushoff hS).arc z))) =
            curveThrough hl (φ (z.1, !markSide z)) := by
        rintro _ d hd rfl
        have e := congrArg (fun p : Point (markCount (IsTailMark S) (IsHeadMark S)) =>
          curveThrough hl (φ (p.1, !markSide p))) (hS.isRunMarking.markArc_headPoint hd)
        refine e.trans ?_
        rw [markSide_headPoint, markSide_tailPoint]
        exact (h.curveThrough_eq hS hd.1 ⟨_, rfl,
          (firstReturn C.next (fun e => C.flip e ∉ S) ⟨d, hd.2.1⟩).2,
          fun i hi => not_not.1 (not_mem_of_le_returnTime (Nat.succ_pos i) hi)⟩).symm
      rcases eq_tailPoint_or_headPoint z with ⟨d, hd, hz⟩ | ⟨d, hd, hz⟩
      · have e : (pushoff hS).arc z = headPoint (hS.isRunMarking.head_firstReturn hd) := by
          rw [hz]
          exact hS.isRunMarking.markArc_tailPoint hd
        have := key _ _ e
        rw [(pushoff hS).arc_arc] at this
        exact this.symm
      · exact key z hd hz

/-- **The parallel surface draws the pushoff.** It is enough to know its points on edges: one at the
time `τ (d, b)` for each end of an edge on the set. -/
theorem RunsBeside.drawsPattern [Finite X] (h : RunsBeside S hl φ F) (hS : C.IsPushable S)
    {edge : Fin C.size → Ico (0 : ℝ) 1 → FlagSpace s} {τ : Fin C.size × Bool → Ico (0 : ℝ) 1}
    (hτ : ∀ d, τ (d, false) < τ (d, true))
    (hedge : ∀ x, edge x.1 (τ x) = .point s (φ x) (sideMiddle 2))
    (hmem : ∀ d y, edge d y ∈ levelCurve hl → ∃ b, τ (d, b) = y ∧ regionLevel S (d, b) = 1) :
    DrawsPattern edge (levelCurve hl) (pushoff hS) fun z => τ (z.1, !markSide z) where
  lt z w h₁ h₂ := by
    rcases eq_tailPoint_or_headPoint w with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact absurd h₂ (Nat.not_lt_zero _)
    rcases eq_tailPoint_or_headPoint z with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · obtain rfl : e = d := h₁
      refine (congrArg (fun b => τ (e, !b)) (markSide_tailPoint he)).trans_lt (lt_of_lt_of_eq (hτ e)
        (congrArg (fun b => τ (e, !b)) (markSide_headPoint hd)).symm)
    · obtain rfl : e = d := h₁
      exact absurd h₂ (lt_irrefl _)
  mem_iff d y := by
    constructor
    · intro hy
      obtain ⟨b, rfl, hb⟩ := hmem d y hy
      cases b
      · exact ⟨tailPoint (regionLevel_eq_one.2.1 hb), rfl,
          congrArg (fun b => τ (d, !b)) (markSide_tailPoint _)⟩
      · exact ⟨headPoint (regionLevel_eq_one.1.1 hb), rfl,
          congrArg (fun b => τ (d, !b)) (markSide_headPoint _)⟩
    · rintro ⟨z, rfl, rfl⟩
      rw [hedge (z.1, !markSide z)]
      show initialSum (l (φ (z.1, !markSide z))) (sideMiddle 2) = 1 / 2
      rw [h.level _ (regionLevel_markSide hS z)]
      exact initialSum_sideMiddle.2.1
  arc z w := by
    rw [hedge (z.1, !markSide z), hedge (w.1, !markSide w)]
    exact markPoint_mem_connectedComponentIn_iff h hS

end Links5
