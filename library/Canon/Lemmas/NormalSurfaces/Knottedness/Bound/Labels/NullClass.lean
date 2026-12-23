/-
No component of the named points is null beside a layer of tops.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.NullPotential

/-!
# Named components beside a layer of tops

A class of named curves of class zero gives the gaps a potential, which rises by the class across
its points, is kept along arcs and edges, and is kept across glued gaps where the labelling has no
defect. It is one number above a face outside which every point has a parallel above in its stack,
and no more than that above every point. The bottoms of stacks with less below them are then
joined only to such bottoms: all of the surface, though outside the face no point has nothing
above it in its stack. So there is no such class.

## Main results

* `PatternedComplex.Pattern.IsLabelling.not_isNull_component`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Function

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- A step up a stack leaves less room above. -/
private theorem roomAbove_lt_of_isStackStep {a b : Point P.count} (hab : P.IsStackStep s a b) :
    P.roomAbove s b < P.roomAbove s a := by
  obtain ⟨d, i⟩ := a
  obtain ⟨e, j⟩ := b
  obtain ⟨hsb, hgap⟩ := hab
  have hi := i.2
  have hj := j.2
  simp only [roomAbove, lowerGap] at hgap ⊢
  cases hsa : s ⟨d, i⟩
  · rw [upperGap_of_down hsa, upperGap_of_up (by simp [hsb, hsa]), gapBefore_eq_iff] at hgap
    obtain ⟨h₁, h₂⟩ := hgap
    simp only [Point.place, Fin.val_succ] at h₁ h₂
    subst h₁
    simp only [hsb, hsa, Bool.false_eq_true, if_false]
    omega
  · rw [upperGap_of_up hsa, upperGap_of_down (by simp [hsb, hsa]), eq_comm,
      gapBefore_eq_iff] at hgap
    obtain ⟨h₁, h₂⟩ := hgap
    simp only [Point.place, Fin.val_succ] at h₁ h₂
    subst h₁
    simp only [hsb, hsa, if_true]
    omega

/-- A glued gap below a point with no step into it has no defect, when there is none at changes
of sign. -/
private theorem labelDefect_lowerGap_eq_zero {ℓ : Point P.count → Bool} (h : P.IsLabelling ℓ)
    (hzero : ∀ p q : Point P.count, C.kind p.1 = .glued → P.gapBefore q = p.place →
      s q ≠ s p → P.labelDefect ℓ p.place = 0)
    {w : Point P.count} (hk : C.kind w.1 = .glued) (hb : ∀ a, ¬ P.IsStackStep s a w) :
    P.labelDefect ℓ (P.lowerGap s w) = 0 := by
  classical
  have hend : ∀ x : Place P.count, C.kind x.1 = .glued → x.2.1 = 0 →
      P.labelDefect ℓ x = 0 := by
    intro x hkx hx
    have h₁ : P.copiesBelow (P.labelWeight ℓ) x = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_filter.1 hi).2
        omega
    have h₂ : P.copiesBelow (P.labelWeight ℓ) (P.glueGap x) =
        P.copiesOn (P.labelWeight ℓ) x.1 := by
      rw [← copiesOn_glue h.matching x.1]
      show ∑ i : Fin (P.count (C.glue x.1)) with i.1 < P.count x.1 - x.2.1, _ = _
      rw [hx, Nat.sub_zero, Finset.filter_true_of_mem fun i _ => by
        exact i.2.trans_eq (P.count_glue x.1)]
      rfl
    simp only [labelDefect, h₁, h₂]
    omega
  obtain ⟨d, i⟩ := w
  rw [lowerGap]
  cases hsw : s ⟨d, i⟩
  · rw [upperGap_of_up (by simp [hsw])]
    by_cases hi : i.1 + 1 < P.count d
    · let r : Point P.count := ⟨d, ⟨i.1 + 1, hi⟩⟩
      have hr : P.gapBefore r = Point.place (⟨d, i⟩ : Point P.count) :=
        Place.ext_val rfl (by simp [r, gapBefore, Point.place])
      refine hzero ⟨d, i⟩ r hk hr fun e => hb r ⟨e.symm, ?_⟩
      rw [upperGap_of_down (e.trans hsw), lowerGap, upperGap_of_up (by simp [hsw])]
      exact hr
    · rw [← labelDefect_glueGap h]
      refine hend _ (by rw [fst_glueGap, C.kind_glue]; exact hk) ?_
      show P.count d - (i.1 + 1) = 0
      omega
  · rw [upperGap_of_down (by simp [hsw])]
    by_cases hi : i.1 = 0
    · exact hend _ hk (by simp [gapBefore, hi])
    · let r : Point P.count := ⟨d, ⟨i.1 - 1, by omega⟩⟩
      have hr : P.gapBefore ⟨d, i⟩ = r.place :=
        Place.ext_val rfl (by simp [r, gapBefore, Point.place]; omega)
      rw [hr]
      refine hzero r ⟨d, i⟩ hk hr fun e => hb r ⟨e, ?_⟩
      rw [upperGap_of_up (e.symm.trans hsw), lowerGap, upperGap_of_down (by simp [hsw])]
      exact hr.symm

/-- A property kept by the arcs, the flips and the gluing holds of all points of a connected
pattern or of none. -/
private theorem forall_of_closed (hconn : P.IsConnected) {W : Point P.count → Prop}
    (harc : ∀ w, W w → W (P.arc w)) (hflip : ∀ w, W w → W (P.flipPoint w))
    (hglue : ∀ w, W w → W (P.gluePoint w)) {w₀ : Point P.count} (h₀ : W w₀) (q : Point P.count) :
    W q := by
  suffices ∀ x y, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) x y → (W x ↔ W y) from
    (this _ _ (hconn w₀ q)).1 h₀
  intro x y hxy
  induction hxy with
  | rel x y e =>
    rcases e with rfl | rfl | rfl
    · exact ⟨harc x, fun e => by simpa only [P.arc_arc] using harc _ e⟩
    · exact ⟨hflip x, fun e => by simpa only [P.flipPoint_flipPoint] using hflip _ e⟩
    · exact ⟨hglue x, fun e => by simpa only [P.gluePoint_gluePoint] using hglue _ e⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A step into the glued copy of a point comes from a step into the point. -/
private theorem isStackStep_gluePoint_of_glued (hs : P.IsCoorientation s) {w a : Point P.count}
    (hk : C.kind w.1 = .glued) (ha : P.IsStackStep s a (P.gluePoint w)) :
    P.IsStackStep s (P.gluePoint a) w := by
  have hka : C.kind a.1 = .glued := by
    rw [← fst_upperGap (s := s) a, ha.2, lowerGap, fst_upperGap, fst_gluePoint, C.kind_glue, hk]
  refine ⟨by rw [hs.glue a hka, ← ha.1, hs.glue w hk, Bool.not_not], ?_⟩
  rw [upperGap_gluePoint hs hka, ha.2, lowerGap, upperGap_gluePoint hs.not hk, P.glueGap_glueGap]
  rfl

/-- A potential constant above a face outside which every point has a parallel above is no more
above any point. -/
private theorem upperGap_le_of_face {ℓ : Point P.count → Bool} {p₀ : Point P.count}
    {V : Place P.count → ℤ} {m : Point P.count → ℤ} {α : ℤ}
    (hα : ∀ a, P.InLabelFace s ℓ p₀ a → V (P.upperGap s a) = α)
    (hA1 : ∀ p, ¬ P.InLabelFace s ℓ p₀ p →
      P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p)
    (hrise : ∀ p, V (P.upperGap s p) = V (P.lowerGap s p) + m p) (hm₀ : ∀ p, 0 ≤ m p)
    (p : Point P.count) : V (P.upperGap s p) ≤ α := by
  induction hn : P.roomAbove s p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hp : P.InLabelFace s ℓ p₀ p
    · exact (hα p hp).le
    obtain ⟨hpar, he⟩ := hA1 p hp
    have := ih _ (hn ▸ (hpar.upperGap_upperMate he).2) _ rfl
    have := congrArg V (hpar.isStackStep he).2
    have := hrise (P.upperMate s p)
    have := hm₀ (P.upperMate s p)
    omega

/-- **No component of the named points is null** beside a face outside which every point has a
parallel above in its stack, when the labelling has no defect at changes of sign. -/
theorem IsLabelling.not_isNull_component {ℓ : Point P.count → Bool} (h : P.IsLabelling ℓ)
    (hN : P.IsNormal) (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hzero : ∀ p q : Point P.count, C.kind p.1 = .glued → P.gapBefore q = p.place →
      s q ≠ s p → P.labelDefect ℓ p.place = 0)
    {p₀ : Point P.count}
    (hA1 : ∀ p, ¬ P.InLabelFace s ℓ p₀ p →
      P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p)
    (hout : ∃ p, ¬ P.InLabelFace s ℓ p₀ p)
    {hA : IsArcSystem P.arc} {hℓ : (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ)}
    (hσ : (Carrier.blow hℓ).IsCoorientation (s ∘ namedPoint hℓ))
    (u₁ : Point (Carrier.blow hℓ).count) :
    ¬ C.IsNull ((part ((Carrier.blow hℓ).isPartition_component u₁)).signedCount
      ((s ∘ namedPoint hℓ) ∘ oldPoint _)) := by
  classical
  intro hnull
  obtain ⟨V, m, hm₀, hm₁, hrise, harcV, hflipV, hglue⟩ := exists_potential hs hσ u₁ hnull
  -- one number above the face
  let α := V (P.upperGap s p₀)
  have hα : ∀ a, P.InLabelFace s ℓ p₀ a → V (P.upperGap s a) = α := fun a ha =>
    h.forall_inLabelFace hA hs (Q := fun q => V (P.upperGap s q) = α)
      (fun q _ e => (harcV s hs q).trans e) (fun q _ e => (hflipV s hs q).trans e)
      (fun q _ h0 e => by
        by_cases hk : C.kind q.1 = .glued
        · rw [upperGap_gluePoint hs hk, hglue _ (by rwa [fst_upperGap]) ?_, e]
          rw [labelFlow, if_pos hk] at h0
          revert h0
          simp only [sideSign]
          cases s q <;> simp
        · rwa [P.gluePoint_eq_self hk]) (Setoid.refl' _ p₀) rfl ha
  -- no more above every point
  have hlow : ∀ {p q}, P.IsStackStep s p q → V (P.lowerGap s q) = V (P.upperGap s p) :=
    fun h => congrArg V h.2.symm
  have hle := upperGap_le_of_face hα hA1 hrise hm₀
  -- a bottom with less below
  let D : Finset (Point P.count) := Finset.univ.filter fun w => V (P.lowerGap s w) < α
  have hD : D.Nonempty := by
    refine ⟨namedPoint hℓ u₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have := hle (namedPoint hℓ u₁)
    have := hrise (namedPoint hℓ u₁)
    omega
  let W : Point P.count → Prop := fun w =>
    (∀ a, ¬ P.IsStackStep s a w) ∧ V (P.lowerGap s w) < α
  obtain ⟨w₀, hw₀, hmax⟩ := D.exists_max_image (P.roomAbove s) hD
  have hw₀' : V (P.lowerGap s w₀) < α := (Finset.mem_filter.1 hw₀).2
  have hW₀ : W w₀ := ⟨fun a ha => by
    by_cases haA : P.InLabelFace s ℓ p₀ a
    · rw [hlow ha, hα a haA] at hw₀'
      omega
    have := hlow ha
    have := hrise a
    have := hm₀ a
    have := hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
    have := roomAbove_lt_of_isStackStep ha
    omega, hw₀'⟩
  -- the bottoms are closed
  have hWflip : ∀ w, W w → W (P.flipPoint w) := fun w ⟨hb, hv⟩ =>
    ⟨fun a ha => hb (P.flipPoint a) ⟨by rw [hs.flip, ← ha.1, hs.flip, Bool.not_not], by
      rw [upperGap_flipPoint hs, ha.2, lowerGap, upperGap_flipPoint hs.not, P.flipGap_flipGap]
      rfl⟩, by
      rw [lowerGap, hflipV _ hs.not]
      exact hv⟩
  have hWarc : ∀ w, W w → W (P.arc w) := fun w ⟨hb, hv⟩ => by
    have hv' : V (P.lowerGap s (P.arc w)) < α := by
      rw [lowerGap, harcV _ hs.not]
      exact hv
    refine ⟨fun a ha => ?_, hv'⟩
    by_cases haA : P.InLabelFace s ℓ p₀ a
    · rw [hlow ha, hα a haA] at hv'
      omega
    obtain ⟨hpar, he⟩ := hA1 a haA
    have hst := hpar.isStackStep he
    have heq : P.upperMate s a = P.arc w := eq_of_upperGap (s := fun q => !s q)
      (hst.2.symm.trans ha.2) (by simp only [hst.1, ha.1])
    refine hb (P.arc a) ?_
    have hpar' := hpar.arc hN hs
    have hmate : P.upperMate s (P.arc a) = w := by
      rw [hpar.upperMate_arc hN hs hpar', heq, P.arc_arc]
    have := hpar'.isStackStep (by
      rw [hmate, hs.arc, ← ha.1, hs.arc, Bool.not_not])
    rwa [hmate] at this
  have hWglue : ∀ w, W w → W (P.gluePoint w) := fun w ⟨hb, hv⟩ => by
    by_cases hk : C.kind w.1 = .glued
    swap
    · rw [P.gluePoint_eq_self hk]
      exact ⟨hb, hv⟩
    refine ⟨fun a ha => hb (P.gluePoint a) (isStackStep_gluePoint_of_glued hs hk ha), ?_⟩
    rw [lowerGap, upperGap_gluePoint hs.not hk,
      hglue _ (by rwa [fst_upperGap]) ?_]
    · exact hv
    exact labelDefect_lowerGap_eq_zero h hzero hk hb
  have hall : ∀ q, W q := forall_of_closed hconn hWarc hWflip hWglue hW₀
  obtain ⟨p, hp⟩ := hout
  obtain ⟨hpar, he⟩ := hA1 p hp
  exact (hall _).1 p (hpar.isStackStep he)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
