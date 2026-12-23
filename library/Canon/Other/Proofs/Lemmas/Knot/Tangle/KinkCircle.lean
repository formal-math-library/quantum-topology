import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosedJuxtaposition

/-!
# A kinked circle drawn above a sliced diagram

A minimum, a crossing and a maximum above a closed sliced diagram add a circle with one kink, so
the code is the split union of that of the diagram and the curl of the sign of the crossing.

## Main definitions

* `Canon.SlicedTangle.kinkCircle`

## Main results

* `Canon.SlicedTangle.linkDiagram_comp_kinkCircle_isIso`
-/

namespace Canon.SlicedTangle

open PartialCode

/-- A circle with one kink, positive when `pos` holds. -/
def kinkCircle (pos : Bool) : SlicedTangle Unit (NoCoupon Unit) [] [] :=
  ⟨[⟨[], .cup ((), true), []⟩, ⟨[], .crossing ((), true) ((), false) (!pos), []⟩,
    ⟨[], .cap ((), false), []⟩], rfl, rfl, rfl, rfl⟩

private theorem addWord_kinkCircle (pos : Bool) (p : PartialCode ([] : List (TangleEnd Unit)) []) :
    let q := addWord (kinkCircle pos).slices (kinkCircle pos).isPath p
    q.signs = p.signs ++ [pos] ∧ q.numFree = p.numFree ∧
      (∀ x y, p.Joins (.inl x) (.inl y) → q.Joins (.inl x) (.inl y)) ∧
      (pos = true → q.Joins (.inl (p.1, 0)) (.inl (p.1, 1)) ∧
        q.Joins (.inl (p.1, 2)) (.inl (p.1, 3))) ∧
      (pos = false → q.Joins (.inl (p.1, 0)) (.inl (p.1, 3)) ∧
        q.Joins (.inl (p.1, 1)) (.inl (p.1, 2))) := by
  let p₁ := p.addCup [] [] ((), true)
  let p₂ := p₁.addCrossing [] [] ((), true) ((), false) (!pos)
  let p₃ := p₂.addCap [] [] ((), false)
  have hp₁ : p₁.1 = p.1 := by obtain ⟨c, sgn, n, σ⟩ := p; rfl
  set k := firstSlot (((), true) : TangleEnd Unit) ((), false) (!pos) with hk
  have hold : ∀ x y, p.Joins (.inl x) (.inl y) → p₃.Joins (.inl x) (.inl y) := fun x y h =>
    joins_addCap_of_kept [] [] ((), false)
      (joins_addCrossing [] [] ((), true) ((), false) (!pos)
        (joins_addCup [] [] ((), true) h))
      (by simp [cupShift, crossingShift]) (by simp [cupShift, crossingShift])
      (by simp [cupShift, crossingShift]) (by simp [cupShift, crossingShift])
  have hlow : p₃.Joins (.inl (p.1, 3 - k)) (.inl (p.1, 0 - k)) := by
    have h := joins_addCrossing [] [] ((), true) ((), false) (!pos)
      (joins_addCup_new [] [] ((), true) p)
    simp only [crossingShift, List.length_nil, zero_add, if_true, one_ne_zero, if_false] at h
    rw [hp₁] at h
    exact joins_addCap_of_kept [] [] ((), false) h (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hl, hr⟩ := joins_addCrossing_left [] [] ((), true) ((), false) (!pos) p₁
  rw [hp₁] at hl hr
  have hhigh : p₃.Joins (.inl (p.1, 2 - k)) (.inl (p.1, 1 - k)) :=
    joins_addCap_of_bridge [] [] ((), false) hl.symm hr (by simp) (by simp) (by simp) (by simp)
  refine ⟨?_, ?_, hold, ?_, ?_⟩
  · refine (signs_addCap [] [] ((), false) p₂).trans
      ((signs_addCrossing [] [] ((), true) ((), false) (!pos) p₁).trans ?_)
    exact congrArg₂ (· ++ [·]) (signs_addCup [] [] ((), true) p).1 (by cases pos <;> rfl)
  · exact (numFree_addCap_of_joins_ne [] [] ((), false) hl (by simp) (by simp)).trans
      ((numFree_addCrossing [] [] ((), true) ((), false) (!pos) p₁).trans
        (signs_addCup [] [] ((), true) p).2)
  · rintro rfl
    exact ⟨hlow, hhigh.symm⟩
  · rintro rfl
    exact ⟨hhigh, hlow⟩

/-- The code of a diagram with a kinked circle on top is the split union with a curl. -/
theorem linkDiagram_comp_kinkCircle_isIso (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (pos : Bool) :
    (d.comp (kinkCircle pos)).linkDiagram.IsIso
      (d.linkDiagram.disjointUnion
        (if pos then LinkDiagram.curl else LinkDiagram.curl.mirror)) := by
  set C := if pos then LinkDiagram.curl else LinkDiagram.curl.mirror with hC
  set p := (PartialCode.initial []).addWord d.slices d.isPath with hp
  have hd : d.linkDiagram = d.code.toLinkDiagram := rfl
  have hword : (PartialCode.initial []).addWord (d.comp (kinkCircle pos)).slices
      (d.comp (kinkCircle pos)).isPath =
        addWord (kinkCircle pos).slices (kinkCircle pos).isPath p :=
    addWord_append _ _ d.isPath (kinkCircle pos).isPath _
  obtain ⟨hsign, hfree, hold, htrue, hfalse⟩ := addWord_kinkCircle pos p
  obtain ⟨hc, hs, hn, he⟩ :
      p.1 = d.linkDiagram.numCrossings ∧ p.signs = List.ofFn d.linkDiagram.isPositive ∧
      p.numFree = d.linkDiagram.numFreeCircles ∧
      ∀ x : Fin d.linkDiagram.numCrossings × Fin 4, p.Joins (.inl (x.1.1, x.2))
        (.inl ((d.linkDiagram.edge x).1.1, (d.linkDiagram.edge x).2)) :=
    partialCode_eq_linkDiagram d
  have hCs : C.numCrossings = 1 ∧ C.numFreeCircles = 0 ∧ ∀ c, C.isPositive c = pos := by
    cases pos
    · exact ⟨rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  refine linkDiagram_isIso_of_joins _ _ ?_ ?_ ?_ <;> rw [hword]
  · rw [hsign, hs]
    refine Eq.trans ?_ (List.ofFn_add (f := (d.linkDiagram.disjointUnion C).isPositive)).symm
    refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) ?_
    · exact (congrArg (Sum.elim _ C.isPositive) (finSumFinEquiv_symm_apply_castAdd i)).symm
    · obtain ⟨h1, -, h3⟩ := hCs
      rw [List.ofFn_congr h1]
      simp [LinkDiagram.disjointUnion, h3]
  · rw [hfree, hn]
    exact (Nat.add_zero _).symm.trans (congrArg (_ + ·) hCs.2.1.symm)
  · intro x
    obtain ⟨z, rfl⟩ := (d.linkDiagram.sumSlots C.toUnorientedDiagram).surjective x
    have hedge : (d.linkDiagram.disjointUnion C).edge
          (d.linkDiagram.sumSlots C.toUnorientedDiagram z)
        = d.linkDiagram.sumSlots C.toUnorientedDiagram (Sum.map d.linkDiagram.edge C.edge z) :=
      congrArg (fun w => d.linkDiagram.sumSlots C.toUnorientedDiagram
        (d.linkDiagram.edge.sumCongr C.edge w)) (Equiv.symm_apply_apply _ z)
    erw [hedge]
    rcases z with ⟨c, q⟩ | ⟨c, q⟩
    · simpa [UnorientedDiagram.sumSlots] using hold _ _ (he (c, q))
    · suffices key : (addWord (kinkCircle pos).slices (kinkCircle pos).isPath p).Joins
          (.inl (d.linkDiagram.numCrossings + c.1, q))
          (.inl (d.linkDiagram.numCrossings + (C.edge (c, q)).1.1, (C.edge (c, q)).2)) by
        simpa [UnorientedDiagram.sumSlots] using key
      cases pos
      · obtain ⟨h03, h12⟩ := hfalse rfl
        rw [hc] at h03 h12
        obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        have hE : LinkDiagram.curl.mirror.edge ((0 : Fin 1), (3 : Fin 4)) =
            ((0 : Fin 1), (0 : Fin 4)) :=
          rfl
        fin_cases q <;> [exact h03; exact h12; exact h12.symm;
          skip]
        change PartialCode.Joins _ _ (.inl (_ + (LinkDiagram.curl.mirror.edge
          ((0 : Fin 1), (3 : Fin 4))).1.1,
          (LinkDiagram.curl.mirror.edge ((0 : Fin 1), (3 : Fin 4))).2))
        rw [hE]
        exact h03.symm
      · obtain ⟨h01, h23⟩ := htrue rfl
        rw [hc] at h01 h23
        obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        fin_cases q <;> [exact h01; exact h01.symm; exact h23; exact h23.symm]

end Canon.SlicedTangle
