/-
The blown up words of the insertion of a collapsed edge.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Turns

/-!
# The blown up insertion

* `Surface.FatGraph.edgeWord_collapseInsert`: a dart of the collapsed graph goes to itself, with
  the edge before and after it where it meets the tail.
* `Surface.FatGraph.forwardArc_collapseInsert`: the circles.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart} (he : G.IsCollapsibleEdge e)

/-- An unmarked vertex of the collapsed graph goes to an unmarked vertex. -/
theorem insertBase_notMem {z : (G.collapseEdge he).Dart} (hz : z ∉ (G.collapseEdge he).marked) :
    G.insertBase e z.1 ∉ G.marked := by
  by_cases hn : G.AtEnds e z.1
  · exact fun h => hz ((he.mem_marked_iff hn).2
      ((sameVertex_insertBase hn).mem_marked.2 h))
  · rw [insertBase, if_neg fun k => hn (Or.inl k)]
    exact fun h => hz (Or.inl h)

theorem over_first_collapseInsert (z : (G.collapseEdge he).Dart) :
    ((collapseInsert he).first z).over = G.insertBase e z.1 :=
  (collapseInsert he).over_first z

theorem junction_first_collapseInsert {x y : (G.collapseEdge he).Dart}
    (hxy : (G.collapseEdge he).SameVertex x y)
    (h : x ∈ (G.collapseEdge he).marked → x = y) :
    (collapseInsert he).junction ((collapseInsert he).first x) ((collapseInsert he).first y) =
      [] := by
  by_cases hx : x ∈ (G.collapseEdge he).marked
  · rw [h hx, FatMap.junction_self]
  · refine FatMap.junction_of_notMem _ ((collapseInsert he).sameVertex_first hxy) ?_
    rw [over_first_collapseInsert]
    exact insertBase_notMem he hx

theorem junctionAt_collapseInsert (z : (G.collapseEdge he).Dart) (k : ℕ) :
    (collapseInsert he).junctionAt z k = [] := by
  by_cases h : 0 < k ∧ k < ((collapseInsert he).word z).length
  · rw [(collapseInsert he).junctionAt_of_pos h.1 h.2]
    have hsv := (collapseInsert he).sameVertex_strandCross
      (s := (collapseInsert he).strandAt z k h.2) (by simp [FatMap.strandAt]; omega)
    refine FatMap.junction_of_notMem _ hsv fun hm => he.notMem ?_
    exact ((sameVertex_over_of_insert_interior he
      (s := (collapseInsert he).strandAt z k h.2) (by simp [FatMap.strandAt]; omega)).1.trans
        ((collapseInsert he).sameVertex_over hsv).symm).mem_marked.2 hm
  · exact dif_neg h

theorem innerWord_collapseInsert (z : (G.collapseEdge he).Dart) :
    ∀ k, k ≤ ((collapseInsert he).word z).length →
      (collapseInsert he).innerWord z k =
        (((collapseInsert he).word z).take k).map (Sum.inl : G.Dart → G.blowUp.Dart) := by
  intro k
  induction k with
  | zero =>
    intro
    rw [List.take_zero]
    rfl
  | succ k ih =>
    intro hk
    rw [(collapseInsert he).innerWord_succ (Nat.lt_of_succ_le hk), ih (by omega),
      junctionAt_collapseInsert, List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hk),
      List.map_append]
    rfl

/-- The blown up image of a dart. -/
theorem edgeWord_collapseInsert (z : (G.collapseEdge he).Dart) :
    (collapseInsert he).edgeWord z =
      G.blowUp.revWalk (G.toHead e z.1) ++ ([Sum.inl z.1] : List G.blowUp.Dart) ++
        G.toHead e (G.τ z.1) := by
  rw [FatMap.edgeWord_eq, innerWord_collapseInsert he z _ le_rfl, List.take_length,
    junction_first_collapseInsert he (FatMap.sameVertex_rep z)
      (fun h => FatMap.rep_of_mem (FatMap.rep_mem_marked.1 h)),
    junction_first_collapseInsert he (FatMap.sameVertex_rep _).symm
      (fun h => (FatMap.rep_of_mem h).symm)]
  refine Eq.trans (List.append_nil _) ?_
  show (G.insertWord e z.1).map (Sum.inl : G.Dart → G.blowUp.Dart) = _
  by_cases h₁ : G.SameVertex e z.1 <;> by_cases h₂ : G.SameVertex e (G.τ z.1) <;>
    simp [insertWord, insertPre, toHead, h₁, h₂, G.τ_τ] <;> rfl

include he in
theorem headPos_insertBase {d : G.Dart} (h : G.AtEnds e d) :
    G.headPos e (G.insertBase e d) = G.headPos e d := by
  simp only [headPos, insertBase_of_right he (sameVertex_insertBase h)]

/-- The arc between first strands over the new vertex. -/
theorem forwardArc_collapseInsert {a b : (G.collapseEdge he).Dart} (ha : G.AtEnds e a.1)
    (hb : G.AtEnds e b.1) :
    (collapseInsert he).forwardArc ((collapseInsert he).first a) ((collapseInsert he).first b) =
      G.signedArc (G.insertBase e a.1) ((G.headPos e b.1 : ℤ) - G.headPos e a.1 +
        G.steps (G.τ e) (G.τ e) * (if G.endKey e a.1 < G.endKey e b.1 then 0 else 1)) := by
  have hvA := sameVertex_insertBase ha
  have hvB := sameVertex_insertBase hb
  rw [(collapseInsert he).forwardArc_eq, ← signedArc_natCast,
    (collapseInsert he).arcLen_eq_headPos he (by rwa [over_first_collapseInsert])
      (by rwa [over_first_collapseInsert]),
    over_first_collapseInsert, over_first_collapseInsert, headPos_insertBase he ha,
    headPos_insertBase he hb]
  refine congrArg (fun c : ℤ => G.signedArc _ (_ + _ * c)) (if_congr ?_ rfl rfl)
  have hlt : ∀ {d : G.Dart}, ¬ G.OnEdge e d → G.SameVertex (G.τ e) d →
      G.endKey e d = G.steps e e + 1 + G.headPos e d ∧ 0 < G.headPos e d := fun {d} hd h => by
    have hl := steps_lt_self h fun k => hd (Or.inr k.symm)
    rw [he.endKey_of_right h, headPos, insertBase_of_right he h, Nat.mod_eq_of_lt hl]
    exact ⟨rfl, steps_pos h⟩
  have hL : ∀ {d : (G.collapseEdge he).Dart}, G.SameVertex e d.1 →
      G.endKey e d.1 < G.steps e e ∧ G.insertBase e d.1 = G.τ e := fun {d} h => by
    rw [he.endKey_of_left h]
    exact ⟨steps_lt_self h fun k => d.2 (Or.inl k.symm), if_pos h⟩
  have hR : ∀ {d : (G.collapseEdge he).Dart}, G.SameVertex (G.τ e) d.1 →
      G.insertBase e d.1 ≠ G.τ e := fun {d} h k =>
    d.2 (Or.inr ((insertBase_of_right he h).symm.trans k))
  rcases ha with hu | hu <;> rcases hb with hw | hw
  · obtain ⟨-, e₁⟩ := hL hu
    obtain ⟨-, e₂⟩ := hL hw
    rw [e₁, e₂, headPos_of_left hu, headPos_of_left hw, he.endKey_of_left hu,
      he.endKey_of_left hw]
    have f₁ := over_first_collapseInsert he a
    have f₂ := over_first_collapseInsert he b
    rw [e₁] at f₁
    rw [e₂] at f₂
    have hne := G.τ_ne e
    have p₁ : insertPos he ((collapseInsert he).first a) =
        2 * G.steps e e + G.steps e a.1 :=
      (if_neg fun k => hne (f₁.symm.trans k)).trans (if_pos f₁)
    have p₂ : insertPos he ((collapseInsert he).first b) =
        2 * G.steps e e + G.steps e b.1 :=
      (if_neg fun k => hne (f₂.symm.trans k)).trans (if_pos f₂)
    refine ⟨fun h => h.elim (fun h => absurd h (lt_irrefl _)) fun ⟨_, _, h⟩ => ?_,
      fun h => Or.inr ⟨rfl, f₁.trans f₂.symm, ?_⟩⟩ <;> rw [p₁, p₂] at *
    all_goals omega
  · obtain ⟨h₁, -⟩ := hL hu
    obtain ⟨h₂, h₃⟩ := hlt b.2 hw
    refine iff_of_true (Or.inl ?_) (by omega)
    rw [headPos_of_left hu]
    omega
  · obtain ⟨h₁, -⟩ := hlt a.2 hu
    obtain ⟨h₂, e₂⟩ := hL hw
    refine iff_of_false (fun h => ?_) (by omega)
    rw [headPos_of_left hw] at h
    exact h.elim (Nat.not_lt_zero _) fun h => hR hu (h.1.trans e₂)
  · obtain ⟨h₁, -⟩ := hlt a.2 hu
    obtain ⟨h₂, -⟩ := hlt b.2 hw
    rw [h₁, h₂]
    refine ⟨fun h => h.elim (fun h => by omega) fun ⟨h, hl⟩ => ?_, fun h => Or.inl (by omega)⟩
    rw [insertBase_of_right he hu, insertBase_of_right he hw] at h
    obtain rfl : a = b := Subtype.ext h
    exact absurd hl ((collapseInsert he).lt_irrefl _)

end FatGraph

end Surface

end
