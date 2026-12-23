/-
The arcs of the marked diagram of a frame lie on its tangle.
-/
import Canon.Lemmas.Tangle.LocalChangeWindows
import Canon.Models.FurtherTheorems.TangleMovie.LongTangle

/-!
# The arcs of a frame

An arc of the marked diagram of a frame, from one mark to the next, is seen on the tangle: the
tangle runs from the point of the first mark to that of the second one without meeting a crossing.

## Main results

* `FurtherTheorems.TangleMovie.Frame.exists_curve_of_mem_arcs`
-/

open Set KhovanovRozansky

namespace FurtherTheorems.TangleMovie

/-- A relation between all members of a list and the later ones holds for consecutive members. -/
theorem rel_of_mem_zip_tail {α : Type*} {R : α → α → Prop} {x y : α} :
    ∀ {L : List α}, L.Pairwise R → (x, y) ∈ L.zip L.tail → R x y
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: L, hL, h => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact List.rel_of_pairwise_cons hL (by simp)
    · exact rel_of_mem_zip_tail hL.of_cons h

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The tangle of a frame runs from a mark to the next one without meeting a crossing. -/
theorem Frame.exists_curve_of_mem_arcs (F : Frame ε) {x y : F.diagram.Mark}
    (h : (x, y) ∈ F.diagram.arcs) : ∃ i s t, s < t ∧ F.tangle.curve i s = F.place x ∧
      F.tangle.curve i t = F.place y ∧
      ∀ u ∈ Ioo s t, TangleB.proj (F.tangle.curve i u) ∉ F.tangle.crossings := by
  obtain ⟨hT, -, -, comp, par, loop, hm, hp, ha, hl⟩ := F.isPlaced
  rcases List.mem_append.1 h with h | h
  · obtain ⟨d, -, h⟩ := List.mem_flatMap.1 h
    unfold Marking.arcsAt at h
    split_ifs at h with hd
    swap
    · simp at h
    obtain ⟨θ, hθ, hr⟩ := ha ⟨d, hd⟩
    obtain ⟨δ, hδ, h1, h2, h3⟩ : ∃ δ > 0, comp (F.diagram.code.edge d) = comp d ∧
      TangleB.SameParam (comp d) (par (F.diagram.code.edge d)) (par d + δ) ∧ ∀ u ∈ Ioo 0 δ,
        TangleB.proj (F.tangle.curve (comp d) (par d + u)) ∉ F.tangle.crossings := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, he, -⟩ := hm
      exact he d hd
    let P (x : F.diagram.Mark) (s : ℝ) : Prop :=
      F.tangle.curve (comp d) (par d + s) = F.place x ∧ ∀ u ∈ Ioo 0 s,
        TangleB.proj (F.tangle.curve (comp d) (par d + u)) ∉ F.tangle.crossings
    have key : (F.diagram.marking.arcMarks F.diagram.orientation ⟨d, hd⟩).Pairwise
        fun x y => ∃ s t, 0 ≤ s ∧ s < t ∧ P x s ∧ P y t := by
      have hP (r) : P (F.diagram.marking.arcMark _ ⟨d, hd⟩ r) (θ r) :=
        ⟨(hr r).2.1.symm, fun u hu => (hr r).2.2.2 u (Ioo_subset_Ioc_self hu)⟩
      have hB (q) (hq : F.diagram.code.edge d = Sum.inr q) :
          P (F.diagram.marking.boundaryMark _ q) δ ∧ ∀ r, θ r < δ := by
        rw [hq] at h1 h2
        refine ⟨⟨?_, h3⟩, fun r => ?_⟩
        · rw [hp, h1, F.tangle.curve_eq_of_sameParam h2]
        · obtain ⟨e, he1, he2, he3⟩ : ∃ e : Fin F.numArcs × Bool, comp (Sum.inr q) = Sum.inl e.1 ∧
              par (Sum.inr q) = (if e.2 then 1 else 0) ∧
              F.diagram.orientation.out (Sum.inr q) = !e.2 := by
            obtain ⟨-, -, -, -, -, -, hb, -, -, ht, -⟩ := hm
            rcases q with q | q
            · exact (hb q).imp fun e he => ⟨he.1, he.2.1, he.2.2.1⟩
            · exact (ht q).imp fun e he => ⟨he.1, he.2.1, he.2.2.1⟩
          have he4 : e.2 = true := by
            have h4 := F.diagram.orientation.out_edge d
            rw [hq, he3, hd] at h4
            simpa using h4
          rw [he4, if_pos rfl] at he2
          rw [← h1, he1, he2] at h2
          have h5 : (1 : ℝ) = par d + δ := h2
          have h6 := (hr r).2.2.1
          rw [← h1, he1] at h6
          have h7 : par d + θ r ≤ 1 := by
            by_contra h7
            exact hT.notMem_Icc e.1 (fun h => h7 h.2) ⟨h6.2.2.2.2.1.le, h6.2.2.2.2.2.le⟩
          refine lt_of_le_of_ne (by linarith) fun h8 => ?_
          rw [h8, ← h5] at h6
          rcases (F.tangle.arc_one_mem e.1).2.2.2 with h9 | h9
          · exact h6.2.2.2.2.1.ne' h9
          · exact h6.2.2.2.2.2.ne h9
      unfold Marking.arcMarks
      rw [List.pairwise_append, List.pairwise_append, List.pairwise_ofFn]
      have h0 (q) (hq : d = Sum.inr q) : P (F.diagram.marking.boundaryMark _ q) 0 := by
        subst hq
        refine ⟨?_, fun u hu => absurd (hu.1.trans hu.2) (lt_irrefl _)⟩
        rw [add_zero, hp]
      refine ⟨⟨?_, fun r r' h => ⟨θ r, θ r', (hr r).1.le, hθ h, hP r, hP r'⟩, ?_⟩, ?_, ?_⟩
      · split <;> simp
      · intro x hx y hy
        obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
        split at hx
        · rename_i q hq
          obtain rfl := List.mem_singleton.1 hx
          exact ⟨0, θ r, le_rfl, (hr r).1, h0 q hq, hP r⟩
        · simp at hx
      · split <;> simp
      · intro x hx y hy
        split at hy
        swap
        · simp at hy
        rename_i q hq
        obtain rfl := List.mem_singleton.1 hy
        obtain ⟨hB, hlt⟩ := hB q hq
        rcases List.mem_append.1 hx with hx | hx
        · split at hx
          swap
          · simp at hx
          rename_i q' hq'
          obtain rfl := List.mem_singleton.1 hx
          exact ⟨0, δ, le_rfl, hδ, h0 q' hq', hB⟩
        · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
          exact ⟨θ r, δ, (hr r).1.le, hlt r, hP r, hB⟩
    obtain ⟨s, t, h0, hst, hx, hy⟩ := rel_of_mem_zip_tail key h
    refine ⟨comp d, par d + s, par d + t, by linarith, hx.1, hy.1, fun u hu => ?_⟩
    have := hy.2 (u - par d) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [add_sub_cancel] at this
  · obtain ⟨L, hL, h⟩ := List.mem_flatten.1 h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hL
    obtain ⟨r, hr⟩ := List.mem_ofFn.1 h
    obtain ⟨θ, -, h1, h2⟩ := hl j
    obtain ⟨hx, hy⟩ := Prod.mk.inj hr
    rw [← hx, ← hy, h2, h2]
    generalize finRotate _ r = r'
    by_cases hlt : θ r < θ r'
    · exact ⟨Sum.inr (loop j), _, _, hlt, rfl, rfl, fun u _ => (loop j).2 u⟩
    · exact ⟨Sum.inr (loop j), _, _, h1 r r', rfl, F.tangle.circle_periodic _ _,
        fun u _ => (loop j).2 u⟩

end FurtherTheorems.TangleMovie
