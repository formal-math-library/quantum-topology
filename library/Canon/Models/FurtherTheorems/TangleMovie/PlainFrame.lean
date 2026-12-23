/-
Frames of tangles whose diagrams have no crossings.
-/
import Canon.FurtherTheorems.TangleMovie
import Canon.Lemmas.Tangle.MatchingPlanar

/-!
# Frames without crossings

A tangle with straight ends whose diagram has no crossings is a frame as soon as its end points are
numbered from left to right and marks are put on its arcs.

## Main results

* `FurtherTheorems.TangleMovie.isPlaced_of_crossings_eq_empty`: a code without crossings is the diagram
  of the tangle if it joins the same end points.
* `FurtherTheorems.TangleMovie.plainFrame`: the frame of a tangle of arcs, with the marks at given
  parameters.
-/

open Set KhovanovRozansky

namespace FurtherTheorems.TangleMovie

variable {a b k l : ℕ} {ε : Fin a ⊕ Fin b → Bool}

theorem openDisc_subset_disc (c : ℝ × ℝ) (r : ℝ) : openDisc c r ⊆ disc c r := by
  intro p hp
  have h : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < r ^ 2 := hp
  exact h.le

/-- The bijection `E` numbers the end points of the tangle `T`, the bottom ones and the top ones
from left to right; the arcs start where `ε` is true. -/
structure IsNumbering (T : TangleB k l) (ε : Fin a ⊕ Fin b → Bool)
    (E : Fin a ⊕ Fin b ≃ Fin k × Bool) : Prop where
  sign : ∀ p, ε p = !(E p).2
  bottom : ∀ i, (T.endPoint (E (Sum.inl i))).2.2 = 0
  top : ∀ j, (T.endPoint (E (Sum.inr j))).2.2 = T.height
  bottom_mono : StrictMono fun i => (T.endPoint (E (Sum.inl i))).1
  top_mono : StrictMono fun j => (T.endPoint (E (Sum.inr j))).1

/-- The end point at the other end of the arc. -/
def otherEnd (E : Fin a ⊕ Fin b ≃ Fin k × Bool) (p : Fin a ⊕ Fin b) : Fin a ⊕ Fin b :=
  E.symm ((E p).1, !(E p).2)

section Placed

variable {T : TangleB k l} {M : MarkedCode ε} {E : Fin a ⊕ Fin b ≃ Fin k × Bool}

/-- A code without crossings is placed on a tangle without crossings whose arcs join the same end
points. -/
theorem isMarking_of_crossings_eq_empty (hE : IsNumbering T ε E) (hc : T.crossings = ∅)
    [IsEmpty M.code.Crossing] (hM : ∀ p, M.code.edge (Sum.inr p) = Sum.inr (otherEnd E p))
    (hl : M.code.loops = l) :
    M.code.IsMarking M.orientation T (Sum.elim (fun x => isEmptyElim x.1) fun p => Sum.inl (E p).1)
      (Sum.elim (fun x => isEmptyElim x.1) fun p => if (E p).2 then 1 else 0) := by
  have hcurve : ∀ p : Fin a ⊕ Fin b, T.curve (Sum.inl (E p).1) (if (E p).2 then 1 else 0) =
      T.endPoint (E p) := fun _ => rfl
  have hend : ∀ e, (∃ i, T.endPoint (E (Sum.inl i)) = T.endPoint e) ∧
      (T.endPoint e).2.2 = 0 ∨ (∃ j, T.endPoint (E (Sum.inr j)) = T.endPoint e) ∧
      (T.endPoint e).2.2 = T.height := by
    intro e
    rcases h : E.symm e with i | j
    · have h' : E (Sum.inl i) = e := by rw [← h, Equiv.apply_symm_apply]
      exact Or.inl ⟨⟨i, by rw [h']⟩, h' ▸ hE.bottom i⟩
    · have h' : E (Sum.inr j) = e := by rw [← h, Equiv.apply_symm_apply]
      exact Or.inr ⟨⟨j, by rw [h']⟩, h' ▸ hE.top j⟩
  have hh := T.height_pos
  refine ⟨fun x => isEmptyElim x.1, ?_, fun c => isEmptyElim c, fun c => isEmptyElim c,
    fun c => isEmptyElim c, ?_, fun i => ⟨E (Sum.inl i), rfl, rfl, ?_, hE.bottom i⟩, hE.bottom_mono,
    fun e he => ?_, fun i => ⟨E (Sum.inr i), rfl, rfl, ?_, hE.top i⟩, hE.top_mono,
    fun e he => ?_, ?_, ?_⟩
  · rintro (x | p)
    · exact isEmptyElim x.1
    · rw [Sum.elim_inr]
      split_ifs <;> simp
  · rw [hc]
    exact ⟨fun c _ => isEmptyElim c, fun c _ => isEmptyElim c, fun p hp => hp.elim⟩
  · exact (M.out_eq _).trans (hE.sign _)
  · rcases hend e with h | h
    · exact h.1
    · exact absurd (he.symm.trans h.2) hh.ne
  · exact (M.out_eq _).trans (hE.sign _)
  · rcases hend e with h | h
    · exact absurd (h.2.symm.trans he) hh.ne
    · exact h.1
  · rintro (x | p) h
    · exact isEmptyElim x.1
    · have h' : (E p).2 = false := by
        have := (hE.sign p).symm.trans ((M.out_eq p).symm.trans h)
        simpa using this
      have h1 : E (otherEnd E p) = ((E p).1, true) := by simp [otherEnd, h']
      refine ⟨1, one_pos, ?_, ?_, fun θ _ => by simp [hc]⟩
      · rw [hM, Sum.elim_inr, Sum.elim_inr, h1]
      · rw [hM, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, h1, h']
        show (1 : ℝ) = 0 + 1
        norm_num
  · simp [hc, hl]

/-- A code without crossings is the diagram of a tangle without crossings whose arcs join the same
end points, with one mark on every circle and marks on the arcs at the parameters `θ`. -/
theorem isPlaced_of_crossings_eq_empty (hT : HasStraightEnds T) (hg : T.HasGenericProjection)
    (hE : IsNumbering T ε E) (hc : T.crossings = ∅) [IsEmpty M.code.Crossing]
    (hM : ∀ p, M.code.edge (Sum.inr p) = Sum.inr (otherEnd E p)) (hl : M.code.loops = l)
    (hm : ∀ j, M.marking.loopMarks j = 1) {place : M.Mark → ℝ × ℝ × ℝ}
    (hp : ∀ p, place (Sum.inl p) = T.endPoint (E p))
    (θ : ∀ p, Fin (M.marking.marks (Sum.inr p)) → ℝ) (hθ : ∀ p, StrictMono (θ p))
    (hI : ∀ p r, θ p r ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ p h r, place (M.marking.arcMark _ ⟨Sum.inr p, h⟩ r) = T.arc (E p).1 (θ p r))
    (hcirc : ∀ j r, place (M.marking.loopMark _ j r) = T.circle (j.cast hl) 0) :
    IsPlaced T M place := by
  refine ⟨hT, hg, fun j => by simp [hm], _, _,
    (finCongr hl).trans (Equiv.subtypeUnivEquiv fun j s => by simp [hc]).symm,
    isMarking_of_crossings_eq_empty hE hc hM hl, hp, ?_, fun j => ⟨fun _ => 0, ?_,
      fun _ _ => by norm_num, fun r => hcirc j r⟩⟩
  · rintro ⟨x | p, h⟩
    · exact isEmptyElim x.1
    · have h' : (E p).2 = false := by
        have := (hE.sign p).symm.trans ((M.out_eq p).symm.trans h)
        simpa using this
      have h0 : ∀ s : ℝ, (Sum.elim (fun x => isEmptyElim x.1) (fun p => if (E p).2 then 1 else 0) :
          M.code.Dart → ℝ) (Sum.inr p) + s = s := fun s => by
        rw [Sum.elim_inr, h']
        exact zero_add s
      refine ⟨θ p, hθ p, fun r => ⟨(hI p r).1, ?_, ?_, fun _ _ => by simp [hc]⟩⟩
      · rw [h0]
        exact ha p h r
      · rw [h0]
        exact T.arc_mem_openBox _ _ (hI p r)
  · have : Subsingleton (Fin (M.marking.loopMarks j)) := by
      rw [hm j]
      infer_instance
    exact Subsingleton.strictMono _

end Placed

theorem strictMono_fin_two {f : Fin 2 → ℝ} (h : f 0 < f 1) : StrictMono f := fun i j hij => by
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)

section Frame

variable {E : Fin a ⊕ Fin b ≃ Fin k × Bool} (hd : TemperleyLiebB.IsDiagram (otherEnd E)) (m : ℕ)

/-- The diagram without crossings and without circles whose arcs join the end points like those of a
tangle, with `m` marks on every arc. -/
abbrev plainCode (ε : Fin a ⊕ Fin b → Bool) (hs : ∀ p, ε p = !(E p).2) : MarkedCode ε where
  code :=
    { numCrossings := 0
      edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (otherEnd E p)
      edge_edge := by
        rintro (x | p)
        · exact x.1.elim0
        · exact congrArg Sum.inr (hd.1 p)
      edge_ne := by
        rintro (x | p) h
        · exact x.1.elim0
        · exact hd.2.1 p (Sum.inr_injective h)
      oddOver := fun _ => false
      loops := 0
      planar := TangleB.PD.isPlanar_of_isDiagram hd }
  orientation :=
    { out := Sum.elim (fun x => x.1.elim0) ε
      out_edge := by
        rintro (x | p)
        · exact x.1.elim0
        · simp [hs, otherEnd]
      out_opp := fun x => x.1.elim0
      loopDir := fun j => j.elim0 }
  marking := ⟨fun _ => m, fun _ => rfl, fun x => x.1.elim0, fun j => j.elim0⟩
  out_eq _ := rfl

variable {m} {T : TangleB k 0}

/-- The frame of a tangle of arcs without crossings, with marks at the parameters `θ` of every
arc. -/
noncomputable def plainFrame (hT : HasStraightEnds T) (hc : T.crossings = ∅)
    (hg : T.HasGenericProjection) (hE : IsNumbering T ε E) {θ : Fin m → ℝ} (hθ : StrictMono θ)
    (hI : ∀ r, θ r ∈ Ioo (0 : ℝ) 1) : Frame ε where
  numArcs := k
  numCircles := 0
  tangle := T
  diagram := plainCode hd m ε hE.sign
  place := Sum.elim (fun p => T.endPoint (E p)) (Sum.elim (fun x =>
    T.arc (Sum.elim (fun x => x.1.elim0) (fun p => (E p).1) x.1.1) (θ x.2)) fun x => x.1.elim0)
  isPlaced := isPlaced_of_crossings_eq_empty hT hg hE hc (fun _ => rfl) rfl (fun j => j.elim0)
    (fun _ => rfl) (fun _ => θ) (fun _ => hθ) (fun _ => hI) (fun _ _ _ => rfl) fun j => j.elim0
  loopDir_iff j := j.elim0

/-- The marks of a tangle of arcs lie at the end points and at the parameters `θ`. -/
theorem range_place_plainFrame (hT : HasStraightEnds T) (hc : T.crossings = ∅)
    (hg : T.HasGenericProjection) (hE : IsNumbering T ε E) {θ : Fin m → ℝ} (hθ : StrictMono θ)
    (hI : ∀ r, θ r ∈ Ioo (0 : ℝ) 1) : range (plainFrame hd hT hc hg hE hθ hI).place =
      {p | ∃ i s, (s = 0 ∨ s = 1 ∨ s ∈ range θ) ∧ T.arc i s = p} := by
  ext p
  constructor
  · rintro ⟨p | ⟨⟨x | p, h⟩, r⟩ | ⟨j, -⟩, rfl⟩
    · refine ⟨(E p).1, if (E p).2 then 1 else 0, ?_, rfl⟩
      split_ifs <;> simp
    · exact x.1.elim0
    · exact ⟨(E p).1, θ r, Or.inr (Or.inr ⟨r, rfl⟩), rfl⟩
    · exact j.elim0
  · rintro ⟨i, s, rfl | rfl | ⟨r, rfl⟩, rfl⟩
    · refine ⟨Sum.inl (E.symm (i, false)), ?_⟩
      show T.endPoint (E (E.symm (i, false))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    · refine ⟨Sum.inl (E.symm (i, true)), ?_⟩
      show T.endPoint (E (E.symm (i, true))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    · refine ⟨Sum.inr (Sum.inl ⟨⟨Sum.inr (E.symm (i, false)), ?_⟩, r⟩), ?_⟩
      · show ε (E.symm (i, false)) = true
        rw [hE.sign, Equiv.apply_symm_apply]
        rfl
      · show T.arc (E (E.symm (i, false))).1 (θ r) = _
        rw [Equiv.apply_symm_apply]

end Frame

end FurtherTheorems.TangleMovie
