/-
Frames of one strand without crossings, with circles beside it.
-/
import Canon.Models.FurtherTheorems.TangleMovie.PlainFrame
import Canon.Models.FurtherTheorems.TangleMovie.Strand
import Canon.Lemmas.Tangle.ExampleCodes

/-!
# Frames of a strand

The marked code `strandCode l m` of one strand with `m` marks and `l` circles with one mark each,
and the tangles whose diagram it is: those of one arc from the bottom to the top and `l` circles,
without crossings.  The frame `strandFrame l m` is that of the tangle `strandTangle l`, with the
marks of the strand at equal distances.
-/

open Set KhovanovRozansky

namespace FurtherTheorems.TangleMovie

variable (l m : ℕ)

/-- The strand starts at the bottom end point and ends at the top end point. -/
abbrev strandSigns : Fin 1 ⊕ Fin 1 → Bool := Sum.isLeft

/-- The code of the diagram of a strand and `l` circles. -/
abbrev strandPD : TangleB.PD 1 1 := { TangleB.PD.Example.strands 1 with loops := l }

/-- The upward direction of the strand. -/
abbrev strandOrientation : (strandPD l).Orientation where
  out := Sum.elim (fun x => x.1.elim0) Sum.isLeft
  out_edge := by
    rintro (x | x | x)
    · exact x.1.elim0
    · rfl
    · rfl
  out_opp x := x.1.elim0
  loopDir _ := true

/-- The diagram of a strand with `m` marks and `l` circles with one mark each. -/
abbrev strandCode : MarkedCode strandSigns where
  code := strandPD l
  orientation := strandOrientation l
  marking := ⟨fun _ => m, fun _ => rfl, fun x => x.1.elim0, fun _ => 1⟩
  out_eq _ := rfl

section Placed

variable {l m} {T : TangleB 1 l}

/-- The end points of an upward strand. -/
def strandEnds : Fin 1 ⊕ Fin 1 ≃ Fin 1 × Bool where
  toFun := Sum.elim (fun i => (i, false)) fun i => (i, true)
  invFun e := if e.2 then Sum.inr e.1 else Sum.inl e.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, _ | _⟩ <;> rfl

/-- A tangle of one arc from the bottom to the top without crossings, with marks on the arc at the
parameters `θ` and one mark on every circle, is a frame with the code of a strand. -/
theorem isPlaced_strandCode (hT : HasStraightEnds T) (hg : T.HasGenericProjection)
    (hc : T.crossings = ∅) (h0 : (T.arc 0 0).2.2 = 0) (h1 : (T.arc 0 1).2.2 = T.height)
    {θ : Fin m → ℝ} (hθ : StrictMono θ) (hI : ∀ r, θ r ∈ Ioo (0 : ℝ) 1)
    {place : (strandCode l m).Mark → ℝ × ℝ × ℝ}
    (hp : ∀ p, place (Sum.inl p) = T.arc 0 (if p.isLeft then 0 else 1))
    (ha : ∀ x, place (Sum.inr (Sum.inl x)) = T.arc 0 (θ x.2))
    (hl : ∀ x, place (Sum.inr (Sum.inr x)) = T.circle x.1 0) :
    IsPlaced T (strandCode l m) place := by
  have : IsEmpty (strandCode l m).code.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hi : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  refine isPlaced_of_crossings_eq_empty (E := strandEnds) hT hg ⟨?_, fun i => ?_, fun i => ?_,
    Subsingleton.strictMono _, Subsingleton.strictMono _⟩ hc ?_ rfl (fun _ => rfl) ?_ (fun _ => θ)
    (fun _ => hθ) (fun _ => hI) ?_ fun j r => hl ⟨j, r⟩
  · rintro (i | i) <;> rfl
  · rw [hi i]
    exact h0
  · rw [hi i]
    exact h1
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> rw [hp, hi i] <;> rfl
  · rintro (i | i) h r <;> rw [hi i] <;> exact ha _

/-- The frame of a tangle of one arc from the bottom to the top without crossings, with marks at the
parameters `θ`. -/
noncomputable def arcFrame {T : TangleB 1 0} (hT : HasStraightEnds T) (hg : T.HasGenericProjection)
    (hc : T.crossings = ∅) (h0 : (T.arc 0 0).2.2 = 0) (h1 : (T.arc 0 1).2.2 = T.height)
    {θ : Fin m → ℝ} (hθ : StrictMono θ) (hI : ∀ r, θ r ∈ Ioo (0 : ℝ) 1) : Frame strandSigns where
  numArcs := 1
  numCircles := 0
  tangle := T
  diagram := strandCode 0 m
  place := Sum.elim (fun p => T.arc 0 (if p.isLeft then 0 else 1))
    (Sum.elim (fun x => T.arc 0 (θ x.2)) fun x => x.1.elim0)
  isPlaced := isPlaced_strandCode hT hg hc h0 h1 hθ hI (fun _ => rfl) (fun _ => rfl)
    fun x => x.1.elim0
  loopDir_iff j := j.elim0

end Placed

variable (hl : l ≤ 1)

/-- The points that carry the marks. -/
noncomputable def strandPlace : (strandCode l m).Mark → ℝ × ℝ × ℝ :=
  Sum.elim (fun p => (1, 0, if p.isLeft then 0 else 1))
    (Sum.elim (fun x => (1, 0, (x.2 + 1) / (m + 1)))
      fun _ => TangleB.Curve.circle 3 (1 / 2) (1 / 4) 0)

/-- The frame of a strand with `m` marks and `l` circles with one mark each. -/
noncomputable def strandFrame : Frame strandSigns where
  numArcs := 1
  numCircles := l
  tangle := strandTangle l hl
  diagram := strandCode l m
  place := strandPlace l m
  isPlaced := by
    refine isPlaced_strandCode (θ := fun r => ((r : ℝ) + 1) / (m + 1)) hasStraightEnds_strandTangle
      (hasGenericProjection_of_flat strandTangle_flat) (crossings_eq_empty strandTangle_flat)
      (by rw [strandTangle_arc]) (by rw [strandTangle_arc]; rfl) (fun r r' hr => ?_) (fun r => ?_)
      (fun p => (strandTangle_arc 0 _).symm) (fun x => (strandTangle_arc 0 _).symm) fun x => rfl
    · have : (r : ℝ) < r' := by exact_mod_cast hr
      show ((r : ℝ) + 1) / (m + 1) < (r' + 1) / (m + 1)
      gcongr
    · have : (r : ℝ) < m := by exact_mod_cast r.2
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  loopDir_iff _ _ _ _ := iff_of_true rfl (isCounterclockwise_circle _ _ (by norm_num))

end FurtherTheorems.TangleMovie
