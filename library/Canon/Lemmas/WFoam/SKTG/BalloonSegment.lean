import Canon.Lemmas.WFoam.SKTG.AssociatorValue
import Canon.Lemmas.WFoam.SKTG.Retype
import Canon.Lemmas.WFoam.SKTG.Opened

/-!
# A series between two bubbles is determined by its diagrams

The zigzag of the balloon ends on a strand with two bubbles, one of them upside down, with the
loop of the balloon on the segment between them. Switching three edges and changing the types
of two vertices gives two bubbles in a row; unzipping the segment and opening the outer edges
gives two strands with the doubled element, from which the element can be read back.

## Main results

* `WFoamB.ArrowSpace.fill_segmentFrame_injective`: placing on the segment is one to one.
* `WFoamB.ArrowSpace.eq_of_toOpened_eq`: without closed components cut open, the quotient by the
  slides loses nothing.
* `WFoamB.ArrowSpace.toOpened_fill_segmentFrame_injective`: the two facts together.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace StrandsPush StrandDiagram

namespace SKTG

/-- A strand with two bubbles, the second upside down, with a slot on the segment between
them. -/
def segmentFrame : Diagram Unit :=
  Diagram.mk 2 [false, true, false, true] 0
    [(End.tangle 0, [], End.leg 2 0), (End.leg 1 0, [Mark.over 0], End.leg 3 0),
      (End.leg 0 0, [], End.tangle 1), (End.leg 0 2, [], End.leg 1 2),
      (End.leg 0 1, [], End.leg 1 1), (End.leg 2 2, [], End.leg 3 2),
      (End.leg 2 1, [], End.leg 3 1)] [] [()]

theorem isFrame_segmentFrame : segmentFrame.IsFrame 1 :=
  ⟨by unfold HasSkeleton; decide, by decide, by decide⟩

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- A bubble with a vertex at each end, to be unzipped to two strands. -/
def segmentWiring : WiringDiagram [[false, true], [false, false, true], [false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [7, 6, 10, 11, 8, 9, 1, 0, 4, 5, 2, 3] 0 (by decide)

/-- Changing the types of the vertices keeps the element in the slots. -/
theorem retype_fill {g : List Bool → List Bool} {T : Raw K true →ₗ[K] Raw K true}
    (hT : ∀ d : Diagram Unit, T (of K true d) = of K true (d.setVertices (g d.vertices)))
    {n : ℕ} {F : Diagram Unit} (hF : F.IsFrame n)
    (hF' : (F.setVertices (g F.vertices)).IsFrame n) (x : ArrowAlgebra K n) :
    T (fill K true F x) = fill K true (F.setVertices (g F.vertices)) x := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul]
    rw [fill_of K true hF, fill_of K true hF', hT, fillIn, fillIn, setVertices_reword]
    rfl

/-- The types that make two bubbles in a row of the segment with switched edges. -/
def rowTypes (vs : List Bool) : List Bool :=
  if vs.length = 4 then [true, false, false, true] else vs

/-- **Placing on the segment is one to one.** -/
theorem fill_segmentFrame_injective :
    Function.Injective (fill K true (n := 1) SKTG.segmentFrame) := by
  intro x y h
  obtain ⟨T, hT⟩ := exists_retype (K := K) rowTypes fun vs => by
    unfold rowTypes
    split_ifs with hl
    · exact hl.symm
    · rfl
  let s₁ : Diagram Unit := SKTG.segmentFrame.switch id (End.leg 1 0)
  let s₂ : Diagram Unit := s₁.switch id (End.leg 0 2)
  let s₃ : Diagram Unit := s₂.switch id (End.leg 0 1)
  let row : Diagram Unit := s₃.setVertices (rowTypes s₃.vertices)
  let G₂ : Diagram Unit := Diagram.mk 2 [true, false] 0
    [(End.tangle 0, [], End.leg 1 0), (End.leg 0 0, [], End.tangle 1),
      (End.leg 1 2, [Mark.over 1], End.leg 0 2), (End.leg 1 1, [Mark.over 0], End.leg 0 1)] []
    (List.replicate 2 ())
  let G₀ : Diagram Unit := Diagram.mk 4 [true, false] 0
    [(End.tangle 1, [Mark.over 1], End.leg 0 2), (End.tangle 0, [Mark.over 0], End.leg 0 1),
      (End.leg 0 0, [], End.leg 1 0), (End.leg 1 1, [], End.tangle 2),
      (End.leg 1 2, [], End.tangle 3)] [] (List.replicate 2 ())
  have h₁ : s₁.IsFrame 1 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have h₂ : s₂.IsFrame 1 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have h₃ : s₃.IsFrame 1 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hrow : row.IsFrame 1 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hG₂ : G₂.IsFrame 2 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hG₀ : G₀.IsFrame 2 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hP : (parallel false 2).frame.IsFrame 2 := (parallel false 2).isFrame_frame (by decide)
  -- the left inverse up to injective maps of the algebra
  have key : ∀ z : ArrowAlgebra K 1,
      openPair K true segmentWiring 2 0 (aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 3 0))))
        (T (aux K true (Sum.inl (Sum.inl (End.leg 0 1))) (aux K true (Sum.inl (Sum.inl (End.leg 0 2)))
          (aux K true (Sum.inl (Sum.inl (End.leg 1 0)))
            (fill K true SKTG.segmentFrame z)))))) =
        strandsPlace K true 2 false (cable K (![0, 0] : Fin 2 → Fin 1)
          (switchStrands K (fun _ => true) z)) := fun z => by
    rw [aux_switch_fill K true SKTG.isFrame_segmentFrame (End.leg 1 0) (S := fun _ => true)
        (by decide),
      aux_switch_fill K true h₁ (End.leg 0 2) (S := fun _ => false) (by decide),
      aux_switch_fill K true h₂ (End.leg 0 1) (S := fun _ => false) (by decide),
      switchStrands_switchStrands, switchStrands_switchStrands,
      retype_fill hT h₃ hrow,
      aux_unzip_fill K true hrow (v := 3) (v' := 1) (w := [Mark.over 0]) (by decide) (by decide)
        (f := (![0, 0] : Fin 2 → Fin 1)) (c₀ := fun _ => 0) (c₁ := fun _ => 1) (by decide)
        (fun _ _ => by decide) (fun i hi => absurd (by simp [Subsingleton.elim i 0]) hi)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
      fill_eq_of_same K true (F' := G₂)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₂ (by decide +kernel),
      openPair_fill true segmentWiring (v' := 1) (w' := 1) (G₀ := G₀)
        (G := (parallel false 2).frame) hG₂
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hG₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
        hP (by decide +kernel), fill_frame_parallel]
    rfl
  have h1 := key x
  rw [h, key y] at h1
  have h2 := (injective_placeMap_strands K true h1).symm
  have h3 := congrArg (cable K (![0] : Fin 1 → Fin 2)) h2
  rw [cable_cable, cable_cable, show (![0, 0] : Fin 2 → Fin 1) ∘ ![0] = fun i : Fin 1 => i from
    funext fun i => Subsingleton.elim _ _, cable_id, cable_id] at h3
  have h4 := congrArg (switchStrands K fun _ : Fin 1 => true) h3
  rw [switchStrands_switchStrands, switchStrands_switchStrands] at h4
  simpa [switchStrands_false] using h4

/-- **Without closed components cut open the quotient by the slides loses nothing.** -/
theorem eq_of_toOpened_eq {P : Raw K true →ₗ[K] Raw K true}
    (hP : ∀ d : Diagram Unit, (d.WenFree ∧ d.ends ≤ 2 → P (of K true d) = of K true d) ∧
      (¬(d.WenFree ∧ d.ends ≤ 2) → P (of K true d) = 0))
    {x y : Raw K true} (hx : P x = x) (hy : P y = y) (h : toOpened K x = toOpened K y) :
    x = y := by
  have hs : slides K ≤ LinearMap.ker P := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, k, m, -, -, h0, hk, -, -, -, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      (hP (appendAt (End.tangle k) m (D.bindMarks (ArrowFlow.rmF m)))).2
        fun h => absurd (show D.ends ≤ 2 from h.2) (by omega),
      (hP (prependAt (End.tangle (k + 1)) m (D.bindMarks (ArrowFlow.rmF m)))).2
        fun h => absurd (show D.ends ≤ 2 from h.2) (by omega), sub_zero]
  have := hs ((Submodule.Quotient.eq _).1 h)
  rw [LinearMap.mem_ker, map_sub, hx, hy, sub_eq_zero] at this
  exact this

/-- **Placing on the segment, with the slides divided out, is one to one.** -/
theorem toOpened_fill_segmentFrame_injective :
    Function.Injective fun x : ArrowAlgebra K 1 =>
      toOpened K (fill K true SKTG.segmentFrame x) := by
  intro x y h
  obtain ⟨P, hP⟩ := exists_keep (K := K) (fun d => d.ends ≤ 2) fun d d' e => by rw [e.1]
  have hfix : ∀ z : ArrowAlgebra K 1,
      P (fill K true SKTG.segmentFrame z) = fill K true SKTG.segmentFrame z := by
    intro z
    induction z using ArrowAlgebra.induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hof c D =>
      simp only [map_smul]
      rw [fill_of K true SKTG.isFrame_segmentFrame, (hP (D.fillIn SKTG.segmentFrame)).1 ⟨wenFree_fillIn (by decide) D, Nat.le_refl 2⟩]
  exact fill_segmentFrame_injective (eq_of_toOpened_eq hP (hfix x) (hfix y) h)

end ArrowSpace

end WFoamB
