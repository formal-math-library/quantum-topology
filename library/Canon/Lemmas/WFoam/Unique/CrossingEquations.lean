import Canon.Lemmas.WFoam.Unique.Append
import Canon.Lemmas.WFoam.Unique.Crossing

/-!
# The equations of the series of the crossing from the moves CP and R3

Let a family of maps that commutes with the operations have as its value on the positive
crossing the series `X` on two strands, the over strand first. The move CP says that `X`
followed by the value `C` of the cap on the under strand is `C` there, on the skeleton of an open
and a capped strand (`WFoamB.FoamValue.crossing_mul_cap`). The move R3 says that
`X₀₁ X₀₂ X₁₂ = X₁₂ X₀₂ X₀₁` on three strands (`WFoamB.FoamValue.crossing_yangBaxter`), as in
Section 3 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*.
-/

namespace WFoamB

open Diagram

namespace StrandsPush

/-- An open strand beside a capped strand. -/
def openCappedShape : StrandShape 2 where
  ends := 3
  caps := 1
  top := ![End.tangle 2, End.cap 0]
  top_injective := by decide
  exists_top k hk := ⟨1, by obtain rfl : k = 0 := by omega
                            rfl⟩

theorem valid_openCappedShape : openCappedShape.skeleton.Valid := by decide

end StrandsPush

namespace FoamValue

open ArrowSpace ArrowAlgebra StrandsPush

/-- The ends of the strand to the cap joined below a second diagram: two strands, the second of
them continued by the input with one end. -/
def capWiring : WiringDiagram [[false, false, true, true], [false]] [false, false, true] :=
  WiringDiagram.ofList [3, 4, 5, 0, 1, 2, 7, 6] 0 (by decide)

/-- Three bare strands. -/
def threeWiring : WiringDiagram [] [false, false, false, true, true, true] :=
  WiringDiagram.ofList [3, 4, 5, 0, 1, 2] 0 (by decide)

/-- Three strands continued by two strands on the first two of them. -/
def wiring01 : WiringDiagram [[false, false, false, true, true, true], [false, false, true, true]]
    [false, false, false, true, true, true] :=
  WiringDiagram.ofList [6, 7, 8, 14, 15, 11, 0, 1, 2, 12, 13, 5, 9, 10, 3, 4] 0 (by decide)

/-- Three strands continued by two strands on the first and the last of them. -/
def wiring02 : WiringDiagram [[false, false, false, true, true, true], [false, false, true, true]]
    [false, false, false, true, true, true] :=
  WiringDiagram.ofList [6, 7, 8, 14, 10, 15, 0, 1, 2, 12, 4, 13, 9, 11, 3, 5] 0 (by decide)

/-- Three strands continued by two strands on the last two of them. -/
def wiring12 : WiringDiagram [[false, false, false, true, true, true], [false, false, true, true]]
    [false, false, false, true, true, true] :=
  WiringDiagram.ofList [6, 7, 8, 9, 14, 15, 0, 1, 2, 3, 12, 13, 10, 11, 4, 5] 0 (by decide)

/-- The crossing continued on two of three strands. -/
def thenCrossing
    (W : WiringDiagram [[false, false, false, true, true, true], [false, false, true, true]]
      [false, false, false, true, true, true]) (d : Diagram Bool) : Diagram Bool :=
  properOp (Diagram.rewire W) (properJuxt d (crossing true))

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {K : Type*} [Field K] {o : Bool}
  {c : κ → (End ⊕ End ⊕ End) ⊕ Unit}
  {Z : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o}
  {allowed : κ → Prop} (hZ : IsOpCompatible c allowed Z) (hM : ∀ a b, ORel a b → M a b)
  {X : Series K 2}
  (hX : HasValue Z (crossing true) (fillSeries K o (parallel false 2).frame X))

include hZ hM hX

/-- **The move CP**: the crossing whose under strand ends in a cap has the value of the cap. -/
theorem crossing_mul_cap {C : Series K 1}
    (hC : HasValue Z cap (fillSeries K o (parallel true 1).frame C)) :
    fillSeries K o openCappedShape.frame (X * placeSeries K ![(1 : Fin 2)] (by decide) C) =
      fillSeries K o openCappedShape.frame (placeSeries K ![(1 : Fin 2)] (by decide) C) := by
  have hF₂ : (parallel false 2).frame.IsFrame 2 :=
    (parallel false 2).isFrame_frame (by decide)
  have hF₁ : (parallel true 1).frame.IsFrame 1 := (parallel true 1).isFrame_frame (by decide)
  have hF := openCappedShape.isFrame_frame valid_openCappedShape
  have hW : Diagram.rewire capWiring
      (Diagram.juxt (parallel false 2).frame (parallel true 1).frame) =
      openCappedShape.frame.regroup (appendRewire (![1] : Fin 1 → Fin 2)) := by
    decide +kernel
  have h1 := HasValue.append hZ hF₂ hF₁ hF capWiring ![1] (by decide) hW hX hC
  have hb : HasValue Z (properOp (Diagram.rewire pairWiring) Diagram.empty)
      (fillSeries K o (parallel false 2).frame (1 : Series K 2)) :=
    hasValue_bare hZ hF₂ pairWiring (by decide +kernel)
  have h2 := HasValue.append hZ hF₂ hF₁ hF capWiring ![1] (by decide) hW hb hC
  rw [one_mul] at h2
  exact (h1.congr (Cong.of _ _ (hM _ _ (by decide +kernel)))).unique h2

/-- **The move R3**: the series of the crossing satisfies the Yang–Baxter equation. -/
theorem crossing_yangBaxter :
    placeSeries K ![(0 : Fin 3), 1] (by decide) X *
          placeSeries K ![(0 : Fin 3), 2] (by decide) X *
        placeSeries K ![(1 : Fin 3), 2] (by decide) X =
      placeSeries K ![(1 : Fin 3), 2] (by decide) X *
          placeSeries K ![(0 : Fin 3), 2] (by decide) X *
        placeSeries K ![(0 : Fin 3), 1] (by decide) X := by
  have hF₂ : (parallel false 2).frame.IsFrame 2 :=
    (parallel false 2).isFrame_frame (by decide)
  have hF : (parallel false 3).frame.IsFrame 3 := (parallel false 3).isFrame_frame (by decide)
  have h0 : HasValue Z (properOp (Diagram.rewire threeWiring) Diagram.empty)
      (fillSeries K o (parallel false 3).frame (1 : Series K 3)) :=
    hasValue_bare hZ hF threeWiring (by decide +kernel)
  have step01 : ∀ {d : Diagram Bool} {S : Series K 3},
      HasValue Z d (fillSeries K o (parallel false 3).frame S) →
      HasValue Z (thenCrossing wiring01 d) (fillSeries K o (parallel false 3).frame
        (S * placeSeries K ![(0 : Fin 3), 1] (by decide) X)) :=
    fun h => HasValue.append hZ hF hF₂ hF wiring01 ![0, 1] (by decide) (by decide +kernel) h hX
  have step02 : ∀ {d : Diagram Bool} {S : Series K 3},
      HasValue Z d (fillSeries K o (parallel false 3).frame S) →
      HasValue Z (thenCrossing wiring02 d) (fillSeries K o (parallel false 3).frame
        (S * placeSeries K ![(0 : Fin 3), 2] (by decide) X)) :=
    fun h => HasValue.append hZ hF hF₂ hF wiring02 ![0, 2] (by decide) (by decide +kernel) h hX
  have step12 : ∀ {d : Diagram Bool} {S : Series K 3},
      HasValue Z d (fillSeries K o (parallel false 3).frame S) →
      HasValue Z (thenCrossing wiring12 d) (fillSeries K o (parallel false 3).frame
        (S * placeSeries K ![(1 : Fin 3), 2] (by decide) X)) :=
    fun h => HasValue.append hZ hF hF₂ hF wiring12 ![1, 2] (by decide) (by decide +kernel) h hX
  have hA := step12 (step02 (step01 h0))
  have hB := step01 (step02 (step12 h0))
  have e := (hA.congr ((Cong.of _ _ (hM _
    ((thenCrossing wiring01 (thenCrossing wiring02 (thenCrossing wiring12
      (properOp (Diagram.rewire threeWiring) Diagram.empty)))).swapChords 0 2)
    (by decide +kernel))).trans _ _ (Cong.of _ _ (hM _ _ (by decide +kernel))))).unique hB
  refine GradedCompletion.ext fun d => injective_placeMap_strands K o ?_
  have e' := congrFun e d
  simp only [fillSeries, fill_frame_parallel, one_mul] at e'
  exact e'

end FoamValue

end WFoamB
