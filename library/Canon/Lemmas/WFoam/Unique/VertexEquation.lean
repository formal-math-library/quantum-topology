import Canon.Lemmas.WFoam.Unique.CrossingValue
import Canon.Lemmas.WFoam.Eval.CableFrame
import Canon.Lemmas.WFoam.Eval.CrossingEquations
import Canon.Lemmas.WFoam.Eval.GeneratorValue
import Canon.Lemmas.WFoam.StrandMap.CableSwitch

/-!
# The equation R4 of the series of a vertex from the move R4

The vertex, continued by a second vertex on its stem and unzipped, becomes two strands. So a
value on a vertex beside a strand determines a series on three strands, and slots on the stem
are cabled to the two strands. Read in this way, the move R4 says that the series `V` of the
vertex and `X` of the crossing satisfy `V₀₁ · (X cabled) = X₁₂ X₀₂ V₀₁`, the equation R4 of
Section 4.5 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*.

* `WFoamB.ArrowSpace.glueUnzip`.
* `WFoamB.FoamValue.crossing_vertex_r4`, `WFoamB.IsHomomorphicExpansion.vertex_r4`,
  `WFoamB.IsHomomorphicExpansionOn.vertex_r4`.
-/

namespace WFoamB

open Diagram

namespace StrandsPush

/-- The vertex with a slot on each of its two merging edges, the outer edge first. -/
def vertexFrame : Diagram Unit :=
  Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
    (End.tangle 1, [Mark.over 1], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] []
    (List.replicate 2 ())

/-- A vertex beside a strand, with slots on the merging edges and on the strand. -/
def vertexStrandFrame : Diagram Unit :=
  Diagram.mk 5 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
    (End.tangle 1, [Mark.over 1], End.leg 0 1), (End.tangle 2, [Mark.over 2], End.tangle 4),
    (End.leg 0 0, [], End.tangle 3)] [] (List.replicate 3 ())

end StrandsPush

/-- The vertex beside a strand, continued by a splitting vertex. -/
def glueWiring : WiringDiagram [[false, false, false, true, true], [false, true, true]]
    [false, false, false, true, true, true] :=
  WiringDiagram.ofList [6, 7, 8, 13, 12, 10, 0, 1, 2, 11, 5, 9, 4, 3] 0 (by decide)

namespace ArrowSpace

open StrandsPush StrandDiagram

variable (K : Type*) [Field K] (o : Bool)

/-- A vertex beside a strand is continued by a splitting vertex on its stem, and the edge
between the two vertices is unzipped. -/
noncomputable def glueUnzip : Raw K o →ₗ[K] Raw K o :=
  (aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))).comp
    ((rewire K o glueWiring).comp ((juxt K o).flip (of K o (vertexOf false false true true))))

variable {n m : ℕ}

/-- Frames that are equal as diagrams on a skeleton receive an element with the same result. -/
theorem fill_eq_of_same {F F' : Diagram Unit} (hF : F.IsFrame n) (hF' : F'.IsFrame n)
    (h : Same F F') (x : ArrowAlgebra K n) : fill K o F x = fill K o F' x := by
  refine LinearMap.congr_fun (ArrowAlgebra.hom_ext fun D => ?_) x
  rw [fill_of K o hF, fill_of K o hF']
  exact of_eq_of_same K o (valid_fillIn hF D) (valid_fillIn hF' D) (h.reword_flatMap _ _)

/-- The glued and unzipped frame, with the slots of the stem cabled. -/
theorem glueUnzip_fill {F : Diagram Unit} (hF : F.IsFrame n) {v' : ℕ} {w : List Mark}
    (hG : (Diagram.rewire glueWiring
      (Diagram.juxt F (vertexOf false false true true))).IsFrame n)
    (hs : (Diagram.rewire glueWiring (Diagram.juxt F (vertexOf false false true true))).strandFrom
      (End.leg 0 0) = some (End.leg 0 0, w, End.leg v' 0))
    (hu : EdgeUnzippable 0 v'
      (Diagram.rewire glueWiring (Diagram.juxt F (vertexOf false false true true))))
    {f : Fin m → Fin n} {c₀ c₁ : Fin n → Fin m}
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ w → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ w → c₀ i = c₁ i)
    (hG' : (edgeUnzipWith 0 v' (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
      ((Diagram.rewire glueWiring (Diagram.juxt F (vertexOf false false true true))).reword
        (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ()))).IsFrame m)
    (x : ArrowAlgebra K n) :
    glueUnzip K o (fill K o F x) =
      fill K o (edgeUnzipWith 0 v' (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
        ((Diagram.rewire glueWiring (Diagram.juxt F (vertexOf false false true true))).reword
          (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ())))
        (ArrowAlgebra.cable K f x) := by
  have hV : (vertexOf false false true true : Diagram Unit).IsFrame 0 :=
    ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have h1 : fill K o (vertexOf false false true true) (1 : ArrowAlgebra K 0) =
      of K o (vertexOf false false true true) := by
    rw [show (1 : ArrowAlgebra K 0) = ArrowAlgebra.of K (1 : StrandDiagram 0) from
      (map_one (ArrowAlgebra.mk K 0)).symm, fill_of K o hV]
    exact congrArg _ (by decide +kernel)
  have ht : ArrowAlgebra.tensor K x (1 : ArrowAlgebra K 0) = x := by
    change ArrowAlgebra.placeHom K (Fin.castAdd 0) (Fin.castAdd_injective n 0) x *
      ArrowAlgebra.placeHom K (Fin.natAdd n) (Fin.natAdd_injective 0 n) 1 = x
    rw [map_one, mul_one]
    exact ArrowAlgebra.placeHom_id Function.injective_id x
  rw [← aux_unzip_fill K o hG hs hu hfib hne heq hG', fill_rewire K o (isFrame_juxt hF hV)]
  unfold glueUnzip
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, ← h1,
    ← fill_juxt K o hF hV, ht]

end ArrowSpace

namespace FoamValue

open ArrowSpace ArrowAlgebra StrandsPush StrandDiagram

/-- The stem of a vertex continued by the over strand of two strands. -/
def stemWiring : WiringDiagram [[false, false, true], [false, false, true, true]]
    [false, false, false, true, true] :=
  WiringDiagram.ofList [5, 6, 9, 10, 11, 0, 1, 8, 7, 2, 3, 4] 0 (by decide)

/-- Three strands, the first two of them continued by a vertex. -/
def mergeWiring : WiringDiagram [[false, false, false, true, true, true], [false, false, true]]
    [false, false, false, true, true] :=
  WiringDiagram.ofList [5, 6, 7, 13, 10, 0, 1, 2, 11, 12, 4, 8, 9, 3] 0 (by decide)

/-- The crossing on the stem of a vertex, the stem passing over. -/
def stemCrossing : Diagram Bool :=
  properOp (Diagram.rewire stemWiring) (properJuxt (WFoamB.vertex true) (crossing true))

/-- The two crossings before the vertex. -/
def crossingsVertex : Diagram Bool :=
  properOp (Diagram.rewire mergeWiring) (properJuxt
    (thenCrossing wiring02 (thenCrossing wiring12
      (properOp (Diagram.rewire threeWiring) Diagram.empty))) (WFoamB.vertex true))

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {K : Type*} [Field K] {o : Bool}
  {c : κ → (End ⊕ End ⊕ End) ⊕ Unit}
  {Z : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o}
  {allowed : κ → Prop} (hZ : IsOpCompatible c allowed Z) (hM : ∀ a b, ORel a b → M a b)
  {X V : Series K 2}
  (hX : HasValue Z (crossing true) (fillSeries K o (parallel false 2).frame X))
  (hV : HasValue Z (WFoamB.vertex true) (fillSeries K o vertexFrame V))

include hZ hM hX hV

/-- **The move R4**: the series of a vertex and of the positive crossing satisfy the equation
R4. -/
theorem crossing_vertex_r4 :
    placeSeries K ![(0 : Fin 3), 1] (by decide) V * cableSeries K ![(0 : Fin 2), 0, 1] X =
      placeSeries K ![(1 : Fin 3), 2] (by decide) X *
          placeSeries K ![(0 : Fin 3), 2] (by decide) X *
        placeSeries K ![(0 : Fin 3), 1] (by decide) V := by
  have hF₂ : (parallel false 2).frame.IsFrame 2 :=
    (parallel false 2).isFrame_frame (by decide)
  have hF₃ : (parallel false 3).frame.IsFrame 3 :=
    (parallel false 3).isFrame_frame (by decide)
  have hFv : vertexFrame.IsFrame 2 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hFm : vertexStrandFrame.IsFrame 3 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  have hFj := isFrame_juxt hFv hF₂
  have hS : (Diagram.rewire stemWiring
      (Diagram.juxt vertexFrame (parallel false 2).frame)).IsFrame (2 + 2) :=
    ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
  -- the values on the two sides of the move
  have hL : HasValue Z stemCrossing (fillSeries K o
      (Diagram.rewire stemWiring (Diagram.juxt vertexFrame (parallel false 2).frame))
      (tensorSeries V X)) := by
    unfold stemCrossing
    convert hV.rewire_two hZ stemWiring hX using 1
    funext d
    simp only [fillSeries, component_tensorSeries, map_sum, fill_rewire K o hFj,
      fill_juxt K o hFv hF₂]
  have h0 : HasValue Z (properOp (Diagram.rewire threeWiring) Diagram.empty)
      (fillSeries K o (parallel false 3).frame (1 : Series K 3)) :=
    hasValue_bare hZ hF₃ threeWiring (by decide +kernel)
  have h1 := HasValue.append hZ hF₃ hF₂ hF₃ wiring12 ![1, 2] (by decide) (by decide +kernel) h0 hX
  have h2 := HasValue.append hZ hF₃ hF₂ hF₃ wiring02 ![0, 2] (by decide) (by decide +kernel) h1 hX
  have hR := HasValue.append hZ hF₃ hFv hFm mergeWiring ![0, 1] (by decide) (by decide +kernel)
    h2 hV
  rw [one_mul] at hR
  have e := (hL.congr ((Cong.of _ _ (hM stemCrossing (moveR4 false 0 0 stemCrossing)
    (by decide +kernel))).trans _ _ (Cong.of _ _ (hM _ crossingsVertex
    (by decide +kernel))))).unique hR
  -- both sides, glued to a second vertex and unzipped
  refine GradedCompletion.ext fun d => injective_placeMap_strands K o ?_
  have e' := congrArg (glueUnzip K o) (congrFun e d)
  simp only [fillSeries] at e'
  rw [glueUnzip_fill K o hS (v' := 1) (w := [Mark.over 2])
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      (by decide +kernel)
      (by decide +kernel)
      (f := Fin.addCases (fun i => Fin.castAdd 2 ((fun i : Fin 2 => i) i))
        (fun i => Fin.natAdd 2 ((![0, 0, 1] : Fin 3 → Fin 2) i)))
      (c₀ := ![0, 1, 3, 4]) (c₁ := ![0, 1, 2, 4]) (by decide) (by decide) (by decide)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩,
    glueUnzip_fill K o hFm (v' := 1) (w := [])
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      (by decide +kernel)
      (by decide +kernel) (f := fun i => i) (c₀ := fun i => i) (c₁ := fun i => i)
      (fun i j => by simp) (fun i h => absurd h List.not_mem_nil) (fun i _ => rfl)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩, cable_id] at e'
  set g : Fin 3 → List (Fin (2 + 3)) := ![[0, 2], [1, 3], [4]] with hg
  have hgr : IsRewiring g := by unfold IsRewiring; decide
  rw [fill_eq_of_same K o
      (F := edgeUnzipWith 0 1 ([Mark.over 2].flatMap (renameSlots ![0, 1, 3, 4]))
        ([Mark.over 2].flatMap (renameSlots ![0, 1, 2, 4])) _)
      (F' := (parallel false 3).frame.regroup g)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      (hF₃.regroup hgr) (by decide +kernel),
    fill_regroup K o hF₃ hgr,
    fill_eq_of_same K o (F' := (parallel false 3).frame)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      hF₃ (by decide +kernel)] at e'
  rw [← fill_frame_parallel, ← fill_frame_parallel]
  refine Eq.trans (congrArg _ ?_) e'
  rw [← component_cableSeries, ← component_rewordSeries, cableSeries_tensorSeries,
    cableSeries_id, rewordSeries_tensor_two ![(0 : Fin 3), 1] (by decide) ![(0 : Fin 3), 1, 2]
      (by decide) (g := g) hgr (by decide),
    (placeSeries_congr (f := ![(0 : Fin 3), 1, 2]) (by decide) (by decide) _).trans
      (placeSeries_id (fun a b h => h) _)]

end FoamValue

open ArrowSpace ArrowAlgebra StrandsPush FoamValue

/-- A value read on the two edges of the vertex fills the frame of the vertex. -/
theorem fillSeries_vertexFrame {K : Type*} [Field K] {o : Bool} {k : (foamSig o).Kind}
    {y : ∀ m, ArrowSpace K o k m} {V : Series K 2}
    (h : IsPlaced K o (WFoamB.vertex true) ![End.tangle 0, End.tangle 1] V y) :
    (fun m => (y m).1) = fillSeries K o vertexFrame V := by
  funext m
  obtain ⟨x, hx, hy⟩ := h m
  have hF : vertexFrame.IsFrame 2 := ⟨by unfold HasSkeleton; decide, by decide, by decide⟩
  change (y m).1 = fill K o vertexFrame _
  rw [← hy, ← hx, fill_eq_placeMap o hF (s := WFoamB.vertex true)
    (e := ![End.tangle 0, End.tangle 1]) (by decide) (by decide) (by decide) fun D => ?_]
  · rfl
  unfold StrandDiagram.fillIn StrandDiagram.place Diagram.reword vertexFrame
  have f₀ : ((List.finRange 2).filter fun i =>
      ![End.tangle 0, End.tangle 1] i = End.tangle 0) = [0] := by decide
  have f₁ : ((List.finRange 2).filter fun i =>
      ![End.tangle 0, End.tangle 1] i = End.tangle 1) = [1] := by decide
  have f₂ : ((List.finRange 2).filter fun i =>
      ![End.tangle 0, End.tangle 1] i = End.leg 0 0) = [] := by decide
  simp [WFoamB.vertex, WFoamB.vertexOf, vertexEdge, slotWord, Diagram.setStrands,
    Diagram.setChords, f₀, f₁, f₂]
  rfl

/-- **The equation R4**: the value `V` on the vertex of a group-like expansion of orientable
w-tangled foams that is homomorphic for the wiring diagrams satisfies R4. -/
theorem IsHomomorphicExpansionOn.vertex_r4 {K : Type*} [Field K] [CharZero K]
    {P : Set oSkeletonSig.2.1} (hP : ∀ D, Sum.inl D ∈ P)
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K P Z)
    (hg : ∀ g, ArrowSpace.IsGroupLike K true (Z (wTFo.gen g).1 (wTFo.gen g).2))
    {V : Series K 2} (hV : ArrowSpace.IsVertexValue K true Z V) :
    placeSeries K ![(0 : Fin 3), 1] (by decide) V *
        cableSeries K ![(0 : Fin 2), 0, 1] (crossingSeries K true) =
      placeSeries K ![(1 : Fin 3), 2] (by decide) (crossingSeries K true) *
          placeSeries K ![(0 : Fin 3), 2] (by decide) (crossingSeries K true) *
        placeSeries K ![(0 : Fin 3), 1] (by decide) V := by
  have hop := isOpCompatible_wTFo (fun _ => False) fun β a h => hZ.2 β a <| by
    rcases β with D | ⟨i, s⟩
    · exact hP D
    · exact (h i s rfl).elim
  exact crossing_vertex_r4 hop (fun _ _ h => h)
    (hZ.crossing_value hP hg true ▸ hasValue_gen (Sum.inl true))
    (fillSeries_vertexFrame hV ▸ hasValue_gen (Sum.inr (Sum.inl (true, true, false, false))))

/-- **The equation R4**: the value `V` on the vertex of a group-like homomorphic expansion of
w-tangled foams satisfies R4. -/
theorem IsHomomorphicExpansion.vertex_r4 {K : Type*} [Field K] [CharZero K]
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hZ : IsHomomorphicExpansion K Z)
    (hg : ∀ g, ArrowSpace.IsGroupLike K false (Z (wTF.gen g).1 (wTF.gen g).2))
    {V : Series K 2} (hV : ArrowSpace.IsVertexValue K false Z V) :
    placeSeries K ![(0 : Fin 3), 1] (by decide) V *
        cableSeries K ![(0 : Fin 2), 0, 1] (crossingSeries K true) =
      placeSeries K ![(1 : Fin 3), 2] (by decide) (crossingSeries K true) *
          placeSeries K ![(0 : Fin 3), 2] (by decide) (crossingSeries K true) *
        placeSeries K ![(0 : Fin 3), 1] (by decide) V :=
  crossing_vertex_r4 (isOpCompatible_wTF hZ.2.1) (fun _ _ h => Or.inl h)
    (hZ.crossing_value hg true ▸ hasValue_gen (Sum.inl (Sum.inl true)))
    (fillSeries_vertexFrame hV ▸
      hasValue_gen (Sum.inl (Sum.inr (Sum.inl (true, true, false, false)))))

end WFoamB
