import Canon.Lemmas.WFoam.CappedStrand
import Canon.Lemmas.WFoam.ArrowOnSkeleton
import Canon.Lemmas.WFoam.ArrowCoproductJuxt
import Canon.Lemmas.WKnot.ChainWeight

/-!
# A family of arrow diagrams on the capped strand

The arrow diagrams on the capped strand that are needed for Lemma 4.5 of Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*, are built from the single arrow
between two strands and the cap by wiring diagrams. On two strands the product of `k + 1`
arrows from the first strand to the second and of one arrow back is obtained by stacking
(`WFoamB.CappedStrand.wStack`, `WFoamB.CappedStrand.wStackX`); joining the two strands into
one and attaching it to a capped strand (`WFoamB.CappedStrand.wClose`) gives the diagram on
the capped strand whose word is `WKnot.chainWord (k + 1)` followed by the word of the capped
strand. Hence the diagrams on the capped strand whose words are products of such words
(`WFoamB.CappedStrand.wheelChains`) are arrow diagrams on the skeleton of the cap
(`WFoamB.ArrowSpace.of_cappedWord_wheelChains_mem_part`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

section Wire

variable (K : Type*) [Field K]

/-- Two valid arrow diagrams on skeleta of orientable foams, joined by a wiring diagram with
two inputs, give an arrow diagram on the skeleton of the output, and the numbers of arrows add
up. -/
theorem of_rewire_two_mem_part {i j out : List Bool} (D : WiringDiagram [i, j] out)
    {s t r : oSkeletonSig.Kind} {p q : ℕ} {x y : Diagram Unit}
    (hx : of K true x ∈ part K true s p) (hy : of K true y ∈ part K true t q)
    (hxv : x.Valid) (hyv : y.Valid)
    (hr : oSkeletonSig.cod (@Sum.inl (_ × List oSkeletonSig.Kind)
      (((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind) (⟨_, _, D⟩, [s, t])) = r) :
    of K true (Diagram.rewire D (Diagram.juxt x (Diagram.juxt y Diagram.empty))) ∈
      part K true r (p + q) := by
  subst hr
  obtain ⟨a, ha, hax⟩ := Submodule.mem_map.1 hx
  obtain ⟨b, hb, hby⟩ := Submodule.mem_map.1 hy
  have h := rewireLin_mem_combOn K _ _ _ _ _ ⟨_, _, D⟩ [s, t] ![p, q] ![a, b] (by
    intro l
    match l with
    | ⟨0, _⟩ => exact ha
    | ⟨1, _⟩ => exact hb)
  have h1 : (∑ l : Fin [s, t].length, (![p, q] : Fin 2 → ℕ) l) = p + q := Fin.sum_univ_two _
  rw [h1] at h
  have h2 := Submodule.mem_map_of_mem (f := mk K true) h
  have h3 : mk K true (rewireLin K D ((List.ofFn (![a, b] : Fin [s, t].length → _)).foldr
      (fun x z => juxtLin K x z) (Finsupp.single Diagram.empty 1))) =
      of K true (Diagram.rewire D (Diagram.juxt x (Diagram.juxt y Diagram.empty))) := by
    change rewire K true D (juxt K true (mk K true a)
      (juxt K true (mk K true b) (of K true Diagram.empty))) = _
    rw [hax, hby, juxt_of K true hyv valid_empty, juxt_of K true hxv (hyv.juxt valid_empty),
      rewire_of K true D (hxv.juxt (hyv.juxt valid_empty))]
  rw [h3] at h2
  exact h2

end Wire

/-- The skeleton of the output of a wiring diagram with two inputs, on skeleta of orientable
foams given by valid foam diagrams: it is the skeleton of a valid foam diagram `C` as soon as
the wiring diagram, acting on the two diagrams, gives a diagram with the same edges and wens
as `C`. -/
theorem cod_rewire_two_eq {i j out : List Bool} (D : WiringDiagram [i, j] out)
    {s t r : oSkeletonSig.Kind} {A B C : Diagram Bool} (hs : s.1 = Quot.mk _ A)
    (ht : t.1 = Quot.mk _ B) (hr : r.1 = Quot.mk _ C) (hA : A.Valid) (hB : B.Valid)
    (hC : C.Valid)
    (hsk : ((Diagram.rewire D (Diagram.juxt A (Diagram.juxt B Diagram.empty))).skeleton :
      Diagram Bool) = C.skeleton) :
    oSkeletonSig.cod (@Sum.inl (_ × List oSkeletonSig.Kind)
      (((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind) (⟨_, _, D⟩, [s, t])) = r := by
  apply Subtype.ext
  rw [hr]
  change Skeleton.rewire D (Skeleton.juxt s.1 (Skeleton.juxt t.1 (Quot.mk _ Diagram.empty))) = _
  rw [hs, ht]
  change Quot.mk _ (properOp (Diagram.rewire D) (properJuxt A (properJuxt B Diagram.empty))) = _
  have hv := hA.juxt (hB.juxt valid_empty)
  rw [properJuxt_of_valid hB valid_empty, properJuxt_of_valid hA (hB.juxt valid_empty),
    properOp_of_valid hv (hv.rewire D),
    ← mk_skeleton_eq_mk (M := ORel) (u := ofoamAux) _ (hv.rewire D), hsk,
    mk_skeleton_eq_mk (M := ORel) (u := ofoamAux) _ hC]

end ArrowSpace

namespace CappedStrand

open VertexPush

/-! ### Diagrams on two strands and the three wiring diagrams -/

/-- The arrow diagram on two strands with the words `x₁` and `x₂` and `p` arrows: the first
strand runs from the tangle end `0` to the tangle end `2`, the second one from `1` to `3`. -/
def twoStrands (x₁ x₂ : List Mark) (p : ℕ) : Diagram Unit :=
  Diagram.mk 4 [] 0 [(End.tangle 0, x₁, End.tangle 2), (End.tangle 1, x₂, End.tangle 3)] []
    (List.replicate p ())

/-- The arrow diagram on the capped strand with the word `z` of marks and `q` arrows. -/
def cappedMarks (z : List Mark) (q : ℕ) : Diagram Unit :=
  Diagram.mk 1 [] 1 [(End.tangle 0, z, End.cap 0)] [] (List.replicate q ())

/-- The wiring diagram that stacks a second diagram on two strands on top of a first one. -/
def wStack : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 8, 9, 6, 7, 2, 3] 0 (by decide)

/-- The wiring diagram that stacks a second diagram on two strands on top of a first one, with
its two strands exchanged. -/
def wStackX : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 11, 10, 0, 1, 9, 8, 7, 6, 3, 2] 0 (by decide)

/-- The wiring diagram that joins the two strands of a diagram on two strands into one strand,
the first strand before the second, and attaches it to a capped strand. -/
def wClose : WiringDiagram [[false, false, true, true], [false]] [false] :=
  WiringDiagram.ofList [1, 0, 3, 2, 5, 4] 0 (by decide)

/-- The disjoint union of two diagrams on two strands. -/
theorem juxt_twoStrands (x₁ x₂ y₁ y₂ : List Mark) (p q : ℕ) :
    juxt (twoStrands x₁ x₂ p) (twoStrands y₁ y₂ q) =
      Diagram.mk 8 [] 0 [(End.tangle 0, x₁, End.tangle 2), (End.tangle 1, x₂, End.tangle 3),
        (End.tangle 4, y₁.map (Mark.map (· + p)), End.tangle 6),
        (End.tangle 5, y₂.map (Mark.map (· + p)), End.tangle 7)] []
          (List.replicate (p + q) ()) := by
  change Diagram.mk 8 [] 0 [(End.tangle 0, x₁, End.tangle 2), (End.tangle 1, x₂, End.tangle 3),
    (End.tangle 4, y₁.map (Mark.map (· + (List.replicate p ()).length)), End.tangle 6),
    (End.tangle 5, y₂.map (Mark.map (· + (List.replicate p ()).length)), End.tangle 7)] []
      (List.replicate p () ++ List.replicate q ()) = _
  rw [List.length_replicate, List.replicate_add]

/-- The disjoint union of a diagram on two strands and a diagram on the capped strand. -/
theorem juxt_twoStrands_cappedMarks (x₁ x₂ z : List Mark) (p q : ℕ) :
    juxt (twoStrands x₁ x₂ p) (cappedMarks z q) =
      Diagram.mk 5 [] 1 [(End.tangle 0, x₁, End.tangle 2), (End.tangle 1, x₂, End.tangle 3),
        (End.tangle 4, z.map (Mark.map (· + p)), End.cap 0)] [] (List.replicate (p + q) ()) := by
  change Diagram.mk 5 [] 1 [(End.tangle 0, x₁, End.tangle 2), (End.tangle 1, x₂, End.tangle 3),
    (End.tangle 4, z.map (Mark.map (· + (List.replicate p ()).length)), End.cap 0)] []
      (List.replicate p () ++ List.replicate q ()) = _
  rw [List.length_replicate, List.replicate_add]

/-- Stacking two diagrams on two strands: the words are concatenated strand by strand, the
arrows of the second diagram numbered after those of the first. -/
theorem rewire_wStack (x₁ x₂ y₁ y₂ : List Mark) (p q : ℕ) :
    Diagram.rewire wStack (juxt (twoStrands x₁ x₂ p) (juxt (twoStrands y₁ y₂ q) Diagram.empty)) =
      twoStrands (x₁ ++ y₁.map (Mark.map (· + p))) (x₂ ++ y₂.map (Mark.map (· + p))) (p + q) := by
  let g : Mark → List Mark
    | Mark.over 0 => x₁
    | Mark.over 1 => x₂
    | Mark.over 2 => y₁.map (Mark.map (· + p))
    | Mark.over 3 => y₂.map (Mark.map (· + p))
    | _ => []
  have e : juxt (twoStrands x₁ x₂ p) (twoStrands y₁ y₂ q) =
      (Diagram.mk 8 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 1, [Mark.over 1], End.tangle 3), (End.tangle 4, [Mark.over 2], End.tangle 6),
        (End.tangle 5, [Mark.over 3], End.tangle 7)] [] ([] : List Unit)).reword
          (fun w => w.flatMap g) (List.replicate (p + q) ()) := by
    rw [juxt_twoStrands]
    unfold reword
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hd : Diagram.rewire wStack (Diagram.mk 8 [] 0
      [(End.tangle 0, [Mark.over 0], End.tangle 2), (End.tangle 1, [Mark.over 1], End.tangle 3),
        (End.tangle 4, [Mark.over 2], End.tangle 6),
        (End.tangle 5, [Mark.over 3], End.tangle 7)] [] ([] : List Unit)) =
      Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 2], End.tangle 2),
        (End.tangle 1, [Mark.over 1, Mark.over 3], End.tangle 3)] [] [] := by decide
  rw [juxt_empty, e, rewire_reword _ _ rfl (fun u v => List.flatMap_append) wStack, hd]
  unfold reword twoStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- Stacking two diagrams on two strands, the second one with its strands exchanged. -/
theorem rewire_wStackX (x₁ x₂ y₁ y₂ : List Mark) (p q : ℕ) :
    Diagram.rewire wStackX
        (juxt (twoStrands x₁ x₂ p) (juxt (twoStrands y₁ y₂ q) Diagram.empty)) =
      twoStrands (x₁ ++ y₂.map (Mark.map (· + p))) (x₂ ++ y₁.map (Mark.map (· + p))) (p + q) := by
  let g : Mark → List Mark
    | Mark.over 0 => x₁
    | Mark.over 1 => x₂
    | Mark.over 2 => y₁.map (Mark.map (· + p))
    | Mark.over 3 => y₂.map (Mark.map (· + p))
    | _ => []
  have e : juxt (twoStrands x₁ x₂ p) (twoStrands y₁ y₂ q) =
      (Diagram.mk 8 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 1, [Mark.over 1], End.tangle 3), (End.tangle 4, [Mark.over 2], End.tangle 6),
        (End.tangle 5, [Mark.over 3], End.tangle 7)] [] ([] : List Unit)).reword
          (fun w => w.flatMap g) (List.replicate (p + q) ()) := by
    rw [juxt_twoStrands]
    unfold reword
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hd : Diagram.rewire wStackX (Diagram.mk 8 [] 0
      [(End.tangle 0, [Mark.over 0], End.tangle 2), (End.tangle 1, [Mark.over 1], End.tangle 3),
        (End.tangle 4, [Mark.over 2], End.tangle 6),
        (End.tangle 5, [Mark.over 3], End.tangle 7)] [] ([] : List Unit)) =
      Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 3], End.tangle 2),
        (End.tangle 1, [Mark.over 1, Mark.over 2], End.tangle 3)] [] [] := by decide
  rw [juxt_empty, e, rewire_reword _ _ rfl (fun u v => List.flatMap_append) wStackX, hd]
  unfold reword twoStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- Closing a diagram on two strands onto a capped strand: the word of the first strand, the
word of the second strand and the word of the capped strand follow each other, the arrows of
the capped strand numbered after those of the two strands. -/
theorem rewire_wClose (x₁ x₂ z : List Mark) (p q : ℕ) :
    Diagram.rewire wClose (juxt (twoStrands x₁ x₂ p) (juxt (cappedMarks z q) Diagram.empty)) =
      cappedMarks (x₁ ++ (x₂ ++ z.map (Mark.map (· + p)))) (p + q) := by
  let g : Mark → List Mark
    | Mark.over 0 => x₁
    | Mark.over 1 => x₂
    | Mark.over 2 => z.map (Mark.map (· + p))
    | _ => []
  have e : juxt (twoStrands x₁ x₂ p) (cappedMarks z q) =
      (Diagram.mk 5 [] 1 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 1, [Mark.over 1], End.tangle 3), (End.tangle 4, [Mark.over 2], End.cap 0)] []
          ([] : List Unit)).reword (fun w => w.flatMap g) (List.replicate (p + q) ()) := by
    rw [juxt_twoStrands_cappedMarks]
    unfold reword
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have hd : Diagram.rewire wClose (Diagram.mk 5 [] 1
      [(End.tangle 0, [Mark.over 0], End.tangle 2), (End.tangle 1, [Mark.over 1], End.tangle 3),
        (End.tangle 4, [Mark.over 2], End.cap 0)] [] ([] : List Unit)) =
      Diagram.mk 1 [] 1
        [(End.tangle 0, [Mark.over 0, Mark.over 1, Mark.over 2], End.cap 0)] [] [] := by decide
  rw [juxt_empty, e, rewire_reword _ _ rfl (fun u v => List.flatMap_append) wClose, hd]
  unfold reword cappedMarks
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-! ### The words of the family -/

/-- The words `WKnot.chainWord (k + 1)` for the numbers `k` of a list, one after the other
along the strand, each with its arrows numbered after those of the words before it. The word
`WKnot.chainWord (k + 1)` is the word on one strand of the product, on two strands, of `k + 1`
arrows from the first strand to the second and of one arrow back, the first strand read
before the second; it has `k + 2` arrows. -/
def wheelChains : List ℕ → List (ℕ ⊕ ℕ)
  | [] => []
  | k :: ks => WKnot.chainWord (k + 1) ++ (wheelChains ks).map (Sum.map (· + (k + 2)) (· + (k + 2)))

/-- The word `WKnot.chainWord (k + 1)` has `2 * (k + 2)` letters. -/
theorem length_chainWord (k : ℕ) : (WKnot.chainWord (k + 1)).length = 2 * (k + 2) := by
  unfold WKnot.chainWord
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  omega

/-- The marks of the word `WKnot.chainWord (k + 1)`. -/
theorem map_ofEnd_chainWord (k : ℕ) :
    (WKnot.chainWord (k + 1)).map ofEnd =
      ((List.range (k + 1)).map Mark.over ++ [Mark.under (k + 1)]) ++
        ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]) := by
  unfold WKnot.chainWord
  rw [List.map_append, List.map_append, List.map_append, List.map_map, List.map_map]
  rfl

/-- The marks of a word whose arrows are renumbered. -/
theorem map_ofEnd_map (f : ℕ → ℕ) (w : List (ℕ ⊕ ℕ)) :
    (w.map (Sum.map f f)).map ofEnd = (w.map ofEnd).map (Mark.map f) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  cases e <;> rfl

/-- The diagram on the capped strand with the words of a list of numbers is obtained by
closing the diagram on two strands of the first number onto the diagram of the others. -/
theorem cappedWord_wheelChains_cons (k : ℕ) (ks : List ℕ) :
    ArrowSpace.cappedWord (wheelChains (k :: ks)) =
      Diagram.rewire wClose (juxt
        (twoStrands ((List.range (k + 1)).map Mark.over ++ [Mark.under (k + 1)])
          ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]) (k + 2))
        (juxt (ArrowSpace.cappedWord (wheelChains ks)) Diagram.empty)) := by
  have hc : ∀ w : List (ℕ ⊕ ℕ),
      ArrowSpace.cappedWord w = cappedMarks (w.map ofEnd) (w.length / 2) := fun _ => rfl
  have hw : wheelChains (k :: ks) = WKnot.chainWord (k + 1) ++
      (wheelChains ks).map (Sum.map (· + (k + 2)) (· + (k + 2))) := rfl
  have hl : (WKnot.chainWord (k + 1) ++
      (wheelChains ks).map (Sum.map (· + (k + 2)) (· + (k + 2)))).length / 2 =
        k + 2 + (wheelChains ks).length / 2 := by
    rw [List.length_append, List.length_map, length_chainWord]
    omega
  rw [hc (wheelChains ks), rewire_wClose, hc, hw, hl, List.map_append, map_ofEnd_chainWord,
    map_ofEnd_map, List.append_assoc]

end CappedStrand

namespace ArrowSpace

open CappedStrand

/-- Stacking two diagrams on the skeleton of the crossing gives a diagram on this skeleton. -/
theorem cod_wStack :
    oSkeletonSig.cod (@Sum.inl (_ × List oSkeletonSig.Kind)
      (((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind)
      (⟨_, _, wStack⟩, [(wTFo.gen (Sum.inl true)).1, (wTFo.gen (Sum.inl true)).1])) =
        (wTFo.gen (Sum.inl true)).1 :=
  cod_rewire_two_eq wStack (A := crossing true) (B := crossing true) (C := crossing true)
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- Stacking two diagrams on the skeleton of the crossing, the second one with its strands
exchanged, gives a diagram on this skeleton. -/
theorem cod_wStackX :
    oSkeletonSig.cod (@Sum.inl (_ × List oSkeletonSig.Kind)
      (((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind)
      (⟨_, _, wStackX⟩, [(wTFo.gen (Sum.inl true)).1, (wTFo.gen (Sum.inl true)).1])) =
        (wTFo.gen (Sum.inl true)).1 :=
  cod_rewire_two_eq wStackX (A := crossing true) (B := crossing true) (C := crossing true)
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- Closing a diagram on the skeleton of the crossing onto a diagram on the skeleton of the
cap gives a diagram on the skeleton of the cap. -/
theorem cod_wClose :
    oSkeletonSig.cod (@Sum.inl (_ × List oSkeletonSig.Kind)
      (((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind)
      (⟨_, _, wClose⟩, [(wTFo.gen (Sum.inl true)).1, (wTFo.gen (Sum.inr (Sum.inr ()))).1])) =
        (wTFo.gen (Sum.inr (Sum.inr ()))).1 :=
  cod_rewire_two_eq wClose (A := crossing true) (B := cap) (C := cap)
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

variable (K : Type*) [Field K]

/-- The single arrow between two strands is an arrow diagram of degree `1` on the skeleton of
the crossing. -/
theorem of_crossing_mem_part :
    of K true (crossing ()) ∈ part K true (wTFo.gen (Sum.inl true)).1 1 :=
  Submodule.mem_map_of_mem (gen_mem_combOn K _ (fun g => foamGen (Sum.inl g)) _ _ _
    (Sum.inl true))

/-- The product of `k + 1` arrows from the first strand to the second is a valid diagram, and
an arrow diagram of degree `k + 1` on the skeleton of the crossing. -/
theorem of_twoStrands_mem_part (k : ℕ) :
    (twoStrands ((List.range (k + 1)).map Mark.over) ((List.range (k + 1)).map Mark.under)
      (k + 1)).Valid ∧
    of K true (twoStrands ((List.range (k + 1)).map Mark.over)
      ((List.range (k + 1)).map Mark.under) (k + 1)) ∈
        part K true (wTFo.gen (Sum.inl true)).1 (k + 1) := by
  have hc : crossing () = twoStrands [Mark.over 0] [Mark.under 0] 1 := rfl
  induction k with
  | zero =>
    have e : twoStrands ((List.range (0 + 1)).map Mark.over)
        ((List.range (0 + 1)).map Mark.under) (0 + 1) = crossing () := rfl
    rw [e]
    exact ⟨by decide, of_crossing_mem_part K⟩
  | succ k ih =>
    have h1 : [Mark.over 0].map (Mark.map (· + (k + 1))) = [Mark.over (k + 1)] :=
      congrArg (fun n => [Mark.over n]) (Nat.zero_add (k + 1))
    have h2 : [Mark.under 0].map (Mark.map (· + (k + 1))) = [Mark.under (k + 1)] :=
      congrArg (fun n => [Mark.under n]) (Nat.zero_add (k + 1))
    have e : Diagram.rewire wStack (Diagram.juxt
        (twoStrands ((List.range (k + 1)).map Mark.over) ((List.range (k + 1)).map Mark.under)
          (k + 1)) (Diagram.juxt (crossing ()) Diagram.empty)) =
        twoStrands ((List.range (k + 1 + 1)).map Mark.over)
          ((List.range (k + 1 + 1)).map Mark.under) (k + 1 + 1) := by
      rw [hc, rewire_wStack, h1, h2, List.range_succ (n := k + 1), List.map_append,
        List.map_append]
      rfl
    have hcv : (crossing ()).Valid := by decide
    have h3 := of_rewire_two_mem_part K wStack ih.2 (of_crossing_mem_part K) ih.1 hcv cod_wStack
    rw [← e]
    exact ⟨(ih.1.juxt (hcv.juxt valid_empty)).rewire wStack, h3⟩

/-- The product of `k + 1` arrows from the first strand to the second and of one arrow back
is a valid diagram, and an arrow diagram of degree `k + 2` on the skeleton of the crossing. -/
theorem of_twoStrands_chain_mem_part (k : ℕ) :
    (twoStrands ((List.range (k + 1)).map Mark.over ++ [Mark.under (k + 1)])
      ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]) (k + 2)).Valid ∧
    of K true (twoStrands ((List.range (k + 1)).map Mark.over ++ [Mark.under (k + 1)])
      ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]) (k + 2)) ∈
        part K true (wTFo.gen (Sum.inl true)).1 (k + 2) := by
  have hc : crossing () = twoStrands [Mark.over 0] [Mark.under 0] 1 := rfl
  have h1 : [Mark.over 0].map (Mark.map (· + (k + 1))) = [Mark.over (k + 1)] :=
    congrArg (fun n => [Mark.over n]) (Nat.zero_add (k + 1))
  have h2 : [Mark.under 0].map (Mark.map (· + (k + 1))) = [Mark.under (k + 1)] :=
    congrArg (fun n => [Mark.under n]) (Nat.zero_add (k + 1))
  have e : Diagram.rewire wStackX (Diagram.juxt
      (twoStrands ((List.range (k + 1)).map Mark.over) ((List.range (k + 1)).map Mark.under)
        (k + 1)) (Diagram.juxt (crossing ()) Diagram.empty)) =
      twoStrands ((List.range (k + 1)).map Mark.over ++ [Mark.under (k + 1)])
        ((List.range (k + 1)).map Mark.under ++ [Mark.over (k + 1)]) (k + 2) := by
    rw [hc, rewire_wStackX, h1, h2]
  obtain ⟨hv, hm⟩ := of_twoStrands_mem_part K k
  have hcv : (crossing ()).Valid := by decide
  have h3 := of_rewire_two_mem_part K wStackX hm (of_crossing_mem_part K) hv hcv cod_wStackX
  rw [← e]
  exact ⟨(hv.juxt (hcv.juxt valid_empty)).rewire wStackX, h3⟩

/-- **The diagrams of the family are arrow diagrams on the capped strand**: for a list `ks` of
numbers, the diagram on the capped strand with the word `wheelChains ks` is a valid diagram,
and an arrow diagram on the skeleton of the cap whose degree is the sum of the numbers
`k + 2` for `k` in the list. -/
theorem of_cappedWord_wheelChains_mem_part (ks : List ℕ) :
    (cappedWord (wheelChains ks)).Valid ∧
    of K true (cappedWord (wheelChains ks)) ∈
      part K true (wTFo.gen (Sum.inr (Sum.inr ()))).1 (ks.map (· + 2)).sum := by
  induction ks with
  | nil =>
    have e : cappedWord (wheelChains []) = (cap : Diagram Unit) := rfl
    rw [e]
    exact ⟨by decide, Submodule.mem_map_of_mem
      (gen_mem_combOn K _ (fun g => foamGen (Sum.inl g)) _ _ _ (Sum.inr (Sum.inr ())))⟩
  | cons k ks ih =>
    obtain ⟨hv, hm⟩ := of_twoStrands_chain_mem_part K k
    have h3 := of_rewire_two_mem_part K wClose hm ih.2 hv ih.1 cod_wClose
    rw [cappedWord_wheelChains_cons, List.map_cons, List.sum_cons]
    exact ⟨(hv.juxt (ih.1.juxt valid_empty)).rewire wClose, h3⟩

end ArrowSpace

end WFoamB
