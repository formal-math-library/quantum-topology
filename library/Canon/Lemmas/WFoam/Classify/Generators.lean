import Canon.Lemmas.WFoam.Eval.GeneratorValue
import Canon.Lemmas.WFoam.Unique.CrossingValue
import Canon.Lemmas.WFoam.Unique.Determined
import Canon.Lemmas.WFoam.VertexPushMap

/-!
# The values on all generators from those on the vertex and the cap

An expansion of orientable foams that commutes with the operations of Theorem 4.23 of Bar-Natan
and Dancso, *Finite type invariants of w-knotted objects II*, has on every crossing, vertex and
cap the product of the boxes of its vertex series `V` and its cap series `C`: the vertices of
all directions come from the positive one by switches, those of negative type by wenjugation,
which is allowed as vertices have no caps. Hence `V` and `C` determine the expansion.

## Main results

* `WFoamB.ArrowSpace.value_crossing`: the value of the standard boxes on a crossing.
* `WFoamB.ArrowSpace.eq_of_isVertexValue`: the value on the vertex is unique.
* `WFoamB.IsHomomorphicExpansionOn.hasValue_aux`: the value after an allowed operation.
* `WFoamB.IsHomomorphicExpansionOn.hasValue_vertexOf`,
  `WFoamB.IsHomomorphicExpansionOn.eq_of_isVertexValue_of_isPlacedOnStrands`.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue StrandsPush

variable {K : Type*} [Field K] [CharZero K]

namespace FoamValue

/-- The sequence `y` is the value on the diagram `d` of a family on the orientable foams. -/
abbrev HasValueO (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (d : Diagram Bool) (y : ℕ → Raw K true) : Prop :=
  HasValue (M := ORel) (u := ofoamAux) (G := fun g => foamGen (Sum.inl g))
    (fun β x m => (Z β x m).1) d y

end FoamValue

namespace ArrowSpace

/-- The value on a crossing. -/
theorem value_crossing (o : Bool) (W : ℕ → Series K 2) (C : Series K 1) (b : Bool) :
    value K o (BoxValues.standard W C) (WFoamB.crossing b) =
      fillSeries K o (parallel false 2).frame (crossingSeries K b) := by
  let d : Diagram Bool := WFoamB.crossing b
  have : IsEmpty (Fin d.vertices.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 2 :=
    { toFun := fun x => x.elim (fun p => p.2) Fin.elim0
      invFun := fun j => Sum.inl (Sum.inl ⟨0, Nat.one_pos⟩, j)
      left_inv := by
        rintro (⟨c | v, j⟩ | k)
        · exact congrArg (fun c => Sum.inl (Sum.inl c, j)) (Fin.ext (Nat.lt_one_iff.1 c.2).symm)
        · exact v.elim0
        · exact k.elim0
      right_inv := fun j => rfl }
  have hd : d.Valid := by cases b <;> decide
  change value K o (BoxValues.standard W C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      {Sum.inl (Sum.inl ⟨0, Nat.one_pos⟩)} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun x _ => by
      rcases x with (c | v) | k
      · exact congrArg (fun c => Sum.inl (Sum.inl c)) (Fin.ext (Nat.lt_one_iff.1 c.2))
      · exact v.elim0
      · exact k.elim0⟩
  have hX : (BoxValues.standard W C).two d (Sum.inl ⟨0, Nat.one_pos⟩) = crossingSeries K b := rfl
  have hp : boxProd e.toEmbedding ((BoxValues.standard W C).two d)
      ((BoxValues.standard W C).one d) = crossingSeries K b := by
    unfold boxProd
    simp only [hu, Finset.noncommProd_singleton, boxTerm, hX]
    exact placeSeries_id _ _
  rw [hp]
  have hF : (d.frameWith fun x => (d.slotAt x).map e) = (parallel false 2).frame := rfl
  rw [hF]

end ArrowSpace

namespace ArrowSpace

omit [CharZero K] in
/-- **The value on the vertex is unique**, as placing on the vertex is one to one. -/
theorem eq_of_isVertexValue
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    {V V' : Series K 2} (hV : IsVertexValue K true Z V) (hV' : IsVertexValue K true Z V') :
    V = V' := by
  obtain ⟨Φ, hΦ, hx⟩ := exists_vertexPush K
  refine GradedCompletion.ext fun m => ?_
  obtain ⟨x, e, hy⟩ := hV m
  obtain ⟨x', e', hy'⟩ := hV' m
  rw [← e, ← e', ← hx x, ← hx x', ← sub_eq_zero, ← map_sub]
  have h := (Submodule.Quotient.eq _).1 (hy.trans hy'.symm)
  rw [ideal_eq_span] at h
  exact (Submodule.span_le.2 fun r hr => hΦ r hr : Submodule.span K _ ≤ LinearMap.ker Φ) h

/-- The skeleton of the cap is the capped strand. -/
theorem isOnSkeleton_capGen : IsOnSkeleton true (capGen true).1 (strands true 1) := by
  change Quot.mk _ _ = _
  exact congrArg (Quot.mk _) (by decide)

end ArrowSpace

namespace IsHomomorphicExpansionOn

variable {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}

section

variable {P : Set oSkeletonSig.2.1} (hZ : IsHomomorphicExpansionOn K P Z)

include hZ

omit [CharZero K] in
/-- The value after an auxiliary operation that is allowed on the skeleton of the diagram. -/
theorem hasValue_aux {d : Diagram Bool} {y : ℕ → Raw K true}
    (h : HasValueO Z d y)
    (hd : d.Valid) {i : (End ⊕ End ⊕ End) ⊕ Unit}
    (hi : ∀ s : oSkeletonSig.Kind, IsOnSkeleton true s d.skeleton → Sum.inr (i, s) ∈ P) :
    HasValueO Z
      (ofoamAux i d) (fun m => ArrowSpace.aux K true i (y m)) := by
  obtain ⟨β, x, hx, rfl⟩ := h
  have hs : IsOnSkeleton true β d.skeleton := by
    change Quot.mk _ _ = β.1
    rw [skeleton_unit_skeleton]
    exact (mk_skeleton_eq_mk d hd).trans ((congrArg FoamClass.skeleton hx.symm).trans x.2.2)
  refine ⟨_, wTFo.op (Sum.inr (i, β)) fun j => Fin.cases x (fun l => l.elim0) j, ?_, ?_⟩
  · change FoamClass.aux i x.1 = _
    rw [hx]
    exact congrArg (Quot.mk _) (properOp_of_valid hd (valid_ofoamAux hd i))
  · funext m
    exact congrArg Subtype.val (congrFun (hZ.2 (Sum.inr (i, β)) _ (hi β hs)) m)

/-- The switch of an edge carries standard values to standard values. -/
theorem hasValue_switchEdge {V : Series K 2} {C : Series K 1} {d : Diagram Bool} (hd : d.Valid)
    (h : HasValueO Z d
      (value K true (BoxValues.standard (fun _ => V) C) d))
    (ε : End) (hP : ∀ s, Sum.inr (Sum.inl (Sum.inl ε), s) ∈ P) :
    HasValueO Z (switchEdge ε d)
      (value K true (BoxValues.standard (fun _ => V) C) (switchEdge ε d)) := by
  rw [value_switchEdge K true _ _ hd]
  exact hZ.hasValue_aux h hd fun s _ => hP s

end

variable (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)

omit [CharZero K] in
/-- Wiring diagrams are operations of Theorem 4.23. -/
theorem wire_mem_capFreeWenjugationPositiveDiscOperations (D) :
    Sum.inl D ∈ capFreeWenjugationPositiveDiscOperations :=
  ⟨fun _ h => absurd h Sum.inl_ne_inr, fun _ _ h => absurd h Sum.inl_ne_inr⟩

omit [CharZero K] in
/-- Switches are operations of Theorem 4.23. -/
theorem switch_mem_capFreeWenjugationPositiveDiscOperations (ε : End) (s) :
    Sum.inr (Sum.inl (Sum.inl ε), s) ∈ capFreeWenjugationPositiveDiscOperations :=
  ⟨fun _ h => absurd (Prod.mk.inj (Sum.inr.inj h)).1 Sum.inl_ne_inr,
    fun _ _ h => absurd (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj h)).1) Sum.inl_ne_inr⟩

include hZ

/-- **The values on the vertices of both types and all directions** are the standard ones of
the series of the positive vertex. -/
theorem hasValue_vertexOf {V : Series K 2} (hV : IsVertexValue K true Z V) (C : Series K 1)
    (t a b c : Bool) :
    HasValueO Z (vertexOf t a b c)
      (value K true (BoxValues.standard (fun _ => V) C) (vertexOf t a b c)) := by
  -- the switches reach all directions from one
  have hall : ∀ {t a₀ b₀ c₀}, HasValueO Z (vertexOf t a₀ b₀ c₀)
      (value K true (BoxValues.standard (fun _ => V) C) (vertexOf t a₀ b₀ c₀)) →
      ∀ a b c, HasValueO Z
        (vertexOf t a b c)
        (value K true (BoxValues.standard (fun _ => V) C) (vertexOf t a b c)) := by
    intro t a₀ b₀ c₀ h a b c
    have hval : ∀ t a b c : Bool, (vertexOf t a b c : Diagram Bool).Valid := by decide
    have e₀ : ∀ t a b c : Bool,
        switchEdge (End.leg 0 0) (vertexOf t a b c) = vertexOf t (!a) b c := by decide
    have e₁ : ∀ t a b c : Bool,
        switchEdge (End.leg 0 1) (vertexOf t a b c) = vertexOf t a (!b) c := by decide
    have e₂ : ∀ t a b c : Bool,
        switchEdge (End.leg 0 2) (vertexOf t a b c) = vertexOf t a b (!c) := by decide
    have key : ∀ {a₀ b₀ c₀}, HasValueO Z (vertexOf t a₀ b₀ c₀)
        (value K true (BoxValues.standard (fun _ => V) C) (vertexOf t a₀ b₀ c₀)) →
        ∀ l : Leg, HasValueO Z
          (switchEdge (End.leg 0 l) (vertexOf t a₀ b₀ c₀))
          (value K true (BoxValues.standard (fun _ => V) C)
            (switchEdge (End.leg 0 l) (vertexOf t a₀ b₀ c₀))) := fun h l =>
      hZ.hasValue_switchEdge (hval _ _ _ _) h _
          (switch_mem_capFreeWenjugationPositiveDiscOperations _)
    have h₁ : HasValueO Z
        (vertexOf t a b₀ c₀)
        (value K true (BoxValues.standard (fun _ => V) C) (vertexOf t a b₀ c₀)) := by
      rcases Bool.eq_or_eq_not a a₀ with rfl | rfl
      · exact h
      · exact e₀ t a₀ b₀ c₀ ▸ key h 0
    have h₂ : HasValueO Z
        (vertexOf t a b c₀)
        (value K true (BoxValues.standard (fun _ => V) C) (vertexOf t a b c₀)) := by
      rcases Bool.eq_or_eq_not b b₀ with rfl | rfl
      · exact h₁
      · exact e₁ t a b₀ c₀ ▸ key h₁ 1
    rcases Bool.eq_or_eq_not c c₀ with rfl | rfl
    · exact h₂
    · exact e₂ t a b c₀ ▸ key h₂ 2
  -- the positive vertex
  have hpos : HasValueO Z
      (vertexOf true true false false)
      (value K true (BoxValues.standard (fun _ => V) C) (vertexOf true true false false)) := by
    change HasValueO Z (WFoamB.vertex true) (value K true _ (WFoamB.vertex true))
    refine ⟨(vertexGen true).1, (vertexGen true).2, rfl, funext fun m => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hV m
    rw [value_vertex]
    exact hx'.symm.trans (Eq.trans (by rfl) (congrArg (placeMap K true _ _ _ _ _) hx))
  cases t
  · -- wenjugation gives the negative one
    have hd : (WFoamB.vertex true : Diagram Bool).Valid := by decide
    have h := hZ.hasValue_aux (d := WFoamB.vertex true)
      (y := value K true (BoxValues.standard (fun _ => V) C) (WFoamB.vertex true)) hpos hd
      (i := Sum.inr ()) fun s hs =>
      ⟨fun s' e => ⟨WFoamB.vertex true, by
        obtain rfl : s = s' := (Prod.mk.inj (Sum.inr.inj e)).2
        rw [← (hs : Quot.mk _ _ = s.1), skeleton_unit_skeleton, mk_skeleton_eq_mk _ hd], rfl⟩,
      fun _ _ e => absurd (Prod.mk.inj (Sum.inr.inj e)).1 Sum.inr_ne_inl⟩
    have hw : ofoamAux (Sum.inr ()) (WFoamB.vertex true) = WFoamB.wenjugate (vertex true) := rfl
    rw [hw, value_standard_congr_cap K true _ C
      (tailSignSeries K (fun _ => true) C)
      (show (WFoamB.vertex true : Diagram Bool).caps = 0 from rfl),
      ← value_wenjugate K true _ C hd] at h
    let D : WiringDiagram [[false, false, true]] [true, false, false] :=
      WiringDiagram.ofList [5, 4, 3, 2, 1, 0] 0 (by decide)
    have hop := isOpCompatible_wTFo (Z := Z) (fun _ => False) fun β a hb => hZ.2 β a <| by
      rcases β with D | ⟨i, s⟩
      · exact wire_mem_capFreeWenjugationPositiveDiscOperations D
      · exact (hb i s rfl).elim
    have hwv : (WFoamB.wenjugate (vertex true)).Valid := by decide
    have h' := h.rewire hop D
    rw [properOp_of_valid hwv (hwv.rewire D), ← value_rewire K true _ hwv D] at h'
    have hS : Same (Diagram.rewire D (WFoamB.wenjugate (vertex true)))
        (vertexOf false true false false) := by decide
    have hv' : (vertexOf false true false false : Diagram Bool).Valid := by decide
    rw [value_same K true _ (hwv.rewire D) hv' hS] at h'
    exact hall (h'.congr (Cong.of _ _ ⟨hwv.rewire D, hv', Or.inl hS⟩)) a b c
  · exact hall hpos a b c

/-- **The series of the vertex and of the cap determine the expansion.** -/
theorem eq_of_isVertexValue_of_isPlacedOnStrands
    {Z' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ' : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z')
    (hg : ∀ α x, IsGroupLike K true (Z α x)) (hg' : ∀ α x, IsGroupLike K true (Z' α x))
    {V : Series K 2} (hV : IsVertexValue K true Z V) (hV' : IsVertexValue K true Z' V)
    {C : Series K 1}
    (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Z))
    (hC' : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C
      (capValue K true Z')) :
    Z = Z' := by
  refine eq_of_gen (K := K) (P := capFreeWenjugationPositiveDiscOperations)
    (fun β hβ => ⟨fun s e => ?_, fun ε s e => ?_⟩)
    hZ hZ' fun g => ?_
  · exact absurd (hβ _ _ e) Sum.inr_ne_inl
  · exact absurd (Sum.inl.inj (hβ _ _ e)) Sum.inr_ne_inl
  · funext m
    refine Subtype.ext ?_
    rcases g with s | ⟨t, a, b, c⟩ | u
    · exact (congrFun (hZ.crossing_value wire_mem_capFreeWenjugationPositiveDiscOperations
        (fun g => hg _ _) s)
        m).trans (congrFun (hZ'.crossing_value wire_mem_capFreeWenjugationPositiveDiscOperations
          (fun g => hg' _ _) s) m).symm
    · exact congrFun (((hasValue_gen (Z := fun β x m => (Z β x m).1)
        (Sum.inr (Sum.inl (t, a, b, c)))).unique
        (hZ.hasValue_vertexOf hV C t a b c)).trans
          ((hasValue_gen (Sum.inr (Sum.inl (t, a, b, c)))).unique
            (hZ'.hasValue_vertexOf hV' C t a b c)).symm) m
    · exact (hC m).trans (hC' m).symm

end IsHomomorphicExpansionOn

end WFoamB
