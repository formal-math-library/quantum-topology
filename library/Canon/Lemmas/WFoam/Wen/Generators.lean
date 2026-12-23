import Canon.Lemmas.WFoam.Classify.Generators
import Canon.Lemmas.WFoam.VertexPushWen

/-!
# The values of an expansion of w-tangled foams on the vertices and the cap

A homomorphic expansion of w-tangled foams has on every vertex and on the cap the product of
the boxes of its vertex series `V` and its cap series `C`, as in the proof of Theorem 4.8 of
Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*: the vertices of all
directions come from the positive one by switches, and the vertex composed with a wen at every
end is the negative one by TV. The cap composed with a wen is the cap by CW, so its series can
be replaced by its wenjugate.

## Main results

* `WFoamB.ArrowSpace.eq_of_isVertexValue_wTF`: the value on the vertex is unique.
* `WFoamB.IsHomomorphicExpansion.hasValue_vertexOf`,
  `WFoamB.FoamValue.hasValueW_cap`.
* `WFoamB.IsHomomorphicExpansion.isPlacedOnStrands_tailSignSeries`: the cap is its own
  wenjugate.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue StrandsPush

variable {K : Type*} [Field K]

namespace FoamValue

/-- The sequence `y` is the value on the diagram `d` of a family on the w-tangled foams. -/
abbrev HasValueW (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (d : Diagram Bool) (y : ℕ → Raw K false) : Prop :=
  HasValue (M := WRel) (u := foamAux) (G := foamGen) (fun β x m => (Z β x m).1) d y

/-- The value on the cap is the standard one of the cap series. -/
theorem hasValueW_cap [CharZero K]
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    {V : Series K 2} {C : Series K 1}
    (hC : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1)) C
      (capValue K false Z)) :
    HasValueW Z WFoamB.cap (value K false (BoxValues.standard (fun _ => V) C) WFoamB.cap) := by
  refine ⟨(capGen false).1, (capGen false).2, rfl, funext fun m => ?_⟩
  rw [value_cap]
  exact hC m

end FoamValue

namespace ArrowSpace

/-- **The value on the vertex is unique**, as placing on the vertex is one to one also beside
wens. -/
theorem eq_of_isVertexValue_wTF
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    {V V' : Series K 2} (hV : IsVertexValue K false Z V) (hV' : IsVertexValue K false Z V') :
    V = V' := by
  refine GradedCompletion.ext fun m => ?_
  obtain ⟨x, e, hy⟩ := hV m
  obtain ⟨x', e', hy'⟩ := hV' m
  refine injective_of_place_vertex_wen K (placeMap K false (WFoamB.vertex true)
    ![End.tangle 0, End.tangle 1] (by decide) (by decide) (by decide)) (fun _ => rfl) ?_
  rw [← e, ← e']
  exact hy.trans hy'.symm

end ArrowSpace

namespace IsHomomorphicExpansion

variable [CharZero K] {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
  (hZ : IsHomomorphicExpansion K Z)

include hZ

omit [CharZero K] in
/-- The values on a foam without wens and on the foam with a wen at every end are wenjugate. -/
theorem hasValue_withEndWens {d : Diagram Bool} (hd : d.Valid) (hw : Mark.wen ∉ d.marks)
    {β : oSkeletonSig.Kind} (y₀ : wTFo.Obj β) (hy₀ : y₀.1 = Quot.mk _ d)
    {y y' : ℕ → Raw K false} (h : HasValueW Z d y) (h' : HasValueW Z (withEndWens d) y') :
    y' = fun m => ArrowSpace.aux K false (Sum.inr ()) (y m) := by
  obtain ⟨α, x, hx, rfl⟩ := h
  obtain ⟨α', x', hx', rfl⟩ := h'
  exact funext (hZ.2.2 β y₀ d hd hw hy₀ α α' x x' hx hx')

omit [CharZero K] in
/-- The value after an auxiliary operation. -/
theorem hasValue_aux {d : Diagram Bool} {y : ℕ → Raw K false} (h : HasValueW Z d y)
    (hd : d.Valid) (i : End ⊕ End ⊕ End) :
    HasValueW Z (foamAux i d) (fun m => ArrowSpace.aux K false (Sum.inl i) (y m)) := by
  have h' := h.aux (isOpCompatible_wTF hZ.2.1) i trivial
  have hv : (foamAux i d).Valid := valid_ofoamAux hd (Sum.inl i)
  rwa [properOp_of_valid hd hv] at h'

/-- **The values on the vertices of both types and all directions** are the standard ones of
the series of the positive vertex. -/
theorem hasValue_vertexOf {V : Series K 2} (hV : IsVertexValue K false Z V) (C : Series K 1)
    (t a b c : Bool) :
    HasValueW Z (vertexOf t a b c)
      (value K false (BoxValues.standard (fun _ => V) C) (vertexOf t a b c)) := by
  set X := BoxValues.standard (fun _ : ℕ => V) C with hX
  have hall : ∀ {t a₀ b₀ c₀}, HasValueW Z (vertexOf t a₀ b₀ c₀)
      (value K false X (vertexOf t a₀ b₀ c₀)) →
      ∀ a b c, HasValueW Z (vertexOf t a b c) (value K false X (vertexOf t a b c)) := by
    intro t a₀ b₀ c₀ h a b c
    have hval : ∀ t a b c : Bool, (vertexOf t a b c : Diagram Bool).Valid := by decide
    have e₀ : ∀ t a b c : Bool,
        switchEdge (End.leg 0 0) (vertexOf t a b c) = vertexOf t (!a) b c := by decide
    have e₁ : ∀ t a b c : Bool,
        switchEdge (End.leg 0 1) (vertexOf t a b c) = vertexOf t a (!b) c := by decide
    have e₂ : ∀ t a b c : Bool,
        switchEdge (End.leg 0 2) (vertexOf t a b c) = vertexOf t a b (!c) := by decide
    have key : ∀ {a₀ b₀ c₀}, HasValueW Z (vertexOf t a₀ b₀ c₀)
        (value K false X (vertexOf t a₀ b₀ c₀)) →
        ∀ l : Leg, HasValueW Z (switchEdge (End.leg 0 l) (vertexOf t a₀ b₀ c₀))
          (value K false X (switchEdge (End.leg 0 l) (vertexOf t a₀ b₀ c₀))) := fun h l => by
      rw [hX, value_switchEdge K false _ _ (hval _ _ _ _)]
      exact hZ.hasValue_aux h (hval _ _ _ _) (Sum.inl _)
    have h₁ : HasValueW Z (vertexOf t a b₀ c₀) (value K false X (vertexOf t a b₀ c₀)) := by
      rcases Bool.eq_or_eq_not a a₀ with rfl | rfl
      · exact h
      · exact e₀ t a₀ b₀ c₀ ▸ key h 0
    have h₂ : HasValueW Z (vertexOf t a b c₀) (value K false X (vertexOf t a b c₀)) := by
      rcases Bool.eq_or_eq_not b b₀ with rfl | rfl
      · exact h₁
      · exact e₁ t a b₀ c₀ ▸ key h₁ 1
    rcases Bool.eq_or_eq_not c c₀ with rfl | rfl
    · exact h₂
    · exact e₂ t a b c₀ ▸ key h₂ 2
  have hpos : HasValueW Z (WFoamB.vertex true) (value K false X (WFoamB.vertex true)) := by
    refine ⟨(vertexGen false).1, (vertexGen false).2, rfl, funext fun m => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hV m
    rw [hX, value_vertex]
    exact hx'.symm.trans (Eq.trans (by rfl) (congrArg (placeMap K false _ _ _ _ _) hx))
  cases t
  · -- TV and the wenjugation clause give the negative one
    have hop := isOpCompatible_wTF hZ.2.1
    let D : WiringDiagram [[true, false, false]] [false, false, true] :=
      WiringDiagram.ofList [5, 4, 3, 2, 1, 0] 0 (by decide)
    let D' : WiringDiagram [[false, false, true]] [true, false, false] :=
      WiringDiagram.ofList [5, 4, 3, 2, 1, 0] 0 (by decide)
    have hf : (vertexOf false true false false : Diagram Bool).Valid := by decide
    have hwv : (WFoamB.wenjugate (vertex true)).Valid := by decide
    obtain ⟨y, hy⟩ : ∃ y, HasValueW Z (WFoamB.wenjugate (vertex true)) y := by
      have h := ((hasValue_gen (Z := fun β x m => (Z β x m).1)
        (Sum.inl (Sum.inr (Sum.inl (false, true, false, false))))).rewire hop D)
      rw [show foamGen (Sum.inl (Sum.inr (Sum.inl (false, true, false, false)))) =
        vertexOf false true false false from rfl, properOp_of_valid hf (hf.rewire D)] at h
      exact ⟨_, h.congr (Cong.of _ _ (Or.inl ⟨hf.rewire D, hwv, Or.inl (by decide)⟩))⟩
    have htv : WRel (withEndWens (WFoamB.vertex true)) (WFoamB.wenjugate (vertex true)) := by
      decide +kernel
    have e := hZ.hasValue_withEndWens (d := WFoamB.vertex true) (by decide) (by decide)
      (vertexGen true).2 rfl hpos (hy.congr ((Cong.of _ _ htv).symm _ _))
    rw [hX, value_standard_congr_cap K false _ C (tailSignSeries K (fun _ => true) C)
        (show (WFoamB.vertex true : Diagram Bool).caps = 0 from rfl),
      ← value_wenjugate K false _ C (show (WFoamB.vertex true : Diagram Bool).Valid by decide)] at e
    subst e
    have h' := hy.rewire hop D'
    rw [properOp_of_valid hwv (hwv.rewire D'), ← value_rewire K false _ hwv D'] at h'
    have hS : Same (Diagram.rewire D' (WFoamB.wenjugate (vertex true)))
        (vertexOf false true false false) := by decide
    rw [value_same K false _ (hwv.rewire D') hf hS] at h'
    exact hall (h'.congr (Cong.of _ _ (Or.inl ⟨hwv.rewire D', hf, Or.inl hS⟩))) a b c
  · exact hall hpos a b c

/-- **The cap is its own wenjugate**: a series of the cap may be replaced by its wenjugate, as
the cap composed with a wen is the cap by CW. -/
theorem isPlacedOnStrands_tailSignSeries {C : Series K 1}
    (hC : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1)) C
      (capValue K false Z)) :
    IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
      (tailSignSeries K (fun _ => true) C) (capValue K false Z) := by
  have hd : (WFoamB.cap : Diagram Bool).Valid := by decide
  have hcap := hasValueW_cap (V := 1) hC
  have hcw : WRel (withEndWens (WFoamB.cap : Diagram Bool)) WFoamB.cap := by decide +kernel
  have e := hZ.hasValue_withEndWens hd (by decide) (capGen true).2 rfl hcap
    (hcap.congr ((Cong.of _ _ hcw).symm _ _))
  have e2 := value_wenjugate K false (fun _ => (1 : Series K 2))
    (tailSignSeries K (fun _ => true) C) hd
  rw [tailSignSeries_tailSignSeries, show WFoamB.wenjugate (WFoamB.cap : Diagram Bool) =
    WFoamB.cap from by decide] at e2
  intro m
  have := congrFun (e.trans e2.symm) m
  rw [value_cap, value_cap] at this
  exact (hC m).trans this

end IsHomomorphicExpansion

end WFoamB
