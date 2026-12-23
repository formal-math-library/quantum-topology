import Canon.Lemmas.WFoam.Classify.Generators
import Canon.Lemmas.WFoam.Symbol.AugSpan

/-!
# The value of an expansion on every orientable foam diagram

An expansion of orientable foams for the operations of Bar-Natan–Dancso II, Theorem 4.23, with
the series `V` on the vertex and `C` on the cap has on every valid diagram without wens the value
that these series give at its vertices, crossings and caps. So its values on the images of the
generators of knotted graphs in Theorem 4.27 are products of placed copies of `V` and `e^a`.

## Main results

* `WFoamB.IsHomomorphicExpansionOn.hasValue_standard`.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue StrandsPush

namespace IsHomomorphicExpansionOn

variable {K : Type*} [Field K] [CharZero K]
  {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}

/-- **The value on a valid diagram without wens** is the product of the boxes of the vertex and
cap series. -/
theorem hasValue_standard (hZ : IsHomomorphicExpansionOn K
    capFreeWenjugationPositiveDiscOperations Z)
    (hg : ∀ α x, IsGroupLike K true (Z α x)) {V : Series K 2} (hV : IsVertexValue K true Z V)
    {C : Series K 1}
    (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Z))
    {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree) :
    HasValueO Z d (value K true (BoxValues.standard (fun _ => V) C) d) := by
  have hop := isOpCompatible_wTFo (Z := Z) (fun _ => False) fun β a hb => hZ.2 β a <| by
    rcases β with D | ⟨i, s⟩
    · exact wire_mem_capFreeWenjugationPositiveDiscOperations D
    · exact (hb i s rfl).elim
  have hcap : HasValueO Z WFoamB.cap
      (value K true (BoxValues.standard (fun _ => V) C) WFoamB.cap) :=
    ⟨(capGen true).1, (capGen true).2, rfl, funext fun m => by
      rw [value_cap]
      exact hC m⟩
  refine (show ClosedUnderGluing fun d => HasValueO Z d
      (value K true (BoxValues.standard (fun _ => V) C) d) from ?_).of_valid hd (Or.inr hw)
  constructor
  · intro a b ha hb h hval
    rw [← value_same K true _ ha hb h]
    exact hval.congr (Cong.of _ _ ⟨ha, hb, Or.inl h⟩)
  · intro a b ha hb hA hB
    have h := hA.rewire_two hop WFoamB.emptyWiring hB
    rw [properJuxt_of_valid ha hb,
      properOp_of_valid (ha.juxt hb) (by rw [rewire_emptyWiring]; exact ha.juxt hb),
      rewire_emptyWiring] at h
    convert h using 1
    conv_lhs => rw [← rewire_emptyWiring (Diagram.juxt a b)]
    rw [value_rewire K true _ (ha.juxt hb), value_juxt K true _ ha hb, BoxValues.shift_standard]
    funext m
    simp only [juxtSeries, map_sum]
  · intro ins out D a ha _ hA
    rw [value_rewire K true _ ha]
    have h := hA.rewire hop D
    rwa [properOp_of_valid ha (ha.rewire D)] at h
  · have h := hasValue_rewire_empty hop WFoamB.emptyWiring
    rw [properOp_of_valid valid_empty (by rw [rewire_emptyWiring]; exact valid_empty),
      rewire_emptyWiring] at h
    convert h using 1
    rw [← rewire_emptyWiring (Diagram.empty : Diagram Bool), value_rewire K true _ valid_empty,
      value_empty]
    funext m
    split_ifs with hm
    · simp [hm]
    · simp [hm]
  · intro s
    rw [value_crossing]
    exact ⟨_, (wTFo.gen (Sum.inl s)).2, rfl,
      hZ.crossing_value wire_mem_capFreeWenjugationPositiveDiscOperations (fun g => hg _ _) s⟩
  · exact hZ.hasValue_vertexOf hV C
  · exact hcap
  · have h := hZ.hasValue_switchEdge (d := WFoamB.cap) (by decide) hcap (End.cap 0)
      (switch_mem_capFreeWenjugationPositiveDiscOperations _)
    rwa [switchEdge_cap] at h

end IsHomomorphicExpansionOn

end WFoamB
