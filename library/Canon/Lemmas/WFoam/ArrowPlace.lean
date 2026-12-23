import Canon.WFoam.ArrowFoam
import Canon.Lemmas.WFoam.ArrowAugmentation
import Canon.Lemmas.WFoam.ArrowFlowRel

/-!
# Arrow diagrams on strands placed on a foam skeleton

Placing arrow diagrams on `n` strands on edges of a valid skeleton without arrows respects
the relations, so it is a linear map from the algebra of arrow diagrams on strands to the
space of arrow diagrams on foam skeleta (`ArrowSpace.exists_placeMap`).

On the two edges that merge at a vertex the four placed diagrams with one arrow are told
apart by the weights of flows: for a flow with the values `a` on the outer edge and `b` on
the inner edge, the arrow from strand `i` to strand `j` has the weight of a tail on the edge
of `i` times that of a head on the edge of `j` (`ArrowFlow.exists_weight_place_arrow`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool) {n : ℕ}

/-- Placing on a valid skeleton without arrows descends to the algebra of arrow diagrams on
strands: there is a linear map to the space of arrow diagrams on foam skeleta that sends the
class of a combination of diagrams on strands to the class of the placed combination. -/
theorem exists_placeMap (s : Diagram Unit) (e : Fin n → End) (hs : s.Valid) (hb : s.Bare)
    (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i) :
    ∃ φ : ArrowAlgebra K n →ₗ[K] Raw K o, ∀ x : MonoidAlgebra K (StrandDiagram n),
      φ (ArrowAlgebra.mk K n x) = mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff) := by
  have h2 : Submodule.span K (ArrowRel K o) ≤ ideal K o :=
    Submodule.span_le.2 (subset_ideal K o)
  have hker : ∀ x y : MonoidAlgebra K (StrandDiagram n), ArrowAlgebra.mk K n x =
      ArrowAlgebra.mk K n y →
      mk K o (StrandDiagram.placeLin K s e x) = mk K o (StrandDiagram.placeLin K s e y) :=
    fun x y h => (Submodule.Quotient.eq _).2
      (h2 (StrandDiagram.placeLin_sub_mem_span K o s e hs hb he h))
  have hsurj : Function.Surjective (ArrowAlgebra.mk K n) := Ideal.Quotient.mk_surjective
  refine ⟨{ toFun := fun a => mk K o (StrandDiagram.placeLin K s e (Function.surjInv hsurj a))
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro a b
    rw [← map_add, ← map_add]
    refine hker _ _ ?_
    rw [map_add, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj]
  · intro c a
    rw [RingHom.id_apply, ← map_smul, ← map_smul]
    refine hker _ _ ?_
    rw [map_smul, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj]
  · intro x
    exact hker _ _ (Function.surjInv_eq hsurj _)

/-- Two valid diagrams that are equal as diagrams on a skeleton, their edges and closed
components listed in a different order, have the same class in the space of arrow
diagrams. -/
theorem of_eq_of_same {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    of K o d = of K o d' :=
  (Submodule.Quotient.eq _).2 (subset_ideal K o
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨d, d', hd, hd', Or.inl h, rfl⟩)))))))

/-- A linear map as in `exists_placeMap` sends the class of a diagram on strands to the class
of the placed diagram. -/
theorem placeMap_of (s : Diagram Unit) (e : Fin n → End) (φ : ArrowAlgebra K n →ₗ[K] Raw K o)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram n),
      φ (ArrowAlgebra.mk K n x) = mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff))
    (D : StrandDiagram n) :
    φ (ArrowAlgebra.of K D) = of K o (StrandDiagram.place s e D) := by
  unfold ArrowAlgebra.of of
  rw [hφ, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]

end ArrowSpace

namespace ArrowFlow

variable {K : Type*} [Field K]

/-- The pair of functions on the ends of the vertex at which two edges merge that takes the
value `a` along the outer edge, the value `b` along the inner edge and the value `a + b`
along the stem: a flow on the skeleton of the vertex. -/
def mergeFlow (a b : K × K) : End → K × K :=
  fun e => if e = End.tangle 0 ∨ e = End.leg 0 2 then a
    else if e = End.tangle 1 ∨ e = End.leg 0 1 then b else a + b

/-- The vertex at which two edges merge, with the word `wo` on the outer edge, the word `wi`
on the inner edge, no mark on the stem, and the arrows `cs`. -/
def mergeWords (wo wi : List Mark) (cs : List Unit) : Diagram Unit :=
  Diagram.mk 3 [true] 0 [(End.tangle 0, wo, End.leg 0 2), (End.tangle 1, wi, End.leg 0 1),
    (End.leg 0 0, [], End.tangle 2)] [] cs

/-- The weight of a valid diagram on the vertex at which two edges merge, without wens, for
the flow with the values `a` along the outer edge and `b` along the inner edge: the arrow
ends on the outer edge count as `a` says, a tail its first component and a head its second
one, and those on the inner edge as `b` says. -/
theorem V_mergeWords (a b : K × K) (wo wi : List Mark) (cs : List Unit)
    (hv : (mergeWords wo wi cs).Valid) (ho : wenCount wo = 0) (hi : wenCount wi = 0) :
    V (mergeFlow a b) (mergeWords wo wi cs) = wordWt a.1 a.2 wo * wordWt b.1 b.2 wi := by
  classical
  have t0 : mergeFlow a b (End.tangle 0) = a := if_pos (by decide)
  have t1 : mergeFlow a b (End.tangle 1) = b :=
    (if_neg (by decide)).trans (if_pos (by decide))
  have t2 : mergeFlow a b (End.tangle 2) = a + b :=
    (if_neg (by decide)).trans (if_neg (by decide))
  have l0 : mergeFlow a b (End.leg 0 0) = a + b :=
    (if_neg (by decide)).trans (if_neg (by decide))
  have l1 : mergeFlow a b (End.leg 0 1) = b :=
    (if_neg (by decide)).trans (if_pos (by decide))
  have l2 : mergeFlow a b (End.leg 0 2) = a := if_pos (by decide)
  have hst : (mergeWords wo wi cs).strands = [(End.tangle 0, wo, End.leg 0 2),
    (End.tangle 1, wi, End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] := rfl
  have hvs : (mergeWords wo wi cs).vertices = [true] := rfl
  have hk : KirL (mergeFlow a b) (mergeWords wo wi cs).vertices.length
      (mergeWords wo wi cs).strands := by
    intro v hv'
    have hv0 : v = 0 := by
      have : (mergeWords wo wi cs).vertices.length = 1 := rfl
      omega
    subst hv0
    have hm : (mergeWords wo wi cs).strands.map (fun s => s.2.2) =
        [End.leg 0 2, End.leg 0 1, End.tangle 2] := rfl
    have m0 : End.leg 0 0 ∉ (mergeWords wo wi cs).strands.map (fun s => s.2.2) := by
      rw [hm]
      decide
    have m1 : End.leg 0 1 ∈ (mergeWords wo wi cs).strands.map (fun s => s.2.2) := by
      rw [hm]
      decide
    have m2 : End.leg 0 2 ∈ (mergeWords wo wi cs).strands.map (fun s => s.2.2) := by
      rw [hm]
      decide
    rw [Fin.sum_univ_three, if_neg m0, if_pos m1, if_pos m2, l0, l1, l2]
    simp [add_comm]
  have hfl : SFlow (mergeFlow a b) (mergeWords wo wi cs).vertices
      (mergeWords wo wi cs).strands := by
    intro s hs
    rw [hst] at hs
    have hs' : s = (End.tangle 0, wo, End.leg 0 2) ∨ s = (End.tangle 1, wi, End.leg 0 1) ∨
        s = (End.leg 0 0, [], End.tangle 2) := by
      simpa using hs
    rcases hs' with rfl | rfl | rfl
    · simp [chi, hvs, tau_leg, ho, t0, l2]
    · simp [chi, hvs, tau_leg, hi, t1, l1]
    · simp [chi, hvs, tau_leg, wenCount, t2, l0]
  unfold V
  rw [if_pos ⟨hv, rfl, rfl, hk, hfl⟩, hst, hvs]
  simp [SWt, t0, t1, l0]

/-- Over a field in which `2` is not zero, the weights of the flows on the vertex at which
two edges merge tell the four diagrams with one arrow on the two edges apart: for every pair
of values `a` on the outer edge and `b` on the inner edge there is a linear functional on the
space of arrow diagrams whose value on the arrow from strand `i` to strand `j`, placed on the
two edges, is the weight of a tail on the edge of `i` times the weight of a head on the edge
of `j`. -/
theorem exists_weight_place_arrow (h2 : (2 : K) ≠ 0) (o : Bool) (a b : K × K) :
    ∃ φ : ArrowSpace.Raw K o →ₗ[K] K, ∀ i j : Fin 2,
      φ (ArrowSpace.of K o (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
        (StrandDiagram.arrow i j))) = (![a, b] i).1 * (![a, b] j).2 := by
  classical
  have p00 : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 0 0) = mergeWords [Mark.over 0, Mark.under 0] [] [()] := by
    decide
  have p01 : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 0 1) = mergeWords [Mark.over 0] [Mark.under 0] [()] := by
    decide
  have p10 : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 1 0) = mergeWords [Mark.under 0] [Mark.over 0] [()] := by
    decide
  have p11 : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 1 1) = mergeWords [] [Mark.over 0, Mark.under 0] [()] := by
    decide
  have c01 : cls K (mergeWords [Mark.over 0] [Mark.under 0] [()]) =
      cls K (mergeWords [Mark.over 0, Mark.under 0] [] [()]) := rfl
  have c10 : cls K (mergeWords [Mark.under 0] [Mark.over 0] [()]) =
      cls K (mergeWords [Mark.over 0, Mark.under 0] [] [()]) := rfl
  have c11 : cls K (mergeWords [] [Mark.over 0, Mark.under 0] [()]) =
      cls K (mergeWords [Mark.over 0, Mark.under 0] [] [()]) := rfl
  obtain ⟨φ, hφ⟩ := exists_weight h2 o (mergeFlow a b)
    (cls K (mergeWords [Mark.over 0, Mark.under 0] [] [()]))
  have h00 : φ (ArrowSpace.of K o (StrandDiagram.place (vertex true)
      ![End.tangle 0, End.tangle 1] (StrandDiagram.arrow 0 0))) = a.1 * a.2 := by
    rw [hφ, p00, if_pos rfl, V_mergeWords a b _ _ _ (by decide) rfl rfl]
    simp
  have h01 : φ (ArrowSpace.of K o (StrandDiagram.place (vertex true)
      ![End.tangle 0, End.tangle 1] (StrandDiagram.arrow 0 1))) = a.1 * b.2 := by
    rw [hφ, p01, if_pos c01, V_mergeWords a b _ _ _ (by decide) rfl rfl]
    simp
  have h10 : φ (ArrowSpace.of K o (StrandDiagram.place (vertex true)
      ![End.tangle 0, End.tangle 1] (StrandDiagram.arrow 1 0))) = b.1 * a.2 := by
    rw [hφ, p10, if_pos c10, V_mergeWords a b _ _ _ (by decide) rfl rfl]
    simp [mul_comm]
  have h11 : φ (ArrowSpace.of K o (StrandDiagram.place (vertex true)
      ![End.tangle 0, End.tangle 1] (StrandDiagram.arrow 1 1))) = b.1 * b.2 := by
    rw [hφ, p11, if_pos c11, V_mergeWords a b _ _ _ (by decide) rfl rfl]
    simp
  refine ⟨φ, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

end ArrowFlow

end WFoamB
