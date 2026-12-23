import Canon.Lemmas.WFoam.ArrowSplit

/-!
# Wenjugation of arrow diagrams is an involution

Wenjugation of arrow diagrams multiplies a diagram by `-1` for every arrow tail and exchanges
the two types of vertices. Applied twice to a valid diagram it gives the diagram back: the
types of the vertices are exchanged twice and the sign is squared
(`ArrowFlow.auxLin_wenjugate_wenjugate_single`). Every element of a space of arrow diagrams
on a foam skeleton is the class of a combination of valid diagrams, so wenjugation is an
involution on these spaces (`ArrowFlow.aux_wenjugate_wenjugate`). A tuple that is no valid
diagram is sent to zero, so the statement is one about the elements of these spaces, not
about all formal combinations of tuples.
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-- Exchanging the two types of vertices twice gives the diagram back. -/
theorem setVertices_not_not (d : Diagram Unit) :
    (d.setVertices (d.vertices.map not)).setVertices
      ((d.setVertices (d.vertices.map not)).vertices.map not) = d := by
  obtain ⟨n, vs, c, ss, ls, cs⟩ := d
  change (n, (vs.map not).map not, c, ss, ls, cs) = (n, vs, c, ss, ls, cs)
  rw [List.map_map, show (not ∘ not) = id from funext Bool.not_not, List.map_id]

/-- Wenjugation, applied twice to a valid diagram, gives the diagram back. -/
theorem auxLin_wenjugate_wenjugate_single {d : Diagram Unit} (hd : d.Valid) :
    ArrowSpace.auxLin K (Sum.inr ()) (ArrowSpace.auxLin K (Sum.inr ()) (Finsupp.single d 1)) =
      Finsupp.single d 1 := by
  have hd' : (d.setVertices (d.vertices.map not)).Valid :=
    (valid_setVertices d _ (List.length_map _)).2 hd
  have h : ∀ e : Diagram Unit, e.Valid → ArrowSpace.auxLin K (Sum.inr ()) (Finsupp.single e 1) =
      Finsupp.single (e.setVertices (e.vertices.map not))
        (((-1 : ℤ) ^ e.marks.countP ArrowOp.isTail : ℤ) : K) := by
    intro e he
    rw [auxLin_eq, termLin_single, if_pos he]
    simp [ArrowOp.aux, ArrowOp.wenjugate, ArrowRel.formalSum]
  rw [h d hd, ← mul_one ((((-1 : ℤ) ^ d.marks.countP ArrowOp.isTail : ℤ) : K)),
    ← smul_eq_mul, ← Finsupp.smul_single, map_smul, h _ hd', setVertices_not_not,
    Finsupp.smul_single, smul_eq_mul]
  congr 1
  rw [marks_setVertices]
  push_cast
  exact neg_one_pow_mul_self K _

/-- Wenjugation is an involution on the combinations of valid diagrams. -/
theorem auxLin_wenjugate_wenjugate {x : Diagram Unit →₀ K} (hx : x ∈ validSpan K) :
    ArrowSpace.auxLin K (Sum.inr ()) (ArrowSpace.auxLin K (Sum.inr ()) x) = x := by
  rw [mem_validSpan] at hx
  have h : x = ∑ d ∈ x.support, x d • Finsupp.single d (1 : K) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    exact Finset.sum_congr rfl fun d _ => by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_smul, map_smul, auxLin_wenjugate_wenjugate_single (hx d hd)]

/-- **Wenjugation is an involution** on the arrow diagrams on a foam skeleton: applied twice
to an element of the space of arrow diagrams with `m` arrows on the skeleton `s`, it gives
the element back. -/
theorem aux_wenjugate_wenjugate (o : Bool) (s : (foamSig o).Kind) (m : ℕ)
    {x : ArrowSpace.Raw K o} (hx : x ∈ ArrowSpace.part K o s m) :
    ArrowSpace.aux K o (Sum.inr ()) (ArrowSpace.aux K o (Sum.inr ()) x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (ArrowSpace.ideal K o) x
  change ArrowSpace.mk K o y ∈ _ at hx
  change ArrowSpace.mk K o
    (ArrowSpace.auxLin K (Sum.inr ()) (ArrowSpace.auxLin K (Sum.inr ()) y)) = ArrowSpace.mk K o y
  rw [auxLin_wenjugate_wenjugate (mem_validSpan.2 (valid_of_mk_mem_part o s m hx))]

end ArrowFlow

end WFoamB
