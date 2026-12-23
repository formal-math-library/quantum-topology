import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketKink
import Canon.Other.Proofs.Lemmas.Knot.Cable.Grid
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.CableTurns
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspWord

/-!
# The cabled clasp goes into the box

The bracket of the cable with `j` parallels of a doubled diagram is the state sum of the cable
with `j + j` parallels of the cut diagram with the clasp tangle in its box.

## Main results

* `Canon.WhiteheadDouble.kauffmanBracket_cable_whiteheadDouble`
-/

noncomputable section

open LaurentPolynomial CategoryTheory

namespace Canon.WhiteheadDouble

/-- Without parallels the clasp tangle is empty. -/
theorem claspTangle_zero {R : Type*} [CommRing R] (a b d : R) (σ : Bool) :
    claspTangle a b d σ 0 = 𝟙 (TLCat.of d 0) := by
  have h : ∀ M : PlanarMatching 0 0, TL.diagram d M = 𝟙 (TLCat.of d 0) := fun M => by
    rw [← TL.diagram_id]
    congr 1
    refine PlanarMatching.ext (funext fun x => ?_)
    rcases x with i | i <;> exact i.elim0
  have hl : gridLines 0 = [] := rfl
  simp only [claspTangle, hl, List.map_nil, List.append_nil, crossingWord, List.foldr_nil]
  erw [h, h, Category.id_comp, Category.id_comp]

variable (K : CutDiagram) (σ : Bool)

/-- The bracket of the cable of a doubled diagram is the state sum of the cable of the cut diagram
with the clasp tangle in its box. -/
theorem kauffmanBracket_cable_whiteheadDouble {D : LinkDiagram}
    (hiso : D.toUnorientedDiagram.IsIso (K.whiteheadDouble σ)) {R : Type*} [Field R] {a b d : R}
    (φ : ℤ[T;T⁻¹] →+* R) (ha : φ (T 1) = a) (hb : φ (T (-1)) = b) (hd : φ circleValue = d)
    (hd0 : d ≠ 0) (j : ℕ) :
    φ (D.cable fun _ => j).kauffmanBracket =
      K.eval a b d (j + j) (claspTangle a b d σ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [D.cable_zero_kauffmanBracket, map_one, claspTangle_zero]
    exact (K.eval_zero a b d).symm
  have : NeZero j := ⟨hj.ne'⟩
  obtain ⟨E, hE, hgc⟩ := (D.isGridCable_cable j).exists_of_isIso hiso
  rw [UnorientedDiagram.IsIso.kauffmanBracket_eq hE,
    UnorientedDiagram.kauffmanBracket_eq_smoothingSum,
    UnorientedDiagram.smoothingSum, map_sum]
  simp only [map_mul, map_pow, ha, hb, hd]
  rw [← K.boxEval_splicedEdge hgc]
  set r : Fin 4 := if σ then 0 else 1 with hr
  obtain ⟨π, hex, hfix, hclosed, hval⟩ := BoxSum.boxEval_absorb_word a b d (id : Empty → Empty)
    (show Function.Involutive ⇑(K.splicedEdge r j) from K.splicedStep_involutive r)
    (K.claspCells r) 1 (fun i => .inr (.inr i)) ∅ (fun i => rfl) (K.claspCells_fst r).1
    (fun c _ => ⟨Finset.notMem_empty c, fun q => rfl⟩) (K.isFedWord_claspCells r)
  set f := π * K.splicedEdge r j * π⁻¹
  have hπexit : ∀ g h p, π (K.exitSlot r g h p) = .inr (.inr (clusterLine ((g, h), p))) :=
    fun g h p => by rw [← K.exitsAfter_claspCells r g h p, hex]
  have hπ : ∀ z, π (K.splicedPoint r z) = K.linePoint z := by
    rintro ((⟨x, s⟩ | e) | (u | u))
    · refine hfix _ rfl (fun c hc q => ?_) fun i => Sum.inl_ne_inr
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (((K.claspCells_fst r).2 c).1 hc)
      simp [CutDiagram.splicedPoint]
    · exact e.elim
    · exact hfix _ rfl (fun c hc q => Sum.inr_ne_inl) fun i h =>
        Sum.inl_ne_inr (Sum.inr_injective h)
    · exact hπexit _ _ _
  have hf : ∀ x, f (π x) = π (K.splicedStep r x) := fun x => by
    simp [f, Equiv.Perm.mul_apply]
  have hcable : ∀ z, f (K.linePoint z) = K.linePoint (K.cableStep _ z) := fun z => by
    rw [← hπ z, hf, K.splicedStep_splicedPoint, hπ]
  have hturn : ∀ g p, f (.inr (.inr (clusterLine ((g, Fin.rev g), p)))) =
      .inr (.inr (clusterLine ((Fin.rev g, g), p.rev))) := fun g p => by
    rw [← hπexit, hf, K.splicedStep_turn, hπexit]
  have hclasp : ∀ y q, f (.inl (.inl (.inr y, q))) = .inl (.inl (.inr y, r + r + 3 - q)) :=
    fun y q => hclosed _ (.inl (((K.claspCells_fst r).2 _).2 (by simp))) q
  have key := hval (TL.diagram d (middleCup j))
  have hS : ∅ ∪ ((K.claspCells r (j := j)).map Prod.fst).toFinset =
      Finset.univ.image Sum.inr := by
    ext c
    simp only [Finset.empty_union, List.mem_toFinset]
    exact (K.claspCells_fst r).2 c
  have hlen : (K.claspCells r (j := j)).length = j * j + j * j := by
    simp [CutDiagram.claspCells, CutDiagram.claspGrid, List.length_flatMap]
  rw [hS, hlen, one_mul, inv_one, mul_one, wordTerm_claspCells K a b d σ,
    K.boxEval_turns r f hcable hturn hclasp] at key
  rw [mul_left_cancel₀ (pow_ne_zero _ hd0) key, claspTangle]
  simp only [Category.assoc]
  rfl

end Canon.WhiteheadDouble

end
