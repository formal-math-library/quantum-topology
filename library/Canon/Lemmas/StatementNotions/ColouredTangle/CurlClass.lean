/-
The complex of a curl with projectors on its arcs.
-/
import Canon.Lemmas.StatementNotions.ColouredTangle.OpenedCurl
import Canon.Lemmas.StatementNotions.ColouredTangle.TracedCrossing

/-!
# The complex of a curl

A curl with a projector on each of its arcs is, up to homotopy equivalence, a strand with one
projector, moved in both degrees.  The projector on the arc of the curl is absorbed by the one
below the crossing, so a crossing of two cables is traced between two projectors on the first one.

## Main results

* `StatementNotions.ColouredTangle.mk_boxedBracket_kink`: the class of a curl.
* `StatementNotions.ColouredTangle.mk_boxedBracket_strand`: the class of a strand.
-/

open BarNatan BarNatan.ArcDiagram CategoryTheory FurtherTheory.ColouredLink OrientedTangleDiagram

noncomputable section

namespace StatementNotions

namespace ColouredTangle

variable {R : Type} [CommRing R] {m : ℕ} {C : BddTangleComplex R m}

/-- A box on the first band. -/
theorem bandBox_zero {l r : ℕ} (hN : m + l = m * (r + 1)) (C : BddTangleComplex R m) :
    bandBox hN C 0 = pad l (StackClass.mk C) :=
  (mk_placedComplex _ (fun i => by simp) (isDrawable_padArcs_right m m l) C).symm

/-- A projector is a box on the band of all strands. -/
theorem isBox_mk (hC : C.IsProjectorLike) : StackClass.IsBox m 0 (StackClass.mk C) := by
  obtain ⟨Q, hQ, e⟩ := hC
  exact ⟨⟨Q, hQ.boundedAbove⟩, .ofProjector hQ, StackClass.mk_eq_mk.2 (e.map .symm)⟩

/-- All caps kill a projector. -/
theorem killedAt_mk (hC : C.IsProjectorLike) (i : ℕ) (hi : i + 1 < m) :
    (StackClass.mk C).KilledAt i :=
  mul_one (StackClass.mk C) ▸ (isBox_mk hC).killedAt_mul i.zero_le (by omega) 1

/-- A projector below a crossing of cables absorbs the one above it on the same cable. -/
theorem bandBox_one_mul (hN : m + m = m * 2) (hC : C.IsProjectorLike)
    (hL : LetterMoves R (m + m)) (o : Bool) :
    bandBox hN C 1 * (shiftClass R (m + m) (-((m * m : ℤ) * signedShift o)) *
        hL.cableUnit m 0 o * bandBox hN C 0) =
      shiftClass R (m + m) (-((m * m : ℤ) * signedShift o)) * hL.cableUnit m 0 o *
        bandBox hN C 0 := by
  have h := (sideClass_eq_sideClass (boundedAbove_attach _ _ _ _ _)
    (boundedAbove_attach _ _ _ _ _)).2 (nonempty_attach_attach_cabledCrossing hC 2 o)
  have h₁ := sideClass_attach hN C _ (boundedAbove_attach (Or.inl rfl) false 0
    (boundedAbove_cabledCrossing R m o) C.2) true 1
  have h₂ := sideClass_attach hN C _ (boundedAbove_cabledCrossing R m o) false 0
  rw [← sideClass_cabledCrossing o hL]
  exact (congrArg (bandBox hN C 1 * ·) h₂.symm).trans (h₁.symm.trans (h.trans h₂))

/-- The class of an opened curl. -/
theorem mk_openComplex (b a : Bool) (hC : C.IsProjectorLike) (hL : LetterMoves R (m + m)) :
    StackClass.mk (openComplex b a C) = pad m (StackClass.mk C) *
      (shiftClass R (m + m) (-((m * m : ℤ) * signedShift b)) * hL.cableUnit m 0 b *
        pad m (StackClass.mk C)) := by
  have hN : m + m = m * 2 := (Nat.mul_two m).symm
  refine (mk_layers (kink b a) hN hL hC (kinkLayers b a) (bijective_kinkLayers b a)
    (draws_openKink b a) rfl (four_mul_eq_add m) (isDrawable_openCable m b a)).trans ?_
  rw [← bandBox_zero hN, ← bandBox_one_mul hN hC hL b]
  simp [List.ofFn_succ, kinkLayers, layerClass, kink, TangleDiagram.kink, TangleDiagram.ofTable,
    mul_assoc]

/-- **The class of a curl** is that of a projector, moved in both degrees. -/
theorem mk_boxedBracket_kink [Nontrivial R] (b a : Bool) (hC : C.IsProjectorLike)
    (h : 2 * m = m + m) :
    StackClass.mk (⟨h ▸ (kink b a).boxedBracket R m C.1 C.2,
      boundedAbove_rec h (boundedAbove_boxedBracket _ C)⟩ : BddTangleComplex R m) =
      shiftClass R m (-((m * m : ℤ) * signedShift b)) *
        (quantumClass R m (m * bif b then 1 else -1) * StackClass.mk C) := by
  have hL := letterMoves R (m + m)
  set π := StackClass.mk C
  set σ := shiftClass R m (-((m * m : ℤ) * signedShift b))
  have hπ : π * π = π := (isBox_mk hC).mul_eq fun i _ hi => killedAt_mk hC i (by omega)
  rw [mk_kink, mk_openComplex b a hC hL, partialTrace_pad_mul, partialTrace_mul_pad,
    partialTrace_shiftClass_mul, mul_assoc σ,
    partialTrace_cableUnit_mul (killedAt_mk hC) b hL, ← mul_assoc π,
    ← (shiftClass_commute _ π).eq, mul_assoc σ, ← mul_assoc π, ← (quantumClass_commute _ π).eq,
    mul_assoc _ π, hπ]

/-- The one layer of a strand. -/
def strandLayers (a : Bool) : Fin 1 → (strand a).PlanLayer 1 :=
  fun _ => Sum.inr (Sum.inl (0 : Fin 2), 0)

/-- It has the one hole. -/
theorem bijective_strandLayers (a : Bool) :
    Function.Bijective fun i => (strand a).layerHole (strandLayers a i) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩ <;> (cases a <;> decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- It draws the strand. -/
theorem draws_strand (a : Bool) :
    ((strand a).tanglePlan (strandLayers a) (bijective_strandLayers a)).Draws
      ((cutBands (strand a).arcs (strand a).boxArc (strand a).isParallel_boxArc.isCut).castOuter
        (rfl : [a, !a].length = 1 + 1)) := by
  constructor <;> (cases a <;> decide +kernel)

/-- **The class of a strand** is that of a projector. -/
theorem mk_boxedBracket_strand (a : Bool) (hC : C.IsProjectorLike) (h : 2 * m = m + m) :
    StackClass.mk (⟨h ▸ (strand a).boxedBracket R m C.1 C.2,
      boundedAbove_rec h (boundedAbove_boxedBracket _ C)⟩ : BddTangleComplex R m) =
      StackClass.mk C := by
  have hN : m = m * 1 := (Nat.mul_one m).symm
  refine ((strand a).mk_boxedBracket hN C (letterMoves R m) hC rfl h (strandLayers a)
    (bijective_strandLayers a) (draws_strand a) (rec_heq_self h _)).trans ?_
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
  exact (bandBox_zero (l := 0) (r := 0) hN C).trans (pad_zero _)

end ColouredTangle

end StatementNotions

end
