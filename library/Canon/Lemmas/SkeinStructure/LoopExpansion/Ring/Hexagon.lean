/-
The hexagon relations of a braiding pair, for both crossings and both sides.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.AssociatorPull
import Canon.Lemmas.StrandChord.SlicedPlat.Pair

/-!
# A strand passing two strands

For an associator `Φ` and a crossing of either sign, moving a strand across two bracketed strands,
one at a time with the moves of brackets between, carries the crossing with the second of the two
cabled strands doubled.  These are the two hexagon relations and their inverses.

* `SkeinStructure.LoopExpansion.hexagon_right`: the strand passes to the right.
* `SkeinStructure.LoopExpansion.hexagon_left`: the strand passes to the left.
-/

open StrandChord StrandChord.CompletedChordAlgebra

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The element of a crossing of the sign `pos` between the strands `0` and `1` of two. -/
noncomputable def crossElement (R : Type*) [CommRing R] [Algebra ℚ R] (pos : Bool) :
    (CompletedChordAlgebra R (Fin 2))ˣ :=
  if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹

/-- The crossing of the other sign has the inverse element. -/
theorem crossElement_not (pos : Bool) : crossElement R (!pos) = (crossElement R pos)⁻¹ := by
  cases pos <;> simp [crossElement]

/-- Exchanging the two strands of a crossing keeps its element. -/
theorem pullU_swap_crossElement (h : IsAssociator R Φ) (pos : Bool) :
    pullU R ![some 1, some 0] (crossElement R pos) = crossElement R pos := by
  cases pos <;> simp [crossElement, h.isBraidingPair.symm]

/-- **A strand passes two strands to the right**, on the three strands in their order on top:
the strand, then the two. -/
theorem hexagon_right (h : IsAssociator R Φ) (pos : Bool) :
    h.unit * pullU R ![some 0, some 1, none] (crossElement R pos) *
        (pullU R ![some 1, some 0, some 2] h.unit)⁻¹ *
        pullU R ![some 0, none, some 1] (crossElement R pos) *
        pullU R ![some 2, some 0, some 1] h.unit =
      pullU R ![some 0, some 1, some 1] (crossElement R pos) := by
  have hex := h.isBraidingPair.hexagon
  cases pos
  · simp only [crossElement, Bool.false_eq_true, if_false, map_inv]
    have k := congrArg (fun z => h.unit * z⁻¹ * pullU R ![some 2, some 0, some 1] h.unit) hex
    simpa [mul_assoc] using k.symm
  · have k := congrArg (pullU R ![some 0, some 2, some 1]) hex
    rw [map_mul, map_mul, map_mul, map_mul,
      pullU_pullU_eq R _ _ ![some 2, some 1, some 0] (by decide),
      pullU_pullU_eq R _ _ ![some 0, some 1, some 1] (by decide),
      pullU_pullU_eq R _ _ ![some 0, some 1, none] (by decide),
      pullU_pullU_eq R _ _ ![some 1, some 2, some 0] (by decide),
      pullU_pullU_eq R _ _ ![some 0, none, some 1] (by decide), h.pullU_reverse_unit] at k
    have s1 : pullU R ![some 1, some 2, some 0] h.unit =
        (pullU R ![some 1, some 0, some 2] h.unit)⁻¹ := by
      rw [← map_inv, ← h.pullU_reverse_unit]
      exact (pullU_pullU_eq R _ _ _ (by decide) _).symm
    have s2 : pullU R ![some 0, some 2, some 1] h.unit =
        (pullU R ![some 2, some 0, some 1] h.unit)⁻¹ := by
      rw [← map_inv, ← h.pullU_reverse_unit]
      exact (pullU_pullU_eq R _ _ _ (by decide) _).symm
    rw [s1, s2] at k
    simp only [crossElement, if_true]
    have k' := congrArg (fun z => h.unit * z * pullU R ![some 2, some 0, some 1] h.unit) k
    simpa [mul_assoc] using k'.symm

/-- **A strand passes two strands to the left**, on the three strands in their order on top: the
two, then the strand. -/
theorem hexagon_left (h : IsAssociator R Φ) (pos : Bool) :
    h.unit⁻¹ * pullU R ![none, some 0, some 1] (crossElement R pos) *
        pullU R ![some 0, some 2, some 1] h.unit *
        pullU R ![some 0, none, some 1] (crossElement R pos) *
        (pullU R ![some 1, some 2, some 0] h.unit)⁻¹ =
      pullU R ![some 0, some 0, some 1] (crossElement R pos) := by
  have k := congrArg (fun z => (pullU R ![some 1, some 2, some 0] z)⁻¹)
    (hexagon_right h (!pos))
  simp only [map_mul, map_inv, crossElement_not, mul_inv_rev, inv_inv, ← mul_assoc] at k
  rw [pullU_pullU_eq R _ _ (some : Fin 3 → Option (Fin 3)) (by decide),
    pullU_pullU_eq R _ _ ![none, some 1, some 0] (by decide),
    pullU_pullU_eq R _ _ ![some 0, some 2, some 1] (by decide),
    pullU_pullU_eq R _ _ ![some 1, none, some 0] (by decide),
    pullU_pullU_eq R _ _ ![some 1, some 1, some 0] (by decide), pullU_some] at k
  have hs : ∀ (f g : Fin 3 → Option (Fin 2)),
      (∀ c, (f c).bind ![some 1, some 0] = g c) →
      pullU R g (crossElement R pos) = pullU R f (crossElement R pos) := fun f g hg => by
    conv_rhs => rw [← pullU_swap_crossElement h pos]
    exact (pullU_pullU_eq R _ _ g hg _).symm
  rw [hs ![none, some 0, some 1] ![none, some 1, some 0] (by decide),
    hs ![some 0, none, some 1] ![some 1, none, some 0] (by decide),
    hs ![some 0, some 0, some 1] ![some 1, some 1, some 0] (by decide)] at k
  exact k

end SkeinStructure.LoopExpansion
