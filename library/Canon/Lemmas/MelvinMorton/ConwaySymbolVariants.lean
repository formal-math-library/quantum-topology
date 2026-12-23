/-
Symbols of Conway coefficients of too small an index on the space of unframed chord diagrams.
-/
import Canon.Lemmas.MelvinMorton.ConwayCoefficientSymbol
import Canon.Lemmas.ChordDiagram.OrderFunctional
import Canon.Lemmas.ChordDiagram.UnitCounit

/-!
# Symbols of Conway coefficients of too small an index

The Conway coefficient `c_m` of knots in `ℝ³` is a Vassiliev invariant of order at most `m`, so
its extension vanishes on the singular knots with more than `m` double points.  Hence, if
`f 0 = 0` and `f n < n` for `n > 0`, the values at the chord diagrams `D` of the symbols of the
coefficients `c_{f n}`, `n` the number of chords of `D`, are `1` at the diagram without chords
and `0` at every other diagram, and they are the values of exactly one linear functional on the
space of unframed chord diagrams.  This is the functional that a wrong index in the definition
of the weight system `S_A` of the Alexander–Conway power series produces.

## Main results

* `MelvinMorton.existsUnique_forall_isSymbolAt_conwayCoefficient_of_lt`: the functional exists
  and is unique.
* `MelvinMorton.apply_of_eq_ite_of_forall_isSymbolAt`: its values.
-/

open scoped Manifold

namespace MelvinMorton

open ChordDiagram

/-- If `f 0 = 0` and `f n < n` for `n > 0`, the value at a chord diagram `D` with `n` chords of
the symbol of the Conway coefficient `c_{f n}` is `1` if `D` has no chord and `0` otherwise. -/
theorem isSymbolAt_conwayCoefficient_of_lt {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hf : ∀ n, 0 < n → f n < n) (D : OnCircles 1) :
    Vassiliev.IsSymbolAt
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
        (K.conwayCoefficient (f D.order) : ℚ))
      D (if D.order = 0 then 1 else 0) := by
  have hle : f D.order ≤ D.order := by
    rcases Nat.eq_zero_or_pos D.order with h | h
    · rw [h, h0]
    · exact (hf D.order h).le
  refine ⟨⟨(isVassilievOfOrderLE_conwayCoefficient_cast (f D.order)).1, fun k K T hk hT =>
      (isVassilievOfOrderLE_conwayCoefficient_cast (f D.order)).2 k K T
        (lt_of_le_of_lt hle hk) hT⟩,
    fun k K T hK hT => ?_⟩
  have hk : D.order = k := by rw [← hK, Knot.MarkedSingularLink.order_chordDiagram]
  by_cases h : D.order = 0
  · obtain rfl : k = 0 := hk.symm.trans h
    rw [if_pos h, h, h0]
    simp [conwayCoefficient_zero]
  · obtain ⟨F, hF, -, hc⟩ := hT
    rw [if_neg h]
    exact (isVassilievOfOrderLE_conwayCoefficient_cast (f D.order)).2 k K T
      (hk ▸ hf D.order (Nat.pos_of_ne_zero h)) ⟨F, hF, hc⟩

/-- There is a linear functional on the space of unframed chord diagrams on a circle with value
`1` on the class of the diagram without chords and `0` on the class of every other diagram. -/
theorem exists_forall_apply_of_eq_ite :
    ∃ S : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ, ∀ D : OnCircles 1,
      S (ReducedSpace.of ℚ D) = if D.order = 0 then 1 else 0 := by
  have hker : fourTerm ℚ 1 ⊔ oneTerm ℚ 1 ≤ LinearMap.ker
      (Finsupp.linearCombination ℚ fun D : OnCircles 1 => if D.order = 0 then (1 : ℚ) else 0) := by
    refine sup_le
      (fourTerm_le_ker_linearCombination_order ℚ 1 fun n => if n = 0 then (1 : ℚ) else 0) ?_
    unfold oneTerm
    rw [Submodule.span_le]
    rintro x ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
    refine if_neg fun h => ?_
    rw [(OnCircles.order_eq_zero_iff_eq_mk_empty D).1 h] at hD
    revert hD
    decide
  refine ⟨Submodule.liftQ _ _ hker, fun D => ?_⟩
  exact (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single ℚ (1 : ℚ) D).trans (one_smul ℚ _))

/-- **The symbols of Conway coefficients of too small an index.** If `f 0 = 0` and `f n < n` for
`n > 0`, there is exactly one linear functional on the space of unframed chord diagrams on a
circle whose value on the class of every chord diagram `D` is the value at `D` of the symbol of
the Conway coefficient `c_{f n}`, `n` the number of chords of `D`. -/
theorem existsUnique_forall_isSymbolAt_conwayCoefficient_of_lt (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hf : ∀ n, 0 < n → f n < n) :
    ∃! S : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ, ∀ D : OnCircles 1,
      Vassiliev.IsSymbolAt
        (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
          (K.conwayCoefficient (f D.order) : ℚ))
        D (S (ReducedSpace.of ℚ D)) := by
  obtain ⟨S, hS⟩ := exists_forall_apply_of_eq_ite
  refine ⟨S, fun D => by rw [hS D]; exact isSymbolAt_conwayCoefficient_of_lt h0 hf D,
    fun S' hS' => ?_⟩
  refine ReducedSpace.hom_ext fun D => ?_
  rw [hS D]
  exact Vassiliev.isSymbolAt_unique (hS' D) (isSymbolAt_conwayCoefficient_of_lt h0 hf D)

/-- If `f 0 = 0` and `f n < n` for `n > 0`, a linear functional whose value on the class of every
chord diagram `D` is the value at `D` of the symbol of the Conway coefficient `c_{f n}`, `n` the
number of chords of `D`, is `1` on the class of the diagram without chords and `0` on the class
of every other diagram. -/
theorem apply_of_eq_ite_of_forall_isSymbolAt {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hf : ∀ n, 0 < n → f n < n) {S : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ}
    (hS : ∀ D : OnCircles 1, Vassiliev.IsSymbolAt
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
        (K.conwayCoefficient (f D.order) : ℚ))
      D (S (ReducedSpace.of ℚ D))) (D : OnCircles 1) :
    S (ReducedSpace.of ℚ D) = if D.order = 0 then 1 else 0 :=
  Vassiliev.isSymbolAt_unique (hS D) (isSymbolAt_conwayCoefficient_of_lt h0 hf D)

end MelvinMorton
