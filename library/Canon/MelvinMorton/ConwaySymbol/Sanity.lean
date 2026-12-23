import Canon.MelvinMorton.ConwaySymbol
import Canon.MelvinMorton.Symbol.Sanity
import Canon.Vassiliev.Symbol.Sanity
import Canon.ChordDiagram.WeightFunctional
import Canon.Lemmas.MelvinMorton.ConwayCoefficientSymbol
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.ChordDiagram.Product

/-!
# Tests for the weight system `S_A` on unframed chord diagrams

* There is exactly one linear functional with the values of the symbols of the Conway
  coefficients on the classes of the chord diagrams, so `MelvinMorton.conwaySymbol` is
  determined by these values; its value on the chord diagram of a singular knot is
  the extension of `c_n`, computed from any positive resolution; in each order `n` it is the
  symbol of `c_n`, and its part of degree `n` is the functional of an unframed weight system.
* `S_A` is the symbol of the Alexander–Conway power series `A`: the symbol of the coefficient of
  `hⁿ` of `A` has the same values, and the functional `MelvinMorton.alexanderConwaySymbol` on
  closed diagrams takes the same values on chord diagrams.
* Values: `1` or `0` on a chord diagram according to whether doubling all the chords leaves one
  curve; so `1` on the diagram without chords, on two crossed chords and on four chords that
  cross each other, `0` on two parallel chords, on the square of four chords and on every
  diagram with an odd number of chords.
* `S_A` is multiplicative for the connected sum and is not zero.
-/

namespace MelvinMorton.ConwaySymbolSanity

open scoped Manifold

open ChordDiagram

variable {D : OnCircles 1}

/-! ### The functional exists and is unique -/

/-- The choice in the definition is among one: exactly one linear functional on the space of
unframed chord diagrams has the values of the symbols of the Conway coefficients on the classes
of the chord diagrams. -/
theorem existsUnique :
    ∃! S : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ, ∀ D : OnCircles 1,
      Vassiliev.IsSymbolAt
        (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
        D (S (ReducedSpace.of ℚ D)) :=
  existsUnique_forall_isSymbolAt_conwayCoefficient

/-- Property. The value of `S_A` on the class of a chord diagram `D` with `n` chords is the
value at `D` of the symbol of the Conway coefficient `c_n`. -/
theorem isSymbolAt_conwaySymbol (D : OnCircles 1) :
    Vassiliev.IsSymbolAt
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
      D (conwaySymbol (ReducedSpace.of ℚ D)) :=
  (ExistsUnique.exists existsUnique_forall_isSymbolAt_conwayCoefficient).choose_spec D

/-- Value. A linear functional with the values of the symbols of the Conway coefficients on the
classes of the chord diagrams is `S_A`. -/
theorem eq_conwaySymbol {S : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ}
    (hS : ∀ D : OnCircles 1, Vassiliev.IsSymbolAt
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
      D (S (ReducedSpace.of ℚ D))) : S = conwaySymbol :=
  existsUnique.unique hS isSymbolAt_conwaySymbol

/-- Value, the source's form. For a singular knot `K` with `k` double points, `S_A` of the chord
diagram of `K` is the value on `K` of the extension of `c_k`: the alternating sum of `c_k` over
any positive complete resolution of `K`. -/
theorem conwaySymbol_chordDiagram {k : ℕ}
    (K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k)
    (T : (Fin k → Bool) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hT : K.IsPositiveResolution T) :
    conwaySymbol (ReducedSpace.of ℚ K.chordDiagram) =
      ∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          ((T ε).conwayCoefficient k : ℚ) := by
  have h := (isSymbolAt_conwaySymbol K.chordDiagram).2 k K T rfl hT
  rw [← h]
  simp only [Vassiliev.Sanity.order_chordDiagram]

/-- Property. On the chord diagrams with `n` chords `S_A` is the symbol in order `n` of the
Conway coefficient `c_n`. -/
theorem isSymbol_conwaySymbol (n : ℕ) :
    Vassiliev.IsSymbol n
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient n : ℚ))
      fun D => conwaySymbol (ReducedSpace.of ℚ D.1) := by
  intro D
  have h := isSymbolAt_conwaySymbol D.1
  simp only [D.2] at h
  exact h

/-- Property. The part of degree `n` of `S_A` is the linear functional of an unframed weight
system of order `n`, and this weight system is the symbol of the Conway coefficient `c_n`. -/
theorem isSymbol_weightFunctional_symm (n : ℕ) :
    Vassiliev.IsSymbol n
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient n : ℚ))
      ((weightFunctional ℚ n).symm (conwaySymbol.domRestrict (ReducedSpace.degree ℚ 1 n))).1 :=
  isSymbol_conwaySymbol n

/-! ### The symbol of the Alexander–Conway power series -/

/-- Property. `S_A` is the symbol of the Alexander–Conway power series `A` of knots: its value on
the class of a chord diagram `D` with `n` chords is the value at `D` of the symbol of the
coefficient of `hⁿ` of `A`. -/
theorem isSymbolAt_coeff_alexanderConwaySeries (D : OnCircles 1) :
    Vassiliev.IsSymbolAt
      (fun K => PowerSeries.coeff D.order (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K))
      D (conwaySymbol (ReducedSpace.of ℚ D)) := by
  simp only [closureValueNeZero_alexanderConwaySeries_eq_closureValue]
  exact (isSymbolAt_conwayCoefficient_iff D _).1 (isSymbolAt_conwaySymbol D)

/-- Property. The weight system `MelvinMorton.alexanderConwaySymbol`, a linear functional on the
space of closed diagrams, takes on the closed diagram of a chord diagram `D` the value of `S_A`
on the class of `D`: the two are the same weight system. -/
theorem alexanderConwaySymbol_ofChordDiagram (D : OnCircles 1) :
    alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) =
      conwaySymbol (ReducedSpace.of ℚ D) :=
  Vassiliev.isSymbolAt_unique (SymbolSanity.isSeriesSymbol_alexanderConwaySymbol D)
    (isSymbolAt_coeff_alexanderConwaySeries D)

/-! ### Values -/

/-- Value. On a chord diagram with Gauss word `w`, `S_A` is `1` if doubling all the chords
leaves one curve, and `0` otherwise. -/
theorem conwaySymbol_mk {w : Fin 1 → List ℕ} (hw : IsCode w) :
    conwaySymbol (ReducedSpace.of ℚ (OnCircles.mk w hw)) =
      if ∀ x y, (Jacobi.smoothingPerm (w 0) (Jacobi.count_eq_two_of_isCode hw)).SameCycle x y
        then 1 else 0 := by
  rw [← alexanderConwaySymbol_ofChordDiagram, SymbolSanity.alexanderConwaySymbol_ofChordDiagram]

/-- Value. `S_A` is `1` on the chord diagram without chords: the Conway polynomial of every knot
begins with `1`. -/
theorem conwaySymbol_empty :
    conwaySymbol (ReducedSpace.of ℚ (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ))
      isCode_empty)) = 1 := by
  have h := (Vassiliev.Sanity.isSymbolAt_empty_iff _ _ _).1
    (isSymbolAt_conwaySymbol (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) isCode_empty))
    Knot.unknot
  rw [OnCircles.order_mk_empty, conwayCoefficient_zero, Int.cast_one] at h
  exact h.symm

/-- Value. `S_A` vanishes on the chord diagrams with an odd number of chords: the Conway
polynomial of a knot is even. -/
theorem conwaySymbol_eq_zero_of_odd (hD : Odd D.order) :
    conwaySymbol (ReducedSpace.of ℚ D) = 0 := by
  refine Vassiliev.isSymbolAt_unique (isSymbolAt_conwaySymbol D) ?_
  have h0 : (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
      (K.conwayCoefficient D.order : ℚ)) = fun _ => 0 :=
    funext fun K => by rw [conwayCoefficient_of_odd K hD, Int.cast_zero]
  rw [h0]
  exact Vassiliev.Sanity.isSymbolAt_const_zero 0 hD.pos

/-- Value. `S_A` is `1` on the chord diagram with two crossed chords. -/
theorem conwaySymbol_crossed :
    conwaySymbol (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 1 := by
  rw [conwaySymbol_mk, if_pos]
  decide

/-- Value, from a singular knot. The value of `S_A` on two crossed chords is the Conway
coefficient `c_2` of the left trefoil minus that of the trivial knot: these two knots and two more
trivial knots are the positive resolution of a singular knot with two double points whose chord
diagram is the two crossed chords. -/
theorem conwaySymbol_crossed_eq_sub :
    conwaySymbol (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
      (Knot.leftTrefoil.conwayCoefficient 2 : ℚ) - (Knot.unknot.conwayCoefficient 2 : ℚ) := by
  rw [conwaySymbol_crossed, conwayCoefficient_two_leftTrefoil_sub_unknot]

/-- Value. `S_A` is `0` on the chord diagram with two parallel chords. -/
theorem conwaySymbol_parallel :
    conwaySymbol (ReducedSpace.of ℚ (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) = 0 := by
  rw [conwaySymbol_mk, if_neg]
  decide

/-- Value. `S_A` is `1` on the chord diagram with four chords each of which crosses the three
others. -/
theorem conwaySymbol_fourCrossed :
    conwaySymbol (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 2, 3, 0, 1, 2, 3]] (by decide))) =
      1 := by
  rw [conwaySymbol_mk, if_pos]
  decide

/-- Value. `S_A` is `0` on the chord diagram with four chords that cross in a square: each chord
crosses its two neighbours and not the opposite one. -/
theorem conwaySymbol_square :
    conwaySymbol (ReducedSpace.of ℚ (OnCircles.mk ![[0, 1, 2, 0, 3, 2, 1, 3]] (by decide))) =
      0 := by
  rw [conwaySymbol_mk, if_neg]
  decide

/-! ### Properties -/

/-- Property. `S_A` is multiplicative for the connected sum of unframed chord diagrams, as the
symbol of an invariant that is multiplicative for the connected sum of knots. -/
theorem conwaySymbol_connectedSum (x y : ReducedSpace ℚ 1) :
    conwaySymbol (ReducedSpace.connectedSum 0 x y) = conwaySymbol x * conwaySymbol y := by
  have h : conwaySymbol.comp (Space.toReduced ℚ 1) =
      alexanderConwaySymbol.comp (Jacobi.ofChordSpace ℚ) :=
    Space.hom_ext fun D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.toReduced_of,
        Jacobi.ofChordSpace_of, alexanderConwaySymbol_ofChordDiagram]
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective (R := ℚ) x
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective (R := ℚ) y
  have h1 := LinearMap.congr_fun h (Space.connectedSum 0 a b)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.toReduced_connectedSum,
    Jacobi.ofChordSpace_connectedSum, ← Jacobi.ClosedSpace.mul_def,
    SymbolSanity.alexanderConwaySymbol_mul] at h1
  rw [h1]
  exact congrArg₂ (· * ·) (LinearMap.congr_fun h a).symm (LinearMap.congr_fun h b).symm

/-- Non-example. `S_A` is not the zero functional. -/
theorem conwaySymbol_ne_zero : conwaySymbol ≠ 0 := fun h => by
  have h1 := conwaySymbol_empty
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- Non-example. `S_A` is not the functional with the value `1` on every chord diagram: it
vanishes on two parallel chords and on every diagram with a chord that no other chord
crosses. -/
theorem conwaySymbol_ne_one :
    ¬ ∀ D : OnCircles 1, conwaySymbol (ReducedSpace.of ℚ D) = 1 := fun h => by
  have h1 := h (OnCircles.mk ![[0, 0, 1, 1]] (by decide))
  rw [conwaySymbol_parallel] at h1
  exact zero_ne_one h1

end MelvinMorton.ConwaySymbolSanity
