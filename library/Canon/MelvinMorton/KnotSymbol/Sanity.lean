import Canon.MelvinMorton.KnotSymbol
import Canon.MelvinMorton.Symbol.Sanity
import Canon.Vassiliev.Symbol.Sanity
import Canon.Lemmas.MelvinMorton.KnotSeries
import Canon.Lemmas.Jacobi.OfChordDiagram

/-!
# Tests for the symbol `S_MM` on chord diagrams

* Every chord diagram has exactly one value of the symbol of the coefficient of the
  Melvin–Morton series, so the default of `MelvinMorton.symbol` is not used; the value is the
  extension of `b_{n,n}` on any singular knot with that chord diagram, computed from any positive
  resolution, and in each order `n` the function is the symbol of `b_{n,n}`.
* The linear functional `MelvinMorton.highestOrderSymbol` on closed diagrams takes the value
  `MelvinMorton.symbol D` on the closed diagram of `D`, and `S_MM` satisfies the four-term
  relations.
* Values: `1` on the diagram without chords, `0` on the diagrams with an odd number of chords,
  minus the symbol of the Alexander–Conway series on the diagrams with two chords, that is `-1`
  on two crossed chords and `0` on two parallel chords.
-/

namespace MelvinMorton.KnotSymbolSanity

open scoped Manifold

open PowerSeries

variable {D : ChordDiagram.OnCircles 1}

/-! ### The value exists and is unique -/

/-- Example. On every chord diagram the symbol of the coefficient of the Melvin–Morton series has
a value: the value on the closed diagram of `D` of the inverse, for the convolution product, of
the state sum `Jacobi.conwayWeight` of the Alexander–Conway weight system. -/
theorem isSymbolAt_convInverse (D : ChordDiagram.OnCircles 1) :
    Vassiliev.IsSymbolAt (fun K => coeff D.order (series K)) D
      (Jacobi.convInverse (Jacobi.conwayWeight ℚ)
        (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D))) :=
  isSymbolAt_coeff_series D

/-- The condition in the definition holds for every chord diagram: exactly one number is the
value of the symbol. The default value is not used. -/
theorem existsUnique (D : ChordDiagram.OnCircles 1) :
    ∃! r : ℚ, Vassiliev.IsSymbolAt (fun K => coeff D.order (series K)) D r :=
  ⟨_, isSymbolAt_convInverse D, fun _ h =>
    Vassiliev.isSymbolAt_unique h (isSymbolAt_convInverse D)⟩

/-- Property. `S_MM(D)` is the value at `D` of the symbol of the coefficient of `hⁿ` of the
Melvin–Morton series, `n` being the number of chords of `D`. -/
theorem isSymbolAt_symbol (D : ChordDiagram.OnCircles 1) :
    Vassiliev.IsSymbolAt (fun K => coeff D.order (series K)) D (symbol D) := by
  rw [symbol, dif_pos (existsUnique D)]
  exact (existsUnique D).choose_spec.1

/-- Value. A number that is the value at `D` of the symbol of the coefficient is `S_MM(D)`. -/
theorem symbol_eq_of_isSymbolAt {r : ℚ}
    (h : Vassiliev.IsSymbolAt (fun K => coeff D.order (series K)) D r) : symbol D = r :=
  Vassiliev.isSymbolAt_unique (isSymbolAt_symbol D) h

/-- Value, the source's form. For a singular knot `K` with `k` double points, `S_MM` of the chord
diagram of `K` is the value on `K` of the extension of `b_{k,k}`: the alternating sum of
`b_{k,k}` over any positive complete resolution of `K`. -/
theorem symbol_chordDiagram {k : ℕ}
    (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    (T : (Fin k → Bool) → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hT : K.IsPositiveResolution T) :
    symbol K.chordDiagram =
      ∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • expansionCoeff (T ε) k k := by
  have h := (isSymbolAt_symbol K.chordDiagram).2 k K T rfl hT
  rw [← h]
  simp only [Vassiliev.Sanity.order_chordDiagram, series, coeff_mk]

/-- Property. On the chord diagrams with `n` chords `S_MM` is the symbol in order `n` of the
knot invariant `b_{n,n}`. -/
theorem isSymbol_symbol (n : ℕ) :
    Vassiliev.IsSymbol n (fun K => expansionCoeff K n n) fun D => symbol D.1 := by
  intro D
  have h := isSymbolAt_symbol D.1
  simp only [D.2, series, coeff_mk] at h
  exact h

/-! ### The functional on closed diagrams and the four-term relations -/

/-- The invariant of knots whose symbol is `MelvinMorton.highestOrderSymbol` is the
Melvin–Morton series of the knot. -/
theorem closureValue_highestOrderPart_eq_series
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Braid.closureValue highestOrderPart K = series K := by
  obtain ⟨m, w, hw⟩ := Braid.exists_isClosure_mk K
  rw [closureValue_highestOrderPart hw, series_eq_highestOrderPart hw]

/-- Property. The weight system `MelvinMorton.highestOrderSymbol`, a linear functional on the
space of closed diagrams, takes on the closed diagram of a chord diagram `D` the value
`S_MM(D)`: the two are the same weight system. -/
theorem highestOrderSymbol_ofChordDiagram (D : ChordDiagram.OnCircles 1) :
    highestOrderSymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) = symbol D := by
  rw [highestOrderSymbol_eq_convInverse]
  exact (symbol_eq_of_isSymbolAt (isSymbolAt_convInverse D)).symm

/-- Property. `S_MM` is a framed weight system: its linear extension to the combinations of chord
diagrams vanishes on the four-term relations. -/
theorem fourTerm_le_ker_lift_symbol :
    ChordDiagram.fourTerm ℚ 1 ≤
      LinearMap.ker (Finsupp.lift ℚ ℚ (ChordDiagram.OnCircles 1) symbol) := by
  have h : Finsupp.lift ℚ ℚ (ChordDiagram.OnCircles 1) symbol =
      highestOrderSymbol ∘ₗ Finsupp.lift (Jacobi.ClosedSpace ℚ) ℚ (ChordDiagram.OnCircles 1)
        fun D => Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D) := by
    refine Finsupp.lhom_ext fun D c => ?_
    simp [highestOrderSymbol_ofChordDiagram]
  intro x hx
  rw [LinearMap.mem_ker, h, LinearMap.comp_apply,
    LinearMap.mem_ker.1 (Jacobi.fourTerm_le_ker_lift_ofChordDiagram ℚ hx), map_zero]

/-! ### Values -/

/-- Value. `S_MM` is `1` on the chord diagram without chords: the Melvin–Morton series of every
knot begins with `1`. -/
theorem symbol_empty :
    symbol (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ))
      ChordDiagram.isCode_empty) = 1 := by
  apply symbol_eq_of_isSymbolAt
  rw [ChordDiagram.OnCircles.order_mk_empty]
  exact (Vassiliev.Sanity.isSymbolAt_empty_iff _ _ _).2 coeff_zero_series

/-- Value. `S_MM` vanishes on the chord diagrams with an odd number of chords: the Melvin–Morton
series of every knot is even. -/
theorem symbol_eq_zero_of_odd (hD : Odd D.order) : symbol D = 0 := by
  apply symbol_eq_of_isSymbolAt
  have h0 : (fun K => coeff D.order (series K)) = fun _ => 0 :=
    funext fun K => coeff_series_of_odd K hD
  rw [h0]
  exact Vassiliev.Sanity.isSymbolAt_const_zero 0 hD.pos

/-- Value. `S_MM` vanishes on the chord diagram with one chord. -/
theorem symbol_one_chord :
    symbol (ChordDiagram.OnCircles.mk ![[0, 0]] (by decide)) = 0 :=
  symbol_eq_zero_of_odd (by rw [ChordDiagram.OnCircles.order_mk]; decide)

/-- The coefficient of `h²` of the Melvin–Morton series of a knot is minus that of its
Alexander–Conway power series: the two series are inverse to each other, begin with `1` and have
no term in `h`. -/
theorem coeff_two_series
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    coeff 2 (series K) = -coeff 2 (Braid.closureValueNeZero (fun m [NeZero m] w =>
      alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K) := by
  have h1 := congrArg (coeff 2) (SymbolSanity.closureValue_highestOrderPart_mul K)
  have h2 := (SymbolSanity.closureValueNeZero_alexanderConwaySeries_even K).2
  have h3 := coeff_zero_series K
  have h4 := coeff_series_of_odd K (n := 1) (by decide)
  rw [closureValue_highestOrderPart_eq_series, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h1
  simp only [h2, h3, h4] at h1
  simp at h1
  linarith

/-- Value. On a chord diagram with two chords `S_MM` is minus the symbol `S_A` of the
Alexander–Conway power series. -/
theorem symbol_of_order_two (hD : D.order = 2) :
    symbol D = -alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) := by
  apply symbol_eq_of_isSymbolAt
  have h1 := Vassiliev.Sanity.isSymbolAt_neg (SymbolSanity.isSeriesSymbol_alexanderConwaySymbol D)
  have h2 : (fun K => coeff D.order (series K)) =
      -fun K => coeff D.order (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K) := by
    funext K
    rw [Pi.neg_apply, hD, coeff_two_series]
  rw [h2]
  exact h1

/-- Value. `S_MM` is `-1` on the chord diagram with two crossed chords. -/
theorem symbol_crossed :
    symbol (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = -1 := by
  rw [symbol_of_order_two (by rw [ChordDiagram.OnCircles.order_mk]; decide),
    SymbolSanity.alexanderConwaySymbol_crossed]

/-- Value. `S_MM` is `0` on the chord diagram with two parallel chords. -/
theorem symbol_parallel :
    symbol (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide)) = 0 := by
  rw [symbol_of_order_two (by rw [ChordDiagram.OnCircles.order_mk]; decide),
    SymbolSanity.alexanderConwaySymbol_parallel, neg_zero]

/-- Non-example. `S_MM` is not the symbol of the Alexander–Conway power series: on the two
crossed chords the former is `-1` and the latter is `1`. -/
theorem symbol_crossed_ne :
    symbol (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ≠
      alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram
        (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide)))) := by
  rw [symbol_crossed, SymbolSanity.alexanderConwaySymbol_crossed]
  norm_num

end MelvinMorton.KnotSymbolSanity
