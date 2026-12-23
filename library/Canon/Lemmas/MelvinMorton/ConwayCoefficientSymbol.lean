import Canon.Knot.ConwayPolynomial
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.Vassiliev.ConwayCoeff
import Canon.Lemmas.LinkPoly.ConwayParity
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.OneTerm
import Canon.Lemmas.Vassiliev.TrefoilUnfolding
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.MelvinMorton.SymbolValues

/-!
# The symbols of the Conway coefficients of knots

The Conway coefficient `c_n` of a knot in `ℝ³`, the coefficient of `z ^ n` of its Conway
polynomial, is a Vassiliev invariant of order at most `n`.  Its symbol in order `n` is the symbol
of the coefficient of `hⁿ` of the Alexander–Conway power series
`h / (e^{h/2} - e^{-h/2}) · C(e^{h/2} - e^{-h/2})`, because the two coefficients differ by a
combination of the `c_j` with `j < n`, which vanish on the singular knots with `n` double points.
So the value of the symbol of `c_n` at a chord diagram with `n` chords is the state sum
`Jacobi.conwayWeight` of the diagram; it vanishes on the diagrams with an isolated chord, and the
values are those of exactly one linear functional on the space of unframed chord diagrams.

## Main results

* `MelvinMorton.isVassilievOfOrderLE_conwayCoefficient`: the order of `c_n`.
* `MelvinMorton.isSymbolAt_conwayCoefficient_iff`: the symbols of `c_n` and of the coefficient of
  `hⁿ` of the Alexander–Conway power series have the same values at the chord diagrams with `n`
  chords.
* `MelvinMorton.isSymbolAt_conwayCoefficient`: the value is the state sum.
* `MelvinMorton.existsUnique_forall_isSymbolAt_conwayCoefficient`: the linear functional on the
  space of unframed chord diagrams with these values exists and is unique.
-/

open scoped Manifold

namespace MelvinMorton

open Diagram ChordDiagram

/-- The Conway polynomial of a link in `ℝ³` is the Conway polynomial of each of its oriented
diagrams. -/
theorem conwayPolynomial_eq_conway_of_isDiagramOf {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o L) : L.conwayPolynomial = LinkPoly.conway D o :=
  LinkPoly.conway_eq_of_isDiagramOf (PD.exists_isDiagramOf_link L).choose_spec.choose_spec h

/-- The Conway coefficient `c_0` of a knot in `ℝ³` is `1`. -/
theorem conwayCoefficient_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.conwayCoefficient 0 = 1 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link K
  rw [Knot.Link.conwayCoefficient, conwayPolynomial_eq_conway_of_isDiagramOf hD]
  exact LinkPoly.coeff_zero_conway_of_numComponents_eq_one D o hD.numComponents_eq

/-- The Conway coefficients with odd index of a knot in `ℝ³` vanish. -/
theorem conwayCoefficient_of_odd (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {n : ℕ}
    (hn : Odd n) : K.conwayCoefficient n = 0 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link K
  rw [Knot.Link.conwayCoefficient, conwayPolynomial_eq_conway_of_isDiagramOf hD]
  exact LinkPoly.coeff_conway_of_odd D o hD.numComponents_eq hn

/-- The Conway coefficient `c_n` of knots in `ℝ³` is a Vassiliev invariant of order at most
`n`. -/
theorem isVassilievOfOrderLE_conwayCoefficient (n : ℕ) :
    Knot.Link.IsVassilievOfOrderLE n
      fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => K.conwayCoefficient n :=
  Vassiliev.isVassilievOfOrderLE_coeff_conway (C := Knot.Link.conwayPolynomial)
    (fun _ _ _ h => (conwayPolynomial_eq_conway_of_isDiagramOf h).symm) n

/-- The Conway coefficient `c_n` of knots in `ℝ³`, as a rational number, is a Vassiliev invariant
of order at most `n`. -/
theorem isVassilievOfOrderLE_conwayCoefficient_cast (n : ℕ) :
    Knot.Link.IsVassilievOfOrderLE n
      fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient n : ℚ) := by
  obtain ⟨h1, h2⟩ := isVassilievOfOrderLE_conwayCoefficient n
  refine ⟨fun L L' h => congrArg (Int.cast : ℤ → ℚ) (h1 L L' h), fun k K T hk hT => ?_⟩
  have h := congrArg (Int.cast : ℤ → ℚ) (h2 k K T hk hT)
  rw [Int.cast_sum, Int.cast_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [smul_eq_mul, Int.cast_mul, zsmul_eq_mul]

/-- The Alexander–Conway power series of a knot in `ℝ³` is `h / (e^{h/2} - e^{-h/2})` times the
value of its Conway polynomial at `z = e^{h/2} - e^{-h/2}`. -/
theorem closureValue_alexanderConwaySeriesOfWord_eq
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Braid.closureValue alexanderConwaySeriesOfWord K =
      hDivExpHalfSub * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
        K.conwayPolynomial := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link K
  rw [apply_eq_of_isDiagramOf (A := Braid.closureValue alexanderConwaySeriesOfWord)
      (fun _ _ _ _ h => closureValue_alexanderConwaySeries h) hD,
    conwayPolynomial_eq_conway_of_isDiagramOf hD]

/-- On a complete resolution of a singular knot with `k` double points the alternating sums of
the Conway coefficient `c_k` and of the coefficient of `hᵏ` of the Alexander–Conway power series
agree: the coefficients `c_j` with `j < k` have vanishing alternating sums. -/
theorem sum_conwayCoefficient_eq_sum_coeff {k : ℕ}
    (K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k)
    (T : (Fin k → Bool) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hT : K.IsUnsignedResolution T) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        ((T ε).conwayCoefficient k : ℚ) =
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        PowerSeries.coeff k (Braid.closureValue alexanderConwaySeriesOfWord (T ε)) := by
  set Q : Polynomial ℤ := ∑ ε : Fin k → Bool,
    (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • (T ε).conwayPolynomial with hQ
  have hcoeff : ∀ j, Q.coeff j = ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • (T ε).conwayCoefficient j := by
    intro j
    rw [hQ, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun ε _ => Polynomial.coeff_smul _ _ _
  have hlow : ∀ j < k, Q.coeff j = 0 := fun j hj => by
    rw [hcoeff]
    exact (isVassilievOfOrderLE_conwayCoefficient j).2 k K T hj hT
  have hsum : ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        PowerSeries.coeff k (Braid.closureValue alexanderConwaySeriesOfWord (T ε)) =
      PowerSeries.coeff k (hDivExpHalfSub *
        Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub Q) := by
    rw [hQ, ← Polynomial.coe_eval₂RingHom, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [map_zsmul, mul_smul_comm, map_zsmul, Polynomial.coe_eval₂RingHom,
      closureValue_alexanderConwaySeriesOfWord_eq]
  rw [hsum, coeff_hDivExpHalfSub_mul_eval₂ Q k hlow, hcoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [smul_eq_mul, Int.cast_mul, zsmul_eq_mul]

/-- **The symbol of the Alexander–Conway power series is the symbol of the Conway polynomial.**
At a chord diagram with `n` chords the symbol of the Conway coefficient `c_n` and the symbol of
the coefficient of `hⁿ` of the Alexander–Conway power series have the same values. -/
theorem isSymbolAt_conwayCoefficient_iff (D : OnCircles 1) (r : ℚ) :
    Vassiliev.IsSymbolAt
        (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
        D r ↔
      Vassiliev.IsSymbolAt
        (fun K => PowerSeries.coeff D.order (Braid.closureValue alexanderConwaySeriesOfWord K))
        D r := by
  have key : ∀ (k : ℕ) (K : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k)
      (T : (Fin k → Bool) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      K.chordDiagram = D → K.IsPositiveResolution T →
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          ((T ε).conwayCoefficient D.order : ℚ) =
        ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          PowerSeries.coeff D.order (Braid.closureValue alexanderConwaySeriesOfWord (T ε)) := by
    intro k K T hD hT
    have hk : D.order = k := by rw [← hD, Knot.MarkedSingularLink.order_chordDiagram]
    obtain ⟨F, hF, -, hc⟩ := hT
    rw [hk]
    exact sum_conwayCoefficient_eq_sum_coeff K T ⟨F, hF, hc⟩
  exact ⟨fun h => ⟨isVassilievOfOrderLE_coeff_of_forall_isClosure
        (A := Braid.closureValue alexanderConwaySeriesOfWord)
        (fun _ _ _ _ hc => closureValue_alexanderConwaySeries hc) D.order,
      fun k K T hD hT => (key k K T hD hT).symm.trans (h.2 k K T hD hT)⟩,
    fun h => ⟨isVassilievOfOrderLE_conwayCoefficient_cast D.order,
      fun k K T hD hT => (key k K T hD hT).trans (h.2 k K T hD hT)⟩⟩

/-- The value at a chord diagram with `n` chords of the symbol of the Conway coefficient `c_n` is
the state sum of the diagram: `1` if smoothing all the chords leaves one circle and `0`
otherwise. -/
theorem isSymbolAt_conwayCoefficient (D : OnCircles 1) :
    Vassiliev.IsSymbolAt
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
      D (Jacobi.conwayWeight ℚ (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D))) :=
  (isSymbolAt_conwayCoefficient_iff D _).2 (isSeriesSymbol_conwayWeight D)

/-- The Conway coefficient `c_2` of the left trefoil exceeds that of the trivial knot by `1`, the
value of the symbol of `c_2` at the chord diagram of two crossing chords: the two knots, with two
more trivial knots, are the positive resolution of a singular knot with this chord diagram. -/
theorem conwayCoefficient_two_leftTrefoil_sub_unknot :
    (Knot.leftTrefoil.conwayCoefficient 2 : ℚ) - (Knot.unknot.conwayCoefficient 2 : ℚ) = 1 := by
  have hord : (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)).order = 2 := by
    rw [OnCircles.order_mk]
    decide
  have h := isSymbolAt_conwayCoefficient (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide))
  rw [hord, Jacobi.conwayWeight_ofChordDiagram ℚ, if_pos (by decide)] at h
  exact Vassiliev.apply_leftTrefoil_sub_apply_unknot _
    (isVassilievOfOrderLE_conwayCoefficient_cast 2).1 (by decide) h

/-- The symbol of the Conway coefficient `c_n` vanishes at the chord diagrams with `n` chords one
of which is isolated. -/
theorem isSymbolAt_conwayCoefficient_zero_of_hasIsolatedChord {D : OnCircles 1}
    (hD : D.HasIsolatedChord) :
    Vassiliev.IsSymbolAt
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
      D 0 :=
  Vassiliev.isSymbolAt_zero_of_cornerSum_eq_zero rfl hD
    (isVassilievOfOrderLE_conwayCoefficient_cast _) fun _ _ _ _ hab hX hj =>
    Vassiliev.cornerSum_eq_zero_of_isIsolatedChord
      (Vassiliev.isIsotopyInvariant_curveVal (isVassilievOfOrderLE_conwayCoefficient_cast _).1)
      (Vassiliev.hasOrderLE_curveVal (isVassilievOfOrderLE_conwayCoefficient_cast _)) hab hX hj
      one_pos (by norm_num)

/-- The state sum `Jacobi.conwayWeight` vanishes on the closed diagram of a chord diagram with an
isolated chord. -/
theorem conwayWeight_ofChordDiagram_of_hasIsolatedChord {D : OnCircles 1}
    (hD : D.HasIsolatedChord) :
    Jacobi.conwayWeight ℚ (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) = 0 :=
  Vassiliev.isSymbolAt_unique (isSymbolAt_conwayCoefficient D)
    (isSymbolAt_conwayCoefficient_zero_of_hasIsolatedChord hD)

/-- There is a linear functional on the space of unframed chord diagrams on a circle whose value
on the class of each chord diagram is the state sum `Jacobi.conwayWeight` of the diagram. -/
theorem exists_forall_apply_of_eq_conwayWeight :
    ∃ S : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ, ∀ D : OnCircles 1,
      S (ReducedSpace.of ℚ D) =
        Jacobi.conwayWeight ℚ (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) := by
  set φ : (OnCircles 1 →₀ ℚ) →ₗ[ℚ] ℚ := (Jacobi.conwayWeight ℚ).comp
    (Finsupp.lift (Jacobi.ClosedSpace ℚ) ℚ (OnCircles 1)
      fun D => Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) with hφ
  have hsingle : ∀ D : OnCircles 1, φ (Finsupp.single D 1) =
      Jacobi.conwayWeight ℚ (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) := by
    intro D
    rw [hφ, LinearMap.comp_apply]
    simp
  have hker : fourTerm ℚ 1 ⊔ oneTerm ℚ 1 ≤ LinearMap.ker φ := by
    refine sup_le (fun x hx => ?_) ?_
    · rw [LinearMap.mem_ker, hφ, LinearMap.comp_apply,
        LinearMap.mem_ker.1 (Jacobi.fourTerm_le_ker_lift_ofChordDiagram ℚ hx), map_zero]
    · unfold oneTerm
      rw [Submodule.span_le]
      rintro x ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hsingle,
        conwayWeight_ofChordDiagram_of_hasIsolatedChord hD]
  exact ⟨Submodule.liftQ _ φ hker, fun D => (Submodule.liftQ_apply _ φ _).trans (hsingle D)⟩

/-- **The symbol of the Conway polynomial on the space of unframed chord diagrams.** There is
exactly one linear functional on the space of unframed chord diagrams on a circle whose value on
the class of every chord diagram `D` is the value at `D` of the symbol of the Conway coefficient
`c_n`, `n` the number of chords of `D`. -/
theorem existsUnique_forall_isSymbolAt_conwayCoefficient :
    ∃! S : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ, ∀ D : OnCircles 1,
      Vassiliev.IsSymbolAt
        (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => (K.conwayCoefficient D.order : ℚ))
        D (S (ReducedSpace.of ℚ D)) := by
  obtain ⟨S, hS⟩ := exists_forall_apply_of_eq_conwayWeight
  refine ⟨S, fun D => by rw [hS D]; exact isSymbolAt_conwayCoefficient D, fun S' hS' => ?_⟩
  refine ReducedSpace.hom_ext fun D => ?_
  rw [hS D]
  exact Vassiliev.isSymbolAt_unique (hS' D) (isSymbolAt_conwayCoefficient D)

end MelvinMorton
