/-
The degree-two invariant of knots in the Jones and Conway polynomials.
-/
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LinkPoly.JonesEmptyLink
import Canon.Lemmas.LinkPoly.JonesUnique
import Canon.Lemmas.MelvinMorton.AlexanderConway
import Canon.Lemmas.MelvinMorton.ConwayCoefficientSymbol
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.Lemmas.Vassiliev.KnotDegreeTwo

/-!
# The only invariant of degree two

A Vassiliev invariant of knots of order at most two with the same value on the left-handed
trefoil and on the unknot is constant.  So the coefficient of `h ^ 2` of the Jones polynomial at
`t = e ^ h` is `-3` times the coefficient of `z ^ 2` of the Conway polynomial.

## Main results

* `Vassiliev.apply_eq_apply_unknot_of_order_two`: the criterion.
* `Vassiliev.coeff_two_expExpansion_jones`: the identity.
-/

open scoped Manifold

namespace Vassiliev

open Knot Diagram LinkPoly

variable {R : Type*} [CommRing R]

/-- A Vassiliev invariant of order at most two with equal values on the left-handed trefoil and
on the unknot has the same value on every knot. -/
theorem apply_eq_apply_unknot_of_order_two
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hv : v ∈ invariantsOfOrderLE R 1 2) (h : v leftTrefoil = v unknot)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    v K = v unknot := by
  have hX : (ChordDiagram.OnCircles.mk (k := 1) ![[0, 1, 0, 1]] (by decide)).order = 2 := by
    decide
  have key : ∀ D ∈ ChordDiagram.OnCircles.ofOrder 1 2, D.HasIsolatedChord ∨
      D = ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by decide
  have h0 : symbolMap (R := R) 2 ⟨v, hv⟩ = 0 := by
    apply Subtype.ext
    funext D
    rcases key D.1 (ChordDiagram.OnCircles.mem_ofOrder.2 D.2) with hD | hD
    · exact (symbolMap (R := R) 2 ⟨v, hv⟩).2.2 D hD
    · obtain rfl : D = ⟨_, hX⟩ := Subtype.ext hD
      have hr := apply_leftTrefoil_sub_apply_unknot v hv.1 (by decide)
        (isSymbol_symbolMap (R := R) ⟨v, hv⟩ ⟨_, hX⟩)
      rw [h, sub_self] at hr
      exact hr.symm
  have hker : (⟨v, hv⟩ : ↥(invariantsOfOrderLE R 1 2)) ∈ LinearMap.ker (symbolMap (R := R) 2) :=
    LinearMap.mem_ker.2 h0
  rw [ker_symbolMap 1] at hker
  obtain ⟨c, rfl⟩ := exists_eq_const_of_mem_invariantsOfOrderLE_one
    (show v ∈ invariantsOfOrderLE R 1 1 from hker)
  rfl

/-- **The degree-two term of the Jones polynomial.**  The coefficient of `h ^ 2` of the Jones
polynomial of a knot diagram at `t = e ^ h` is `-3` times the coefficient of `z ^ 2` of its Conway
polynomial. -/
theorem coeff_two_expExpansion_jones
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o K) :
    PowerSeries.coeff 2 (LaurentPolynomial.expExpansion (1 / 2) (jones D o)) =
      -3 * ((conway D o).coeff 2 : ℚ) := by
  obtain ⟨S, hS, hV⟩ := exists_isVassilievOfOrderLE_coeff_jones ℚ
  obtain ⟨hc1, hc2⟩ := MelvinMorton.isVassilievOfOrderLE_conwayCoefficient_cast 2
  let w : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℚ := fun L =>
    (L.conwayCoefficient 2 : ℚ)
  let v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℚ := fun L =>
    PowerSeries.coeff 2 (S L)
  have hv : v ∈ invariantsOfOrderLE ℚ 1 2 := hV 2
  have hw : w ∈ invariantsOfOrderLE ℚ 1 2 := ⟨hc1, hc2⟩
  -- the crossingless diagram of the unknot
  obtain ⟨U, hU, hcU⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  obtain ⟨P, q, hP, hl⟩ := PD.exists_numCrossings_eq_zero 1
  have hPU : P.IsDiagramOf q Knot.unknot :=
    ⟨U, PD.presents_of_numCrossings_eq_zero P q U hP hl (U.crossingNumber_eq_zero_iff.1 hcU), hU⟩
  have hvU : v unknot = 0 := by
    show PowerSeries.coeff 2 (S unknot) = 0
    rw [← hS _ _ _ hPU, jones_eq_one_of_isDiagramOf_unknot hPU, map_one]
    simp
  have hwU : w unknot = 0 := by
    show ((unknot.conwayCoefficient 2 : ℤ) : ℚ) = 0
    rw [Link.conwayCoefficient, MelvinMorton.conwayPolynomial_eq_conway_of_isDiagramOf hPU,
      conway_eq_one_of_numCrossings_eq_zero P q hP hl.le]
    simp [Polynomial.coeff_one]
  have hvL : v leftTrefoil = -3 := by
    show PowerSeries.coeff 2 (S leftTrefoil) = -3
    rw [← hS _ _ _ PD.isDiagramOf_trefoilCode_leftTrefoil, PD.jones_trefoilCode]
    simp only [map_add, map_neg, LaurentPolynomial.expExpansion_T_eq_expUnit,
      PowerSeries.coeff_coe_expUnit]
    norm_num [Nat.factorial]
  have hwL : w leftTrefoil - w unknot = 1 :=
    MelvinMorton.conwayCoefficient_two_leftTrefoil_sub_unknot
  have hu := apply_eq_apply_unknot_of_order_two
    (v := v + (3 : ℚ) • w) (add_mem hv (Submodule.smul_mem _ _ hw)) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvU, hwU, hvL]
      linarith) K
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvU, hwU] at hu
  have hwK : w K = ((conway D o).coeff 2 : ℚ) := by
    show ((K.conwayCoefficient 2 : ℤ) : ℚ) = _
    rw [Link.conwayCoefficient, MelvinMorton.conwayPolynomial_eq_conway_of_isDiagramOf hD]
  rw [hS K D o hD, ← hwK]
  show v K = _
  linarith

end Vassiliev
