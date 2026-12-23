import Canon.Vassiliev.Symbol
import Canon.Lemmas.MelvinMorton.ConwayOrder
import Canon.Lemmas.LinkPoly.ConwayMarkedWalk
import Canon.Lemmas.Jacobi.SmoothingRotate
import Canon.Lemmas.LinkPoly.ConwayAnchor
import Canon.Lemmas.Vassiliev.PositiveResolutionCode
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# The symbol of the Alexander–Conway power series

Let `A` be an invariant of knots with values in power series in `h` that on the closure of a
braid word is the Alexander–Conway power series of the word.  The symbol of the coefficient of
`hⁿ` of `A` at a chord diagram with `n` chords is `1` if smoothing all the chords leaves one
circle and `0` otherwise.

A singular knot has a positive resolution on one code with marked negative crossings; on the cube
of crossing changes at the marked crossings the alternating sum of the Conway polynomials starts
in degree `k` with the coefficient `(-1) ^ k` or `0`, according to whether the diagram with the
marked crossings smoothed is one closed curve; and this happens exactly when the smoothing of
the chords of the chord diagram of the singular knot has one cycle.

## Main results

* `MelvinMorton.isSymbolAt_coeff_of_forall_isClosure`: the symbol.
-/

open scoped Manifold

namespace MelvinMorton

open Diagram

variable
  {A : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ}

/-- A Gauss code on one circle of a chord diagram without chords is the empty word. -/
theorem length_eq_zero_of_order_eq_zero {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w)
    (h : (ChordDiagram.OnCircles.mk w hw).order = 0) : (w 0).length = 0 := by
  rw [ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one] at h
  rcases List.eq_nil_or_concat (w 0) with h0 | ⟨l, a, h0⟩
  · rw [h0]; rfl
  · have hmem : a ∈ w 0 := by rw [h0]; simp
    have h2 := Jacobi.count_eq_two_of_isCode hw a hmem
    have h3 := List.count_le_length (a := a) (l := w 0)
    omega

/-- The value of the symbol of the coefficient of `hⁿ` of an invariant of knots that on the
closure of a braid word is the Alexander–Conway power series of the word, at a chord diagram of
order `n` with Gauss word `w`: `1` if smoothing all the chords leaves one circle, `0`
otherwise. -/
theorem isSymbolAt_coeff_of_forall_isClosure
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w) :
    Vassiliev.IsSymbolAt
      (fun K => PowerSeries.coeff (ChordDiagram.OnCircles.mk w hw).order (A K))
      (ChordDiagram.OnCircles.mk w hw)
      (if ∀ x y, (Jacobi.smoothingPerm (w 0) (Jacobi.count_eq_two_of_isCode hw)).SameCycle x y
        then (1 : ℚ) else 0) := by
  classical
  refine ⟨isVassilievOfOrderLE_coeff_of_forall_isClosure hA _, fun k K T hcd hT => ?_⟩
  have hk : (ChordDiagram.OnCircles.mk w hw).order = k := by
    rw [← hcd]
    exact ChordDiagram.order_ofEndpoints _
  rw [hk]
  obtain ⟨T', P, o, c, hT', hc, hsign, hdiag, hword⟩ := Vassiliev.exists_positiveResolution_code K
  rw [Vassiliev.sum_eq_of_isPositiveResolution K hT hT' (fun L => PowerSeries.coeff k (A L))
    fun L L' h => by
      obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
      rw [apply_eq_of_isDiagramOf hA hD, apply_eq_of_isDiagramOf hA (hD.of_isotopic h)]]
  -- the series of the diagrams
  have hterm : ∀ ε : Fin k → Bool,
      PowerSeries.coeff k (A (T' ε)) =
      (fun S : Finset P.Crossing => PowerSeries.coeff k (hDivExpHalfSub *
        Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
          (LinkPoly.conway (P.crossingChanges S) (o.crossingChanges S))))
        ((Finset.univ.filter fun j => ε j = true).image c) := fun ε => by
    rw [apply_eq_of_isDiagramOf hA (hdiag ε)]
  rw [Finset.sum_congr rfl fun ε _ => by rw [hterm ε],
    Finset.sum_cube_eq_sum_powerset_image c hc fun S : Finset P.Crossing =>
      PowerSeries.coeff k (hDivExpHalfSub *
        Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
          (LinkPoly.conway (P.crossingChanges S) (o.crossingChanges S)))]
  have hcard : (Finset.univ.image c).card = k := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  -- the alternating sum is the series of one polynomial
  have hsum : ∑ S ∈ (Finset.univ.image c).powerset, (-1 : ℤ) ^ S.card •
      PowerSeries.coeff k (hDivExpHalfSub *
        Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
          (LinkPoly.conway (P.crossingChanges S) (o.crossingChanges S))) =
      PowerSeries.coeff k (hDivExpHalfSub *
        Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
          (∑ S ∈ (Finset.univ.image c).powerset, (-1 : Polynomial ℤ) ^ S.card *
            LinkPoly.conway (P.crossingChanges S) (o.crossingChanges S))) := by
    rw [← sum_crossingChanges_series, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rcases Nat.even_or_odd S.card with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_smul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, map_neg, neg_one_smul]
  rw [hsum, coeff_hDivExpHalfSub_mul_eval₂ _ k fun j hj =>
    coeff_sum_crossingChanges_conway_of_lt o _ (hcard.symm ▸ hj), coeff_sum_crossingChanges_conway]
  have hcomp : P.numComponentsB = 1 := (hdiag fun _ => false).numComponents_eq
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- no double points: the constant term of the series of a knot
    subst hk0
    have hlen := length_eq_zero_of_order_eq_zero hw hk
    rw [if_pos fun x => absurd x.2 (by omega)]
    have hU : (Finset.univ.image c) = ∅ := by
      rw [Finset.univ_eq_empty, Finset.image_empty]
    rw [hU, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      one_smul,
      LinkPoly.coeff_zero_conway_of_numComponents_eq_one (P.crossingChanges ∅)
        (o.crossingChanges ∅) hcomp]
    simp
  · -- the lowest coefficient of the cube
    have hn : 0 < P.numCrossings := Fin.pos (c ⟨0, hkpos⟩)
    have hl : P.loops = 0 := by
      rcases P.numComponents_eq_one_iff.1 hcomp with ⟨h0, -⟩ | ⟨-, hl⟩
      · omega
      · exact hl
    have hcube := LinkPoly.conway.sum_crossingChanges_coeff_card o hn hl (Finset.univ.image c)
    rw [hcard] at hcube
    rw [hcube]
    have hprod : ∏ x ∈ Finset.univ.image c, P.sign o x = (-1) ^ k := by
      rw [Finset.prod_image fun x _ y _ h => hc h, Finset.prod_congr rfl fun j _ => hsign j,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hb := LinkPoly.conway.out_start P o hn
    have h1 := LinkPoly.conway.sameCycle_walk_of_isAscending o hb
      (LinkPoly.conway.isAscending_empty_of_numComponents_eq_one o hb hcomp)
    have ha : o.out (P.edge (LinkPoly.conway.start P o hn)) = false := by
      rw [o.out_edge, hb]
      rfl
    obtain ⟨hw', hmk⟩ := hword _ ha
    have e1 := LinkPoly.conway.forall_sameCycle_walk_iff_smoothingPerm o c hc h1 _ ha
      (Jacobi.count_eq_two_of_isCode hw')
    have e2 := Jacobi.forall_sameCycle_smoothingPerm_iff_of_mk_eq hw' hw (hmk.trans hcd)
    by_cases hs : ∀ x y,
        (Jacobi.smoothingPerm (w 0) (Jacobi.count_eq_two_of_isCode hw)).SameCycle x y
    · rw [if_pos hs, if_pos (e1.2 (e2.2 hs)), hprod]
      rcases Nat.even_or_odd k with h | h
      · rw [h.neg_one_pow]; simp
      · rw [h.neg_one_pow]; simp
    · rw [if_neg hs, if_neg fun h => hs (e2.1 (e1.1 h))]
      simp

end MelvinMorton
