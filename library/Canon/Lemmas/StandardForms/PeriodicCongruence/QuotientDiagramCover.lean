/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.AxisWinding
import Canon.Lemmas.Knot.RotationIsotopy
import Canon.Lemmas.Knot.RotationQuotientDiagram
import Canon.Lemmas.StandardForms.PeriodicCongruence.CutTotal
import Canon.Lemmas.StandardForms.PeriodicCongruence.JonesFormula
import Canon.Lemmas.StandardForms.PeriodicCongruence.RotationCover
import Canon.Lemmas.StandardForms.PeriodicCongruence.Sheets
import Canon.Lemmas.StandardForms.PeriodicCongruence.StateSum

/-!
# The codes of a rotation invariant link and of its quotient, for any period

A regular projection of a link invariant under the rotation of order `q` gives one of the quotient,
and a code of the first covers a code of the second freely.  The numbers of circles less one of a
lifted state and of `q` copies of the state below agree modulo `q - 1`; modulo `2 (q - 1)` they
agree if the linking number with the axis is odd and differ by `q - 1` if it is even.  Hence the
Jones polynomials satisfy the congruences, if `q` is a power of a prime.

## Main results

* `StandardForms.PeriodicCongruence.sub_one_modEq_of_count`: the congruences of the counts.
* `StandardForms.PeriodicCongruence.exists_diagram_cover`: the diagrams and the covering.
* `StandardForms.PeriodicCongruence.jonesPolynomial_sub_pow_mem`,
  `StandardForms.PeriodicCongruence.jonesPolynomial_sub_mul_pow_mem`: the congruences.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial Diagram Knot

namespace StandardForms.PeriodicCongruence

/-- If `c + (q - 1) f = q c'` with `c ≥ 1`, then `c - 1` is `q (c' - 1)` modulo `q - 1`, modulo
`2 (q - 1)` for odd `f`, and for even `f` it is `q (c' - 1) + (q - 1)` modulo `2 (q - 1)`. -/
theorem sub_one_modEq_of_count {c c' f q : ℕ} (hq : 1 < q) (hc : 1 ≤ c)
    (h : c + (q - 1) * f = q * c') :
    c - 1 ≡ q * (c' - 1) [MOD q - 1] ∧ (Odd f → c - 1 ≡ q * (c' - 1) [MOD 2 * (q - 1)]) ∧
      (Even f → c - 1 ≡ q * (c' - 1) + (q - 1) [MOD 2 * (q - 1)]) := by
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  obtain ⟨b, rfl⟩ : ∃ b, c' = b + 1 := ⟨c' - 1, by
    rcases Nat.eq_zero_or_pos c' with rfl | h'
    · simp at h; omega
    · omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  have e : (Q + 1) * b + Q = a + Q * f := by
    rw [mul_add, mul_one] at h
    omega
  refine ⟨?_, fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
  · refine Nat.ModEq.add_right_cancel' Q ?_
    rw [e]
    exact Nat.modEq_iff_dvd.2 ⟨(f : ℤ) - 1, by push_cast; ring⟩
  · subst hj
    have e' : (Q + 1) * b = a + 2 * Q * j := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm Q 2] at e
      omega
    rw [e']
    exact Nat.modEq_iff_dvd.2 ⟨j, by push_cast; ring⟩
  · subst hj
    rw [e]
    exact Nat.modEq_iff_dvd.2 ⟨j, by push_cast; ring⟩

variable {n m q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The covering of diagrams for any period.**  The quotient of a rotation invariant link with
regular projection has a regular projection, and a code of the first diagram covers a code of the
second freely, keeping directions, with the congruences of the numbers of circles less one. -/
theorem exists_diagram_cover (hL : L.IsRotationQuotient q L') {D : PlaneDiagram n}
    (hD : D.IsProjectionOf L) :
    ∃ D' : PlaneDiagram m, D'.IsProjectionOf L' ∧
      ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
        P.Presents o D → P'.Presents o' D' →
          ∃ C : PD.CyclicCover P P' q, (∀ d, o'.out (C.proj d) = o.out d) ∧
            (∀ c j, C.deckCrossing^[j] c = c → q ∣ j) ∧
            (∀ k : ℕ, (k = q - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (q - 1))) → ∀ s,
              P.numCircles (s ∘ C.crossing) - 1 ≡ q * (P'.numCircles s - 1) + 0 [MOD k]) ∧
            (0 < n → Even L.axisLinkingNumber → ∀ s, P.numCircles (s ∘ C.crossing) - 1 ≡
              q * (P'.numCircles s - 1) + (q - 1) [MOD 2 * (q - 1)]) := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.1.exists_symmetry
  obtain ⟨κ, ψ, hκ, hκπ, hκfib, hq, hψ⟩ := exists_projection hL hsym hφ hpos hper
  obtain ⟨D', hD'⟩ := exists_isProjectionOf_quotient hL hD
  refine ⟨D', hD', fun P o P' o' hP hP' => ?_⟩
  obtain ⟨comp, par, hmark⟩ := id hP
  obtain ⟨comp', par', hmark'⟩ := id hP'
  have hψd : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ i).1.differentiable (by simp)
  obtain ⟨C, ho, hdeck, hproj, hloops⟩ := exists_cyclicCover_of_rotation hL hD hD' hsym hφ hpos
    hper hκ hκπ hκfib hq hψd (fun i => (hψ i).2.1) (fun i => (hψ i).2.2.1)
    (fun i => (hψ i).2.2.2) hmark hmark'
  have h0 : ∀ i t, D i t ≠ 0 := fun i t e => hL.1.2.1 i t <| by
    rw [hD.1] at e
    exact ⟨by simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e,
      by simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e⟩
  have hq0 : q ≠ 0 := (Nat.zero_lt_of_lt hL.1.1).ne'
  have hfree : ∀ c j, C.deckCrossing^[j] c = c → q ∣ j :=
    dvd_of_deckCrossing_iterate C (Complex.isPrimitiveRoot_exp q hq0)
      (planeToComplex_planeRotation q) h0 hdeck
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := by
      by_contra hm
      exact (hκ ⟨0, Nat.pos_of_ne_zero hm⟩).choose.elim0
    refine ⟨C, ho, hfree, fun k _ s => ?_, fun h => absurd h (lt_irrefl 0)⟩
    rw [hP.numCircles_eq_zero, hP'.numCircles_eq_zero, Nat.zero_sub, mul_zero]
  have hpow : ∀ i t, planeToComplex (D' (κ i) (ψ i t)) = planeToComplex (D i t) ^ q :=
    fun i t => by rw [hD'.1, ← hq, vertProj_axisPow, planeToComplex_planePow, hD.1]
  have hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings :=
    fun i t => mem_crossings_quotient_iff hL hD hD' (hq i t)
  have h0' : ∀ c x, D' c x ≠ 0 := fun c x e => by
    obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := (hψ i).2.2.1 x
    have a := hpow i t
    rw [e, map_zero] at a
    exact h0 i t
      (planeToComplex_injective ((eq_zero_of_pow_eq_zero a.symm).trans (map_zero _).symm))
  obtain ⟨w, hw, hlk⟩ := hD.exists_winding h0
  obtain ⟨A', hA', -, hAc, hAp⟩ := (PD.IsMarking.toRaw hmark').exists_complexDrawing
  have hA0 : (0 : ℂ) ∉ A'.support := by
    rintro ⟨c, x, e⟩
    exact h0' c x
      (planeToComplex_injective ((hA' c x).symm.trans e |>.trans (map_zero _).symm))
  obtain ⟨u, hu, hlog⟩ := PD.exists_cutNumber A' hA0
  have hψ' : ∀ i, Continuous (deriv (ψ i)) := fun i => (hψ i).1.continuous_deriv (by simp)
  have hmono : ∀ i, StrictMono (ψ i) := fun i => strictMono_of_deriv_pos (hψ i).2.1
  have key : ∀ s, P.numCircles (s ∘ C.crossing) + (q - 1) * C.fixedCircles s =
      q * P'.numCircles s ∧ (C.fixedCircles s : ZMod 2) = (L.axisLinkingNumber : ZMod 2) :=
    fun s => by
      obtain ⟨h1, h2⟩ := numCircles_add_fixedCircles_of_marking C hL.1.1 hmark hmark' ho
        (planeToComplex_planeRotation q) hdeck κ ψ hψd hψ' hmono hpow hcross h0 h0' hproj A' hA'
        hAc hAp hu hlog s
      refine ⟨h1, h2.trans ?_⟩
      rw [hlk]
      exact intCast_cutTotal_add_fixedLoops C hL.1.1 hfree hmark hmark' ho
        (planeToComplex_planeRotation q) (hD.map_planeRotation hsym)
        (fun i => (hφ i).continuous) hloops κ ψ hψd hψ' hmono hpow hcross h0 h0' hproj A' hA' hAc
        hAp hlog w hw
  have hodd : ∀ s, Odd (C.fixedCircles s) ↔ Odd L.axisLinkingNumber := fun s => by
    rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.intCast_eq_one_iff_odd, (key s).2]
  have h1 : ∀ s, 1 ≤ P.numCircles (s ∘ C.crossing) := fun s =>
    P.one_le_numCircles (hn.trans_eq hP.numComponents_eq.symm) _
  refine ⟨C, ho, hfree, ?_, fun _ heven s => ?_⟩
  · rintro k (rfl | ⟨hlk', rfl⟩) s
    · exact (sub_one_modEq_of_count hL.1.1 (h1 s) (key s).1).1
    · exact (sub_one_modEq_of_count hL.1.1 (h1 s) (key s).1).2.1 ((hodd s).2 hlk')
  · refine (sub_one_modEq_of_count hL.1.1 (h1 s) (key s).1).2.2 ?_
    rw [← Nat.not_odd_iff_even, hodd, Int.not_odd_iff_even]
    exact heven

/-- Codes of equivariantly isotopic regular positions of a rotation invariant link and of its
quotient, with the Jones polynomials of the two links. -/
theorem exists_code_cover (hL : L.IsRotationQuotient q L') :
    ∃ (P P' : PD) (o : P.Orientation) (o' : P'.Orientation) (C : PD.CyclicCover P P' q),
      L.jonesPolynomial = LinkPoly.jones P o ∧ L'.jonesPolynomial = LinkPoly.jones P' o' ∧
      (∀ d, o'.out (C.proj d) = o.out d) ∧
      (∀ c j, C.deckCrossing^[j] c = c → q ∣ j) ∧
      (∀ k : ℕ, (k = q - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (q - 1))) → ∀ s,
        P.numCircles (s ∘ C.crossing) - 1 ≡ q * (P'.numCircles s - 1) + 0 [MOD k]) ∧
      (0 < n → Even L.axisLinkingNumber → ∀ s, P.numCircles (s ∘ C.crossing) - 1 ≡
        q * (P'.numCircles s - 1) + (q - 1) [MOD 2 * (q - 1)]) := by
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.1.exists_symmetry
  obtain ⟨κ, ψ, hκ, -, -, hq, hψ⟩ := exists_projection hL hsym hφ hpos hper
  obtain ⟨w, L₁, D, hiso, hD, hlk, hw⟩ := hL.1.exists_regular
  obtain ⟨L₁', hiso', hw'⟩ := L'.exists_isotopic_shear (w := ofHoriz (w, 0)) (by simp)
  obtain ⟨F, hF, hF0, hF1, hFinv⟩ := hiso
  have hq₁ : L₁.IsRotationQuotient q L₁' :=
    Link.isRotationQuotient_of_projection (hF1 ▸ hFinv 1) hκ (fun i t => by rw [hw, hq, hw'])
      (fun i => (hψ i).1.differentiable (by simp)) (fun i => (hψ i).2.1) fun i => (hψ i).2.2.1
  obtain ⟨D', hD', hcov⟩ := exists_diagram_cover hq₁ hD
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  obtain ⟨P', o', hP'⟩ := PD.exists_presents D'
  obtain ⟨C, ho, hfree, hm, hm'⟩ := hcov P o P' o' hP hP'
  rw [hlk] at hm hm'
  exact ⟨P, P', o, o', C,
    jonesPolynomial_eq_jones_of_isDiagramOf ⟨D, hP, L₁, ⟨F, hF, hF0, hF1⟩, hD⟩,
    jonesPolynomial_eq_jones_of_isDiagramOf ⟨D', hP', L₁', hiso', hD'⟩, ho, hfree, hm, hm'⟩

/-- The congruence of the Jones polynomials in `t ^ (1 / 4)` from that of the codes. -/
theorem eval₂_sub_mul_pow_mem {p r k : ℕ} {a b : ℤ[T;T⁻¹]}
    (h : a - (-T 1 - T (-1)) ^ r * b ^ q ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 1 - T (-1)) ^ k - 1}) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit a -
        (-T 2 - T (-2)) ^ r * eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit b ^ q ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1} := by
  have h2 := Ideal.mem_map_of_mem (eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit) h
  rw [Ideal.map_span, Set.image_pair] at h2
  simpa [val_inv_unit_T] using h2

/-- **Murasugi's congruence for a period `q = p ^ e`**, in the variable `t ^ (1 / 4)`. -/
theorem jonesPolynomial_sub_pow_mem {p e : ℕ} (hp : p.Prime) (hq : q = p ^ e)
    (hL : L.IsRotationQuotient q L') {k : ℕ}
    (hk : k = q - 1 ∨ (Odd L.axisLinkingNumber ∧ k = 2 * (q - 1))) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit
        (L.jonesPolynomial - L'.jonesPolynomial ^ q) ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ k - 1} := by
  obtain ⟨P, P', o, o', K, hV, hV', ho, hfree, hm, -⟩ := exists_code_cover hL
  rw [hV, hV', map_sub, map_pow]
  simpa using eval₂_sub_mul_pow_mem (jones_sub_mul_pow_mem K hp hq hfree o o' ho (hm k hk))

/-- **The shifted congruence** if the linking number with the axis is even. -/
theorem jonesPolynomial_sub_mul_pow_mem {p e : ℕ} (hp : p.Prime) (hq : q = p ^ e)
    (hL : L.IsRotationQuotient q L') (hn : 0 < n) (hlk : Even L.axisLinkingNumber) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit L.jonesPolynomial -
        (-T 2 - T (-2)) ^ (q - 1) *
          eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit L'.jonesPolynomial ^ q ∈
      Ideal.span {(p : ℤ[T;T⁻¹]), (-T 2 - T (-2)) ^ (2 * (q - 1)) - 1} := by
  obtain ⟨P, P', o, o', K, hV, hV', ho, hfree, -, hm⟩ := exists_code_cover hL
  rw [hV, hV']
  exact eval₂_sub_mul_pow_mem (jones_sub_mul_pow_mem K hp hq hfree o o' ho (hm hn hlk))

end StandardForms.PeriodicCongruence
