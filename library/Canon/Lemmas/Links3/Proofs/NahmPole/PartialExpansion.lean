import Canon.Lemmas.Links3.Proofs.NahmPole.Conormal
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion
import Canon.Published3.NahmPole.PartialExpansion

/-!
# Partial expansions on open sets of coordinates

`KapustinWitten.HasExpansionTo` asks for an expansion of a complex function near the boundary points
of an open set `W` of coordinates, with complex terms `y^γ (log y)^p c(x)`.  For functions that are
smooth where `y > 0` it is `Published3.HasExpansionTo` on the part of `W` in the half space.

## Main results

* `Published3.Links.PartialExpansion.hasExpansionTo_iff`: the comparison.
-/

open Set KapustinWitten
open scoped ContDiff

namespace Published3.Links.PartialExpansion

/-- The power of the normal coordinate with a complex exponent. -/
theorem exp_mul_log (γ : ℂ) {y : ℝ} (hy : 0 < y) : Complex.exp (γ * Real.log y) =
    (y ^ γ.re : ℝ) * (Real.cos (γ.im * Real.log y) + Real.sin (γ.im * Real.log y) * Complex.I) := by
  apply Complex.ext <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.exp_re,
      Complex.exp_im, Real.rpow_def_of_pos hy, mul_comm (Real.log y)]

/-- A complex term as a term with a pair of coefficients. -/
theorem expansionTerm_eq (q : ℂ × ℕ) (c : (Fin 3 → ℝ) → ℂ) {z : Coord} (hz : 0 < z 3) :
    expansionTerm q (fun x => (c x, -Complex.I * c x)) z = complexTerm q.1 q.2 c z := by
  simp only [expansionTerm, complexTerm, exp_mul_log _ hz, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring

/-- A term with a pair of coefficients as a sum of two complex terms. -/
theorem expansionTerm_eq_add (q : ℂ × ℕ) (c : (Fin 3 → ℝ) → ℂ × ℂ) {z : Coord} (hz : 0 < z 3) :
    expansionTerm q c z = complexTerm q.1 q.2 (fun x => ((c x).1 + Complex.I * (c x).2) / 2) z +
      complexTerm (starRingEnd ℂ q.1) q.2 (fun x => ((c x).1 - Complex.I * (c x).2) / 2) z := by
  simp only [expansionTerm, complexTerm, exp_mul_log _ hz, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.conj_re, Complex.conj_im, neg_mul, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  linear_combination (-(z 3 ^ q.1.re : ℝ) * (Real.log (z 3) : ℂ) ^ q.2 *
    Real.sin (q.1.im * Real.log (z 3)) * (c (Fin.init z)).2) * Complex.I_mul_I

variable {W : Set Coord}

/-- Conormality near the boundary part of an open set is conormality on the points above it. -/
theorem isConormal_overBoundary_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hW : IsOpen W) {M : ℝ} {g : Coord → E} : IsConormal M (overBoundary W) g ↔
      (∀ z ∈ overBoundary W ∩ upperPart, ContDiffAt ℝ ∞ g z) ∧ IsConormalNear W M g := by
  refine ⟨fun h => ⟨(h 0).1, fun U Y _ hY hUW =>
    h.mono_set (boundaryBox_subset_overBoundary hY hUW)⟩, fun ⟨hg, h⟩ => .of_forall_exists ?_⟩
  intro z hz
  by_cases h0 : z 3 = 0
  · obtain ⟨U, Y, hU, hY, hzU, hUW⟩ := exists_boundaryBox_subset hW hz.2
    exact ⟨boundaryBox U Y, isOpen_boundaryBox hU Y, ⟨hzU, by rwa [h0, abs_zero]⟩,
      h U Y hU hY hUW⟩
  · exact ⟨overBoundary W ∩ {w | w 3 ≠ 0},
      (isOpen_overBoundary hW).inter (isOpen_ne_fun (continuous_apply 3) continuous_const),
      ⟨hz, h0⟩, isConormal_of_ne_zero (fun w hw => hw.2) fun w hw => hg w ⟨hw.1.1, hw.2⟩⟩

/-- **The two notions of a partial expansion agree**: a complex function has an expansion to the
order `M` on the part of an open set `W` in the half space exactly when it is smooth on `W` for
`y > 0` and has one near the boundary part of `W`. -/
theorem hasExpansionTo_iff (hW : IsOpen W) {M : ℝ} {f : Coord → ℂ} :
    Published3.HasExpansionTo M (W ∩ {z | 0 ≤ z 3}) f ↔
      ContDiffOn ℝ ∞ f (W ∩ {z | 0 < z 3}) ∧ KapustinWitten.HasExpansionTo W M f := by
  have hS : W ∩ {z : Coord | 0 ≤ z 3} ∩ {z | 0 < z 3} = W ∩ {z | 0 < z 3} := by
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_of_lt (show 0 < z 3 from h.2)⟩, h.2⟩⟩
  have hX : {x : Fin 3 → ℝ | (Fin.snoc x 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}} = boundaryPart W :=
    boundaryPart_eq W
  have hO : {z ∈ W ∩ {z : Coord | 0 ≤ z 3} |
      (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}} =
        overBoundary W ∩ {z | 0 ≤ z 3} := by
    ext z
    have hz : (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3} ↔
        Fin.init z ∈ boundaryPart W := hX ▸ Iff.rfl
    exact ⟨fun h => ⟨⟨h.1.1, hz.1 h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, hz.2 h.1.2⟩⟩
  simp only [Published3.HasExpansionTo, hS, hX, hO,
    ← Conormal.isConormal_iff (isOpen_overBoundary hW), isConormal_overBoundary_iff hW]
  constructor
  · rintro ⟨-, hf, I, c, hc, -, h⟩
    refine ⟨hf, ∑ q ∈ I,
      (complexTerm q.1 q.2 (fun x => ((c q x).1 + Complex.I * (c q x).2) / 2) +
        complexTerm (starRingEnd ℂ q.1) q.2 fun x => ((c q x).1 - Complex.I * (c q x).2) / 2),
      sum_mem fun q hq => add_mem (complexTerm_mem _ _ ?_) (complexTerm_mem _ _ ?_),
      h.congr fun z hz => ?_⟩
    · exact ((hc q hq).fst.add (contDiffOn_const.mul (hc q hq).snd)).div_const 2
    · exact ((hc q hq).fst.sub (contDiffOn_const.mul (hc q hq).snd)).div_const 2
    · simp only [Finset.sum_apply, Pi.add_apply, expansionTerm_eq_add _ _ hz.2]
  · rintro ⟨hf, T, hT, h⟩
    obtain ⟨s, c, hc, -, hs⟩ := exists_sum_eq_of_mem hT
    have he : EqOn (fun z => f z - T z) (fun z => f z - ∑ q ∈ s,
        expansionTerm q (fun x => (c q x, -Complex.I * c q x)) z) upperPart := fun z hz => by
      simp only [hs, expansionTerm_eq _ _ hz]
    refine ⟨⟨W, hW, rfl⟩, hf, s, fun q x => (c q x, -Complex.I * c q x),
      fun q _ => (hc q).prodMk (contDiffOn_const.mul (hc q)), fun z hz => ?_,
      h.congr fun z hz => he hz.2⟩
    refine ContDiffAt.congr_of_eventuallyEq ?_
      (he.symm.eventuallyEq_of_mem (isOpen_upperPart.mem_nhds hz.2))
    refine (hf.contDiffAt ((hW.inter isOpen_upperPart).mem_nhds ⟨hz.1.1, hz.2⟩)).sub ?_
    rw [funext hs]
    exact ContDiffAt.sum fun q _ =>
      contDiffAt_complexTerm _ _ (isOpen_boundaryPart hW) (hc q) hz.1.2 hz.2

end Published3.Links.PartialExpansion
