import Canon.Lemmas.Soergel.Coloured.Markov
import Canon.Lemmas.Soergel.Yified.Components
import Canon.Soergel.Singular.Hochschild
import Canon.Braid.LabelledClosure

/-!
# Invariance of coloured homology from the series of the cable

If the dimensions of the coloured homology of a closable coloured word are, up to a shift, those
of the cable of the word divided by the Poincaré polynomial of its blocks
(`Soergel.Singular.HasCabledSeries`), then the invariance of the quotient under labelled Markov
moves makes the coloured homology an invariant of the coloured closure up to one shift of the
three degrees.

## Main results

* `Soergel.Singular.endColours_strandPerm`: colours travel along the strands.
* `Soergel.Singular.exists_shift_of_seriesRel`: words with related series have the same homology
  up to a shift.
* `Soergel.Singular.exists_shift_colouredHomology_of_hasCabledSeries`: invariance under isotopy of
  the coloured closure.
-/

noncomputable section

open scoped Manifold

namespace Soergel.Singular

variable {n : ℕ}

/-- The colour at the end of the slot to which a strand goes is that of the strand. -/
theorem endColours_strandPerm (w : List (Fin (n - 1) × Bool)) (μ : Fin n → ℕ) (a : Fin n) :
    endColours w μ (Braid.strandPerm w a) = μ a := by
  induction w generalizing μ a with
  | nil => simp [endColours]
  | cons l w ih =>
    rw [endColours, Braid.strandPerm_cons, Equiv.Perm.mul_apply, ih, Function.comp_apply,
      Braid.BraidGroup.adjSwap, Equiv.swap_apply_self]

/-- In a closable word the strands keep their colours. -/
theorem colour_strandPerm_of_endColours_eq {w : List (Fin (n - 1) × Bool)} {μ : Fin n → ℕ}
    (h : endColours w μ = μ) (a : Fin n) : μ (Braid.strandPerm w a) = μ a :=
  (congrFun h _).symm.trans (endColours_strandPerm w μ a)

variable (K : Type) [Field K] (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- The coloured homology of a closable word is finite in each degree and, up to a shift, its
dimensions are those of the cable divided by the Poincaré polynomial of the blocks: the Hochschild
degree of the cable counts downwards, and its letters are inverted in place. -/
def HasCabledSeries (h : endColours w μ = μ) : Prop :=
  ∃ H : ℤ → ℤ → LaurentSeries ℤ,
    (∀ i j l, Module.Finite K (colouredHomology K μ w h i j l) ∧
      (H i l).coeff j = Module.finrank K (colouredHomology K μ w h i j l)) ∧
      ∃ d c v : ℤ, ∀ i l, H i l * blockPoincare μ =
        HahnSeries.single d 1 * colouredSeries μ K (flipLetters w) (c - l) (i + v)

variable {K μ w}

/-- **Words with related series have the same coloured homology up to a shift.** -/
theorem exists_shift_of_seriesRel {n' : ℕ} {μ' : Fin n' → ℕ}
    {w' : List (Fin (n' - 1) × Bool)} {h : endColours w μ = μ} {h' : endColours w' μ' = μ'}
    (hw : HasCabledSeries K μ w h) (hw' : HasCabledSeries K μ' w' h')
    (hrel : SeriesRel (colouredSeries μ' K (flipLetters w')) (blockPoincare μ')
      (colouredSeries μ K (flipLetters w)) (blockPoincare μ)) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (colouredHomology K μ' w' h' i j l ≃ₗ[K]
        colouredHomology K μ w h (i + a) (j + b) (l + c)) := by
  obtain ⟨H, hH, d, c, v, hs⟩ := hw
  obtain ⟨H', hH', d', c', v', hs'⟩ := hw'
  obtain ⟨e, u, t, hr⟩ := hrel
  refine ⟨v' + t - v, -(d' + e - d), c - c' - u, fun i j l => ?_⟩
  have hH'' : H' i l =
      HahnSeries.single (d' + e - d) 1 * H (i + (v' + t - v)) (l + (c - c' - u)) := by
    refine mul_right_cancel₀ (mul_ne_zero (blockPoincare_ne_zero μ')
      (blockPoincare_ne_zero μ)) ?_
    have hs0 := hs (i + (v' + t - v)) (l + (c - c' - u))
    rw [show c - (l + (c - c' - u)) = c' - l + u by ring,
      show i + (v' + t - v) + v = i + v' + t by ring] at hs0
    calc H' i l * (blockPoincare μ' * blockPoincare μ)
        = HahnSeries.single d' 1 *
            (colouredSeries μ' K (flipLetters w') (c' - l) (i + v') * blockPoincare μ) := by
          rw [← mul_assoc, hs', mul_assoc]
      _ = HahnSeries.single (d' + e - d) 1 * (HahnSeries.single d 1 *
            colouredSeries μ K (flipLetters w) (c' - l + u) (i + v' + t)) * blockPoincare μ' := by
          rw [hr, ← mul_assoc, ← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single,
            HahnSeries.single_mul_single, mul_one, sub_add_cancel]
      _ = _ := by rw [← hs0]; ring
  have hcoeff := congrArg (fun F => HahnSeries.coeff F j) hH''
  rw [show j = j + -(d' + e - d) + (d' + e - d) by ring] at hcoeff
  simp only [HahnSeries.coeff_single_mul_add, one_mul] at hcoeff
  rw [show j + -(d' + e - d) + (d' + e - d) = j by ring, (hH' i j l).2,
    (hH (i + (v' + t - v)) (j + -(d' + e - d)) (l + (c - c' - u))).2] at hcoeff
  have := (hH' i j l).1
  have := (hH (i + (v' + t - v)) (j + -(d' + e - d)) (l + (c - c' - u))).1
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by exact_mod_cast hcoeff)

/-- **Coloured homology is an invariant of the coloured closure up to a shift** if it has the
series of the cables and the series satisfy the moves of Markov. -/
theorem exists_shift_colouredHomology_of_hasCabledSeries (hM : BlockMoves K) {n' m : ℕ}
    {μ' : Fin n' → ℕ} {w' : List (Fin (n' - 1) × Bool)} {h : endColours w μ = μ}
    {h' : endColours w' μ' = μ'} (hw : HasCabledSeries K μ w h)
    (hw' : HasCabledSeries K μ' w' h') (f : Fin m → Fin n) (f' : Fin m → Fin n')
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsLabelledClosure w f L) (hL' : Braid.IsLabelledClosure w' f' L')
    (hiso : L.IsotopicB L') (hcol : ∀ c, μ (f c) = μ' (f' c)) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (colouredHomology K μ' w' h' i j l ≃ₗ[K]
        colouredHomology K μ w h (i + a) (j + b) (l + c)) := by
  obtain ⟨C, hC, hCL⟩ := hL
  obtain ⟨C', hC', hC'L⟩ := hL'
  have hCC : C.IsotopicB C' := (hCL.trans hiso).trans hC'L.symm
  obtain ⟨lab, hlab, hf, hcyc⟩ := exists_label hC
  obtain ⟨lab', hlab', hf', hcyc'⟩ := exists_label hC'
  have hμ : (μ ∘ f) ∘ lab = μ := funext fun a =>
    (eq_of_sameCycle (colour_strandPerm_of_endColours_eq h) (hcyc a)).symm
  have hμ' : (μ ∘ f) ∘ lab' = μ' := funext fun a => (hcol (lab' a)).trans
    (eq_of_sameCycle (colour_strandPerm_of_endColours_eq h') (hcyc' a)).symm
  have hrel := seriesRel_flipLetters_of_lMarkovEquiv hM (μ ∘ f) w w' lab lab' hlab
    (Braid.lMarkovEquiv_of_isotopic_closedBraids hC hC' hCC hlab hf hlab' hf')
  rw [hμ, hμ'] at hrel
  exact exists_shift_of_seriesRel hw hw' hrel.symm

end Soergel.Singular
