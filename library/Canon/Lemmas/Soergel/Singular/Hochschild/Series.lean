import Canon.Lemmas.Braid.Cable.Split
import Canon.Lemmas.Soergel.Singular.Hochschild.Comparison
import Canon.Lemmas.Soergel.Singular.Hochschild.FreeRight
import Canon.Lemmas.Soergel.Singular.Outer.Invariance

/-!
# The series of coloured homology from those of the cable

If a closable coloured word is modelled by its cable, then the triply graded homology of the
complex of the cable tensored with the bimodule of the blocks is the product of copies of the
coloured homology of the word, one for each monomial of the basis of the polynomials in the
strands over those symmetric in the blocks.  So the dimensions of coloured homology are those of
the cable divided by the Poincaré polynomial of the blocks, up to a shift.

## Main results

* `Soergel.Singular.sum_single_blockExponents_cableBlock`: the Poincaré polynomial of the blocks.
* `Soergel.Singular.nonempty_tripleHomology_colouredComplex_equiv`: the decomposition.
* `Soergel.Singular.hasCabledSeries_of_isCableModel`: the series.
-/

noncomputable section

namespace Soergel.Singular

open Braid GradedBimoduleComplex

variable {n N : ℕ} (μ : Fin n → ℕ) (hN : ∑ a, μ a = N)

/-- In a cable the earlier strands of the block of a strand are those before it in its cable. -/
theorem earlierCount_cableSlot (y : Σ a, Fin (μ a)) :
    earlierCount (cableBlock μ hN) (cableSlot μ hN (Equiv.refl _) y) = (y.2 : ℕ) := by
  classical
  obtain ⟨a, j⟩ := y
  rw [earlierCount]
  refine (congrArg Finset.card (Finset.ext fun x => ?_ :
    _ = (Finset.Iio j).image fun i => cableSlot μ hN (Equiv.refl _) ⟨a, i⟩)).trans ?_
  · obtain ⟨⟨b, i⟩, rfl⟩ := (cableSlot μ hN (Equiv.refl _)).surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio,
      cableBlock, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, cableSlot_lt_iff,
      Equiv.refl_apply]
    constructor
    · rintro ⟨h | ⟨-, h⟩, rfl⟩
      · exact absurd h (lt_irrefl _)
      · exact ⟨i, h, rfl⟩
    · rintro ⟨i', hi', h⟩
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := eq_of_heq h
      exact ⟨Or.inr ⟨rfl, hi'⟩, rfl⟩
  rw [Finset.card_image_of_injective _ fun i i' h => by simpa using h, Fin.card_Iio]

/-- **The Poincaré polynomial of the blocks of a cable** sums the powers of the degrees of the
monomials of the basis. -/
theorem sum_single_blockExponents_cableBlock :
    ∑ e : blockExponents (cableBlock μ hN),
      HahnSeries.single (2 * ∑ x, (e.1 x : ℤ)) (1 : ℤ) = blockPoincare μ := by
  classical
  rw [Finset.sum_coe_sort (blockExponents (cableBlock μ hN))
    (fun e => HahnSeries.single (2 * ∑ x, (e x : ℤ)) (1 : ℤ))]
  have hprod : ∀ (s : Finset (Fin N)) (e : Fin N → ℕ),
      ∏ x ∈ s, HahnSeries.single (2 * (e x : ℤ)) (1 : ℤ) =
        HahnSeries.single (2 * ∑ x ∈ s, (e x : ℤ)) (1 : ℤ) := fun s e => by
    induction s using Finset.induction_on with
    | empty => simp [HahnSeries.single_zero_one]
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, ih, HahnSeries.single_mul_single, Finset.sum_insert hx, mul_add,
        mul_one]
  calc ∑ e ∈ blockExponents (cableBlock μ hN), HahnSeries.single (2 * ∑ x, (e x : ℤ)) (1 : ℤ)
      = ∑ e ∈ Fintype.piFinset fun x => Finset.range (earlierCount (cableBlock μ hN) x + 1),
          ∏ x, HahnSeries.single (2 * (e x : ℤ)) (1 : ℤ) :=
        Finset.sum_congr (by ext e; simp [mem_blockExponents, Fintype.mem_piFinset])
          fun e _ => (hprod _ e).symm
    _ = ∏ x, ∑ t ∈ Finset.range (earlierCount (cableBlock μ hN) x + 1),
          HahnSeries.single (2 * (t : ℤ)) (1 : ℤ) :=
        (Finset.prod_univ_sum _ fun _ (t : ℕ) => HahnSeries.single (2 * (t : ℤ)) (1 : ℤ)).symm
    _ = blockPoincare μ := by
        rw [← (cableSlot μ hN (Equiv.refl _)).prod_comp, Fintype.prod_sigma, blockPoincare]
        refine Finset.prod_congr rfl fun a _ => ?_
        simp only [earlierCount_cableSlot]
        rw [Finset.prod_range]

/-- Inverting the letters in place does not change the colours at the end. -/
theorem endColours_flipLetters (w : List (Fin (n - 1) × Bool)) :
    endColours (flipLetters w) μ = endColours w μ := by
  induction w generalizing μ with
  | nil => rfl
  | cons l w ih => exact ih _

/-- For colours that agree the variables of the blocks agree. -/
theorem cableVar_cast (k : Type) [CommRing k] {μ' : Fin n → ℕ} (h : μ' = μ)
    (hN' : ∑ a, μ' a = N) (y : ColourVar μ) :
    cableVar k μ' hN' ⟨y.1, Fin.cast (congrFun h y.1).symm y.2⟩ = cableVar k μ hN y := by
  subst h
  rfl

variable {μ}

set_option maxSynthPendingDepth 3 in
/-- **The homology of the cable with the blocks at its end is a product of copies of coloured
homology**, one for each monomial of the basis, shifted by its degree. -/
theorem nonempty_tripleHomology_colouredComplex_equiv (k : Type) [CommRing k] [IsDomain k]
    {w : List (Fin (n - 1) × Bool)} (h : endColours w μ = μ) (hw : IsCableModel k μ hN w)
    (i j l : ℤ) :
    Nonempty (tripleHomology (colouredComplex k μ hN (flipLetters w)) l (j - 2 * l) i ≃ₗ[k]
      ((e : blockExponents (cableBlock (endColours w μ) (sum_endColours μ hN w))) →
        colouredHomology k μ w h i (j - 2 * ∑ x, (e.1 x : ℤ)) l)) := by
  set M := rouquierBraid k N (cableBraid μ hN (flipLetters w) (Equiv.refl _)) with hM
  have hblock : cableEndBlock μ hN (flipLetters w) = cableBlock μ hN :=
    cableBlock_congr (((comp_slotsAfter_symm_eq_endColours μ _).trans
      (endColours_flipLetters μ w)).trans h) _ hN
  let p := cableVar k (endColours w μ) (sum_endColours μ hN w)
  have hpf := cableVar_family k (endColours w μ) (sum_endColours μ hN w)
  obtain ⟨e₁⟩ := nonempty_termwiseHomology_equiv_tripleHomology M (cableBlock μ hN)
    (hasIntervalFibres_cableBlock μ hN) (card_cableBlock μ hN)
    ((M.toGraded.restrictLeft (cableVar k μ hN) (cableVar_family k μ hN)).restrictRight p hpf)
    (colourVarAt μ) (endVarAt μ w h) (fun _ => rfl) (LinearEquiv.refl k M.carrier)
    (fun t m => M.toGraded_leftAct _ m)
    (fun t m => by
      have hv : p (endVarAt μ w h t) = cableVar k μ hN (colourVarAt μ t) :=
        cableVar_cast μ hN k h _ (colourVarAt μ t)
      exact (congrArg (fun f => M.toGraded.rightAct f m) hv).trans (M.toGraded_rightAct _ m))
    (fun _ => rfl) (fun _ _ => Submodule.map_id _) l j i
  obtain ⟨e₂⟩ := ((hw.restrictRight p hpf).trans
    (HtpyEquiv.tensor_restrictRight (M := braidComplex k μ w)
      (blockRegular k (endColours w μ) (sum_endColours μ hN w)) p hpf)
    ).nonempty_termwiseHomology_equiv (colourVarAt μ) (endVarAt μ w h) l j i
  obtain ⟨e₃⟩ := nonempty_termwiseHomology_tensor_blockRegular_equiv (endColours w μ)
    (sum_endColours μ hN w) (braidComplex k μ w) (colourVarAt μ) (endVarAt μ w h) l j i
  rw [colouredComplex, hblock]
  exact ⟨(e₁.symm.trans e₂).trans e₃⟩

variable (K : Type) [Field K]

/-- **A closable word that is modelled by its cable has the series of the cable.** -/
theorem hasCabledSeries_of_isCableModel {w : List (Fin (n - 1) × Bool)} (h : endColours w μ = μ)
    (hw : IsCableModel K μ hN w) : HasCabledSeries K μ w h := by
  classical
  let E := blockExponents (cableBlock (endColours w μ) (sum_endColours μ hN w))
  let C := colouredComplex K μ hN (flipLetters w)
  have hdec : ∀ i j l, Nonempty (HHH C (j - 2 * N) ((N : ℤ) - l) i ≃ₗ[K]
      ((e : E) → colouredHomology K μ w h i (j - 2 * ∑ x, (e.1 x : ℤ)) l)) := fun i j l => by
    obtain ⟨e⟩ := nonempty_tripleHomology_colouredComplex_equiv hN K h hw i j l
    have e' := HHH.equivTripleHomology C (j - 2 * N) ((N : ℤ) - l) i
    rw [show (N : ℤ) - ((N : ℤ) - l) = l by ring,
      show j - 2 * N + 2 * ((N : ℤ) - l) = j - 2 * l by ring] at e'
    exact ⟨e'.trans e⟩
  have hfin := fun i l => finite_colouredComplex μ hN K (flipLetters w) ((N : ℤ) - l) i
  have hfinite : ∀ i j l, Module.Finite K (colouredHomology K μ w h i j l) := fun i j l => by
    obtain ⟨e⟩ := hdec i j l
    have := (hfin i l).1 (j - 2 * N)
    let e₀ : E := ⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩
    have := Module.Finite.of_surjective
      ((LinearMap.proj (φ := fun e : E =>
        colouredHomology K μ w h i (j - 2 * ∑ x, (e.1 x : ℤ)) l) e₀).comp e.toLinearMap)
      ((Function.surjective_eval e₀).comp e.surjective)
    have h₀ : j - 2 * ∑ x, (e₀.1 x : ℤ) = j := by simp [e₀]
    rwa [h₀] at this
  have hdim : ∀ i j l, (Module.finrank K (HHH C (j - 2 * N) ((N : ℤ) - l) i) : ℤ) =
      ∑ e : E, (Module.finrank K
        (colouredHomology K μ w h i (j - 2 * ∑ x, (e.1 x : ℤ)) l) : ℤ) := fun i j l => by
    obtain ⟨e⟩ := hdec i j l
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    push_cast
    rfl
  have hbdd : ∀ i l, BddBelow (Function.support fun j : ℤ =>
      (Module.finrank K (colouredHomology K μ w h i j l) : ℤ)) := fun i l => by
    obtain ⟨b, hb⟩ := (hfin i l).2
    refine ⟨b + 2 * N, fun j hj => ?_⟩
    have hle : (Module.finrank K (colouredHomology K μ w h i j l) : ℤ) ≤
        Module.finrank K (HHH C (j - 2 * N) ((N : ℤ) - l) i) := by
      rw [hdim]
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun e _ => Int.natCast_nonneg _)
        (Finset.mem_univ (⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩ : E)))
      rw [show j - 2 * ∑ x : Fin N, (((0 : Fin N → ℕ) x : ℕ) : ℤ) = j by simp]
    have := hb (show j - 2 * N ∈ Function.support fun a : ℤ =>
        Module.finrank K (HHH C a ((N : ℤ) - l) i) from fun h0 => by
      simp only [Function.mem_support] at hj
      simp only at h0
      omega)
    omega
  refine ⟨fun i l => HahnSeries.ofSuppBddBelow _ (hbdd i l),
    fun i j l => ⟨hfinite i j l, rfl⟩, 2 * (N : ℤ), N, 0, fun i l => ?_⟩
  ext j
  have hP : blockPoincare μ = ∑ e : E, HahnSeries.single (2 * ∑ x, (e.1 x : ℤ)) (1 : ℤ) := by
    rw [sum_single_blockExponents_cableBlock, h]
  have hcoeff : ∀ s : ℤ, (HahnSeries.ofSuppBddBelow _ (hbdd i l) *
      HahnSeries.single s (1 : ℤ)).coeff j =
        Module.finrank K (colouredHomology K μ w h i (j - s) l) := fun s => by
    conv_lhs => rw [show j = j - s + s by ring]
    rw [HahnSeries.coeff_mul_single_add, mul_one]
    rfl
  have hR : ((HahnSeries.single (2 * (N : ℤ))) (1 : ℤ) *
      colouredSeries μ K (flipLetters w) ((N : ℤ) - l) i).coeff j =
        Module.finrank K (HHH C (j - 2 * N) ((N : ℤ) - l) i) := by
    conv_lhs => rw [show j = j - 2 * (N : ℤ) + 2 * N by ring]
    rw [HahnSeries.coeff_single_mul_add, one_mul, colouredSeries_coeff μ hN K]
  rw [add_zero, hR, hdim, hP, Finset.mul_sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun e _ => hcoeff _

end Soergel.Singular
