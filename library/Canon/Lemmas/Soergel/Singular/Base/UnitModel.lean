import Canon.Lemmas.Braid.Cable.Split
import Canon.Lemmas.Soergel.Singular.Base.UnitLetter
import Canon.Lemmas.Soergel.Singular.CableModel

/-!
# A crossing of two slots of colour one is modelled by its cable

When the two slots of a letter have colour one, the cable of the letter is a single Artin
generator or its inverse, and the Rouquier complex of it, restricted on the left to the blocks,
is the complex of singular Soergel bimodules of the letter extended on the right to all
polynomials, whatever the colours of the other slots are.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.isCableModel_singleton_of_one`: the letter is modelled by its cable.
-/

noncomputable section

namespace Soergel.Singular

open Braid Braid.BraidGroup GradedBimoduleComplex Polynomial QuantumInvariant

variable (k : Type) [CommRing k] {n : ℕ} (μ : Fin n → ℕ) {N : ℕ} (hN : ∑ a, μ a = N)

/-- A block of one strand. -/
theorem filter_cableBlock_of_one {s : Fin n} (hs : μ s = 1) {p : Fin N}
    (hp : p.val = bundleOffset id μ s.val) :
    (Finset.univ.filter fun x => cableBlock μ hN x = s) = {p} := by
  ext x
  rw [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun h => Fin.ext ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨i, hi', hx⟩ := exists_eq_bundleOffset_add μ hN x
    rw [h.2] at hi' hx
    omega
  · subst h
    exact cableBlock_eq_of_le_of_lt μ hN (by omega) (by omega)

/-- The variable of a block of one strand is minus the strand. -/
theorem blockVar_of_one {c : Fin N → Fin n} {μ' : Fin n → ℕ} {y : ColourVar μ'} {p : Fin N}
    (hy : μ' y.1 = 1) (hc : (Finset.univ.filter fun x => c x = y.1) = {p}) :
    blockVar k c μ' y = -MvPolynomial.X p := by
  have h0 : (y.2 : ℕ) = 0 := by have := y.2.isLt; omega
  rw [blockVar, blockPoly, hc, Finset.prod_singleton, h0]
  simp

/-- The variables of a block without the two exchanged strands are invariant. -/
theorem blockVar_mem_invariants {J : Fin (N - 1)} {c : Fin N → Fin n} {μ' : Fin n → ℕ}
    {y : ColourVar μ'} (hlo : c (lo N J) ≠ y.1) (hhi : c (hi N J) ≠ y.1) :
    blockVar k c μ' y ∈ invariants k N J := by
  rw [mem_invariants]
  have h : (blockPoly k c y.1).map (swapVar k N J).toRingHom =
      blockPoly k c y.1 := by
    rw [blockPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx' : c x = y.1 := (Finset.mem_filter.mp hx).2
    rw [Polynomial.map_sub, map_X, map_C]
    change X - C (MvPolynomial.rename (Equiv.swap (lo N J) (hi N J)) (MvPolynomial.X x)) = _
    rw [MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne
      (fun h : x = lo N J => hlo (by rw [← h]; exact hx'))
      fun h : x = hi N J => hhi (by rw [← h]; exact hx')]
  conv_rhs => rw [blockVar, ← h, coeff_map]
  rfl

/-- The variables at the end of a letter are hit by those of its slots and the others. -/
theorem surjective_rightStrandVar (j : Fin (n - 1)) :
    Function.Surjective (rightStrandVar μ j) := by
  have hne : hi n j ≠ lo n j := fun h => absurd (congrArg Fin.val h) (by simp [lo, hi])
  rintro ((r | r) | ⟨⟨s, r⟩, h, h'⟩)
  · exact ⟨⟨lo n j, r.cast (colour_swap_lo μ j).symm⟩, by simp [rightStrandVar]⟩
  · exact ⟨⟨hi n j, r.cast (colour_swap_hi μ j).symm⟩, by simp [rightStrandVar, hne]⟩
  · exact ⟨⟨s, r.cast (by simp [adjSwap_apply_of_ne j h h'])⟩, by
      simp [rightStrandVar, show s ≠ lo n j from h, show s ≠ hi n j from h']⟩

/-- **A letter whose two slots have colour one is modelled by its cable.** -/
theorem isCableModel_singleton_of_one (j : Fin (n - 1)) (e : Bool) (ha : μ (lo n j) = 1)
    (hb : μ (hi n j) = 1) : IsCableModel k μ hN [(j, e)] := by
  set off := bundleOffset id μ j.val with hoff
  have h1 : bundleOffset id μ (j.val + 1) = off + 1 := by
    have := bundleOffset_succ id μ (lo n j)
    rwa [id_eq, ha] at this
  have h2 : off + 1 < N := by
    have := bundleOffset_add_le_sum id μ (hi n j)
    simp only [id_eq, hN, hb] at this
    change bundleOffset id μ (j.val + 1) + 1 ≤ N at this
    omega
  let J : Fin (N - 1) := ⟨off, by omega⟩
  have hp : (Finset.univ.filter fun x => cableBlock μ hN x = lo n j) = {lo N J} :=
    filter_cableBlock_of_one μ hN ha rfl
  have hq : (Finset.univ.filter fun x => cableBlock μ hN x = hi n j) = {hi N J} :=
    filter_cableBlock_of_one μ hN hb h1.symm
  have hJlo : cableBlock μ hN (lo N J) = lo n j :=
    (Finset.mem_filter.mp (by rw [hp]; exact Finset.mem_singleton_self _ :
      lo N J ∈ Finset.univ.filter fun x => cableBlock μ hN x = lo n j)).2
  have hJhi : cableBlock μ hN (hi N J) = hi n j :=
    (Finset.mem_filter.mp (by rw [hq]; exact Finset.mem_singleton_self _ :
      hi N J ∈ Finset.univ.filter fun x => cableBlock μ hN x = hi n j)).2
  let ws : OtherVar μ j → ℤ := fun z => colourWeight μ z.1
  let ω : MvPolynomial (OtherVar μ j) k →ₐ[k] MvPolynomial (Fin N) k :=
    MvPolynomial.aeval fun z => cableVar k μ hN z.1
  have hωX : ∀ z, ω (MvPolynomial.X z) = cableVar k μ hN z.1 := fun z =>
    MvPolynomial.aeval_X _ z
  have hμ : μ ∘ adjSwap n j = μ := by
    funext s
    by_cases h : s = lo n j
    · rw [h, colour_swap_lo, ha, hb]
    by_cases h' : s = hi n j
    · rw [h', colour_swap_hi, ha, hb]
    · exact congrArg μ (adjSwap_apply_of_ne j h h')
  have hbraid : cableBraid μ hN (flipLetters [(j, e)]) (Equiv.refl _) =
      if e then (σ J)⁻¹ else σ J := by
    rw [show flipLetters [(j, e)] = [(j, !e)] from rfl, cableBraid_singleton,
      letterWord_eq μ (j, !e) (a := lo n j) (b := hi n j) rfl rfl, ha, hb]
    cases e <;> simp [Garside.blockCrossingWord, Garside.descWord, Garside.invWord, ← hoff, J,
      σNat_of_lt (show off < N - 1 by omega)]
  have hEH : BimoduleComplex.HtpyEquiv
      (rouquierBraid k N (cableBraid μ hN (flipLetters [(j, e)]) (Equiv.refl _)))
      (if e then negativeEH k N J else positiveEH k N J) := by
    rw [hbraid]
    cases e
    · exact htpyEquiv_rouquierBraid_σ k N J
    · exact htpyEquiv_rouquierBraid_σ_inv k N J
  unfold IsCableModel
  refine (hEH.toGraded.restrictLeft _ _).trans ?_
  refine (GradedBimoduleComplex.HtpyEquiv.trans ?_
    ((GradedBimoduleComplex.HtpyEquiv.rightUnit (letterComplex μ j k e)).symm.tensor
      (GradedBimoduleComplex.HtpyEquiv.refl
        (blockRegular k (μ ∘ adjSwap n j) (sum_adjSwap μ hN j)))))
  refine GradedBimoduleComplex.HtpyEquiv.symm ?_
  refine Unit.htpyEquiv_unitLetter J ω (fun z => ?_) (fun z => ?_) _ e ha hb
    (leftStrandVar μ j) (rightStrandVar μ j) (weight_leftStrandVar μ j)
    (weight_rightStrandVar μ j) (surjective_rightStrandVar μ j) (fun x => ?_) _ fun y => ?_
  · rw [hωX]
    exact cableVar_family k μ hN z.1
  · rw [hωX]
    exact blockVar_mem_invariants k (by rw [hJlo]; exact fun h => z.2.1 h.symm)
      (by rw [hJhi]; exact fun h => z.2.2 h.symm)
  · rw [leftStrandVar]
    split_ifs with h h'
    · exact blockVar_of_one k (h.symm ▸ ha) (by rw [h]; exact hp)
    · exact blockVar_of_one k (h'.symm ▸ hb) (by rw [h']; exact hq)
    · exact (hωX ⟨x, h, h'⟩).symm
  · change blockVar k (cableBlock (μ ∘ adjSwap n j) _) (μ ∘ adjSwap n j) y = _
    rw [cableBlock_congr hμ _ hN, rightStrandVar]
    split_ifs with h h'
    · exact blockVar_of_one k ((congrFun hμ y.1).trans (h.symm ▸ ha)) (by rw [h]; exact hp)
    · exact blockVar_of_one k ((congrFun hμ y.1).trans (h'.symm ▸ hb)) (by rw [h']; exact hq)
    · exact (hωX ⟨⟨y.1, y.2.cast _⟩, h, h'⟩).symm

end Soergel.Singular
