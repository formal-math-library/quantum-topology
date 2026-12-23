import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylFundamentalDomain
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.BoundedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkedWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Monodromy

/-!
# Weyl modules of the fundamental alcove

The dominant weights below a weight inside the walls of the affine Weyl group are inside them and
each orbit has at most one weight there, so by the linkage principle the Weyl modules of these
weights are simple. They are then the indecomposable tilting modules of their highest weights, as
the region is stable under `-w₀`. For a simple datum it is the fundamental alcove.

## Main statements

* `Canon.LusztigSpecialisation.isHighestWeightTilting_weylModule_of_abs_lt`
* `Canon.LusztigSpecialisation.isSimpleModule_weylModule_of_mem_fundamentalAlcove`
* `Canon.LusztigSpecialisation.isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove`
-/

noncomputable section

open Finsupp

namespace Canon

namespace CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- The longest element sends a dominant weight to an antidominant one and `ρ` to `-ρ`. -/
lemma IsLongestWord.weightWord_nonpos {word : List I} (hw : D.IsLongestWord word)
    (h : D.IsFiniteType) :
    (∀ μ : I → ℤ, (∀ i, 0 ≤ μ i) → ∀ i, D.weightWord word μ i ≤ 0) ∧
      D.weightWord word D.weylVector = -D.weylVector := by
  classical
  have hle : ∀ x : I →₀ ℤ, 0 ≤ x → D.wordProd word x ≤ 0 := fun x hx => by
    conv_lhs => rw [← x.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonpos fun l _ => ?_
    rw [show single l (x l) = x l • single l (1 : ℤ) by simp, map_smul]
    exact smul_nonpos_of_nonneg_of_nonpos (hx l) (hw.2 l)
  refine ⟨fun μ hμ i => ?_, ?_⟩
  · set g := D.wordProd word
    have hy : g⁻¹ (single i 1) ≤ 0 := by
      refine (h.nonneg_or_nonpos (inv_mem (D.wordProd_mem_weylGroup word)) i).resolve_left
        fun hp => ?_
      have := hle _ hp i
      rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq, single_eq_same,
        coe_zero, Pi.zero_apply] at this
      omega
    have e := weightPairing_weightWord_wordProd (D := D) μ (g⁻¹ (single i 1)) word
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq,
      weightPairing_single, one_mul] at e
    have h0 := weightPairing_mono (D := D) hμ hy
    rw [map_zero] at h0
    have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
    nlinarith
  · have e := D.rootHom_wordProd word D.twoRho
    rw [hw.wordProd_twoRho h, map_neg, h.rootHom_twoRho_eq, map_zsmul] at e
    funext i
    have := congrFun e i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    omega

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}

/-- In finite type the Weyl modules of the weights inside the walls are simple. -/
theorem isSimpleModule_weylModule_of_abs_lt (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word) {n : I → ℕ}
    (hn : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w ((fun i => (n i : ℤ)) + D.weylVector) i| <
      D.translationMultiple (orderOf (ζ ^ D.symmetriserGcd)) i) :
    IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) := by
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  refine isSimpleModule_weylModule_of_linked (s := s) (word := word) hD n hs (fun ν => ?_)
    fun μ x hμ hx e ⟨a, ha, hax⟩ => ?_
  · have := finiteDimensional_weylModule (ζ := ζ) (n := ν) hD
    exact exists_isRMatrixAction_commute_monodromy hD hword hs (isTypeOne_weylModule D ζ n)
      (isTypeOne_weylModule D ζ ν)
  · have hpos : ∀ ν : I → ℤ, (∀ i, 0 ≤ ν i) → ∀ i, 0 < (ν + D.weylVector) i := fun ν hν i => by
      have := hν i
      simp only [Pi.add_apply, CartanDatum.weylVector]
      omega
    have hμ' := hD.abs_apply_lt_of_le (x' := μ + D.weylVector) (y := x)
      (fun i => (hpos μ hμ i).le) hx (by rw [e, add_right_comm]) hn
    exact add_right_cancel (hD.eq_of_mem_affineWeylGroup_of_abs_lt
      (hpos _ fun i => Int.natCast_nonneg (n i)) (hpos μ hμ) hn hμ' ha hax).symm

/-- In finite type the Weyl modules of the weights inside the walls are the indecomposable tilting
modules of their highest weights. -/
theorem isHighestWeightTilting_weylModule_of_abs_lt (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word) {n : I → ℕ}
    (hn : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w ((fun i => (n i : ℤ)) + D.weylVector) i| <
      D.translationMultiple (orderOf (ζ ^ D.symmetriserGcd)) i) :
    IsHighestWeightTilting D ζ (WeylModule D ζ n) n := by
  refine isHighestWeightTilting_weylModule_of_isSimpleModule hD n
    (isSimpleModule_weylModule_of_abs_lt hD hs hword hn) fun m hm => ?_
  obtain ⟨hneg, hρ⟩ := hword.weightWord_nonpos hD
  set g := D.weightWord word
  set ν : I → ℤ := g (-fun i => (n i : ℤ)) with hνdef
  have hν : D.weightLattice.IsDominant ν := fun i => by
    show 0 ≤ ν i
    rw [hνdef, map_neg, Pi.neg_apply]
    have := hneg _ (fun j => Int.natCast_nonneg (n j)) i
    omega
  -- the two dominant weights in the orbit of `-n` are equal
  have hle : ∀ a b : I → ℕ, (∃ w ∈ D.weightLattice.weylGroup,
      w (fun i => (a i : ℤ)) = fun i => (b i : ℤ)) →
      ∃ x : I →₀ ℤ, 0 ≤ x ∧ (fun i => (a i : ℤ)) =
        (fun i => (b i : ℤ)) + D.weightLattice.rootHom x := by
    rintro a b ⟨w, hw, hab⟩
    have := finiteDimensional_weylModule (ζ := ζ) (n := a) hD
    obtain ⟨-, htop, hweights⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := a) hD
    exact hweights _ (hab ▸ weightSpace_weylGroup_ne_bot hw htop)
  have hνn : (fun i => ((ν i).toNat : ℤ)) = ν := funext fun i => Int.toNat_of_nonneg (hν i)
  obtain ⟨w, hw, hwm⟩ := hm
  have hg : g ∈ D.weightLattice.weylGroup := D.weightWord_mem_weylGroup word
  have hmν : (fun i => (m i : ℤ)) = ν := by
    obtain ⟨x, hx, ex⟩ := hle (fun i => (ν i).toNat) m ⟨w * g⁻¹, mul_mem hw (inv_mem hg), by
      rw [hνn, hνdef, LinearEquiv.mul_apply, ← LinearEquiv.mul_apply g⁻¹ g, inv_mul_cancel,
        LinearEquiv.coe_one, id_eq, hwm]⟩
    obtain ⟨y, hy, ey⟩ := hle m (fun i => (ν i).toNat) ⟨g * w⁻¹, mul_mem hg (inv_mem hw), by
      rw [hνn, hνdef, LinearEquiv.mul_apply, ← hwm, ← LinearEquiv.mul_apply w⁻¹ w, inv_mul_cancel,
        LinearEquiv.coe_one, id_eq]⟩
    rw [hνn] at ex ey
    rw [ex, add_assoc, ← map_add, left_eq_add] at ey
    have h0 := (add_eq_zero_iff_of_nonneg hx hy).1 (hD.eq_zero_of_rootHom_eq_zero ey)
    rw [ex, h0.1, map_zero, add_zero]
  refine isSimpleModule_weylModule_of_abs_lt hD hs hword fun v hv i => ?_
  have e : (fun i => (m i : ℤ)) + D.weylVector =
      g (-((fun i => (n i : ℤ)) + D.weylVector)) := by
    rw [hmν, neg_add, map_add, map_neg g D.weylVector, hρ, neg_neg]
  rw [e, map_neg, map_neg, ← LinearEquiv.mul_apply, Pi.neg_apply, abs_neg]
  exact hn _ (mul_mem hv hg) i

/-- The Weyl modules of the fundamental alcove are simple. -/
theorem isSimpleModule_weylModule_of_mem_fundamentalAlcove (hD : D.IsSimple)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word) {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈
      D.fundamentalAlcove (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd)))) :
    IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) :=
  isSimpleModule_weylModule_of_abs_lt hD.1 hs hword
    fun _ hw i => hD.abs_apply_lt_translationMultiple hn hw i

/-- The Weyl modules of the fundamental alcove are the indecomposable tilting modules of their
highest weights. -/
theorem isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove (hD : D.IsSimple)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word) {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈
      D.fundamentalAlcove (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd)))) :
    IsHighestWeightTilting D ζ (WeylModule D ζ n) n :=
  isHighestWeightTilting_weylModule_of_abs_lt hD.1 hs hword
    fun _ hw i => hD.abs_apply_lt_translationMultiple hn hw i

end LusztigSpecialisation

end Canon

end
