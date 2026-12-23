import Canon.Other.Proofs.Lemmas.Algebra.ComparisonLattice.Frame
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Two comparisons with coprime annihilators

Two comparisons on the same space `M`, with dots killed by coprime monic polynomials `Z₁` and `Z₂`
and with commuting frames, are coupled as the two factors of a tensor product of 2-representations
are: the coupling is by inverses of `Z₂` modulo `Z₁` and of `Z₁` modulo `Z₂`. The coupled
comparison of index `n₁ + n₂` has trivial kernel.

## Main statements

* `Canon.ComparisonLattice.eq_zero_of_coupled`: the coupled comparison is injective.
* `Canon.ComparisonLattice.frame_comm`: a criterion for the frames to commute.
-/

noncomputable section

namespace Canon.ComparisonLattice

open Polynomial PolynomialModule

variable {k P₁ Q₁ P₂ Q₂ M : Type*} [Field k] [AddCommGroup P₁] [Module k P₁] [AddCommGroup Q₁]
  [Module k Q₁] [AddCommGroup P₂] [Module k P₂] [AddCommGroup Q₂] [Module k Q₂]
  [AddCommGroup M] [Module k M]
  {D₁ : Datum k P₁ Q₁ M} {D₂ : Datum k P₂ Q₂ M} {Z₁ Z₂ : k[X]} {n₁ n₂ : ℤ}
  (h₁ : D₁.IsComparison Z₁ n₁) (h₂ : D₂.IsComparison Z₂ n₂)

open Datum

/-- Frames whose coefficients commute commute. -/
lemma frame_comm (hc : ∀ i j m, frameCoeff h₁ i (frameCoeff h₂ j m) =
      frameCoeff h₂ j (frameCoeff h₁ i m)) (f : PolynomialModule k M) :
    frame h₁ (frame h₂ f) = frame h₂ (frame h₁ f) := by
  have hexp : ∀ {g : PolynomialModule k M} {e : ℕ}, g ∈ degreeLT k M e →
      g = ∑ j ∈ Finset.range e, (X : k[X]) ^ j • const (g.coeff j) := by
    intro g e he
    refine PolynomialModule.ext (Finsupp.ext fun j => ?_)
    simp only [PolynomialModule.coeff_sum, Finsupp.finsetSum_apply, X_pow_smul_const, coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact he j (by omega)
  induction f using PolynomialModule.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single l m =>
    rw [← X_pow_smul_const, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul]
    congr 1
    simp only [frame, extend_const]
    conv_lhs => rw [hexp (frameMap_top h₂ m).1, map_sum]
    conv_rhs => rw [hexp (frameMap_top h₁ m).1, map_sum]
    simp only [_root_.map_smul, extend_const]
    simp only [← frameCoeff_apply]
    conv_lhs => enter [2, j]; rw [hexp (frameMap_top h₁ _).1, Finset.smul_sum]
    conv_rhs => enter [2, i]; rw [hexp (frameMap_top h₂ _).1, Finset.smul_sum]
    simp only [← frameCoeff_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hc, smul_comm]

include h₁ h₂ in
/-- An element in both lattices of degree below the sum of the degrees of their frames is zero. -/
lemma eq_zero_of_mem_both (hcop : IsCoprime Z₁ Z₂)
    (hc : ∀ f, frame h₁ (frame h₂ f) = frame h₂ (frame h₁ f)) {S : PolynomialModule k M}
    (hS₁ : S ∈ lattice (D := D₁) (Z := Z₁))
    (hS₂ : S ∈ lattice (D := D₂) (Z := Z₂))
    (hd : S ∈ degreeLT k M (frameDegree Z₁ n₁ + frameDegree Z₂ n₂)) : S = 0 := by
  obtain ⟨f, hf⟩ := (range_frame h₁ S).1 hS₁
  obtain ⟨g, hg⟩ := (range_frame h₂ S).1 hS₂
  obtain ⟨α, β, hab⟩ :=
    ((hcop.mul_left hcop).mul_right (hcop.mul_left hcop) : IsCoprime (Z₁ * Z₁) (Z₂ * Z₂))
  obtain ⟨u, hu⟩ : ∃ u, frame h₂ u = (Z₁ * Z₁) • f := by
    obtain ⟨p, hp⟩ := (range_frame h₁ _).1 (sq_smul_mem_lattice h₁ g)
    refine ⟨p, frame_injective h₁ ?_⟩
    rw [hc, hp, _root_.map_smul, hg, _root_.map_smul, hf]
  obtain ⟨v, hv⟩ := (range_frame h₂ _).1 (sq_smul_mem_lattice h₂ f)
  obtain ⟨w, hw⟩ : ∃ w, frame h₂ w = f := ⟨α • u + β • v, by
    rw [map_add, _root_.map_smul, _root_.map_smul, hu, hv, smul_smul, smul_smul, ← add_smul, hab,
      one_smul]⟩
  have hw0 : w = 0 := by
    refine degreeLT_zero (mem_degreeLT_of_frame h₂ ?_)
    rw [add_zero]
    refine mem_degreeLT_of_frame h₁ ?_
    rw [hw, hf]
    exact hd
  rw [← hf, ← hw, hw0, map_zero, map_zero]

/-- The sum of two commuting comparisons with different centres, coupled by expansions of inverse
powers of `X - c`, has trivial kernel. -/
theorem eq_zero_of_coupled (hcop : IsCoprime Z₁ Z₂)
    (hc : ∀ f, frame h₁ (frame h₂ f) = frame h₂ (frame h₁ f))
    {U₁ U₂ : k[X]}
    (hU₁ : Z₁ ∣ U₁ * Z₂ - 1) (hU₂ : Z₂ ∣ U₂ * Z₁ - 1)
    (a : P₁) (b : P₂) (p : PolynomialModule k M)
    (hp : p ∈ degreeLT k M (-(n₁ + n₂)).toNat)
    (ha : D₁.sigma a + D₁.delta (U₁ • D₂.numerator Z₂ b + p) = 0)
    (hb : D₂.sigma b + D₂.delta (U₂ • D₁.numerator Z₁ a + p) = 0)
    (hrows : ∀ l < (n₁ + n₂).toNat,
      D₁.counit ((D₁.x ^ l) a) + D₂.counit ((D₂.x ^ l) b) = 0) :
    a = 0 ∧ b = 0 ∧ p = 0 := by
  set A := D₁.numerator Z₁ a with hA
  set B := D₂.numerator Z₂ b with hB
  set S := Z₂ • A + Z₁ • B + (Z₁ * Z₂) • p with hS
  obtain ⟨e₁, he₁⟩ := hU₁
  obtain ⟨e₂, he₂⟩ := hU₂
  have hm₁ : Z₁.Monic := h₁.monic
  have hm₂ : Z₂.Monic := h₂.monic
  have hS₁ : S ∈ lattice (D := D₁) (Z := Z₁) := by
    have hv : D₁.value Z₁ a (-(U₁ • B + p)) ∈ lattice (D := D₁) (Z := Z₁) :=
      ⟨a, _, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left ha, rfl⟩
    have key : S = Z₂ • D₁.value Z₁ a (-(U₁ • B + p)) +
        (Z₁ * Z₁) • (-e₁ • B) := by
      rw [hS, value, ← hA]
      match_scalars
      · ring
      · linear_combination -(Z₁ * he₁)
      · ring
    rw [key]
    exact add_mem (smul_mem_lattice h₁ _ hv) (sq_smul_mem_lattice h₁ _)
  have hS₂ : S ∈ lattice (D := D₂) (Z := Z₂) := by
    have hv : D₂.value Z₂ b (-(U₂ • A + p)) ∈ lattice (D := D₂) (Z := Z₂) :=
      ⟨b, _, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hb, rfl⟩
    have key : S = Z₁ • D₂.value Z₂ b (-(U₂ • A + p)) +
        (Z₂ * Z₂) • (-e₂ • A) := by
      rw [hS, value, ← hB]
      match_scalars
      · linear_combination -(Z₂ * he₂)
      · ring
      · ring
    rw [key]
    exact add_mem (smul_mem_lattice h₂ _ hv) (sq_smul_mem_lattice h₂ _)
  have hdeg : S ∈ degreeLT k M (frameDegree Z₁ n₁ + frameDegree Z₂ n₂) := by
    have hn₁ : n₁.natAbs ≤ Z₁.natDegree := h₁.natAbs_le
    have hn₂ : n₂.natAbs ≤ Z₂.natDegree := h₂.natAbs_le
    have hA' := D₁.numerator_mem_degreeLT Z₁
    have hB' := D₂.numerator_mem_degreeLT Z₂
    by_cases hpos : 0 ≤ n₁ + n₂
    · obtain rfl : p = 0 := degreeLT_zero (by rwa [Int.toNat_of_nonpos (by omega)] at hp)
      set l := (n₁ + n₂).toNat with hl
      have hprin : D₁.principal l a + D₂.principal l b = 0 := by
        refine PolynomialModule.ext (Finsupp.ext fun j => ?_)
        rw [PolynomialModule.coeff_add, Finsupp.add_apply, coeff_principal, coeff_principal]
        split_ifs
        · exact hrows _ (by omega)
        · exact add_zero _
      have key : (X : k[X]) ^ l • S = Z₂ • D₁.numerator Z₁ ((D₁.x ^ l) a) +
          Z₁ • D₂.numerator Z₂ ((D₂.x ^ l) b) := by
        rw [hS, smul_zero, add_zero, smul_add, smul_comm _ Z₂, smul_comm _ Z₁, hA, hB,
          D₁.X_pow_smul_numerator h₁.x_annihilated,
          D₂.X_pow_smul_numerator h₂.x_annihilated, eq_neg_of_add_eq_zero_right hprin, smul_add,
          smul_add, smul_neg, smul_neg,
          smul_comm Z₁ Z₂]
        abel
      refine mem_degreeLT_of_monic_smul (monic_X_pow l) ?_
      rw [natDegree_X_pow, key]
      exact add_mem (degreeLT_mono (by unfold frameDegree; omega)
        (smul_mem_degreeLT (p := Z₂) le_rfl (hA' _))) (degreeLT_mono (by unfold frameDegree; omega)
        (smul_mem_degreeLT (p := Z₁) le_rfl (hB' _)))
    · refine add_mem (add_mem
        (degreeLT_mono (by unfold frameDegree; omega) (smul_mem_degreeLT (p := Z₂) le_rfl (hA' a)))
        (degreeLT_mono (by unfold frameDegree; omega) (smul_mem_degreeLT (p := Z₁) le_rfl (hB' b))))
        (degreeLT_mono ?_ (smul_mem_degreeLT (natDegree_mul_le (p := Z₁) (q := Z₂)) hp))
      unfold frameDegree
      omega
  have hS0 := eq_zero_of_mem_both h₁ h₂ hcop hc hS₁ hS₂ hdeg
  rw [hS0] at hS
  have hA0 : A = 0 := by
    have h : A = Z₁ • (-(e₁ • A) - U₁ • B - U₁ • (Z₂ • p)) := by
      calc A = U₁ • (Z₂ • A + Z₁ • B + (Z₁ * Z₂) • p) +
            Z₁ • (-(e₁ • A) - U₁ • B - U₁ • (Z₂ • p)) := by
            match_scalars
            · linear_combination -he₁
            · ring
            · ring
        _ = _ := by rw [← hS, smul_zero, zero_add]
    set g := -(e₁ • A) - U₁ • B - U₁ • (Z₂ • p)
    have hg : g = 0 := by
      refine eq_zero_of_monic_smul hm₁ ?_
      rw [← h]
      exact D₁.numerator_mem_degreeLT Z₁ a
    rw [h, hg, smul_zero]
  have hB0 : B = 0 := by
    have h : B = Z₂ • (-(e₂ • B) - U₂ • A - U₂ • (Z₁ • p)) := by
      calc B = U₂ • (Z₂ • A + Z₁ • B + (Z₁ * Z₂) • p) +
            Z₂ • (-(e₂ • B) - U₂ • A - U₂ • (Z₁ • p)) := by
            match_scalars
            · linear_combination -he₂
            · ring
            · ring
        _ = _ := by rw [← hS, smul_zero, zero_add]
    set g := -(e₂ • B) - U₂ • A - U₂ • (Z₁ • p)
    have hg : g = 0 := by
      refine eq_zero_of_monic_smul hm₂ ?_
      rw [← h]
      exact D₂.numerator_mem_degreeLT Z₂ b
    rw [h, hg, smul_zero]
  have hp0 : p = 0 := by
    rw [hA0, hB0, smul_zero, smul_zero, zero_add, zero_add] at hS
    exact eq_zero_of_monic_smul (hm₁.mul hm₂) (hS ▸ zero_mem _)
  rw [hB0, hp0, smul_zero, zero_add, map_zero, add_zero] at ha
  rw [hA0, hp0, smul_zero, zero_add, map_zero, add_zero] at hb
  refine ⟨(value_eq_zero h₁ (a := a) (p := 0) ?_ ?_).1,
    (value_eq_zero h₂ (a := b) (p := 0) ?_ ?_).1, hp0⟩
  · rw [ha, map_zero]
  · simp [value, ← hA, hA0]
  · rw [hb, map_zero]
  · simp [value, ← hB, hB0]

end Canon.ComparisonLattice
