import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CombValue
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ChordAbelianisation

/-!
# Alternating sums over inserted pure commutators

The abelian image of the series of a braid is multiplicative up to renaming, so it is one on
commutators of pure braids and their conjugates. Hence the alternating sum of the values of the
words in which some of `d` such insertions are left out has `d` brackets of neighbours, and `ι_n`
of its gluing vanishes once `2n < d`.

## Main definitions

* `Canon.FiniteType.StrandBlocks.abelianKernel`: the pure braids with abelian image one.
* `Canon.FiniteType.CupTree.insertWord`: a word with some of the insertions.

## Main results

* `Canon.FiniteType.StrandBlocks.commutator_mem_abelianKernel`.
* `Canon.FiniteType.CupTree.sum_braidValue_insertWord_mem_bracketSeries`.
-/

noncomputable section

namespace Canon.FiniteType

open HorizontalChordAlgebra GradedCompletion BraidGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {n : ℕ}

namespace StrandBlocks

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The braids with the trivial permutation whose series has abelian image one. -/
def abelianKernel : Set (BraidGroup n) :=
  {β | toPerm β = 1 ∧ abelianSeries (braidSeries hΦ β) = 1}

/-- The series of a braid times the renamed series of its inverse is one. -/
theorem braidSeries_mul_relabel_inv (β : BraidGroup n) :
    braidSeries hΦ β * relabel (toPerm β) (braidSeries hΦ β⁻¹) = 1 := by
  rw [← braidSeries_mul, mul_inv_cancel, braidSeries_one]

/-- A commutator of pure braids has abelian image one. -/
theorem commutator_mem_abelianKernel {β γ : BraidGroup n} (hβ : toPerm β = 1)
    (hγ : toPerm γ = 1) : β * γ * β⁻¹ * γ⁻¹ ∈ abelianKernel hΦ := by
  refine ⟨by simp [hβ, hγ], ?_⟩
  have hb := braidSeries_mul_relabel_inv hΦ β
  have hg := braidSeries_mul_relabel_inv hΦ γ
  rw [hβ, relabel_one] at hb
  rw [hγ, relabel_one] at hg
  have h1 := congrArg (abelianSeries (R := R) (m := n)) hb
  have h2 := congrArg (abelianSeries (R := R) (m := n)) hg
  rw [map_mul, map_one] at h1 h2
  simp only [braidSeries_mul, map_mul, hβ, hγ, map_inv, inv_one, mul_one, relabel_one]
  linear_combination (abelianSeries (braidSeries hΦ γ) * abelianSeries (braidSeries hΦ γ⁻¹)) * h1 +
    h2

/-- A conjugate of a braid with abelian image one has it too. -/
theorem conj_mem_abelianKernel (g : BraidGroup n) {β : BraidGroup n}
    (hβ : β ∈ abelianKernel hΦ) : g * β * g⁻¹ ∈ abelianKernel hΦ := by
  refine ⟨by simp [hβ.1], ?_⟩
  simp only [braidSeries_mul, map_mul, hβ.1, mul_one, abelianSeries_relabel_eq_one _ hβ.2]
  rw [← map_mul, braidSeries_mul_relabel_inv, map_one]

/-- The abelian image of a letter of the comb is that of its crossing. -/
theorem abelianSeries_placeCrossing (i : Fin (n - 1)) (c : ℤ) :
    abelianSeries (placeCrossing Φ i c) = abelianSeries (crossing Φ i c) := by
  simp only [placeCrossing, blockCrossing, crossing, map_mul, abelianSeries_assoc hΦ, one_mul,
    mul_one, halfBraid_comm {BraidGroup.left i}]

/-- The value of a word in the comb and the series of its braid have one abelian image. -/
theorem abelianSeries_placeValue : ∀ w : BraidWord n,
    abelianSeries (placeValue Φ w) = abelianSeries (braidSeries hΦ (ofWord w))
  | [] => by simp [placeValue, braidSeries_one]
  | (i, b) :: w => by
    have hr : ∀ (σ : Equiv.Perm (Fin n)) (x y : gradedCompletion (degree R n)),
        abelianSeries x = abelianSeries y →
          abelianSeries (relabel σ x) = abelianSeries (relabel σ y) := fun σ x y h =>
      PowerSeries.ext fun d => by
        have hd := congrArg (PowerSeries.coeff d) h
        rw [coeff_abelianSeries, coeff_abelianSeries] at hd
        rw [coeff_abelianSeries, coeff_abelianSeries, relabel, component_strandMapSeries',
          component_strandMapSeries', abelianHom_strandMap_perm, abelianHom_strandMap_perm, hd]
    rw [placeValue, map_mul, hr _ _ _ (abelianSeries_placeValue w), abelianSeries_placeCrossing hΦ,
      ofWord_cons, braidSeries_mul, map_mul, mul_comm]
    cases b <;> simp [braidSeries_σ, braidSeries_inv_σ, Equiv.swap_inv]

end StrandBlocks

namespace CupTree

open StrandBlocks

/-- The word with the insertions of a choice left out: `x₀ c₀ x₁ ⋯ c_{d-1} x_d`. -/
def insertWord : ∀ {d : ℕ}, (Fin (d + 1) → BraidWord n) → (Fin d → BraidWord n) →
    (Fin d → Bool) → BraidWord n
  | 0, x, _, _ => x 0
  | _ + 1, x, c, s => x 0 ++ ((if s 0 then [] else c 0) ++
      insertWord (fun i => x i.succ) (fun i => c i.succ) fun i => s i.succ)

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The permutation of an insertion word is that of the word without insertions. -/
theorem toPerm_insertWord : ∀ {d : ℕ} (x : Fin (d + 1) → BraidWord n)
    (c : Fin d → BraidWord n), (∀ i, ofWord (c i) ∈ abelianKernel hΦ) → ∀ s,
    toPerm (ofWord (insertWord x c s)) = toPerm (ofWord (insertWord x c fun _ => true))
  | 0, x, c, _, s => rfl
  | d + 1, x, c, hc, s => by
    simp only [insertWord, ofWord_append, map_mul,
      toPerm_insertWord (fun i => x i.succ) (fun i => c i.succ) (fun i => hc i.succ) fun i => s i.succ]
    cases s 0 <;> simp [(hc 0).1]

/-- The alternating sum in the comb has as many brackets as insertions. -/
theorem sum_placeValue_insertWord_mem : ∀ {d : ℕ} (x : Fin (d + 1) → BraidWord n)
    (c : Fin d → BraidWord n), (∀ i, ofWord (c i) ∈ abelianKernel hΦ) →
    toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s)) ∈
      bracketSeries R n d
  | 0, x, c, _ => mem_bracketSeries_zero _
  | d + 1, x, c, hc => by
    let π := toPerm (ofWord (x 0))
    let A : (Fin d → Bool) → ChordSeries R n := fun s =>
      toChordSeries (placeValue Φ (insertWord (fun i => x i.succ) (fun i => c i.succ) s))
    have ih : ∑ s, BracketWord.sign s • A s ∈ bracketSeries R n d := by
      have h := sum_placeValue_insertWord_mem (fun i => x i.succ) (fun i => c i.succ) fun i => hc i.succ
      rwa [map_sum, Finset.sum_congr rfl fun s _ => map_zsmul toChordSeries _ _] at h
    have hC : toChordSeries (placeValue Φ (c 0)) - 1 ∈ bracketSeries R n 1 := by
      have h := toChordSeries_sub_mem_bracketSeries
        (((abelianSeries_placeValue hΦ (c 0)).trans (hc 0).2).trans (map_one _).symm)
      rwa [map_one] at h
    have key : toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s)) =
        ChordSeries.permuteStrands π ((∑ s, BracketWord.sign s • A s) *
          (toChordSeries (placeValue Φ (c 0)) - 1)) * toChordSeries (placeValue Φ (x 0)) := by
      rw [map_sum, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, mul_sub, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : ∀ b, BracketWord.sign ((Fin.consEquiv fun _ : Fin (d + 1) => Bool) (b, s)) =
          (if b then -1 else 1) * BracketWord.sign s := fun b => by
        simp [BracketWord.sign, Fin.prod_univ_succ, Fin.consEquiv]
      rw [hs, hs, map_zsmul toChordSeries, map_zsmul toChordSeries]
      simp only [Fin.consEquiv_apply, insertWord, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
        Bool.false_eq_true, List.nil_append, placeValue_append, (hc 0).1, relabel_one, map_mul,
        one_mul, π, A, permuteStrands_toChordSeries, map_sub, map_zsmul, sub_mul, smul_mul_assoc,
        neg_mul, neg_zsmul]
      abel
    rw [key]
    exact mul_mem_bracketSeries_right _
      (extendStrands_mem_bracketSeries _ (mul_mem_bracketSeries ih hC))

/-- The alternating sum of the values over `d` insertions has `d` brackets. -/
theorem sum_braidValue_insertWord_mem_bracketSeries {d : ℕ} (x : Fin (d + 1) → BraidWord n)
    (c : Fin d → BraidWord n) (hc : ∀ i, ofWord (c i) ∈ abelianKernel hΦ) :
    ∑ s, BracketWord.sign s • braidValue (toChordSeries (onThreeStrands Φ)) (insertWord x c s) ∈
      bracketSeries R (n + n) d := by
  set π := toPerm (ofWord (insertWord x c fun _ => true))
  have hcomb : GradedCompletion.component 0 (combSeries Φ n) = 1 := by
    rw [combSeries]
    induction (List.finRange n).reverse with
    | nil => simp [component_one]
    | cons k l ih =>
      rw [List.map_cons, List.prod_cons]
      simp [component_mul, combFactor, component_zero_assoc hΦ, ih]
  obtain ⟨u, hu⟩ := ((((isUnit_of_component_zero_eq_one hcomb).map (relabel (rightPerm π))).map
    (toChordSeries (R := R))))
  have key : (u : ChordSeries R (n + n)) *
      ∑ s, BracketWord.sign s • braidValue (toChordSeries (onThreeStrands Φ)) (insertWord x c s) =
      ChordSeries.extendStrands (Fin.natAddEmb n)
          (toChordSeries (∑ s, BracketWord.sign s • placeValue Φ (insertWord x c s))) *
        toChordSeries (combSeries Φ n) := by
    rw [extendStrands_toChordSeries _ rightPlaces rightPlaces_eq_some, map_sum, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_smul_comm, map_zsmul (strandMapSeries rightPlaces), map_zsmul toChordSeries,
      smul_mul_assoc, hu, ← permuteStrands_toChordSeries,
      ← map_mul toChordSeries]
    refine congrArg _ ?_
    simp only [π]
    rw [← toPerm_insertWord hΦ x c hc s]
    exact permuteStrands_combSeries_mul_braidValue hΦ (insertWord x c s)
  rw [← one_mul (∑ s, _), ← u.inv_mul, mul_assoc, key]
  exact mul_mem_bracketSeries_left _ (mul_mem_bracketSeries_right _
    (extendStrands_mem_bracketSeries _ (sum_placeValue_insertWord_mem hΦ x c hc)))

end CupTree

namespace LMO

end LMO

end Canon.FiniteType
