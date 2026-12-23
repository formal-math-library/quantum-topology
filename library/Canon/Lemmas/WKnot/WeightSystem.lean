import Canon.Lemmas.WKnot.WeightInvariance
import Canon.Lemmas.WKnot.ArrowClass
import Canon.Lemmas.WKnot.ArrowAlgebra
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The weight system of arrow diagrams

The weight of the word of an arrow diagram respects the TC, RI and 6T relations and is
multiplicative for juxtaposition, so it defines a homomorphism of graded algebras from the
space `𝒜ˢʷ(↑)` of arrow diagrams to the polynomials in variables `X 0, X 1, …`, where `X i`
has degree `i + 1`.
-/

namespace WKnot

open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The sum over the permutations of a set with `n` elements, for an array of integers and
the variable `X (k - 1)` on the cycles of length `k`, is homogeneous of degree `n` when `X i`
has degree `i + 1`. -/
theorem isWeightedHomogeneous_cycleSum {α : Type*} [DecidableEq α] (B : α → α → ℤ) :
    ∀ (n : ℕ) (U : Finset α), U.card = n →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1)
        (cycleSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ))
          (fun i j => ((B i j : ℤ) : MvPolynomial ℕ ℚ)) U) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [cycleSum_empty, ← hU, card_empty]
      exact MvPolynomial.isWeightedHomogeneous_one ℚ _
    · rw [cycleSum_eq_sum _ _ hu]
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun S hS => ?_
      have hSU : insert u S ⊆ U := by
        intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · exact hu
        · exact mem_of_mem_erase (mem_powerset.1 hS ha)
      have huS : u ∉ S := fun h => notMem_erase u U (mem_powerset.1 hS h)
      have hc : S.card + 1 + (U \ insert u S).card = n := by
        rw [card_sdiff_of_subset hSU, card_insert_of_notMem huS, ← hU]
        have := card_le_card hSU
        rw [card_insert_of_notMem huS] at this
        omega
      have h1 : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1)
          (MvPolynomial.X (S.card + 1 - 1) : MvPolynomial ℕ ℚ) (S.card + 1) :=
        MvPolynomial.isWeightedHomogeneous_X ℚ (fun i : ℕ => i + 1) S.card
      have h2 : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1)
          (pathSum (fun i j => ((B i j : ℤ) : MvPolynomial ℕ ℚ)) S u u) 0 := by
        have e := map_pathSum (Int.castRingHom (MvPolynomial ℕ ℚ)) B S u u
        have e' : pathSum (fun i j => ((B i j : ℤ) : MvPolynomial ℕ ℚ)) S u u =
            MvPolynomial.C ((pathSum B S u u : ℤ) : ℚ) := by
          rw [map_intCast]
          exact e.symm
        rw [e']
        exact MvPolynomial.isWeightedHomogeneous_C _ _
      have h3 := ih (U \ insert u S).card (by omega) (U \ insert u S) rfl
      have h := (h1.mul h2).mul h3
      rwa [add_zero, hc] at h

/-- The weight of a word with `m` arrows is homogeneous of degree `m`, the variable `X i`
having degree `i + 1`. -/
theorem isWeightedHomogeneous_wordWeight (w : List (ι ⊕ ι)) :
    MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (wordWeight w)
      (tails w).toFinset.card :=
  isWeightedHomogeneous_cycleSum (spanEntry w) _ _ rfl

/-- The weight of the word of the arrow diagram of a word is the weight of the word. -/
theorem wordWeight_word_ofWord {w : List (ι ⊕ ι)} (hw : Valid w) :
    wordWeight (ArrowDiagram.ofWord w).word = wordWeight w := by
  rw [ArrowDiagram.word_ofWord hw, renumber_eq_map]
  exact wordWeight_map _ hw (renumber_injOn hw)

namespace ArrowSpace

/-- The weight of a formal combination of arrow diagrams. -/
noncomputable def freeWeight : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  Finsupp.linearCombination ℚ fun D : ArrowDiagram => wordWeight D.word

theorem freeWeight_single (D : ArrowDiagram) (c : ℚ) :
    freeWeight (Finsupp.single D c) = c • wordWeight D.word := by
  simp [freeWeight, Finsupp.linearCombination_single]

theorem freeWeight_single_ofWord {w : List (ι ⊕ ι)} (hw : Valid w) (c : ℚ) :
    freeWeight (Finsupp.single (ArrowDiagram.ofWord w) c) = c • wordWeight w := by
  rw [freeWeight_single, wordWeight_word_ofWord hw]

/-- The weight vanishes on the TC, RI and 6T relations. -/
theorem freeWeight_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    freeWeight r = 0 := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, ⟨hac, h1, h2, h3⟩, rfl⟩
  · have hv := D.valid_word
    rw [map_sub, freeWeight_single, sub_eq_zero, one_smul]
    rcases h with ⟨a, -, b, -, hab, rfl⟩ | ⟨a, -, hab, rfl⟩
    · obtain ⟨u, v, e⟩ := pair_infix_iff.1 hab
      rw [e] at hv
      obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hv.nodup
      rw [e, swapLetters_pair h1 h2 h3 h4, freeWeight_single_ofWord, one_smul,
        wordWeight_swap_tails hv]
      exact hv.perm (List.Perm.append_left u (List.Perm.swap _ _ v))
    · obtain ⟨u, v, e⟩ := pair_infix_iff.1 hab
      rw [e] at hv
      obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hv.nodup
      rw [e, swapLetters_pair h1 h2 h3 h4, freeWeight_single_ofWord, one_smul,
        wordWeight_swap_kink hv]
      exact hv.perm (List.Perm.append_left u (List.Perm.swap _ _ v))
  · have hv := D.valid_word
    have ha : a ∈ tails D.word := WKnot.mem_tails.2 (h1.subset (by simp))
    have hb : b ∈ tails D.word := WKnot.mem_tails.2 (h1.subset (by simp))
    have hc : c ∈ tails D.word := WKnot.mem_tails.2 (h2.subset (by simp))
    have hv' := hv.triangleSwap ha hb hc
    rw [sum_sixTerms]
    unfold sixComb
    simp only [map_sub, map_add]
    rw [freeWeight_single_ofWord (hv.deleteArrow c), freeWeight_single_ofWord (hv.deleteArrow b),
      freeWeight_single_ofWord (hv.deleteArrow a), freeWeight_single_ofWord (hv'.deleteArrow c),
      freeWeight_single_ofWord (hv'.deleteArrow b), freeWeight_single_ofWord (hv'.deleteArrow a)]
    simp only [one_smul]
    rw [wordWeight_sixTerm hv hac h1 h2 h3]
    ring

/-- The weight as a linear map on the space of arrow diagrams. -/
noncomputable def weightLin : ArrowSpace →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  (Submodule.span ℚ arrowRelations).liftQ freeWeight
    (Submodule.span_le.2 fun _ hr => freeWeight_eq_zero_of_mem hr)

theorem weightLin_of (D : ArrowDiagram) : weightLin (of D) = wordWeight D.word := by
  have h : weightLin (of D) = freeWeight (Finsupp.single D 1) := rfl
  rw [h, freeWeight_single, one_smul]

theorem weightLin_of_mul_of (D E : ArrowDiagram) :
    weightLin (of D * of E) = weightLin (of D) * weightLin (of E) := by
  rw [of_mul_of, weightLin_of, weightLin_of, weightLin_of, word_juxtapose]
  have hD := D.valid_word
  have hE := E.valid_word
  have hinj : Function.Injective (D.degree + · : ℕ → ℕ) := fun a b h => Nat.add_left_cancel h
  have hlt : ∀ a ∈ arrows D.word, a < D.degree := by
    intro a ha
    have h : a ∈ tails D.word := hD.mem_arrows_iff.1 ha
    rw [D.isArrowWord.1] at h
    exact List.mem_range.1 h
  have hd : Disjoint (arrows D.word)
      (arrows (E.word.map (Sum.map (D.degree + ·) (D.degree + ·)))) := by
    rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨b, -, rfl⟩ := arrows_map_subset _ _ hb
    have h : D.degree + b < D.degree := hlt _ ha
    omega
  rw [wordWeight_append hD (hE.map_injOn hinj.injOn) hd, wordWeight_map _ hE hinj.injOn]

theorem weightLin_mul (x y : ArrowSpace) : weightLin (x * y) = weightLin x * weightLin y := by
  induction x using induction_on with
  | of D =>
    induction y using induction_on with
    | of E => exact weightLin_of_mul_of D E
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z hy hz => rw [mul_add, map_add, map_add, mul_add, hy, hz]
    | smul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x z hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]
  | smul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

theorem weightLin_one : weightLin (1 : ArrowSpace) = 1 := by
  rw [one_eq_of (by decide), weightLin_of]
  unfold wordWeight
  simp only [tails, List.filterMap_nil, List.toFinset_nil]
  exact cycleSum_empty _ _

/-- The weight system: the homomorphism of algebras from the space of arrow diagrams to the
polynomials that sends the class of a diagram to the weight of its word. -/
noncomputable def weightSystem : ArrowSpace →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  AlgHom.ofLinearMap weightLin weightLin_one weightLin_mul

theorem weightSystem_of (D : ArrowDiagram) : weightSystem (of D) = wordWeight D.word :=
  weightLin_of D

theorem weightSystem_ofWord {w : List (ι ⊕ ι)} (hw : Valid w) :
    weightSystem (ofWord w) = wordWeight w := by
  unfold ofWord
  rw [weightSystem_of, wordWeight_word_ofWord hw]

/-- The weight system respects degrees: the variable `X i` has degree `i + 1`. -/
theorem isWeightedHomogeneous_weightSystem {m : ℕ} {x : ArrowSpace} (hx : x ∈ degreePart m) :
    MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (weightSystem x) m := by
  have key : degreePart m ≤
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m).comap
        weightSystem.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    change MvPolynomial.IsWeightedHomogeneous _ (weightSystem (of D)) m
    rw [weightSystem_of]
    have h := isWeightedHomogeneous_wordWeight D.word
    have hm : (tails D.word).length = m := hD
    rwa [List.toFinset_card_of_nodup D.valid_word.nodup_tails, hm] at h
  exact key hx

end ArrowSpace

end WKnot
