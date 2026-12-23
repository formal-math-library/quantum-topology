/-
The basis of the bimodules of crossed red strands with one black strand.
-/
import Canon.Lemmas.FoamCategories.Webster.BraidingOne
import Canon.Models.FurtherTheory.Webster.OneBlack.Crossing

/-!
# The basis of `B_w` for one black strand

With one black strand the bimodule `B_w` has one basis diagram for each place `q` of the black
strand at the bottom, each place `p` at the top and each number of units from those of the red
strands that must be crossed on, below the weights on the left of `p`. This holds for `w = 1` and
passes from `τ` to `τ s` for a transposition `s` of neighbours when the inversions add up and
every diagram is a sum of products.

## Main definitions

* `FurtherTheory.Webster.HasBasis`: the coefficients are coordinates on `B_w`.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open FloerLinks.Webster (braidingMul braidingClass mulRange)
open KLR.BraidingBimoduleSanity (exponent exponent_append)
open KLR.StendhalTriple (onePos onePos_step pos_onePos onePos_kappa)
open KLR.TensorProductAlgebra (lamSum lamSum_succ lamSum_mono)
open StendhalAlgebra (Gen genTop genBottom idemAt dotAt upAt downAt pathRight pathLeft path word)
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {i : I}

/-! ### Paths over a diagram -/

/-- The black strand goes on to the right. -/
theorem IsDiagram.pathRight_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram p q n x) (j : ℕ) (hj : p + j ≤ l) :
    IsDiagram (p + j) q (lamSum lam i (p + j) - lamSum lam i p + n)
      (TensorProductAlgebra.mk Q lam (pathRight Q lam i p j) • x) := by
  induction j with
  | zero =>
    rw [add_zero, Nat.sub_self, zero_add]
    have e := (h.idem_smul hj hj).trans (if_pos rfl)
    exact e.symm ▸ h
  | succ j ih =>
    have h1 := (ih (by omega)).downAt_smul (show p + j < l by omega)
    have h2 := lamSum_succ lam i (show p + j < l by omega)
    have h3 := lamSum_mono lam i (show p ≤ p + j by omega)
    rw [← BraidingBimodule.top_mul_smul, ← map_mul] at h1
    have h4 : lamSum lam i (p + (j + 1)) - lamSum lam i p + n =
        lam ⟨p + j, by omega⟩ i + (lamSum lam i (p + j) - lamSum lam i p + n) := by
      rw [← add_assoc p]
      omega
    rw [h4]
    exact h1

/-- The black strand goes on to the left. -/
theorem IsDiagram.pathLeft_smul {p q n : ℕ} (j : ℕ)
    {x : BraidingBimodule Q lam w ({i} : Multiset I)} (h : IsDiagram (p + j) q n x)
    (hj : p + j ≤ l) :
    IsDiagram p q n (TensorProductAlgebra.mk Q lam (pathLeft Q lam i p j) • x) := by
  induction j generalizing p with
  | zero =>
    have e := (h.idem_smul hj hj).trans (if_pos rfl)
    exact e.symm ▸ h
  | succ j ih =>
    have h1 := (ih (p := p + 1) (by rwa [add_right_comm]) (by omega)).upAt_smul
      (show p < l by omega)
    rwa [← BraidingBimodule.top_mul_smul, ← map_mul] at h1

/-- The black strand goes on to a place `p'` and gets dots. -/
theorem IsDiagram.word_smul {p q n p' : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram p q n x) (hp : p ≤ l) (hp' : p' ≤ l) (a : ℕ) :
    IsDiagram p' q (a + (lamSum lam i p' - lamSum lam i p) + n)
      (TensorProductAlgebra.mk Q lam (word Q lam i a p p') • x) := by
  have h1 : IsDiagram p' q (lamSum lam i p' - lamSum lam i p + n)
      (TensorProductAlgebra.mk Q lam (path Q lam i p p') • x) := by
    rcases le_total p p' with hle | hle
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [StendhalAlgebra.path_eq_pathRight Q lam i hle, Nat.add_sub_cancel_left]
      exact h.pathRight_smul j hp'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [StendhalAlgebra.path_eq_pathLeft Q lam i hle, Nat.add_sub_cancel_left,
        Nat.sub_eq_zero_of_le (lamSum_mono lam i hle), zero_add]
      exact h.pathLeft_smul j hp
  rw [word, map_mul, BraidingBimodule.top_mul_smul, add_assoc]
  induction a with
  | zero =>
    rw [pow_zero, map_one, one_smul, zero_add]
    exact h1
  | succ a ih =>
    rw [pow_succ', map_mul, BraidingBimodule.top_mul_smul, add_right_comm, add_comm _ 1]
    exact ih.dotAt_smul

variable (Q lam w i) in
/-- The diagrams that can be drawn below the weights on the left form a basis of `B_w`: they exist
and an element without coefficients is zero. -/
structure HasBasis : Prop where
  /-- All numbers of units from the required ones on occur. -/
  exists_isDiagram {p q n : ℕ} (hp : p ≤ l) (hq : q ≤ l) (hn : crossedWeight lam w i p q ≤ n) :
    ∃ x : BraidingBimodule Q lam w ({i} : Multiset I), IsDiagram p q n x
  /-- The coefficients determine an element. -/
  eq_zero (x : BraidingBimodule Q lam w ({i} : Multiset I))
    (h : ∀ p q n, coefficient Q lam w i p q n x = 0) : x = 0

/-! ### No crossing -/

/-- Scalars come out of the action at the top. -/
theorem top_smul_assoc (r : k) (a : TensorProductAlgebra Q lam ({i} : Multiset I))
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) : (r • a) • x = r • a • x := by
  rw [Algebra.smul_def, BraidingBimodule.top_mul_smul,
    FloerLinks.Webster.algebraMap_smul_braiding]

variable (Q lam i) in
/-- The straight strands with the black strand in the place `q`. -/
theorem isDiagram_straight (q : ℕ) : IsDiagram q q 0 (TensorProductAlgebra.idem Q lam
    (onePos lam i q) • braidingOneUnit Q lam ({i} : Multiset I)) := by
  classical
  refine ⟨[], rfl, isReducedFor_one fun _ h => by simp at h, rfl, ?_⟩
  refine Eq.symm ((FloerLinks.Webster.gen_smul_braidingClass Q (Sum3.in₀ (onePos lam i q))
    (rawOne k lam _)).trans (congrArg (fun y => braidingClass Q lam 1 _ (toSpan 1 y)) ?_))
  rw [FloerLinks.Webster.rawGen_idem, rawOne, map_sum, Finset.sum_eq_single (onePos lam i q)]
  · simp only [prepend, Finsupp.linearCombination_single, one_smul]
    exact if_pos rfl
  · intro b _ hb
    simp only [prepend, Finsupp.linearCombination_single, one_smul]
    exact if_neg hb
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For no crossing the required units are those of the red strands between the places. -/
theorem crossedWeight_one (p q : ℕ) :
    crossedWeight lam 1 i p q = lamSum lam i p - lamSum lam i q := by
  rcases le_total p q with h | h
  · rw [Nat.sub_eq_zero_of_le (lamSum_mono lam i h)]
    exact Finset.sum_eq_zero fun m _ => if_neg fun h' =>
      absurd (h.trans h'.2) (not_le.2 h'.1)
  · refine (Nat.sub_eq_of_eq_add ?_).symm
    rw [lamSum, lamSum, crossedWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : (m : ℕ) < q
    · rw [if_pos (h1.trans_le h), if_neg fun h2 => absurd h2.2 (not_le.2 h1), if_pos h1, zero_add]
    · rw [if_neg h1, add_zero]
      exact if_congr ⟨fun h2 => ⟨h2, not_lt.1 h1⟩, fun h2 => h2.1⟩ rfl rfl

variable (Q lam i) in
/-- **The basis of `B_1`.** -/
theorem hasBasis_one : HasBasis Q lam 1 i := by
  refine ⟨fun {p q n} hp hq hn => ?_, fun x hx => ?_⟩
  · rw [crossedWeight_one] at hn
    have h := (isDiagram_straight Q lam i q).word_smul hq hp (n - (lamSum lam i p - lamSum lam i q))
    rw [Nat.sub_add_cancel hn, add_zero] at h
    exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := smul_braidingOneUnit_surjective x
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
      ((TensorProductAlgebra.span_range_oneFamily Q lam i).ge (Submodule.mem_top (x := a)))
    have h (y : Σ pq : Fin (l + 1) × Fin (l + 1),
        Fin (min (lamSum lam i pq.1) (lamSum lam i pq.2))) :
        IsDiagram (y.1.2 : ℕ) (y.1.1 : ℕ)
          ((y.2 : ℕ) + (lamSum lam i y.1.2 - lamSum lam i y.1.1) + 0)
          (TensorProductAlgebra.oneFamily Q lam i y • braidingOneUnit Q lam {i}) := by
      have h1 := (isDiagram_straight Q lam i y.1.1).word_smul (Nat.le_of_lt_succ y.1.1.isLt)
        (Nat.le_of_lt_succ y.1.2.isLt) y.2
      rw [← BraidingBimodule.top_mul_smul] at h1
      have h2 : TensorProductAlgebra.mk Q lam (word Q lam i y.2 y.1.1 y.1.2) *
          TensorProductAlgebra.idem Q lam (onePos lam i y.1.1) =
            TensorProductAlgebra.oneFamily Q lam i y :=
        (map_mul (TensorProductAlgebra.mk Q lam) _ _).symm.trans
          (congrArg _ (StendhalAlgebra.word_mul_idemAt Q lam i _ _ _))
      rwa [h2] at h1
    have h0 (y : Σ pq : Fin (l + 1) × Fin (l + 1),
        Fin (min (lamSum lam i pq.1) (lamSum lam i pq.2))) : c y = 0 := by
      have h1 := hx y.1.2 y.1.1 (y.2 + (lamSum lam i y.1.2 - lamSum lam i y.1.1) + 0)
      have h2 : (y.2 : ℕ) + (lamSum lam i y.1.2 - lamSum lam i y.1.1) + 0 < lamSum lam i y.1.2 := by
        have := lt_min_iff.1 y.2.isLt
        omega
      simp only [Finset.sum_smul, top_smul_assoc, map_sum, map_smul] at h1
      rw [Finset.sum_eq_single y, (h y).coefficient_eq (Nat.le_of_lt_succ y.1.2.isLt)
        (Nat.le_of_lt_succ y.1.1.isLt), if_pos ⟨rfl, rfl, rfl, h2⟩, smul_eq_mul, mul_one] at h1
      · exact h1
      · intro z _ hz
        rw [(h z).coefficient_eq (Nat.le_of_lt_succ z.1.2.isLt) (Nat.le_of_lt_succ z.1.1.isLt),
          if_neg, smul_zero]
        rintro ⟨e1, e2, e3, -⟩
        obtain ⟨⟨p, q⟩, a⟩ := y
        obtain ⟨⟨p', q'⟩, a'⟩ := z
        obtain rfl : q' = q := Fin.ext e1
        obtain rfl : p' = p := Fin.ext e2
        exact hz (congrArg _ (Fin.ext (Nat.add_right_cancel (Nat.add_right_cancel e3))))
      · exact fun h2 => absurd (Finset.mem_univ _) h2
    rw [Finset.sum_congr rfl fun y _ => by rw [h0 y, zero_smul], Finset.sum_const_zero]
    exact zero_smul _ _

end FurtherTheory.Webster

end
