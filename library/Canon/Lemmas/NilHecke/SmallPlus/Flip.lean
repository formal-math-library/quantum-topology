import Canon.Lemmas.NilHecke.StrandPDG
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The flip of the strands of `NH_n`

Reading the strands from right to left and negating the crossings is an involution
`NilHecke.strandFlip` of `NilHecke.StrandAlgebra k n`. It preserves the grading, carries the
derivation with `δ ↦ 1 - 2 x δ` to the one with `δ ↦ -1 - 2 y δ`, and on polynomials it is the
renaming `i ↦ n - 1 - i` (`NilHecke.rename_rev_strandRep_strandFlip`), which carries the weight
`∑ (i + 1 - n) x_i` to `∑ (-i) x_i`.
-/

noncomputable section

open MvPolynomial

namespace NilHecke

variable {n : ℕ}

/-- The left strand of a reversed crossing is the reversed right strand. -/
theorem leftStrand_rev (j : Fin (n - 1)) : leftStrand j.rev = (rightStrand j).rev :=
  Fin.ext (by simp [leftStrand, rightStrand, Fin.val_rev]; omega)

/-- The right strand of a reversed crossing is the reversed left strand. -/
theorem rightStrand_rev (j : Fin (n - 1)) : rightStrand j.rev = (leftStrand j).rev :=
  Fin.ext (by simp [leftStrand, rightStrand, Fin.val_rev]; omega)

section Flip

variable (k : Type*) [CommRing k] (n : ℕ)

/-- Negation by a scalar cancels. -/
theorem neg_one_smul_add_self (a : StrandAlgebra k n) : (-1 : k) • a + a = 0 :=
  (congrArg (· + a) (neg_one_smul k a)).trans (neg_add_cancel a)

/-- The map with `x_i ↦ x_(n-1-i)` and `δ_j ↦ -δ_(n-2-j)`. -/
def strandFlipHom : StrandAlgebra k n →ₐ[k] StrandAlgebra k n :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
      (Sum.elim (fun i => dot k i.rev) fun j => (-1 : k) • crossing k j.rev), fun a b h => by
    cases h with
    | dot_comm i i' =>
      simpa [dot] using RingQuot.mkAlgHom_rel k (StrandRel.dot_comm (k := k) i.rev i'.rev)
    | crossing_sq j =>
      simpa [crossing, smul_smul] using
        RingQuot.mkAlgHom_rel k (StrandRel.crossing_sq (k := k) j.rev)
    | crossing_comm j j' hj =>
      simpa [crossing, smul_smul] using (RingQuot.mkAlgHom_rel k
        (StrandRel.crossing_comm (k := k) j'.rev j.rev (by simp [Fin.val_rev]; omega))).symm
    | crossing_braid j j' hj =>
      simpa [crossing, smul_smul] using congrArg ((-1 : k) • ·) (RingQuot.mkAlgHom_rel k
        (StrandRel.crossing_braid (k := k) j'.rev j.rev (by simp [Fin.val_rev]; omega))).symm
    | crossing_dot_comm j i hl hr =>
      simpa [dot, crossing] using congrArg ((-1 : k) • ·) (RingQuot.mkAlgHom_rel k
        (StrandRel.crossing_dot_comm (k := k) j.rev i.rev
          (fun e => hr (Fin.rev_injective (e.trans (leftStrand_rev j))))
          (fun e => hl (Fin.rev_injective (e.trans (rightStrand_rev j))))))
    | crossing_dot j =>
      have h := RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) j.rev)
      simp only [map_mul, map_add, map_one, leftStrand_rev, rightStrand_rev] at h
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        smul_mul_assoc, mul_smul_comm, dot, crossing]
      rw [h, smul_add, add_assoc, neg_one_smul_add_self, add_zero]
    | dot_crossing j =>
      have h := RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot (k := k) j.rev)
      simp only [map_mul, map_add, map_one, leftStrand_rev, rightStrand_rev] at h
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        smul_mul_assoc, mul_smul_comm, dot, crossing]
      rw [h, smul_add, add_assoc, neg_one_smul_add_self, add_zero]⟩

/-- The flip applied twice is the identity. -/
theorem strandFlipHom_comp_self :
    (strandFlipHom k n).comp (strandFlipHom k n) = AlgHom.id k _ :=
  RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun g => by
    rcases g with i | j <;> simp [strandFlipHom, dot, crossing, smul_smul]))

/-- The flip of the strands of `NH_n`: `x_i ↦ x_(n-1-i)` and `δ_j ↦ -δ_(n-2-j)`. -/
def strandFlip : StrandAlgebra k n ≃ₐ[k] StrandAlgebra k n :=
  AlgEquiv.ofAlgHom (strandFlipHom k n) (strandFlipHom k n) (strandFlipHom_comp_self k n)
    (strandFlipHom_comp_self k n)

variable {n}

/-- The flip of a dot. -/
theorem strandFlip_dot (i : Fin n) : strandFlip k n (dot k i) = dot k i.rev := by
  simp [strandFlip, strandFlipHom, dot]

/-- The flip of a crossing. -/
theorem strandFlip_crossing (j : Fin (n - 1)) :
    strandFlip k n (crossing k j) = -crossing k j.rev :=
  (show _ = (-1 : k) • crossing k j.rev by simp [strandFlip, strandFlipHom, crossing]).trans
    (neg_one_smul k (crossing (n := n) k j.rev))

variable (n)

/-- The flip is an involution. -/
theorem strandFlip_strandFlip (a : StrandAlgebra k n) :
    strandFlip k n (strandFlip k n a) = a :=
  DFunLike.congr_fun (strandFlipHom_comp_self k n) a

/-- The flip preserves every piece of the grading. -/
theorem map_strandFlip_strandGrading (d : ℤ) :
    (strandGrading k n d).map (strandFlip k n).toLinearMap = strandGrading k n d := by
  have key : ∀ a ∈ strandGrading k n d, strandFlip k n a ∈ strandGrading k n d := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun r a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) ha
    rintro _ ⟨l, rfl, rfl⟩
    clear ha
    induction l with
    | nil => simpa using (gradedMonoid_strandGrading k n).one_mem
    | cons g l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      refine (gradedMonoid_strandGrading k n).mul_mem ?_ ih
      rcases g with i | j
      · rw [Sum.elim_inl, Sum.elim_inl, strandFlip_dot]
        exact Submodule.subset_span ⟨[.inl i.rev], by simp⟩
      · rw [Sum.elim_inr, Sum.elim_inr, strandFlip_crossing]
        exact neg_mem (Submodule.subset_span ⟨[.inr j.rev], by simp⟩)
  refine le_antisymm ?_ fun a ha => ⟨_, key a ha, strandFlip_strandFlip k n a⟩
  rintro _ ⟨a, ha, rfl⟩
  exact key a ha

end Flip

section Derivation

variable {k : Type*} [CommRing k] {D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n}

/-- The value `-xδ - δy` is the formula of parameter `1`. -/
theorem strandDerivation_crossing_one
    (hu : ∀ j, D (crossing k j) =
      -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j))
    (j : Fin (n - 1)) :
    D (crossing k j) = algebraMap k _ (1 : k) -
      ((1 : k) + 1) • (dot k (leftStrand j) * crossing k j) +
      ((1 : k) - 1) • (dot k (rightStrand j) * crossing k j) := by
  have h := RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) j)
  simp only [map_mul, map_add, map_one] at h
  rw [hu, map_one, sub_self, zero_smul, add_zero, add_smul, one_smul]
  simp only [dot, crossing] at h ⊢
  rw [h]
  abel

/-- The flip carries `x ↦ x²` to itself. -/
theorem strandDerivation_strandFlip_dot (hx : ∀ i, D (dot k i) = dot k i ^ 2) (i : Fin n) :
    D (strandFlip k n (dot k i)) = strandFlip k n (dot k i ^ 2) := by
  rw [strandFlip_dot, hx, map_pow, strandFlip_dot]

/-- After the flip the derivation has the formula of parameter `-1`. -/
theorem strandDerivation_strandFlip_crossing
    (hu : ∀ j, D (crossing k j) =
      -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j))
    (j : Fin (n - 1)) :
    D (strandFlip k n (crossing k j)) = strandFlip k n (algebraMap k _ (-1 : k) -
      ((-1 : k) + 1) • (dot k (leftStrand j) * crossing k j) +
      ((-1 : k) - 1) • (dot k (rightStrand j) * crossing k j)) := by
  have hs : strandFlip k n (crossing k j) = (-1 : k) • crossing k j.rev :=
    (strandFlip_crossing k j).trans (neg_one_smul k (crossing (n := n) k j.rev)).symm
  have hm : strandFlip k n (dot k (rightStrand j) * crossing k j) =
      (-1 : k) • (dot k (rightStrand j).rev * crossing k j.rev) := by
    rw [map_mul, strandFlip_dot, hs, mul_smul_comm]
  rw [hs, map_smul, strandDerivation_crossing_one hu, leftStrand_rev]
  simp only [Algebra.algebraMap_eq_smul_one, map_add, map_sub, map_smul, map_one, hm,
    neg_add_cancel, zero_smul, map_zero, sub_self]
  module

end Derivation

section Polynomials

variable {k : Type*} [CommRing k]

/-- Reversing the variables intertwines the flip with the action on polynomials. -/
theorem rename_rev_strandRep_strandFlip [IsDomain k]
    {ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k)}
    (hx : ∀ i, ρ (dot k i) = LinearMap.mulLeft k (X i))
    (hu : ∀ j P, (X (leftStrand j) - X (rightStrand j)) * ρ (crossing k j) P =
      P - rename (Equiv.swap (leftStrand j) (rightStrand j)) P)
    (a : StrandAlgebra k n) (P : MvPolynomial (Fin n) k) :
    rename Fin.rev (ρ (strandFlip k n a) P) = ρ a (rename Fin.rev P) := by
  induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
      a ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
    using Algebra.adjoin_induction generalizing P with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [strandFlip_dot, hx, hx, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul,
        rename_X, Fin.rev_rev]
    · refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := k)).ne
        (Fin.ne_of_val_ne (by simp [leftStrand, rightStrand]) :
          leftStrand j ≠ rightStrand j))) ?_
      have hs := congrArg (rename Fin.rev) (hu j.rev P)
      simp only [map_mul, map_sub, rename_X, leftStrand_rev, rightStrand_rev, Fin.rev_rev,
        rename_rename] at hs
      have hc : (Fin.rev ∘ Equiv.swap (rightStrand j).rev (leftStrand j).rev : Fin n → Fin n) =
          Equiv.swap (leftStrand j) (rightStrand j) ∘ Fin.rev := by
        funext i
        rw [Function.comp_apply, Function.comp_apply, Fin.rev_injective.map_swap, Fin.rev_rev,
          Fin.rev_rev, Equiv.swap_comm]
      rw [strandFlip_crossing, map_neg, LinearMap.neg_apply, map_neg, hu, rename_rename,
        mul_neg, ← neg_mul, neg_sub, hs, hc]
  | algebraMap r =>
    rw [AlgEquiv.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b _ _ ha hb => simp only [map_mul, Module.End.mul_apply, hb, ha]

/-- Reversing the variables commutes with the derivation `x ↦ x²`. -/
theorem rename_rev_mkDerivation (P : MvPolynomial (Fin n) k) :
    rename Fin.rev (mkDerivation k (fun i => (X i : MvPolynomial (Fin n) k) ^ 2) P) =
      mkDerivation k (fun i => (X i : MvPolynomial (Fin n) k) ^ 2) (rename Fin.rev P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    rw [Derivation.leibniz, map_mul (rename Fin.rev) P (X i), Derivation.leibniz]
    simp only [smul_eq_mul, mkDerivation_X, map_add, map_mul, map_pow, rename_X, hP]

variable (k n)

/-- Reversing the variables carries the weight of `P⁺` for parameter `1` to that for `-1`. -/
theorem rename_rev_weight :
    rename Fin.rev (∑ i : Fin n, C (((i : ℕ) : k) + 1 - (n : k)) * X i) =
      ∑ i : Fin n, C (-((i : ℕ) : k)) * (X i : MvPolynomial (Fin n) k) := by
  rw [map_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  rw [map_mul, rename_C, rename_X, Fin.revPerm_apply]
  congr 2
  rw [Fin.val_rev, Nat.cast_sub i.2, Nat.cast_succ]
  ring

variable {k n}

/-- Reversing the variables preserves total degrees. -/
theorem forall_mem_support_rename_rev (f : ℤ → Prop) (P : MvPolynomial (Fin n) k) :
    (∀ b ∈ (rename Fin.rev P).support, f (b.sum fun _ r => (r : ℤ))) ↔
      ∀ b ∈ P.support, f (b.sum fun _ r => (r : ℤ)) := by
  classical
  rw [support_rename_of_injective Fin.rev_injective, Finset.forall_mem_image]
  refine forall₂_congr fun b _ => ?_
  rw [Finsupp.sum_mapDomain_index_inj Fin.rev_injective]

end Polynomials

end NilHecke
