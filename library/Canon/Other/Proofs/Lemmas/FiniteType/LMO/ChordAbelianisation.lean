import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BracketSeries
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Horizontal chords up to brackets

Sending each chord to a variable for its pair of strands abelianises the horizontal chord
algebra. Horizontal series with the same image differ by series with a bracket of neighbours, and
an associator of blocks has image one, as a group-like series without linear term has in every
commutative algebra.

## Main definitions

* `Canon.HorizontalChordAlgebra.abelianSeries`: the image of a series.

## Main results

* `Canon.FiniteType.toChordSeries_sub_mem_bracketSeries`.
* `Canon.FiniteType.StrandBlocks.abelianSeries_assoc`.
-/

noncomputable section

namespace Canon

open GradedCompletion

namespace FreeSeries

variable {R C X : Type*} [CommRing R] [Algebra ℚ R] [CommRing C] [Algebra R C] [Fintype X]

/-- In a commutative algebra a group-like series without linear term is one. -/
theorem IsGroupLike.map_component_eq_zero {a : FreeSeries R X} (ha : IsGroupLike a)
    (h1 : GradedCompletion.component 1 a = 0) (ψ : FreeAlgebra R X →ₐ[R] C) :
    ∀ n, 1 ≤ n → ψ (GradedCompletion.component n a) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [h1, map_zero]
    let μ : TensorProduct R (FreeAlgebra R X) (FreeAlgebra R X) →ₐ[R] C :=
      Algebra.TensorProduct.lift ψ ψ fun x y => Commute.all _ _
    have hword : ∀ w : List X, μ (freeCoproduct (wordProd w)) =
        (2 : R) ^ w.length • ψ (wordProd w) := fun w => by
      induction w with
      | nil => simp [wordProd]
      | cons x w ih =>
        rw [show (wordProd (x :: w) : FreeAlgebra R X) = FreeAlgebra.ι R x * wordProd w by
          simp [wordProd]]
        simp only [map_mul, ih, List.length_cons, pow_succ', mul_smul, Algebra.mul_smul_comm]
        rw [freeCoproduct, FreeAlgebra.lift_ι_apply, map_add, ← smul_mul_assoc, two_smul]
        simp only [μ, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul,
          Algebra.smul_def]
        ring
    have hdouble : μ (freeCoproduct (GradedCompletion.component n a)) =
        (2 : R) ^ n • ψ (GradedCompletion.component n a) := by
      rw [component_eq_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [map_smul, hword, List.length_ofFn]
      exact smul_comm _ _ _
    rw [ha.2 n, map_sum, Finset.sum_eq_add (0, n) (n, 0) (by simp; omega)] at hdouble
    rotate_left
    · rintro ⟨i, j⟩ hij ⟨hne, hne'⟩
      rw [Finset.mem_antidiagonal] at hij
      have hi : i ≠ 0 := by rintro rfl; exact hne (by simp_all)
      have hj : j ≠ 0 := by rintro rfl; exact hne' (by simp_all)
      simp [μ, ih i (by omega) (by omega)]
    · simp
    · simp
    simp only [μ, Algebra.TensorProduct.lift_tmul, ha.1, map_one, one_mul, mul_one] at hdouble
    have hz : ((2 : R) ^ n - 2) • ψ (GradedCompletion.component n a) = 0 := by
      rw [sub_smul, ← hdouble, two_smul, sub_self]
    refine (IsUnit.smul_eq_zero ?_).1 hz
    rw [show (2 : R) ^ n - 2 = algebraMap ℚ R (2 ^ n - 2) by
      rw [map_sub, map_pow, map_ofNat]]
    refine (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (ne_of_gt ?_))).map _
    calc (2 : ℚ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn2

end FreeSeries

namespace HorizontalChordAlgebra

open FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The variable of a pair of strands; none for a strand with itself. -/
def pairVariable (R : Type*) [CommRing R] (i j : Fin m) : MvPolynomial (Sym2 (Fin m)) R :=
  if i = j then 0 else MvPolynomial.X s(i, j)

/-- The variables of pairs satisfy the infinitesimal braid relations. -/
theorem isInfinitesimalBraidFamily_pairVariable :
    IsInfinitesimalBraidFamily
        (pairVariable R : Fin m → Fin m → MvPolynomial (Sym2 (Fin m)) R) where
  symm i j := by
    simp only [pairVariable, eq_comm (a := j)]
    rw [Sym2.eq_swap]
  diag i := if_pos rfl
  disjoint _ _ _ _ _ _ := Commute.all _ _
  fourTerm _ _ _ := Commute.all _ _

/-- Each chord to the variable of its pair of strands. -/
def abelianHom : HorizontalChordAlgebra R m →ₐ[R] MvPolynomial (Sym2 (Fin m)) R :=
  lift (pairVariable R) isInfinitesimalBraidFamily_pairVariable

/-- The image of a horizontal series among series of polynomials in the pairs of strands. -/
def abelianSeries :
    gradedCompletion (degree R m) →ₐ[R] PowerSeries (MvPolynomial (Sym2 (Fin m)) R) where
  toFun x := PowerSeries.mk fun d => abelianHom (component d x)
  map_one' := PowerSeries.ext fun d => by
    rcases eq_or_ne d 0 with rfl | hd <;>
      simp [PowerSeries.coeff_one, component_one, *]
  map_mul' x y := PowerSeries.ext fun d => by
    simp [PowerSeries.coeff_mul, component_mul]
  map_zero' := PowerSeries.ext fun d => by simp
  map_add' x y := PowerSeries.ext fun d => by simp
  commutes' r := PowerSeries.ext fun d => by
    rw [Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_mk, map_smul, map_smul,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    rcases eq_or_ne d 0 with rfl | hd <;>
      simp [component_one, MvPolynomial.smul_eq_C_mul, *]

/-- The parts of the image. -/
theorem coeff_abelianSeries (x : gradedCompletion (degree R m)) (d : ℕ) :
    PowerSeries.coeff d (abelianSeries x) = abelianHom (component d x) := by
  show PowerSeries.coeff d (PowerSeries.mk fun d => abelianHom (component d x)) = _
  exact PowerSeries.coeff_mk _ _

/-- Renaming strands renames the variables. -/
theorem abelianHom_strandMap_perm (σ : Equiv.Perm (Fin m)) (a : HorizontalChordAlgebra R m) :
    abelianHom (strandMap (fun s => some (σ.symm s)) a) =
      MvPolynomial.rename (Sym2.map σ) (abelianHom a) := by
  refine AlgHom.congr_fun (algHom_ext (f := abelianHom.comp (strandMap fun s => some (σ.symm s)))
    (g := (MvPolynomial.rename (Sym2.map σ)).comp abelianHom) fun i j => ?_) a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, strandMap_symm_chord, abelianHom, lift_chord,
    lift_chord, pairVariable, pairVariable]
  simp only [σ.injective.eq_iff]
  split_ifs <;> simp

/-- Renaming strands keeps the series with image one. -/
theorem abelianSeries_relabel_eq_one (σ : Equiv.Perm (Fin m))
    {x : gradedCompletion (degree R m)} (hx : abelianSeries x = 1) :
    abelianSeries (StrandBlocks.relabel σ x) = 1 :=
  PowerSeries.ext fun d => by
    have h : abelianHom (component d x) = PowerSeries.coeff d 1 :=
      (coeff_abelianSeries x d).symm.trans (congrArg _ hx)
    rw [coeff_abelianSeries, StrandBlocks.relabel, component_strandMapSeries',
      abelianHom_strandMap_perm, h, PowerSeries.coeff_one]
    split_ifs <;> simp

end HorizontalChordAlgebra

namespace HorizontalChordAlgebra

open FiniteType

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The chord of a pair of strands. -/
def pairChord (R : Type*) [CommRing R] : Sym2 (Fin m) → HorizontalChordAlgebra R m :=
  Sym2.lift ⟨fun i j => chord i j, fun i j => chord_comm i j⟩

/-- A monomial in the pairs read as a product of chords in a fixed order. -/
def orderedLift (R : Type*) [CommRing R] :
    MvPolynomial (Sym2 (Fin m)) R →ₗ[R] HorizontalChordAlgebra R m :=
  (MvPolynomial.basisMonomials (Sym2 (Fin m)) R).constr R fun e =>
    ((Finsupp.toMultiset e).toList.map (pairChord R)).prod

/-- The value at a monomial. -/
theorem orderedLift_monomial (e : Sym2 (Fin m) →₀ ℕ) (r : R) :
    orderedLift R (MvPolynomial.monomial e r) =
      r • ((Finsupp.toMultiset e).toList.map (pairChord R)).prod := by
  have h : MvPolynomial.monomial e r = r • MvPolynomial.basisMonomials (Sym2 (Fin m)) R e := by
    simp [MvPolynomial.smul_monomial]
  rw [h, map_smul, orderedLift, Module.Basis.constr_basis]

variable {M : Submodule R (HorizontalChordAlgebra R m)} (hl : ∀ x, ∀ y ∈ M, x * y ∈ M)
  (hr : ∀ x, ∀ y ∈ M, y * x ∈ M) (hc : ∀ i j k l, chord i j * chord k l - chord k l * chord i j ∈ M)
include hl hr hc

/-- Products of chords in two orders differ by an element of a two-sided submodule with their
commutators. -/
theorem prod_pairChord_sub_mem {l l' : List (Sym2 (Fin m))} (h : l.Perm l') :
    (l.map (pairChord R)).prod - (l'.map (pairChord R)).prod ∈ M := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_sub]
    exact hl _ _ ih
  | swap a b l =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← sub_mul]
    refine hr _ _ ?_
    induction a using Sym2.ind
    induction b using Sym2.ind
    exact hc _ _ _ _
  | trans _ _ ih ih' => simpa using add_mem ih ih'

/-- The ordered reading respects products up to such a submodule. -/
theorem orderedLift_mul_sub_mem (p q : MvPolynomial (Sym2 (Fin m)) R) :
    orderedLift R p * orderedLift R q - orderedLift R (p * q) ∈ M := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    induction q using MvPolynomial.induction_on' with
    | monomial e' r' =>
      rw [MvPolynomial.monomial_mul, orderedLift_monomial, orderedLift_monomial,
        orderedLift_monomial, smul_mul_smul_comm, ← List.prod_append, ← List.map_append]
      convert Submodule.smul_mem M (r * r')
        (prod_pairChord_sub_mem hl hr hc (Multiset.coe_eq_coe.1 ?_)) using 1
      · exact (smul_sub (r * r') _ _).symm
      rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList, Multiset.coe_toList,
        map_add]
    | add q q' hq hq' =>
      rw [mul_add, map_add, map_add, mul_add, add_sub_add_comm]
      exact add_mem hq hq'
  | add p p' hp hp' =>
    rw [add_mul, map_add, map_add, add_mul, add_sub_add_comm]
    exact add_mem hp hp'

/-- The kernel of the abelianisation is in every two-sided submodule with the commutators of
chords. -/
theorem mem_of_abelianHom_eq_zero {a : HorizontalChordAlgebra R m} (ha : abelianHom a = 0) :
    a ∈ M := by
  suffices h : a - orderedLift R (abelianHom a) ∈ M by simpa [ha] using h
  have key : ∀ u w U W Z : HorizontalChordAlgebra R m,
      u * w - Z = (u - U) * w + U * (w - W) + (U * W - Z) := fun u w U W Z => by
    rw [sub_mul, mul_sub]; abel
  clear ha
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R _ a
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_apply, orderedLift_monomial, Algebra.algebraMap_eq_smul_one]
    simp
  | grade1 q =>
    show chord q.1 q.2 - orderedLift R (abelianHom (chord q.1 q.2)) ∈ M
    rw [abelianHom, lift_chord, pairVariable]
    split_ifs with h
    · simp [h, chord_self]
    · rw [MvPolynomial.X, orderedLift_monomial, Finsupp.toMultiset_single, one_nsmul,
        Multiset.toList_singleton]
      simp [pairChord]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  | mul a b ha hb =>
    simp only [map_mul]
    generalize RingQuot.mkAlgHom R (InfinitesimalBraidRel R m) a = u at ha ⊢
    generalize RingQuot.mkAlgHom R (InfinitesimalBraidRel R m) b = w at hb ⊢
    rw [key u w (orderedLift R (abelianHom u)) (orderedLift R (abelianHom w))]
    exact add_mem (add_mem (hr _ _ ha) (hl _ _ hb)) (orderedLift_mul_sub_mem hl hr hc _ _)

end HorizontalChordAlgebra

namespace FiniteType

open HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A horizontal sum with abelian image zero has a bracket. -/
theorem toChordAlgebra_mem_bracketPart_one {a : HorizontalChordAlgebra R m}
    (ha : abelianHom a = 0) : toChordAlgebra a ∈ bracketPart R m 1 := by
  refine mem_of_abelianHom_eq_zero
    (M := (bracketPart R m 1).comap toChordAlgebra.toLinearMap) (fun x y hy => ?_)
        (fun x y hy => ?_)
    (fun i j k l => ?_) ha
  · simpa using mul_mem_bracketPart_left (toChordAlgebra x) hy
  · simpa using mul_mem_bracketPart_right (toChordAlgebra x) hy
  · simpa [toChordAlgebra] using horizontalChord_commutator_mem_bracketPart i j k l

/-- Horizontal series with the same abelian image differ by a series with a bracket. -/
theorem toChordSeries_sub_mem_bracketSeries {x y : gradedCompletion (degree R m)}
    (h : abelianSeries x = abelianSeries y) :
    toChordSeries x - toChordSeries y ∈ bracketSeries R m 1 :=
  mem_bracketSeries.2 fun d => by
    have hd := congrArg (PowerSeries.coeff d) h
    rw [coeff_abelianSeries, coeff_abelianSeries] at hd
    rw [map_sub, toChordSeries, component_map, component_map, ← map_sub]
    exact toChordAlgebra_mem_bracketPart_one (by rw [map_sub, hd, sub_self])

/-- An associator of blocks has abelian image one. -/
theorem StrandBlocks.abelianSeries_assoc [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)}
    (hΦ : IsDrinfeldSeries Φ) (A B C : Finset (Fin m)) :
    abelianSeries (StrandBlocks.assoc A B C Φ) = 1 := by
  have h1 : GradedCompletion.component 1 Φ = 0 := by
    rw [FreeSeries.component_eq_sum, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two]
    simp [Equiv.funUnique, uniqueElim, hΦ.linear_eq_zero]
  refine PowerSeries.ext fun d => ?_
  rw [coeff_abelianSeries, StrandBlocks.assoc, component_strandMapSeries',
    component_onThreeStrands, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hΦ.isGroupLike.1]
  · rw [if_neg (by omega)]
    exact hΦ.isGroupLike.map_component_eq_zero h1
      ((abelianHom.comp (strandMap _)).comp (FreeAlgebra.lift R ![chord 0 1, chord 1 2])) d hd

end FiniteType

end Canon
