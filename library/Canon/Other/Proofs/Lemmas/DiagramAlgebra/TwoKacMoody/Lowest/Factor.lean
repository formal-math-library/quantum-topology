import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Spectrum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Subcategory
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Representation
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Small categories of modules over cyclotomic quotients

The quiver Hecke relations of induction and restriction hold at every family. The two functors keep
the families of modules that vanish for large numbers of strands and, for quotients of finite
dimension, those of finite dimension. On such a family one polynomial in the dot of induction
vanishes as soon as, on each number of strands, one polynomial in the dot of the last strand does.

## Main definitions

* `Canon.KLR.Cyclotomic.boundedModules`, `Canon.KLR.Cyclotomic.finiteModules`: the two properties.

## Main statements

* `Canon.KLR.Cyclotomic.lowest_isQuiverHecke`: the quiver Hecke relations at every family.
* `Canon.KLR.Cyclotomic.isNilpotent_dot_app`, `Canon.KLR.Cyclotomic.exists_aeval_dot_app_eq_zero`:
  the dots of the two factors of a tensor product.
-/

noncomputable section

open CategoryTheory Polynomial
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a : I → Polynomial k}

namespace Cyclotomic

variable (P a) in
/-- The families that vanish for large numbers of strands. -/
def boundedModules : ObjectProperty (Modules P a) := fun M =>
  ∃ N, ∀ n, N ≤ n → Subsingleton (M n)

variable (P a) in
/-- The families of finite total dimension. -/
def finiteModules : ObjectProperty (Modules P a) := fun M =>
  boundedModules P a M ∧ ∀ n, Module.Finite k (M n)

lemma boundedModules_induce {M : Modules P a} (h : boundedModules P a M) (i : I) :
    boundedModules P a ((induce i).obj M) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact subsingleton_induce_succ i (hN n (by omega))

lemma boundedModules_restrict {M : Modules P a} (h : boundedModules P a M) (i : I) :
    boundedModules P a ((restrict i).obj M) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => subsingleton_restrict i (hN (n + 1) (by omega))⟩

lemma finiteModules_restrict {M : Modules P a} (h : finiteModules P a M) (i : I) :
    finiteModules P a ((restrict i).obj M) :=
  ⟨boundedModules_restrict h.1 i, fun n => finite_restrict i (h.2 (n + 1))⟩

variable [∀ n, Module.Finite k (CyclotomicAlgebra P n a)]

lemma finiteModules_induce {M : Modules P a} (h : finiteModules P a M) (i : I) :
    finiteModules P a ((induce i).obj M) := by
  refine ⟨boundedModules_induce h.1 i, fun n => ?_⟩
  cases n with
  | zero =>
    have : Subsingleton ((induce i).obj M 0) := inferInstanceAs (Subsingleton (induceObj i M 0))
    infer_instance
  | succ n =>
    have := h.2 n
    exact finite_induce i

/-- Families of finite dimension are kept by the action. -/
theorem finiteModules_lowestAction (s : SignedIndex I) (M : Modules P a)
    (h : finiteModules P a M) : finiteModules P a (((lowestAction P a).G s).obj M) :=
  match s with
  | pos i => finiteModules_induce h i
  | neg i => finiteModules_restrict h i

omit [∀ n, Module.Finite k (CyclotomicAlgebra P n a)]

/-- Integral dots give quotients of finite dimension. -/
lemma moduleFinite_of_monic (ha : ∀ i, (a i).Monic ∧ (a i).eval 0 ≠ 0) (n : ℕ) :
    Module.Finite k (CyclotomicAlgebra P n a) :=
  finiteDimensional_cyclotomicAlgebra fun _ hb =>
    let ⟨φ, h, _, h'⟩ := exists_aeval_dot_eq_zero ha hb
    ⟨φ, h, h'⟩

/-- Nilpotent dots give quotients of finite dimension. -/
lemma moduleFinite_of_X_pow (ha : ∀ i, ∃ N, a i = Polynomial.X ^ N) (n : ℕ) :
    Module.Finite k (CyclotomicAlgebra P n a) :=
  finiteDimensional_cyclotomicAlgebra fun b _ =>
    let ⟨m, h⟩ := isNilpotent_dot (P := P) (n := n) ha b
    ⟨Polynomial.X ^ m, monic_X_pow m, by simp [h]⟩

/-- The relations of the lowest action hold at all families. -/
theorem lowest_isQuiverHecke (P : KLRParameters D k) (a : I → Polynomial k) :
    (lowestAction P a).IsQuiverHecke P.Q where
  nilHecke_left i M := lowest_nilHecke_left i M
  nilHecke_right i M := lowest_nilHecke_right i M
  dotSlide_left _ _ h M := lowest_dotSlide_left M h
  dotSlide_right _ _ h M := lowest_dotSlide_right M h
  cross_square i j M := lowest_cross_square i j M
  braid i j l h M := lowest_braid i j l M h
  braid_difference _ _ h M := lowest_braid_difference M h

section dots

variable (i : I) (M : Modules P a)

/-- A polynomial in the dot multiplies the images of the unit by the same polynomial in the dot of
the last strand. -/
lemma aeval_dotApp_unitElem (ψ : k[X]) (n : ℕ) (x : M n) :
    ((End.asHom (aeval (End.of (dotApp i M)) ψ)) (n + 1)).hom
        (unitElem (M n) (commute_lastColour n i) (lastColour_mul_self n i) x) =
      aeval (lastDot (P := P) (a := a) n) ψ •
        unitElem (M n) (commute_lastColour n i) (lastColour_mul_self n i) x := by
  induction ψ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_smul, ← hp, ← hq]
    rfl
  | monomial m c =>
    have hpow : ((End.asHom (End.of (dotApp i M) ^ m)) (n + 1)).hom
          (unitElem (M n) (commute_lastColour n i) (lastColour_mul_self n i) x) =
        lastDot (P := P) (a := a) n ^ m •
          unitElem (M n) (commute_lastColour n i) (lastColour_mul_self n i) x := by
      induction m with
      | zero => rw [pow_zero, pow_zero, one_smul]; rfl
      | succ m ih =>
        rw [pow_succ, pow_succ' (lastDot (P := P) (a := a) n)]
        show ((End.asHom (End.of (dotApp i M) ^ m)) (n + 1)).hom
          ((mulRightPart (commute_lastColour n i) (lastDot n) commute_lastDot
            (commute_lastDot_lastColour i) (M n)).hom _) = _
        rw [mulRightPart_unitElem]
        exact ((LinearMap.map_smul _ _ _).trans
          (congrArg (lastDot (P := P) (a := a) n • ·) ih)).trans (smul_smul _ _ _)
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, mul_smul, ← hpow]
    rfl

/-- A polynomial that kills the dots of the last strands, as far as a family does not vanish,
kills the dot of induction on it. -/
theorem aeval_dotApp_eq_zero {N : ℕ} (hN : ∀ n, N ≤ n → Subsingleton (M n)) {ψ : k[X]}
    (h : ∀ n < N, aeval (lastDot (P := P) (a := a) n) ψ = 0) :
    aeval (End.of (dotApp i M)) ψ = 0 := by
  refine funext fun n => ?_
  cases n with
  | zero => exact hom_induceObj_zero i (M := M) _ _
  | succ n =>
    refine inducedObj_hom_ext (commute_lastColour n i) (lastColour_mul_self n i) fun x => ?_
    refine (aeval_dotApp_unitElem i M ψ n x).trans (Eq.trans ?_ rfl)
    rcases Nat.lt_or_ge n N with hn | hn
    · rw [h n hn, zero_smul]
      rfl
    · have := hN n hn
      rw [Subsingleton.elim x 0, map_zero, smul_zero]
      rfl

variable {M}

/-- With powers of `X`, the dot of induction on a bounded family is nilpotent. -/
theorem isNilpotent_dot_app (ha : ∀ i, ∃ N, a i = Polynomial.X ^ N)
    (hM : boundedModules P a M) :
    IsNilpotent (End.of (((lowestAction P a).dot i).app M)) := by
  obtain ⟨N, hN⟩ := hM
  choose e he using fun n => isNilpotent_dot (P := P) (n := n + 1) (a := a) ha n
  refine ⟨∑ n ∈ Finset.range N, e n, ?_⟩
  rw [← aeval_X (R := k) (End.of _), ← map_pow]
  refine aeval_dotApp_eq_zero i M hN fun n hn => ?_
  rw [map_pow, aeval_X]
  exact pow_eq_zero_of_le (Finset.single_le_sum (fun j _ => Nat.zero_le (e j))
    (Finset.mem_range.2 hn)) (he n)

/-- With polynomials that do not vanish at `0`, the dot of induction on a bounded family is killed
by one monic polynomial that does not vanish at `0`. -/
theorem exists_aeval_dot_app_eq_zero (ha : ∀ i, (a i).Monic ∧ (a i).eval 0 ≠ 0)
    (hM : boundedModules P a M) :
    ∃ ψ : k[X], ψ.Monic ∧ ψ.coeff 0 ≠ 0 ∧
      aeval (End.of (((lowestAction P a).dot i).app M)) ψ = 0 := by
  obtain ⟨N, hN⟩ := hM
  choose φ hφ h0 hkill using fun n =>
    exists_aeval_dot_eq_zero (P := P) (n := n + 1) (a := a) ha (b := n) (Nat.lt_succ_self n)
  refine ⟨∏ n ∈ Finset.range N, φ n, monic_prod_of_monic _ _ fun n _ => hφ n, ?_,
    aeval_dotApp_eq_zero i M hN fun n hn => ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun n _ => h0 n
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hn), map_mul,
      show aeval (lastDot n) (φ n) = 0 from hkill n, zero_mul]

end dots

end Cyclotomic

end Canon.KLR

end
