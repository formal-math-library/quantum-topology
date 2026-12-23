/-
Ordered monomials in scaled root vectors, and the braid automorphisms.
-/
import Canon.Lemmas.Links3.QuantumGroup.ScaledHalf
import Canon.Lemmas.QuantumGroup.PBW.Chevalley
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Generic
import Canon.Lemmas.RootSystem.LongestRotation

/-!
# Ordered monomials in the scaled root vectors

The positive half `V⁺` of `Published3.ScaledForm.positiveHalf` is spanned, along every longest
reduced word, by ordered monomials in the scaled root vectors `(1 - v_γ ^ 2) E_γ`. A monomial of the
word `i :: u` is a product `T_i (m) x ^ n` and a monomial of the word `u ++ [j]` is a product
`x ^ n m`, where `m` is a monomial of `u`, `x = (1 - v_i ^ 2) E_i` and `T_i` is Lusztig's braid
automorphism.

## Main results

* `Published3.ScaledForm.positiveHalf_eq_span_monomial`: the spanning monomials.
* `Published3.ScaledForm.positiveHalf_le_span_pow_mul`,
  `Published3.ScaledForm.positiveHalf_le_span_mul_pow`: the two decompositions of the positive half.
-/

noncomputable section

namespace Published3.ScaledForm

open _root_.QuantumGroup _root_.QuantumGroup.LusztigAlgebraB LusztigAlgebra
open _root_.QuantumGroup.LusztigFree (vParameter)

variable {I : Type*}

/-- The quantum group over `ℚ(X)` at the generic parameter `v = X⁻¹`, with the root lattice as the
index set of its torus part. -/
abbrev Generic (C : CartanDatum I) : Type _ :=
  Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C)

/-- The generator `E_i` multiplied by `1 - v_i ^ 2`. -/
def scaledE (C : CartanDatum I) (i : I) : Generic C :=
  (1 - ((vParameter ^ (2 * C.d i) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) • Uq.E _ _ _ i

variable {C : CartanDatum I}

/-- The divided power of a generator, multiplied by the factor `(q; q)_n`, is a power of the scaled
generator up to a power of `v`. -/
theorem exists_smul_dividedPower_eq (i : I) (n : ℕ) : ∃ c ∈ monomialUnits,
    qPochhammerSelf ((vParameter ^ (2 * C.d i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) n •
      dividedPowerB (vParameter ^ C.d i) (Uq.E _ _ _ i : Generic C) n =
    (c : RatFunc ℚ) • scaledE C i ^ n := by
  refine ⟨(vParameter ^ C.d i) ^ n.choose 2,
    pow_mem (pow_mem vParameter_mem_monomialUnits _) _, ?_⟩
  have h1 : ((vParameter ^ (2 * C.d i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((vParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 := by
    rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val (vParameter ^ C.d i)]
  rw [scaledE, h1, qPochhammerSelf_sq, dividedPowerB, smul_smul, smul_pow, smul_smul, mul_assoc,
    Ring.mul_inverse_cancel _ (Uq.isUnit_qFactorial_pow_d inv_mk0_X_pow_ne_one i n), mul_one]
  simp only [Units.val_pow_eq_pow_val]

variable [Fintype I] [DecidableEq I]

/-- Lusztig's braid automorphism `T_i` of the generic quantum group. -/
abbrev braid (hC : C.IsFiniteType) (i : I) : Generic C ≃ₐ[RatFunc ℚ] Generic C :=
  Uq.braid (RatFunc ℚ) vParameter hC inv_mk0_X_pow_ne_one i

/-- The ordered monomial in the scaled root vectors of a word, given as the list of its letters with
their exponents: the last factor belongs to the first letter. -/
def monomial (hC : C.IsFiniteType) : List (I × ℕ) → Generic C
  | [] => 1
  | p :: l => braid hC p.1 (monomial hC l) * scaledE C p.1 ^ p.2

variable (hC : C.IsFiniteType)

/-- The monomial `E^(n)` of a word whose first letter is `i`. -/
theorem posDividedMonomial_cons (i : I) (u : List I) (n : Fin (i :: u).length → ℕ) :
    Uq.posDividedMonomial (RatFunc ℚ) vParameter C (i :: u) n =
      braid hC i (Uq.posDividedMonomial (RatFunc ℚ) vParameter C u fun r => n r.succ) *
        dividedPowerB (vParameter ^ C.d i) (Uq.E _ _ _ i) (n 0) := by
  unfold Uq.posDividedMonomial
  rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, map_list_prod,
    List.map_reverse, List.map_ofFn]
  congr 4
  · funext r
    refine Eq.trans ?_ (map_dividedPower _ _ (braid hC i).toAlgHom _).symm
    rw [Uq.posRootVector, Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one,
      Uq.rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one]
    rfl
  · rw [Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one]
    rfl

/-- The element `(q; q)_n E^(n)` of a word is, up to a factor `± v ^ m`, an ordered monomial in the
scaled root vectors. -/
theorem exists_pochhammer_smul_eq (w : List I) (n : Fin w.length → ℕ) : ∃ c ∈ monomialUnits,
    pochhammer C w n • Uq.posDividedMonomial (RatFunc ℚ) vParameter C w n =
      (c : RatFunc ℚ) • monomial hC (List.ofFn fun r => (w.get r, n r)) := by
  induction w with
  | nil => exact ⟨1, one_mem _, by simp [pochhammer, Uq.posDividedMonomial, monomial]⟩
  | cons i u ih =>
    obtain ⟨c, hc, h⟩ := ih fun r => n r.succ
    obtain ⟨b, hb, h'⟩ := exists_smul_dividedPower_eq (C := C) i (n 0)
    refine ⟨b * c, mul_mem hb hc, ?_⟩
    have h1 : pochhammer C (i :: u) n =
        qPochhammerSelf ((vParameter ^ (2 * C.d i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) (n 0) *
          pochhammer C u fun r => n r.succ := Fin.prod_univ_succ _
    have h2 : ∀ (a b : RatFunc ℚ) (x y : Generic C),
        (a * b) • (braid hC i x * y) = braid hC i (b • x) * (a • y) :=
      fun a b x y => by rw [map_smul, smul_mul_smul_comm, mul_comm b]
    rw [posDividedMonomial_cons hC, h1, h2, h, h', ← h2, Units.val_mul, List.ofFn_succ]
    rfl

/-- Along every longest reduced word `w` the positive half is spanned by the ordered monomials in
the scaled root vectors of `w`. -/
theorem positiveHalf_eq_span_monomial {w : List I} (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (positiveHalf hC) = Submodule.span (laurentSubalgebra ℤ ℚ)
      (monomial hC '' {l | l.map Prod.fst = w}) := by
  rw [positiveHalf_eq_span hC hw, span_range_eq (exists_pochhammer_smul_eq hC w)]
  congr 1
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, List.map_ofFn]
    exact List.ofFn_get w
  · rintro ⟨l, rfl, rfl⟩
    refine ⟨fun r => (l[(r : ℕ)]'(by simpa using r.isLt)).2, congrArg (monomial hC) ?_⟩
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map]) fun m h1 h2 => ?_
    rw [List.getElem_ofFn]
    exact Prod.ext (List.getElem_map ..) rfl

/-- An ordered monomial of a word with the letter `j` appended: the new factor comes first. -/
theorem monomial_append_singleton (l : List (I × ℕ)) (j : I) (n : ℕ) :
    monomial hC (l ++ [(j, n)]) =
      Uq.braidWord (RatFunc ℚ) vParameter hC inv_mk0_X_pow_ne_one (l.map Prod.fst)
        (scaledE C j) ^ n * monomial hC l := by
  induction l with
  | nil => simp [monomial]
  | cons p l ih =>
    rw [List.cons_append, monomial, ih, map_mul, map_pow, mul_assoc, monomial, List.map_cons,
      Uq.braidWord_cons]

/-- Every letter `i` starts a longest reduced word `i :: u`, and for a letter `j` the word
`u ++ [j]` is a longest reduced word in which the root vector of the last position is the generator
`E_i`. -/
theorem exists_split (i : I) : ∃ (u : List I) (j : I), C.IsLongestWord (i :: u) ∧
    C.IsLongestWord (u ++ [j]) ∧
      Uq.braidWord (RatFunc ℚ) vParameter hC inv_mk0_X_pow_ne_one u (scaledE C j) =
        scaledE C i := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨u, hu⟩ := hw.exists_isLongestWord_cons C i
  obtain ⟨j, hj, h⟩ := hu.exists_isLongestWord_concat C
  refine ⟨u, j, hu, hj, ?_⟩
  rw [scaledE, map_smul, Uq.braidWord_E_eq_E_ratFunc hC hj.1 h,
    C.d_eq_of_wordProd_single_eq_single h, scaledE]

omit [Fintype I] [DecidableEq I] in
/-- The scaled generators are homogeneous. -/
theorem exists_scaledE_pow_mem (i : I) (n : ℕ) : ∃ ν : I →₀ ℤ,
    scaledE C i ^ n ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) ν :=
  ⟨_, SetLike.pow_mem_graded n (Submodule.smul_mem _ _ (Uq.E_mem_gradedPart _ _ _ i))⟩

/-- The ordered monomials in the scaled root vectors are homogeneous. -/
theorem exists_monomial_mem (l : List (I × ℕ)) : ∃ ν : I →₀ ℤ,
    monomial hC l ∈ Uq.gradedPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) ν := by
  induction l with
  | nil => exact ⟨0, SetLike.one_mem_graded _⟩
  | cons p l ih =>
    obtain ⟨ν, hν⟩ := ih
    obtain ⟨μ, hμ⟩ := exists_scaledE_pow_mem (C := C) p.1 p.2
    exact ⟨_, SetLike.mul_mem_graded
      ((Uq.isBraidOp_braid hC inv_mk0_X_pow_ne_one p.1).map_gradedPart _ _ hν) hμ⟩

/-- A monomial of a word `u` that a letter at either end prolongs to a longest reduced word lies in
the positive half, and so does its image under `T_i`. -/
theorem monomial_mem {i j : I} {l : List (I × ℕ)} (hi : C.IsLongestWord (i :: l.map Prod.fst))
    (hj : C.IsLongestWord (l.map Prod.fst ++ [j])) :
    monomial hC l ∈ positiveHalf hC ∧ braid hC i (monomial hC l) ∈ positiveHalf hC := by
  constructor
  · rw [← Subalgebra.mem_toSubmodule, positiveHalf_eq_span_monomial hC hj]
    refine Submodule.subset_span ⟨l ++ [(j, 0)], by simp, ?_⟩
    rw [monomial_append_singleton, pow_zero, one_mul]
  · rw [← Subalgebra.mem_toSubmodule, positiveHalf_eq_span_monomial hC hi]
    exact Submodule.subset_span ⟨(i, 0) :: l, by simp, by rw [monomial, pow_zero, mul_one]⟩

/-- For every letter `i` the positive half is spanned by products of a power of the scaled generator
at `i` and a monomial that `T_i` maps into the positive half. -/
theorem positiveHalf_le_span_pow_mul (i : I) : Subalgebra.toSubmodule (positiveHalf hC) ≤
    Submodule.span (laurentSubalgebra ℤ ℚ) {x | ∃ (n : ℕ) (l : List (I × ℕ)),
      monomial hC l ∈ positiveHalf hC ∧ braid hC i (monomial hC l) ∈ positiveHalf hC ∧
        x = scaledE C i ^ n * monomial hC l} := by
  obtain ⟨u, j, hu, hj, h⟩ := exists_split hC i
  rw [positiveHalf_eq_span_monomial hC hj]
  refine Submodule.span_mono ?_
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨l, l', rfl, rfl, hl'⟩ := List.map_eq_append_iff.mp hl
  obtain ⟨⟨j, n⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hl'
  obtain ⟨h1, h2⟩ := monomial_mem hC hu hj
  exact ⟨n, l, h1, h2, by rw [monomial_append_singleton, h]⟩

/-- For every letter `i` the positive half is spanned by products of the image under `T_i` of a
monomial in the positive half and a power of the scaled generator at `i`. -/
theorem positiveHalf_le_span_mul_pow (i : I) : Subalgebra.toSubmodule (positiveHalf hC) ≤
    Submodule.span (laurentSubalgebra ℤ ℚ) {x | ∃ (n : ℕ) (l : List (I × ℕ)),
      monomial hC l ∈ positiveHalf hC ∧ braid hC i (monomial hC l) ∈ positiveHalf hC ∧
        x = braid hC i (monomial hC l) * scaledE C i ^ n} := by
  obtain ⟨u, j, hu, hj, h⟩ := exists_split hC i
  rw [positiveHalf_eq_span_monomial hC hu]
  refine Submodule.span_mono ?_
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨⟨i, n⟩, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨h1, h2⟩ := monomial_mem hC hu hj
  exact ⟨n, l, h1, h2, rfl⟩

end Published3.ScaledForm

end
