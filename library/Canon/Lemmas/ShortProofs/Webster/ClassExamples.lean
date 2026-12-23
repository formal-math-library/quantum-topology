import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Lemmas.FloerLinks.Webster.CompletionBasis
import Canon.Lemmas.FloerLinks.Webster.EulerShift
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules
import Canon.Lemmas.Homology.ZeroDifferential
import Canon.Lemmas.KLR.TensorProductModuleExamples

/-!
# Classes on the block `k[y]/(y^m)`

With one red strand of weight `m` at `i` and one black strand `i` the algebra of the block is
`k[y]/(y^m)`. Its graded dimension is `∑ q^(-2 d_i a)`, `a < m`, for the parameter `q` of the data
of the ribbon element. The projective module of a triple has the vector of the triple as class, and
for `m = 2` the module on which `y` acts by zero has the class `(1 + q^(-2 d_i))⁻¹` times that
vector, the series `∑ (-1)^n q^(-2 d_i n)`.

## Main results

* `ShortProofs.WebsterClass.gram_oneRight`
* `ShortProofs.WebsterClass.gram_oneRight_eq_q`
* `ShortProofs.WebsterClass.isClass_moduleObject_projObj`
* `ShortProofs.WebsterClass.exists_inverse_series`
* `ShortProofs.WebsterClass.isClass_moduleObject_trivialOne`
-/

noncomputable section

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace ShortProofs.WebsterClass

open KLR KLR.CupCap KLR.TensorProductAlgebra FoamCat.Webster QuantumGroup FloerLinks.Webster

section Gram

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]

/-- A triple whose idempotent is zero has no graded dimension with any other. -/
theorem gram_eq_zero {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I} (s t : StendhalTriple ls ν)
    (h : idem Q ls s = 0 ∨ idem Q ls t = 0) : gram C Q D ls s t = 0 := by
  have hz : cutMap Q ls s t = 0 := LinearMap.ext fun x => by
    show idem Q ls s * x * idem Q ls t = 0
    rcases h with h | h <;> simp [h]
  refine qSeries_ext fun j => ?_
  rw [coeff_gram, gramDim, hz, Submodule.map_zero, finrank_bot, Nat.cast_zero]
  exact HahnSeries.coeff_zero.symm

variable (ls : Fin 1 → I → ℕ) (i : I)

/-- The coefficient of `q^(-j/D)` in the graded dimension of `k[y]/(y^m)` counts the powers of the
dot of degree `j`. -/
theorem coeff_gram_oneRight (j : ℤ) :
    QSeries.coeff (gram C Q D ls (StendhalTriple.oneRight ls i) (StendhalTriple.oneRight ls i)) j =
      ((Finset.univ.filter fun a : Fin (ls 0 i) =>
        2 * symmetrizer C D i * (a : ℕ) = j).card : ℤ) := by
  classical
  have hcut : cutMap Q ls (StendhalTriple.oneRight ls i) (StendhalTriple.oneRight ls i) =
      LinearMap.id := LinearMap.ext fun x => by simp [cutMap, idem_oneRight]
  let b := dotBasis Q ls i
  have hspan : grading C Q D ls ({i} : Multiset I) j = Submodule.span k
      (Set.range fun a : {a : Fin (ls 0 i) // 2 * symmetrizer C D i * (a : ℕ) = j} => b a) := by
    refine (grading_oneStrand Q ls i (form C D) (symmetrizer C D) j).trans
      (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_))
    · rintro _ ⟨n, hn, rfl⟩
      by_cases hlt : n < ls 0 i
      · exact Submodule.subset_span ⟨⟨⟨n, hlt⟩, hn⟩, dotBasis_apply Q ls i ⟨n, hlt⟩⟩
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
        rw [pow_add, oneDot_pow, zero_mul]
        exact Submodule.zero_mem _
    · rintro _ ⟨a, rfl⟩
      exact ⟨a.1, a.2, dotBasis_apply Q ls i a.1⟩
  rw [coeff_gram, gramDim, hcut, Submodule.map_id, hspan,
    finrank_span_eq_card
      (b := fun a : {a : Fin (ls 0 i) // 2 * symmetrizer C D i * (a : ℕ) = j} => b a)
      (b.linearIndependent.comp _ Subtype.val_injective), Fintype.card_subtype]

/-- The graded dimension of `k[y]/(y^m)` is the sum of the `T^(-2 d a)`, `a < m`, for the number
`d` of the label in units of `1/D`. -/
theorem gram_oneRight :
    gram C Q D ls (StendhalTriple.oneRight ls i) (StendhalTriple.oneRight ls i) =
      ∑ a : Fin (ls 0 i),
        algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T (-(2 * symmetrizer C D i * (a : ℕ)))) := by
  classical
  refine qSeries_ext fun j => ?_
  rw [coeff_gram_oneRight, coeff_finsetSum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algebraMap_T_eq_single, neg_neg]
  show _ = HahnSeries.coeff (HahnSeries.single _ (1 : ℤ)) j
  rw [HahnSeries.coeff_single]
  split_ifs <;> simp_all

end Gram

section Units

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} (S : STData C hC hN w) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]

/-- The powers of the parameter are those of the variable by the determinant of the Cartan
matrix. -/
theorem val_zpow_q (n : ℤ) :
    ((S.q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (C.index * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, stData_q_eq_T, mul_add, mul_one, LaurentPolynomial.T_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, mul_sub, mul_one, LaurentPolynomial.T_sub]
    congr 1
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [stData_q_eq_T, ← LaurentPolynomial.T_add]; simp)

/-- The graded dimension of `k[y]/(y^m)` is `∑ q^(-2 d_i a)`, `a < m`, in the parameter of the
data. -/
theorem gram_oneRight_eq_q (ls : Fin 1 → I → ℕ) (i : I) :
    gram C Q C.index.natAbs ls (StendhalTriple.oneRight ls i) (StendhalTriple.oneRight ls i) =
      ∑ a : Fin (ls 0 i),
        algebraMap ℤ[T;T⁻¹] QSeries
          ((S.q ^ (-(2 * (C.d i : ℤ) * (a : ℕ))) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
  rw [gram_oneRight]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [val_zpow_q, symmetrizer, Int.natAbs_of_nonneg (C.index_pos hC).le]
  congr 2
  ring

end Units

section Objects

variable {I : Type u} [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I}

omit [DecidableEq I] in
/-- A module in cohomological degree `0` and zero in the others is a complex of `C↑`. -/
theorem scaledComplexes_module (M : Mod C Q D ls ν) :
    scaledComplexes C Q D ls ν (CochainComplex.zeroDiff fun n : ℤ =>
      if n = 0 then M else GradedModuleCatB.fdZero k _) := by
  obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ M.obj M.property
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ n ∈ S, B ≤ n := S.bddBelow
  refine ⟨B - 1, 1, fun a j h => ?_⟩
  show (if a = 0 then M else GradedModuleCatB.fdZero k _).obj.deg j = ⊥
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl]
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    rw [← hS x]
    exact Finset.sum_eq_zero fun n hn => GradedModule.component_of_mem_ne M.obj.isInternal hx (by
      have := hB n hn
      omega)
  · rw [if_neg ha]
    rfl

/-- The object with a module in cohomological degree `0` of one block and zero in the other
blocks. -/
def moduleObject (M : Mod C Q D ls ν) : Cat C Q D ls :=
  Function.update
    (fun μ => (scaledQuasiIso C Q D ls μ).Q.obj
      ⟨_, scaledComplexes_module C Q D ls (GradedModuleCatB.fdZero k _)⟩) ν
    ((scaledQuasiIso C Q D ls ν).Q.obj ⟨_, scaledComplexes_module C Q D ls M⟩)

variable [NeZero D]

omit [DecidableEq I] in
/-- The Euler characteristic of a module in degree `0` is its graded dimension. -/
theorem eulerCoeff_module (M : Mod C Q D ls ν) (s : StendhalTriple ls ν) (j : ℤ) :
    eulerCoeff C Q D ls s
        ((scaledQuasiIso C Q D ls ν).Q.obj ⟨_, scaledComplexes_module C Q D ls M⟩) j =
      (Module.finrank k ((piece C Q D ls s j).obj M) : ℤ) := by
  rw [eulerCoeff_Q_obj, finsum_eq_single _ 0 fun a ha => ?_]
  · show ((0 : ℤ).negOnePow : ℤ) * (Module.finrank k ((piece C Q D ls s j).obj
      (if (0 : ℤ) = 0 then M else GradedModuleCatB.fdZero k _)) : ℤ) = _
    rw [if_pos rfl]
    simp
  · show (a.negOnePow : ℤ) * (Module.finrank k ((piece C Q D ls s j).obj
      (if a = 0 then M else GradedModuleCatB.fdZero k _)) : ℤ) = 0
    rw [if_neg ha]
    have := subsingleton_piece_of_deg s j (GradedModuleCatB.fdZero k _ : Mod C Q D ls ν) rfl
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- In its block the Euler characteristic of the object is the graded dimension of the module. -/
theorem eulerCoeff_moduleObject (M : Mod C Q D ls ν) (s : StendhalTriple ls ν) (j : ℤ) :
    eulerCoeff C Q D ls s (moduleObject C Q D ls M ν) j =
      QSeries.coeff (pieceSeries s M) j := by
  rw [moduleObject, Function.update_self, eulerCoeff_module, coeff_pieceSeries]

/-- In the other blocks it vanishes. -/
theorem eulerCoeff_moduleObject_of_ne (M : Mod C Q D ls ν) {μ : Multiset I} (h : μ ≠ ν)
    (s : StendhalTriple ls μ) (j : ℤ) :
    eulerCoeff C Q D ls s (moduleObject C Q D ls M μ) j = 0 := by
  rw [moduleObject, Function.update_of_ne h, eulerCoeff_module]
  have := subsingleton_piece_of_deg s j (GradedModuleCatB.fdZero k _ : Mod C Q D ls μ) rfl
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

end Objects

section Classes

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials C Q)] {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- A module whose graded dimensions are a series times those of the projective module of one triple
has that series times the vector of the triple as class. -/
theorem isClass_moduleObject (hD : (D : ℤ) = C.index) {ν : Multiset I}
    (M : Mod C Q D (labels C w r) ν)
    (t : StendhalTriple (labels C w r) ν) (f : QSeries)
    (hM : ∀ s, pieceSeries s M = f * gram C Q D (labels C w r) s t) :
    IsClass Q D col (moduleObject C Q D (labels C w r) M)
      (f ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) := by
  classical
  let a : ∀ μ : Multiset I, StendhalTriple (labels C w r) μ → QSeries := fun μ u =>
    if h : μ = ν then (if h ▸ u = t then f else 0) else 0
  refine (isClass_iff_of_eq_index hD).2 ⟨a, (Set.finite_singleton ν).subset fun μ ⟨u, hu⟩ =>
    by_contra fun h => hu (dif_neg h), fun μ s j => ?_, ?_⟩
  · by_cases hμ : μ = ν
    · subst hμ
      rw [eulerCoeff_moduleObject C Q D _ M s j, hM,
        finsum_eq_single _ t fun u hu => by simp [a, hu]]
      simp [a]
    · rw [eulerCoeff_moduleObject_of_ne C Q D _ M hμ s j,
        finsum_eq_zero_of_forall_eq_zero fun u => by simp [a, hμ]]
      exact HahnSeries.coeff_zero
  · rw [finsum_eq_single _ ν fun μ hμ => finsum_eq_zero_of_forall_eq_zero fun u => by
        simp only [a, dif_neg hμ]; exact TensorProduct.zero_tmul _ _,
      finsum_eq_single _ t fun u hu => by
        simp only [a, dif_pos, if_neg hu]; exact TensorProduct.zero_tmul _ _]
    simp only [a, dif_pos, if_pos]
    rfl

/-- The projective module `T^λ e(t)` has the vector of the triple as class. -/
theorem isClass_moduleObject_projObj (hD : (D : ℤ) = C.index) {ν : Multiset I}
    (t : StendhalTriple (labels C w r) ν) :
    IsClass Q D col (moduleObject C Q D (labels C w r) (projObj C Q D t))
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) :=
  isClass_moduleObject col Q D hD _ t 1 fun s => by rw [one_mul, pieceSeries_projObj]

end Classes

/-- The series `∑ (-1)^n q^(-c n / D)`, `n ≥ 0`, is inverse to `1 + q^(-c/D)`. -/
theorem exists_inverse_series {c : ℤ} (hc : 0 < c) :
    ∃ f : QSeries,
      (∀ n : ℕ, QSeries.coeff f (c * n) = (-1) ^ n) ∧
      (∀ j, (∀ n : ℕ, j ≠ c * n) → QSeries.coeff f j = 0) ∧
      f * (1 + QSeries.single c 1) = 1 := by
  classical
  let g : ℤ → ℤ := fun j => if 0 ≤ j ∧ c ∣ j then (-1) ^ (j / c).toNat else 0
  let f : LaurentSeries ℤ :=
    ⟨g, (BddBelow.isWF ⟨0, fun j hj => by_contra fun h =>
      Function.mem_support.1 hj (if_neg fun h' => h h'.1)⟩).isPWO⟩
  have hval : ∀ m : ℕ, g (c * m) = (-1) ^ m := fun m => by
    show (if _ then _ else _) = _
    rw [if_pos ⟨mul_nonneg hc.le (Int.natCast_nonneg m), dvd_mul_right c m⟩,
      Int.mul_ediv_cancel_left _ hc.ne', Int.toNat_natCast]
  have hzero : ∀ j, (∀ m : ℕ, j ≠ c * m) → g j = 0 := fun j hj => if_neg fun ⟨h0, e, he⟩ => by
    have he0 : 0 ≤ e := by nlinarith
    exact hj e.toNat (by rw [he, Int.toNat_of_nonneg he0])
  refine ⟨f, hval, hzero, qSeries_ext fun j => ?_⟩
  let e : LaurentSeries ℤ := HahnSeries.single c 1
  have hco : (f * (1 + e)).coeff j = g j + g (j - c) := by
    rw [mul_add, mul_one, HahnSeries.coeff_add, mul_comm f, HahnSeries.coeff_single_mul, one_mul]
  show (f * (1 + e)).coeff j = (1 : LaurentSeries ℤ).coeff j
  rw [hco, HahnSeries.coeff_one]
  by_cases h : ∃ m : ℕ, j = c * m
  · obtain ⟨m, rfl⟩ := h
    cases m with
    | zero =>
      rw [hval 0, hzero _ fun e he => by
        have := mul_nonneg hc.le (Int.natCast_nonneg e)
        simp only [Nat.cast_zero, mul_zero] at he
        omega]
      simp
    | succ m =>
      have hne : c * ((m + 1 : ℕ) : ℤ) ≠ 0 := mul_ne_zero hc.ne' (by omega)
      rw [hval (m + 1), show c * ((m + 1 : ℕ) : ℤ) - c = c * (m : ℤ) by push_cast; ring, hval m,
        if_neg hne]
      ring
  · push Not at h
    rw [hzero j h, hzero _ fun e he => h (e + 1) (by push_cast; linarith),
      if_neg fun e => h 0 (by simpa using e), add_zero]

section Trivial

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials C Q)] (r : Fin 1 → (I → ℕ) × Bool) (i : I)
  (hm : labels C w r 0 i = 2)

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The module on which `y` acts by zero is one dimension in degree `0` at the triple with the
black strand on the right. -/
theorem coeff_pieceSeries_trivialOne (j : ℤ) :
    QSeries.coeff (pieceSeries (StendhalTriple.oneRight (labels C w r) i)
      (trivialOne (form C D) (symmetrizer C D) Q (labels C w r) i hm : Mod C Q D _ _)) j =
      if j = 0 then 1 else 0 := by
  rw [coeff_pieceSeries]
  split_ifs with hj
  · subst hj
    let M : Mod C Q D (labels C w r) ({i} : Multiset I) :=
      trivialOne (form C D) (symmetrizer C D) Q (labels C w r) i hm
    let one : pieceSubspace C Q D (labels C w r) (StendhalTriple.oneRight (labels C w r) i) 0 M :=
      ⟨(1 : k), GradedModule.mem_concentratedAt_self (G := k) 0 1, by
        rw [idem_oneRight]; exact one_smul _ _⟩
    have h1 : Module.finrank k (pieceSubspace C Q D (labels C w r)
        (StendhalTriple.oneRight (labels C w r) i) 0 M) = 1 := by
      refine finrank_eq_one one (fun h => one_ne_zero (α := k) (congrArg Subtype.val h)) fun x => ?_
      refine ⟨(show k from x.1), Subtype.ext ?_⟩
      show TrivSqZeroExt.fst (dualRep Q (labels C w r) i hm
        (algebraMap k _ (show k from x.1))) * (1 : k) = _
      rw [AlgHom.commutes]
      exact mul_one _
    exact_mod_cast h1
  · have := subsingleton_piece_of_deg (StendhalTriple.oneRight (labels C w r) i) j
      (trivialOne (form C D) (symmetrizer C D) Q (labels C w r) i hm : Mod C Q D _ _)
      (trivialOne_deg_of_ne (form C D) (symmetrizer C D) Q _ i hm hj)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- Example. On `k[y]/(y²)` the module on which `y` acts by zero has the class
`∑ (-1)^n q^(-2 d_i n)` times the vector of the triple with the black strand on the right. -/
theorem isClass_moduleObject_trivialOne (hD : (D : ℤ) = C.index) :
    ∃ f : QSeries,
      (∀ n : ℕ, QSeries.coeff f (2 * symmetrizer C D i * n) = (-1) ^ n) ∧
      (∀ j, (∀ n : ℕ, j ≠ 2 * symmetrizer C D i * n) → QSeries.coeff f j = 0) ∧
      f * gram C Q D (labels C w r) (StendhalTriple.oneRight (labels C w r) i)
          (StendhalTriple.oneRight (labels C w r) i) = 1 ∧
      IsClass Q D col
        (moduleObject C Q D (labels C w r)
          (trivialOne (form C D) (symmetrizer C D) Q (labels C w r) i hm))
        (f ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r (StendhalTriple.oneRight (labels C w r) i) :
          Completion col r) := by
  classical
  obtain ⟨f, hval, hzero, hinv⟩ := exists_inverse_series (c := 2 * symmetrizer C D i)
    (mul_pos two_pos (mul_pos (Int.natCast_pos.2 (NeZero.pos D)) (by exact_mod_cast C.d_pos i)))
  have hgram : gram C Q D (labels C w r) (StendhalTriple.oneRight (labels C w r) i)
      (StendhalTriple.oneRight (labels C w r) i) =
        1 + QSeries.single (2 * symmetrizer C D i) 1 := by
    rw [gram_oneRight]
    refine (Fin.sum_univ_eq_sum_range (fun a : ℕ => algebraMap ℤ[T;T⁻¹] QSeries
      (LaurentPolynomial.T (-(2 * symmetrizer C D i * (a : ℤ))))) _).trans ?_
    rw [hm, Finset.sum_range_succ, Finset.sum_range_one]
    simp [algebraMap_T_eq_single]
  refine ⟨f, hval, hzero, hgram.symm ▸ hinv,
    isClass_moduleObject col Q D hD _ _ f fun s => qSeries_ext fun j => ?_⟩
  by_cases hs : s.kappa 0 = 0
  · rw [StendhalTriple.eq_oneRight hs, hgram, hinv, coeff_pieceSeries_trivialOne Q D r i hm]
    exact Eq.trans (by congr) (HahnSeries.coeff_one (Γ := ℤ) (R := ℤ)).symm
  · have h0 : idem Q (labels C w r) s = 0 :=
      idem_eq_zero_of_isViolated Q _ (StendhalTriple.isViolated_of_kappa_ne hs)
    have : Subsingleton ((piece C Q D (labels C w r) s j).obj
        (trivialOne (form C D) (symmetrizer C D) Q (labels C w r) i hm : Mod C Q D _ _)) := by
      refine ⟨fun x y => Subtype.ext (x.2.2.symm.trans (Eq.trans ?_ y.2.2))⟩
      rw [h0, zero_smul, zero_smul]
    rw [gram_eq_zero C Q _ _ s _ (Or.inl h0), mul_zero, coeff_pieceSeries,
      Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    exact HahnSeries.coeff_zero.symm

end Trivial

end ShortProofs.WebsterClass
