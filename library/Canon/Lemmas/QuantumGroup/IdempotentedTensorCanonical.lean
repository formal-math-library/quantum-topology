/-
Canonical pairs in the layers of the weight spaces of `f ⊗ f`.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedTensorLayer
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Lemmas.QuantumGroup.LusztigIntegralWords
import Canon.RootSystem.Basic

/-!
# Pairs of canonical basis elements and divided monomials in `f ⊗ f`

The layers of the filtration of a weight space of `f ⊗ f` are spanned by the tensors `b ⊗ b''` of
elements of the canonical basis of `f`, and homogeneous elements of `A_f` are integral
combinations of products of divided powers of their weight.

## Main definitions and results

* `QuantumGroup.LusztigFree.divMonomial`: a product of divided powers in the free algebra.
* `QuantumGroup.LusztigAlgebraB.mem_span_divMonomial`: homogeneous elements of `A_f`.
* `QuantumGroup.LusztigAlgebraB.exists_coordinate`: the coordinate at a canonical basis element.
* `QuantumGroup.Udot.TensorRep.pairSet`, `layerSpan_succ_le`: the canonical pairs of a layer.
-/

open scoped TensorProduct RatFunc
open Crystal (regularAtZero evalZero)

namespace QuantumGroup

/-- In finite type a weight determines the difference of the two exponents: the simple roots are
independent. -/
theorem CartanDatum.IsFiniteType.eq_of_linearCombination_eq {I : Type*} [Fintype I] {C : CartanDatum I}
    (hfin : C.IsFiniteType) {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
    (hα : ∀ i j, h i (α j) = C.cartan i j) {ν ν' : I →₀ ℕ}
    (hw : Finsupp.linearCombination ℕ α ν = Finsupp.linearCombination ℕ α ν') : ν = ν' := by
  classical
  let β : I → ℤ := fun i => (ν i : ℤ) - (ν' i : ℤ)
  have hβ : C.toWeight β = 0 := by
    funext j
    have h1 := congrArg (h j) hw
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), map_sum, map_sum]
      at h1
    simp only [map_nsmul, hα, nsmul_eq_mul] at h1
    simp only [CartanDatum.toWeight, Finset.sum_apply, Pi.smul_apply, CartanDatum.simpleRoot,
      smul_eq_mul, Pi.zero_apply, β, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h1
  have h0 : β = 0 := by
    by_contra hne
    have h1 := hfin β hne
    rw [CartanDatum.rootNorm, hβ] at h1
    simp [CartanDatum.form] at h1
  ext i
  have h1 := congrFun h0 i
  simp only [β, Pi.zero_apply, sub_eq_zero] at h1
  exact_mod_cast h1

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- The product `θ_{i₁}^(n₁) ⋯ θ_{i_r}^(n_r)` of divided powers in the free algebra. -/
noncomputable def divMonomial (w : List (I × ℕ)) : FreeAlgebra (RatFunc ℚ) I :=
  (w.map fun p => dividedPowerB (genericParameter ℚ ^ C.d p.1)
    (FreeAlgebra.ι (RatFunc ℚ) p.1) p.2).prod

/-- The weight of a sequence of divided powers. -/
noncomputable def divWeight (w : List (I × ℕ)) : I →₀ ℕ :=
  (w.map fun p => Finsupp.single p.1 p.2).sum

/-- An algebra homomorphism sends a product of divided powers to the product of the divided
powers of the images. -/
theorem map_divMonomial {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]
    (f : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] A) (w : List (I × ℕ)) :
    f (divMonomial C w) = (w.map fun p => dividedPowerB (genericParameter ℚ ^ C.d p.1)
      (f (FreeAlgebra.ι (RatFunc ℚ) p.1)) p.2).prod := by
  rw [divMonomial, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply, dividedPowerB, map_smul, map_pow]

/-- A product of divided powers is a combination of the monomials of its weight. -/
theorem divMonomial_mem_span (w : List (I × ℕ)) :
    divMonomial C w ∈ Submodule.span (RatFunc ℚ)
      {a | ∃ u : List I, weight u = divWeight w ∧ a = word u} := by
  induction w with
  | nil =>
    refine Submodule.subset_span ⟨[], ?_, ?_⟩
    · simp [weight_nil, divWeight]
    · simp [divMonomial, word_nil]
  | cons p w ih =>
    have e : divMonomial C (p :: w) =
        dividedPowerB (genericParameter ℚ ^ C.d p.1) (FreeAlgebra.ι (RatFunc ℚ) p.1) p.2 *
          divMonomial C w := by
      simp [divMonomial]
    rw [e, dividedPowerB, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    generalize divMonomial C w = x at ih
    induction ih using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      refine Submodule.subset_span ⟨List.replicate p.2 p.1 ++ u, ?_, ?_⟩
      · have hr : ∀ n, weight (List.replicate n p.1) = Finsupp.single p.1 n := by
          intro n
          induction n with
          | zero => rw [List.replicate_zero, weight_nil, Finsupp.single_zero]
          | succ n ihn => rw [List.replicate_succ, weight_cons, ihn, ← Finsupp.single_add,
              add_comm]
        rw [weight_append, hr, hu]
        simp [divWeight]
      · have hr : ∀ n (v : List I), word (List.replicate n p.1 ++ v) =
            FreeAlgebra.ι (RatFunc ℚ) p.1 ^ n * word v := by
          intro n v
          induction n with
          | zero => rw [List.replicate_zero, List.nil_append, pow_zero, one_mul]
          | succ n ihn => rw [List.replicate_succ, List.cons_append, word_cons, ihn, pow_succ',
              mul_assoc]
        rw [hr]
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

end LusztigFree

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The class of a product of divided powers is the product of the divided powers of the
generators. -/
theorem mk_divMonomial (w : List (I × ℕ)) :
    mk C (LusztigFree.divMonomial C w) =
      (w.map fun p => dividedPowerB (genericParameter ℚ ^ C.d p.1) (theta C p.1) p.2).prod := by
  rw [LusztigFree.map_divMonomial]
  simp only [mk_ι]

/-- A product of divided powers is homogeneous. -/
theorem mk_divMonomial_mem_weightSpace (w : List (I × ℕ)) :
    mk C (LusztigFree.divMonomial C w) ∈
      LusztigAlgebraB.weightSpace C (LusztigFree.divWeight w) := by
  have h := LusztigFree.divMonomial_mem_span C w
  generalize LusztigFree.divMonomial C w = x at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact hu ▸ mk_word_mem_weightSpace C u
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The bar involution fixes the products of divided powers. -/
theorem bar_mk_divMonomial (w : List (I × ℕ)) :
    bar C (mk C (LusztigFree.divMonomial C w)) = mk C (LusztigFree.divMonomial C w) := by
  rw [mk_divMonomial, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  exact bar_dividedPower_theta C p.1 p.2

/-- A homogeneous element of `A_f` is a combination over `ℤ[q, q⁻¹]` of the products of divided
powers of its weight. -/
theorem mem_span_divMonomial {ν : I →₀ ℕ} {x : LusztigAlgebraB C} (hx : x ∈ integralForm C)
    (hν : x ∈ LusztigAlgebraB.weightSpace C ν) :
    x ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      {y | ∃ w : List (I × ℕ), LusztigFree.divWeight w = ν ∧
        y = mk C (LusztigFree.divMonomial C w)} := by
  have hall : x ∈ Subalgebra.toSubmodule (integralForm C) := hx
  rw [integralForm_toSubmodule_eq_span] at hall
  obtain ⟨z, hz, hzν, hrest⟩ : ∃ z ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      {y | ∃ w : List (I × ℕ), LusztigFree.divWeight w = ν ∧
        y = mk C (LusztigFree.divMonomial C w)},
      z ∈ LusztigAlgebraB.weightSpace C ν ∧
        x - z ∈ ⨆ (μ) (_ : μ ≠ ν), LusztigAlgebraB.weightSpace C μ := by
    clear hν hx
    induction hall using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      dsimp only
      rw [← mk_divMonomial]
      by_cases hw : LusztigFree.divWeight w = ν
      · refine ⟨_, Submodule.subset_span ⟨w, hw, rfl⟩, hw ▸ mk_divMonomial_mem_weightSpace C w,
          ?_⟩
        rw [sub_self]
        exact zero_mem _
      · refine ⟨0, zero_mem _, zero_mem _, ?_⟩
        rw [sub_zero]
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hw
          (mk_divMonomial_mem_weightSpace C w))
    | zero => exact ⟨0, zero_mem _, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, h1, h2, h3⟩ := ha
      obtain ⟨zb, h1', h2', h3'⟩ := hb
      refine ⟨za + zb, add_mem h1 h1', add_mem h2 h2', ?_⟩
      rw [add_sub_add_comm]
      exact add_mem h3 h3'
    | smul r a _ ha =>
      obtain ⟨za, h1, h2, h3⟩ := ha
      refine ⟨r • za, Submodule.smul_mem _ r h1,
        Submodule.smul_mem _ ((r : RatFunc ℚ)) h2, ?_⟩
      rw [← smul_sub]
      exact Submodule.smul_mem _ ((r : RatFunc ℚ)) h3
  have h0 : x - z = 0 :=
    Submodule.disjoint_def.1 (iSupIndep_weightSpace C ν) _ (sub_mem hν hzν) hrest
  rwa [sub_eq_zero.1 h0]

/-- The members of the canonical basis of a given weight span the weight space. -/
theorem weightSpace_le_span_canonicalBasis (ν : I →₀ ℕ) :
    LusztigAlgebraB.weightSpace C ν ≤ Submodule.span (RatFunc ℚ)
      (canonicalBasis C ∩ LusztigAlgebraB.weightSpace C ν) := by
  intro x hx
  have hB := isCanonicalBasisUpToSign_canonicalBasis C
  have hall : x ∈ Submodule.span (RatFunc ℚ) (canonicalBasis C) := by
    refine LusztigAlgebraB.weightSpace_induction C
      (P := fun x => x ∈ Submodule.span (RatFunc ℚ) (canonicalBasis C)) (fun w _ => ?_)
      (zero_mem _) (fun _ _ => add_mem) (fun c _ h => Submodule.smul_mem _ c h) hx
    refine Submodule.span_le_restrictScalars (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) _ ?_
    rw [hB.2.1]
    exact mk_word_mem_integralForm C _ w
  obtain ⟨z, hz, hzν, hrest⟩ : ∃ z ∈ Submodule.span (RatFunc ℚ)
      (canonicalBasis C ∩ LusztigAlgebraB.weightSpace C ν),
      z ∈ LusztigAlgebraB.weightSpace C ν ∧
        x - z ∈ ⨆ (μ) (_ : μ ≠ ν), LusztigAlgebraB.weightSpace C μ := by
    clear hx
    induction hall using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨μ, hμ⟩ := (canonicalBasis_subset_signedBasis C hb).1
      by_cases hμν : μ = ν
      · subst hμν
        refine ⟨b, Submodule.subset_span ⟨hb, hμ⟩, hμ, ?_⟩
        rw [sub_self]
        exact zero_mem _
      · refine ⟨0, zero_mem _, zero_mem _, ?_⟩
        rw [sub_zero]
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hμν hμ)
    | zero => exact ⟨0, zero_mem _, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, h1, h2, h3⟩ := ha
      obtain ⟨zb, h1', h2', h3'⟩ := hb
      refine ⟨za + zb, add_mem h1 h1', add_mem h2 h2', ?_⟩
      rw [add_sub_add_comm]
      exact add_mem h3 h3'
    | smul r a _ ha =>
      obtain ⟨za, h1, h2, h3⟩ := ha
      refine ⟨r • za, Submodule.smul_mem _ r h1, Submodule.smul_mem _ r h2, ?_⟩
      rw [← smul_sub]
      exact Submodule.smul_mem _ r h3
  have h0 : x - z = 0 :=
    Submodule.disjoint_def.1 (iSupIndep_weightSpace C ν) _ (sub_mem hx hzν) hrest
  rwa [sub_eq_zero.1 h0]

/-- The coordinate at a member of the canonical basis: a linear form that is `1` there and `0` on
the other members and on the other weight spaces. -/
theorem exists_coordinate {b : LusztigAlgebraB C} (hb : b ∈ canonicalBasis C) {ν : I →₀ ℕ}
    (hν : b ∈ LusztigAlgebraB.weightSpace C ν) :
    ∃ φ : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ, φ b = 1 ∧
      (∀ b' ∈ canonicalBasis C, b' ≠ b → φ b' = 0) ∧
      ∀ μ, μ ≠ ν → ∀ x ∈ LusztigAlgebraB.weightSpace C μ, φ x = 0 := by
  classical
  have hli := (isCanonicalBasisUpToSign_canonicalBasis C).2.2.2.linearIndependent
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
    ((Finsupp.lapply (⟨b, hb⟩ : canonicalBasis C)).comp hli.repr)
  have key : ∀ b' : canonicalBasis C,
      φ (b' : LusztigAlgebraB C) = Finsupp.single b' (1 : RatFunc ℚ) ⟨b, hb⟩ := by
    intro b'
    have h1 := LinearMap.congr_fun hφ
      ⟨(b' : LusztigAlgebraB C), Submodule.subset_span (Set.mem_range_self b')⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.comp_apply,
      hli.repr_eq_single b' _ rfl] at h1
    exact h1
  have hz : ∀ b' ∈ canonicalBasis C, b' ≠ b → φ b' = 0 := fun b' hb' hne => by
    rw [key ⟨b', hb'⟩, Finsupp.single_apply, if_neg fun e => hne (congrArg Subtype.val e)]
  refine ⟨φ, by rw [key ⟨b, hb⟩, Finsupp.single_eq_same], hz, fun μ hμ x hx => ?_⟩
  have h1 := weightSpace_le_span_canonicalBasis C μ hx
  clear hx
  induction h1 using Submodule.span_induction with
  | mem y hy =>
    refine hz y hy.1 fun e => ?_
    subst e
    exact form_self_ne_zero_of_mem_canonicalBasis C hb
      (form_eq_zero_of_mem_weightSpace C hμ hy.2 hν)
  | zero => exact map_zero φ
  | add a c _ _ ha hc => rw [map_add, ha, hc, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

end LusztigAlgebraB

namespace Udot

namespace TensorRep

open LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)

/-- The tensors `b ⊗ b''` of two members of the canonical basis of weights `ν`, `ν'` with
`ζ + ν = μ + ν'` and `ν'` of degree `m`. -/
def pairSet (ζ μ : X) (m : ℕ) :
    Set (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  {t | ∃ (ν ν' : I →₀ ℕ) (b b' : LusztigAlgebraB C),
    b ∈ canonicalBasis C ∧ b' ∈ canonicalBasis C ∧
    b ∈ LusztigAlgebraB.weightSpace C ν ∧ b' ∈ LusztigAlgebraB.weightSpace C ν' ∧
    ν'.degree = m ∧
    ζ + Finsupp.linearCombination ℕ α ν = μ + Finsupp.linearCombination ℕ α ν' ∧
    t = b ⊗ₜ[RatFunc ℚ] b'}

/-- The pairs lie in the next step. -/
theorem pairSet_subset (ζ μ : X) (m : ℕ) : pairSet C α ζ μ m ⊆ layerSpan C α ζ μ (m + 1) := by
  rintro _ ⟨ν, ν', b, b', -, -, hb, hb', hd, hw, rfl⟩
  exact Submodule.subset_span ⟨ν, ν', b, b', hb, hb', hd.trans_lt m.lt_succ_self, hw, rfl⟩

/-- Each step is spanned by the one below and the canonical pairs of its layer. -/
theorem layerSpan_succ_le (ζ μ : X) (m : ℕ) :
    layerSpan C α ζ μ (m + 1) ≤
      layerSpan C α ζ μ m ⊔ Submodule.span (RatFunc ℚ) (pairSet C α ζ μ m) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ν, ν', a, b, ha, hb, hd, hw, rfl⟩
  rcases (Nat.lt_succ_iff.1 hd).lt_or_eq with hlt | heq
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨ν, ν', a, b, ha, hb, hlt, hw, rfl⟩)
  refine Submodule.mem_sup_right ?_
  have ha' := weightSpace_le_span_canonicalBasis C ν ha
  clear ha
  induction ha' using Submodule.span_induction with
  | mem a ha =>
    have hb' := weightSpace_le_span_canonicalBasis C ν' hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span ⟨ν, ν', a, b, ha.1, hb.1, ha.2, hb.2, heq, hw, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c hx
  | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
  | smul c x _ hx => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ c hx

/-- The pairs of a layer are orthogonal to the step below. -/
theorem tensorForm_pairSet_eq_zero (ζ μ : X) {m : ℕ}
    {x : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (hx : x ∈ pairSet C α ζ μ m)
    {d : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (hd : d ∈ layerSpan C α ζ μ m) :
    tensorForm C x d = 0 := by
  obtain ⟨ν, ν', b, b', -, -, -, hb', hdeg, -, rfl⟩ := hx
  unfold layerSpan at hd
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨ρ, ρ', a, a', -, ha', hlt, -, rfl⟩ := hd
    have hne : ν' ≠ ρ' := fun e => by
      subst e
      omega
    rw [tensorForm_tmul, form_eq_zero_of_mem_weightSpace C hne hb' ha', mul_zero]
  | zero => rw [map_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- The square length of a pair is regular at `0` with value `1`. -/
theorem tensorForm_pairSet_self (ζ μ : X) {m : ℕ}
    {x : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (hx : x ∈ pairSet C α ζ μ m) :
    tensorForm C x x ∈ regularAtZero ∧ evalZero (tensorForm C x x) = 1 := by
  classical
  obtain ⟨ν, ν', b, b', hb, hb', -, -, -, -, rfl⟩ := hx
  have hB := (isCanonicalBasisUpToSign_canonicalBasis C).2.2.2
  obtain ⟨r1, e1⟩ := hB.mem_regularAtZero_and_evalZero hb hb
  obtain ⟨r2, e2⟩ := hB.mem_regularAtZero_and_evalZero hb' hb'
  rw [if_pos rfl] at e1 e2
  rw [tensorForm_tmul]
  exact ⟨mul_mem r1 r2, by rw [Crystal.evalZero_mul r1 r2, e1, e2, one_mul]⟩

end TensorRep

end Udot

end QuantumGroup
