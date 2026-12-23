/-
Maps out of the integral form of the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.KLR.Gamma.BaseChange
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Maps out of the integral form `AU̇` of the idempotented quantum group

Let `K` be a category that is linear over `ℤ[T, T⁻¹]`, with an object `o lam` for every weight
`lam` and a morphism `D w : o lam ⟶ o mu` for every signed sequence with divided powers `w`
with `lam + wtDiv α w = mu`.  If the morphisms `D w` multiply by concatenation, satisfy the
defining relations of the idempotented quantum group `U̇` (the commutator relations between the
`E`s and the `F`s and the quantum Serre relations, the latter written with divided powers) and
`[a]_i! D [(ε, i, a)] = D [(ε, i, 1), …, (ε, i, 1)]`, and if the morphism groups of `K` between
the objects `o lam` have no torsion, then there are `ℤ[T, T⁻¹]`-linear maps `γ` from the weight
spaces `1_mu (AU̇) 1_lam` of the integral form to the morphisms `o lam ⟶ o mu` that send
`1_lam` to the identity, products to composites and `E_w 1_lam` to `D w`.

The proof makes the free algebra on the letters `E_i`, `F_i` over `ℚ(q)` act on the families
`(m μ)_μ` of elements of the base changes `ℚ(q) ⊗ (o lam ⟶ o μ)`: a letter acts by
post-composition with its morphism `D`.  The relations of `U̇` hold on the families concentrated
in one weight, so that `U̇ 1_lam` can be evaluated on the family `1 ⊗ 𝟙` concentrated in `lam`;
a product of divided powers `E_w 1_lam` is sent to `1 ⊗ D w`.  As `ℚ(q)` is the field of
fractions of `ℤ[T, T⁻¹]` and the morphism groups have no torsion, `x ↦ 1 ⊗ x` is injective, and
the values on `AU̇`, the span of the products of divided powers, pull back to `o lam ⟶ o mu`.

## Main results

* `QuantumGroup.UdotOver.qSerre_eq_smul_sum_divWordFree`: the quantum Serre element is `[n]!`
  times the alternating sum of the products of divided powers `E_i^(n-l) E_j E_i^(l)`.
* `QuantumGroup.AUdot.isFractionRing_ratFunc`: `ℚ(q)` is the field of fractions of `ℤ[T, T⁻¹]`.
* `QuantumGroup.AUdot.Lift.rep_apply_eq_zero_of_mem_relIdeal`: the relations of `U̇` hold in the
  representation on the families.
* `QuantumGroup.AUdot.induction_on`: the products of divided powers span `1_mu (AU̇) 1_lam`.
* `QuantumGroup.AUdot.exists_linearMap_of_divClass`: the maps `γ`.
-/

open CategoryTheory TensorProduct

namespace QuantumGroup

namespace UdotOver

variable {I : Type*} (C : CartanDatum I) (k : Type*) [Field k] (q : kˣ)

/-- The quantum Serre element in two letters of the same sign is the quantum factorial
`[n]!`, `n = 1 - a i j`, times the alternating sum of the products of divided powers
`E_i^(n-l) E_j E_i^(l)`, when the quantum factorials at `q_i` do not vanish. -/
theorem qSerre_eq_smul_sum_divWordFree (e : ℤˣ) (i j : I)
    (hfac : ∀ n, qFactorial (q ^ C.d i) n ≠ 0) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k (e, i)) (FreeAlgebra.ι k (e, j)) =
      qFactorial (q ^ C.d i) (C.serreExp i j) •
        ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) •
          divWordFree C k q [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] := by
  rw [qSerre, ← Fin.sum_univ_eq_sum_range
    (fun l => ((-1 : k) ^ l * qBinomial (q ^ C.d i) (C.serreExp i j) l) •
      (FreeAlgebra.ι k (e, i) ^ (C.serreExp i j - l) * FreeAlgebra.ι k (e, j) *
        FreeAlgebra.ι k (e, i) ^ l)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : (l : ℕ) ≤ C.serreExp i j := Nat.lt_succ_iff.mp l.2
  have h1 : divWordFree C k q [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] =
      dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) (C.serreExp i j - l) *
        FreeAlgebra.ι k (e, j) * dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) l := by
    simp [divWordFree, dividedPower_one, mul_assoc]
  rw [h1, ← qFactorial_smul_dividedPower (q ^ C.d i) (FreeAlgebra.ι k (e, i))
      (hfac (C.serreExp i j - l)),
    ← qFactorial_smul_dividedPower (q ^ C.d i) (FreeAlgebra.ι k (e, i)) (hfac l),
    ← qBinomial_mul_qFactorial (q ^ C.d i) hl, ← Int.cast_smul_eq_zsmul k]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  ring

end UdotOver

namespace AUdot

/-- The field `ℚ(q)` as an algebra over `ℤ[T, T⁻¹]`, with `T` acting as the indeterminate `q`. -/
noncomputable abbrev ratFuncAlgebra : Algebra (LaurentPolynomial ℤ) (RatFunc ℚ) :=
  (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate).toAlgebra

attribute [local instance] ratFuncAlgebra

/-- The structure map of `ℚ(q)` over `ℤ[T, T⁻¹]` is the evaluation `T ↦ q`. -/
theorem algebraMap_ratFunc (p : LaurentPolynomial ℤ) :
    algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) p =
      UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p :=
  rfl

/-- The field `ℚ(q)` is the field of fractions of `ℤ[T, T⁻¹]`, embedded by `T ↦ q`. -/
theorem isFractionRing_ratFunc : IsFractionRing (LaurentPolynomial ℤ) (RatFunc ℚ) := by
  have : FaithfulSMul (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr UdotOver.ratFunc_laurentEval_injective
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨x, y, hz⟩ := KLRAlgebra.exists_coe_laurentEquiv_div z
  refine ⟨x, y, ?_⟩
  have e : ∀ f : LaurentPolynomial ℤ, laurentAEval (R₀ := ℤ) (genericParameter ℚ) f =
      algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) f := by
    intro f
    change LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ f =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) _ f
    rw [RingHom.ext_int (algebraMap ℤ (RatFunc ℚ)) (Int.castRingHom (RatFunc ℚ))]
    rfl
  rw [hz, KLRAlgebra.coe_laurentEquiv, KLRAlgebra.coe_laurentEquiv, e, e]

/-- A module over `ℤ[T, T⁻¹]` without torsion embeds in its base change to `ℚ(q)`. -/
theorem tmul_injective {N : Type*} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]
    (htf : ∀ (p : LaurentPolynomial ℤ) (x : N), p • x = 0 → p = 0 ∨ x = 0) :
    Function.Injective (TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) N 1) := by
  have := isFractionRing_ratFunc
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (LaurentPolynomial ℤ))
    (TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) N 1)).mp hx
  exact (htf s x hs).resolve_left (nonZeroDivisors.ne_zero s.2)

/-- The quantum factorials at `q ^ d`, `d ≠ 0`, do not vanish in `ℚ(q)`. -/
theorem qFactorial_indeterminate_pow_ne_zero {d : ℕ} (hd : d ≠ 0) (a : ℕ) :
    qFactorial (Udot.indeterminate ^ d) a ≠ 0 :=
  qFactorial_ne_zero _ (pow_zpow_eq_one _ (fun n hn => ratFuncX_zpow_eq_one n hn) hd) a

namespace Lift

section PostComp

variable {K : Type*} [Category K] [Preadditive K] [Linear (LaurentPolynomial ℤ) K]

/-- The base change to `ℚ(q)` of post-composition with a morphism `g : B ⟶ B'` of a category
that is linear over `ℤ[T, T⁻¹]`, on the morphisms out of `A`; it is linear in `g`. -/
noncomputable def postComp (A : K) {B B' : K} :
    (B ⟶ B') →ₗ[LaurentPolynomial ℤ]
      (RatFunc ℚ ⊗[LaurentPolynomial ℤ] (A ⟶ B)) →ₗ[RatFunc ℚ]
        RatFunc ℚ ⊗[LaurentPolynomial ℤ] (A ⟶ B') :=
  (LinearMap.baseChangeHom (LaurentPolynomial ℤ) (RatFunc ℚ) (A ⟶ B) (A ⟶ B')).comp
    (Linear.comp (S := LaurentPolynomial ℤ) A B B').flip

/-- On a tensor `c ⊗ x` the base change of post-composition with `g` is `c ⊗ (x ≫ g)`. -/
theorem postComp_tmul (A : K) {B B' : K} (g : B ⟶ B') (c : RatFunc ℚ) (x : A ⟶ B) :
    postComp A g (c ⊗ₜ x) = c ⊗ₜ (x ≫ g) :=
  rfl

/-- The base change of post-composition with an identity is the identity. -/
theorem postComp_id (A B : K) (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (A ⟶ B)) :
    postComp A (𝟙 B) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | tmul c x => rw [postComp_tmul, Category.comp_id]
  | add a b ha hb => rw [map_add, ha, hb]

/-- The base change of post-composition with a composite `g ≫ g'` is that with `g` followed by that
with `g'`. -/
theorem postComp_comp (A : K) {B B' B'' : K} (g : B ⟶ B') (g' : B' ⟶ B'')
    (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (A ⟶ B)) :
    postComp A (g ≫ g') z = postComp A g' (postComp A g z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul c x => rw [postComp_tmul, postComp_tmul, postComp_tmul, Category.assoc]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]

/-- The base change of post-composition with `p • g`, for a Laurent polynomial `p`, is the value of
`p` in `ℚ(q)` times the base change of post-composition with `g`. -/
theorem postComp_smul (A : K) {B B' : K} (p : LaurentPolynomial ℤ) (g : B ⟶ B')
    (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (A ⟶ B)) :
    postComp A (p • g) z =
      UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p • postComp A g z := by
  rw [map_smul, LinearMap.smul_apply, ← algebraMap_ratFunc, algebraMap_smul]

end PostComp

section Single

variable {X : Type*} [DecidableEq X] {K : Type*} [Category K] [Preadditive K]
  [Linear (LaurentPolynomial ℤ) K] (o : X → K) (lam : X)

/-- The family, indexed by the weights `μ`, of elements of the base changes to `ℚ(q)` of the
morphisms `o lam ⟶ o μ` that is concentrated in the weight `ν`, with a given component there. -/
noncomputable def single (ν : X) :
    (RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o ν)) →ₗ[RatFunc ℚ]
      ∀ μ : X, RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ) :=
  LinearMap.single (RatFunc ℚ) (fun μ : X => RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)) ν

/-- The component at `ν` of the family concentrated in the weight `ν` is the given component. -/
theorem single_apply_same (ν : X) (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o ν)) :
    single o lam ν z ν = z :=
  Pi.single_eq_same (M := fun μ : X => RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)) ν z

/-- The component at a weight `μ ≠ ν` of a family concentrated in the weight `ν` is zero. -/
theorem single_apply_of_ne {ν μ : X} (hne : μ ≠ ν)
    (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o ν)) : single o lam ν z μ = 0 :=
  Pi.single_eq_of_ne (M := fun μ : X => RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)) hne z

/-- The subspace of the families concentrated in the weight `μ₀`. -/
noncomputable def wtSub (μ₀ : X) :
    Submodule (RatFunc ℚ) (∀ μ : X, RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)) :=
  LinearMap.range (single o lam μ₀)

end Single

section Rep

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)
  {K : Type*} [Category K] [Preadditive K] [Linear (LaurentPolynomial ℤ) K] (o : X → K)
  (D : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + Udot.wtDiv α w = mu → (o lam ⟶ o mu))
  (lam : X)

/-- The operator of the letter `s = (ε, i)` on the families, indexed by the weights `μ`, of
elements of the base changes to `ℚ(q)` of the morphisms `o lam ⟶ o μ`: the component at `μ` of
the image is the component at `μ - ε α_i` followed by the morphism `D [(ε, i, 1)]`. -/
noncomputable def letterOp (s : ℤˣ × I) :
    Module.End (RatFunc ℚ) (∀ μ : X, RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)) :=
  LinearMap.pi fun μ =>
    (postComp (o lam) (D [(s.1, s.2, 1)] (μ - Udot.wtDiv α [(s.1, s.2, 1)]) μ
      (sub_add_cancel _ _))).comp (LinearMap.proj (μ - Udot.wtDiv α [(s.1, s.2, 1)]))

/-- The component at `μ` of the image of a family under the operator of the letter `(ε, i)` is the
component at `ν` followed by the morphism `D [(ε, i, 1)] : o ν ⟶ o μ`, where `ν + ε α_i = μ`. -/
theorem letterOp_apply (s : ℤˣ × I)
    (m : ∀ μ : X, RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)) (ν μ : X)
    (hμ : ν + Udot.wtDiv α [(s.1, s.2, 1)] = μ) :
    letterOp α o D lam s m μ = postComp (o lam) (D [(s.1, s.2, 1)] ν μ hμ) (m ν) := by
  have key : ∀ (ν' : X) (hν' : ν' + Udot.wtDiv α [(s.1, s.2, 1)] = μ), ν' = ν →
      postComp (o lam) (D [(s.1, s.2, 1)] ν' μ hν') (m ν') =
        postComp (o lam) (D [(s.1, s.2, 1)] ν μ hμ) (m ν) := by
    rintro ν' hν' rfl
    rfl
  exact key _ (sub_add_cancel _ _) (by rw [← hμ, add_sub_cancel_right])

/-- The representation of the free algebra on the letters `E_i`, `F_i` over `ℚ(q)` in which
the letters act by the operators `letterOp`. -/
noncomputable def rep : FreeAlgebra (RatFunc ℚ) (ℤˣ × I) →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (∀ μ : X, RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)) :=
  FreeAlgebra.lift (RatFunc ℚ) (letterOp α o D lam)

/-- In the representation a letter acts by its operator. -/
theorem rep_ι (s : ℤˣ × I) :
    rep α o D lam (FreeAlgebra.ι (RatFunc ℚ) s) = letterOp α o D lam s :=
  FreeAlgebra.lift_ι_apply _ _

variable [DecidableEq X]

/-- A letter sends a family concentrated in the weight `ν` to a family concentrated in the
weight `ν ± α_i`. -/
theorem letterOp_single (s : ℤˣ × I) (ν μ : X) (hμ : ν + Udot.wtDiv α [(s.1, s.2, 1)] = μ)
    (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o ν)) :
    letterOp α o D lam s (single o lam ν z) =
      single o lam μ (postComp (o lam) (D [(s.1, s.2, 1)] ν μ hμ) z) := by
  funext μ'
  by_cases h' : μ' = μ
  · subst h'
    rw [single_apply_same, letterOp_apply α o D lam s _ ν μ' hμ, single_apply_same]
  · have hne : μ' - Udot.wtDiv α [(s.1, s.2, 1)] ≠ ν := by
      intro h''
      apply h'
      rw [← hμ, ← h'', sub_add_cancel]
    rw [single_apply_of_ne o lam h', letterOp_apply α o D lam s _ _ μ' (sub_add_cancel _ _),
      single_apply_of_ne o lam hne, map_zero]

variable (hnil : ∀ (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
      D [] lam lam hw = 𝟙 (o lam))
  (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + Udot.wtDiv α v = mu)
      (hu : mu + Udot.wtDiv α u = nu) (huv : lam + Udot.wtDiv α (u ++ v) = nu),
      D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
  (hdiv : ∀ (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
      (hw : lam + Udot.wtDiv α [(e, i, a)] = mu)
      (hw' : lam + Udot.wtDiv α (List.replicate a (e, i, 1)) = mu),
      qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) a •
        D [(e, i, a)] lam mu hw = D (List.replicate a (e, i, 1)) lam mu hw')
  (hEF : ∀ (i : I) (lam : X)
      (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
      (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam),
      D [(1, i, 1), (-1, i, 1)] lam lam hw - D [(-1, i, 1), (1, i, 1)] lam lam hw' =
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • 𝟙 (o lam))
  (hEF' : ∀ (i j : I), i ≠ j → ∀ (lam mu : X)
      (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = mu)
      (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu),
      D [(1, i, 1), (-1, j, 1)] lam mu hw = D [(-1, j, 1), (1, i, 1)] lam mu hw')
  (hSerre : ∀ (e : ℤˣ) (i j : I), i ≠ j → ∀ (lam mu : X)
      (hw : ∀ l : Fin (C.serreExp i j + 1),
        lam + Udot.wtDiv α [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu),
      ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) •
        D [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0)

include hnil happ in
/-- A word acts on a family concentrated in one weight through the morphism `D` of the
sequence of its letters, each with exponent `1`. -/
theorem rep_word_single (u : List (ℤˣ × I)) (ν μ : X)
    (hμ : ν + Udot.wtDiv α (u.map fun s => (s.1, s.2, 1)) = μ)
    (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o ν)) :
    rep α o D lam (UdotOver.word (RatFunc ℚ) u) (single o lam ν z) =
      single o lam μ (postComp (o lam) (D (u.map fun s => (s.1, s.2, 1)) ν μ hμ) z) := by
  induction u generalizing μ with
  | nil =>
    obtain rfl : ν = μ := by simpa [Udot.wtDiv] using hμ
    rw [UdotOver.word_nil, map_one, Module.End.one_apply]
    change _ = single o lam ν (postComp (o lam) (D [] ν ν hμ) z)
    rw [hnil ν hμ, postComp_id]
  | cons s u ih =>
    have h2 : (ν + Udot.wtDiv α (u.map fun s => (s.1, s.2, 1))) +
        Udot.wtDiv α [(s.1, s.2, 1)] = μ := by
      rw [← hμ]
      have := UdotOver.wtDiv_append α [(s.1, s.2, 1)] (u.map fun s => (s.1, s.2, 1))
      rw [add_assoc, add_comm (Udot.wtDiv α _) (Udot.wtDiv α [_]), ← this]
      rfl
    have hw : UdotOver.word (RatFunc ℚ) (s :: u) =
        FreeAlgebra.ι (RatFunc ℚ) s * UdotOver.word (RatFunc ℚ) u := by
      simp [UdotOver.word]
    rw [hw, map_mul, Module.End.mul_apply, ih _ rfl, rep_ι, letterOp_single α o D lam s _ μ h2,
      ← postComp_comp,
      ← happ [(s.1, s.2, 1)] (u.map fun s : ℤˣ × I => ((s.1, s.2, 1) : ℤˣ × I × ℕ)) ν _ μ
        rfl h2 hμ]
    rfl

include hnil happ hdiv in
/-- A divided power of a letter acts on a family concentrated in one weight through the
morphism `D` of the sequence with that one divided power. -/
theorem rep_dividedPower_single (e : ℤˣ) (i : I) (a : ℕ) (ν μ : X)
    (hμ : ν + Udot.wtDiv α [(e, i, a)] = μ)
    (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o ν)) :
    rep α o D lam (dividedPowerB (Udot.indeterminate ^ C.d i)
        (FreeAlgebra.ι (RatFunc ℚ) (e, i)) a) (single o lam ν z) =
      single o lam μ (postComp (o lam) (D [(e, i, a)] ν μ hμ) z) := by
  have hμ' : ν + Udot.wtDiv α (List.replicate a (e, i, 1)) = μ := by
    rw [UdotOver.wtDiv_replicate, hμ]
  have hmap : (List.replicate a (e, i)).map (fun s : ℤˣ × I => ((s.1, s.2, 1) : ℤˣ × I × ℕ)) =
      List.replicate a (e, i, 1) := List.map_replicate
  have hw := rep_word_single α o D lam hnil happ (List.replicate a (e, i)) ν μ
    (by rw [hmap]; exact hμ') z
  have hword : UdotOver.word (RatFunc ℚ) (List.replicate a (e, i)) =
      FreeAlgebra.ι (RatFunc ℚ) (e, i) ^ a := by
    simp [UdotOver.word]
  have key : ∀ (w : List (ℤˣ × I × ℕ)) (_ : w = List.replicate a (e, i, 1))
      (hw : ν + Udot.wtDiv α w = μ), D w ν μ hw = D (List.replicate a (e, i, 1)) ν μ hμ' := by
    rintro w rfl hw
    rfl
  rw [dividedPowerB, map_smul, LinearMap.smul_apply, ← hword, hw, key _ hmap,
    ← hdiv e i a ν μ hμ hμ', postComp_smul, UdotOver.laurentEval_qFactorial, map_smul,
    smul_smul, Ring.inverse_eq_inv',
    inv_mul_cancel₀ (qFactorial_indeterminate_pow_ne_zero (C.d_pos i).ne' a), one_smul]

include hnil happ hdiv in
/-- A product of divided powers acts on a family concentrated in one weight through the
morphism `D` of its sequence. -/
theorem rep_divWordFree_single (w : List (ℤˣ × I × ℕ)) (ν μ : X)
    (hμ : ν + Udot.wtDiv α w = μ) (z : RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o ν)) :
    rep α o D lam (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w) (single o lam ν z) =
      single o lam μ (postComp (o lam) (D w ν μ hμ) z) := by
  induction w generalizing μ with
  | nil =>
    obtain rfl : ν = μ := by simpa [Udot.wtDiv] using hμ
    have h1 : UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate [] = 1 := by
      simp [UdotOver.divWordFree]
    rw [h1, map_one, Module.End.one_apply, hnil ν hμ, postComp_id]
  | cons s w ih =>
    have h2 : (ν + Udot.wtDiv α w) + Udot.wtDiv α [s] = μ := by
      rw [← hμ]
      have := UdotOver.wtDiv_append α [s] w
      rw [add_assoc, add_comm (Udot.wtDiv α w) (Udot.wtDiv α [s]), ← this]
      rfl
    have h1 : UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate (s :: w) =
        dividedPowerB (Udot.indeterminate ^ C.d s.2.1)
          (FreeAlgebra.ι (RatFunc ℚ) (s.1, s.2.1)) s.2.2 *
            UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w := by
      simp [UdotOver.divWordFree]
    rw [h1, map_mul, Module.End.mul_apply, ih _ rfl,
      rep_dividedPower_single C α o D lam hnil happ hdiv s.1 s.2.1 s.2.2 _ μ h2,
      ← postComp_comp, ← happ [s] w ν _ μ rfl h2 hμ]
    rfl

include hnil happ hdiv hEF hEF' hSerre in
/-- The relations of `U̇ 1_ν` kill the families concentrated in the weight `ν`, when the
morphisms `D` satisfy the relations of the idempotented quantum group. -/
theorem rep_apply_eq_zero_of_mem_relIdeal (hα : ∀ i j, h i (α j) = C.cartan i j)
    {ν : X} {m : ∀ μ : X, RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o μ)}
    (hm : m ∈ wtSub o lam ν) {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)}
    (ha : a ∈ UdotOver.relIdeal C α h (RatFunc ℚ) Udot.indeterminate ν) :
    rep α o D lam a m = 0 := by
  refine UdotOver.rep_apply_eq_zero_of_mem_relIdeal (rep α o D lam) (wtSub o lam) hα
    ?_ ?_ ?_ ?_ hm ha
  · rintro s μ _ ⟨z, rfl⟩
    have hμ : μ + Udot.wtDiv α [(s.1, s.2, 1)] = μ + ((s.1 : ℤˣ) : ℤ) • α s.2 := by
      simp [Udot.wtDiv]
    rw [rep_ι, letterOp_single α o D lam s μ _ hμ]
    exact ⟨_, rfl⟩
  · rintro i μ _ ⟨z, rfl⟩
    have hw : μ + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = μ := by
      simp [Udot.wtDiv]
    have hw' : μ + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = μ := by
      simp [Udot.wtDiv]
    have e1 := rep_word_single α o D lam hnil happ [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] μ μ hw z
    have e2 := rep_word_single α o D lam hnil happ [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] μ μ hw' z
    have w1 : UdotOver.word (RatFunc ℚ) [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] =
        FreeAlgebra.ι (RatFunc ℚ) (1, i) * FreeAlgebra.ι (RatFunc ℚ) (-1, i) := by
      simp [UdotOver.word]
    have w2 : UdotOver.word (RatFunc ℚ) [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] =
        FreeAlgebra.ι (RatFunc ℚ) (-1, i) * FreeAlgebra.ι (RatFunc ℚ) (1, i) := by
      simp [UdotOver.word]
    rw [map_sub, LinearMap.sub_apply, ← w1, ← w2, e1, e2, ← map_sub, ← LinearMap.sub_apply,
      ← map_sub]
    change single o lam μ (postComp (o lam)
      (D [(1, i, 1), (-1, i, 1)] μ μ hw - D [(-1, i, 1), (1, i, 1)] μ μ hw') z) = _
    rw [hEF i μ hw hw', postComp_smul, postComp_id, UdotOver.laurentEval_qInt, map_smul]
  · rintro i j hij μ _ ⟨z, rfl⟩
    have hw' : μ + Udot.wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] =
        μ + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] := by
      simp only [Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      abel
    have e1 := rep_word_single α o D lam hnil happ [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] μ _ rfl z
    have e2 := rep_word_single α o D lam hnil happ [((-1 : ℤˣ), j), ((1 : ℤˣ), i)] μ _ hw' z
    have w1 : UdotOver.word (RatFunc ℚ) [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] =
        FreeAlgebra.ι (RatFunc ℚ) (1, i) * FreeAlgebra.ι (RatFunc ℚ) (-1, j) := by
      simp [UdotOver.word]
    have w2 : UdotOver.word (RatFunc ℚ) [((-1 : ℤˣ), j), ((1 : ℤˣ), i)] =
        FreeAlgebra.ι (RatFunc ℚ) (-1, j) * FreeAlgebra.ι (RatFunc ℚ) (1, i) := by
      simp [UdotOver.word]
    rw [map_sub, LinearMap.sub_apply, ← w1, ← w2, e1, e2, sub_eq_zero]
    exact congrArg (fun g => single o lam _ (postComp (o lam) g z))
      (hEF' i j hij μ _ rfl hw')
  · rintro e i j hij μ _ ⟨z, rfl⟩
    have hw : ∀ l : Fin (C.serreExp i j + 1),
        μ + Udot.wtDiv α [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] =
          μ + (((C.serreExp i j : ℕ) : ℤ) * ((e : ℤˣ) : ℤ)) • α i + ((e : ℤˣ) : ℤ) • α j := by
      intro l
      have hl : ((C.serreExp i j - (l : ℕ) : ℕ) : ℤ) = (C.serreExp i j : ℤ) - (l : ℕ) := by
        have := l.2
        omega
      simp only [Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.cast_one, one_mul, add_zero, hl]
      module
    have hterm : ∀ l : Fin (C.serreExp i j + 1),
        rep α o D lam ((-1 : ℤ) ^ (l : ℕ) • UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate
          [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))]) (single o lam μ z) =
        single o lam _ (postComp (o lam) ((-1 : ℤ) ^ (l : ℕ) •
          D [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] μ _ (hw l)) z) := by
      intro l
      rw [map_zsmul, LinearMap.smul_apply,
        rep_divWordFree_single C α o D lam hnil happ hdiv _ μ _ (hw l), map_zsmul,
        LinearMap.smul_apply, map_zsmul]
    rw [UdotOver.qSerre_eq_smul_sum_divWordFree C (RatFunc ℚ) Udot.indeterminate e i j
        (qFactorial_indeterminate_pow_ne_zero (C.d_pos i).ne'),
      map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
      Finset.sum_congr rfl (fun l _ => hterm l), ← map_sum, ← LinearMap.sum_apply, ← map_sum,
      hSerre e i j hij μ _ hw, map_zero, LinearMap.zero_apply, map_zero, smul_zero]

end Rep

end Lift

section Gamma

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The weight space `1_mu (AU̇) 1_lam` of the integral form is spanned over `ℤ[T, T⁻¹]` by the
products of divided powers `E_w 1_lam`: a property of its elements that holds for these, for
zero, for sums and for multiples holds for all of them. -/
theorem induction_on {lam mu : X} {P : Hom C α h lam mu → Prop} (x : Hom C α h lam mu)
    (divWord : ∀ (w : List (ℤˣ × I × ℕ)) (hw : lam + Udot.wtDiv α w = mu),
      P (divWord C α h w lam mu hw))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : LaurentPolynomial ℤ) (x), P x → P (c • x)) : P x := by
  obtain ⟨y, hy⟩ := x
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    exact divWord w hw
  | zero => exact zero
  | add a b ha hb iha ihb => exact add ⟨a, ha⟩ ⟨b, hb⟩ iha ihb
  | smul c a ha iha => exact smul c ⟨a, ha⟩ iha

/-- **Maps out of the integral form of the idempotented quantum group.**  Let `K` be a category
that is linear over `ℤ[T, T⁻¹]`, with objects `o lam` for the weights `lam`, whose morphism
groups `o lam ⟶ o mu` have no torsion, and let `D w : o lam ⟶ o mu` be morphisms, for the signed
sequences with divided powers `w` with `lam + wtDiv α w = mu`, such that: `D []` is the
identity; `D (u ++ v)` is `D v` followed by `D u`; `[a]_i! D [(ε, i, a)]` is the `D` of `a`
letters `(ε, i, 1)`; `D [E_i, F_i] - D [F_i, E_i] = [⟨h_i, lam⟩]_i` and
`D [E_i, F_j] = D [F_j, E_i]` for `i ≠ j`; and the Serre relations
`∑_l (-1)^l D [(ε, i, n - l), (ε, j, 1), (ε, i, l)] = 0`, `n = 1 - a i j`, hold.  Then there are
`ℤ[T, T⁻¹]`-linear maps `γ` from the weight spaces `1_mu (AU̇) 1_lam` to the morphisms
`o lam ⟶ o mu` that send `1_lam` to the identity, products to composites and the products of
divided powers `E_w 1_lam` to `D w`. -/
theorem exists_linearMap_of_divClass (hα : ∀ i j, h i (α j) = C.cartan i j)
    {K : Type*} [Category K] [Preadditive K] [Linear (LaurentPolynomial ℤ) K] (o : X → K)
    (htf : ∀ (lam mu : X) (p : LaurentPolynomial ℤ) (x : o lam ⟶ o mu),
      p • x = 0 → p = 0 ∨ x = 0)
    (D : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + Udot.wtDiv α w = mu → (o lam ⟶ o mu))
    (hnil : ∀ (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
      D [] lam lam hw = 𝟙 (o lam))
    (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + Udot.wtDiv α v = mu)
      (hu : mu + Udot.wtDiv α u = nu) (huv : lam + Udot.wtDiv α (u ++ v) = nu),
      D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
    (hdiv : ∀ (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
      (hw : lam + Udot.wtDiv α [(e, i, a)] = mu)
      (hw' : lam + Udot.wtDiv α (List.replicate a (e, i, 1)) = mu),
      qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) a •
        D [(e, i, a)] lam mu hw = D (List.replicate a (e, i, 1)) lam mu hw')
    (hEF : ∀ (i : I) (lam : X)
      (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
      (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam),
      D [(1, i, 1), (-1, i, 1)] lam lam hw - D [(-1, i, 1), (1, i, 1)] lam lam hw' =
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • 𝟙 (o lam))
    (hEF' : ∀ (i j : I), i ≠ j → ∀ (lam mu : X)
      (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = mu)
      (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu),
      D [(1, i, 1), (-1, j, 1)] lam mu hw = D [(-1, j, 1), (1, i, 1)] lam mu hw')
    (hSerre : ∀ (e : ℤˣ) (i j : I), i ≠ j → ∀ (lam mu : X)
      (hw : ∀ l : Fin (C.serreExp i j + 1),
        lam + Udot.wtDiv α [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu),
      ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) •
        D [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0) :
    ∃ γ : ∀ lam mu : X, Hom C α h lam mu →ₗ[LaurentPolynomial ℤ] (o lam ⟶ o mu),
      (∀ lam : X, γ lam lam (one C α h lam) = 𝟙 (o lam)) ∧
      (∀ (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu),
        γ lam nu (comp C α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
        γ lam mu (divWord C α h w lam mu hw) = D w lam mu hw := by
  classical
  have hrel : ∀ (lam : X) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)),
      a ∈ UdotOver.relIdeal C α h (RatFunc ℚ) Udot.indeterminate lam →
        Lift.rep α o D lam a (Lift.single o lam lam (1 ⊗ₜ 𝟙 (o lam))) = 0 := fun lam a ha =>
    Lift.rep_apply_eq_zero_of_mem_relIdeal C α h o D lam hnil happ hdiv hEF hEF' hSerre hα
      ⟨_, rfl⟩ ha
  -- the evaluation of `1_mu U̇ 1_lam` on the family `1 ⊗ 𝟙`, followed by the component at `mu`
  let T : ∀ lam mu : X, UdotOver.Hom C α h (RatFunc ℚ) Udot.indeterminate lam mu →ₗ[RatFunc ℚ]
      RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o mu) := fun lam mu =>
    (LinearMap.proj mu).comp ((UdotOver.evalFrom (Lift.rep α o D lam) lam _ (hrel lam)).comp
      (UdotOver.valₗ C α h (RatFunc ℚ) Udot.indeterminate lam mu))
  have hT : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
      T lam mu (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu hw) =
        1 ⊗ₜ D w lam mu hw := by
    intro w lam mu hw
    change (UdotOver.evalFrom (Lift.rep α o D lam) lam _ (hrel lam)
      (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
        (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w))) mu = _
    rw [UdotOver.evalFrom_mkFrom,
      Lift.rep_divWordFree_single C α o D lam hnil happ hdiv w lam mu hw,
      Lift.single_apply_same, Lift.postComp_tmul, Category.id_comp]
  let Γ : ∀ lam mu : X, Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o mu) := fun lam mu =>
    { toFun := fun x => T lam mu x.1
      map_add' := fun x y => map_add (T lam mu) x.1 y.1
      map_smul' := fun c x => by
        change T lam mu (c • x.1) = c • T lam mu x.1
        rw [UdotOver.laurent_smul_def, map_smul, ← algebraMap_ratFunc, algebraMap_smul] }
  have hΓ : ∀ (lam mu : X) (x : Hom C α h lam mu), Γ lam mu x ∈
      LinearMap.range (TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) (o lam ⟶ o mu) 1) := by
    intro lam mu x
    induction x using induction_on with
    | divWord w hw => exact ⟨D w lam mu hw, (hT w lam mu hw).symm⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hinj : ∀ lam mu : X, Function.Injective
      (TensorProduct.mk (LaurentPolynomial ℤ) (RatFunc ℚ) (o lam ⟶ o mu) 1) :=
    fun lam mu => tmul_injective (htf lam mu)
  let γ : ∀ lam mu : X, Hom C α h lam mu →ₗ[LaurentPolynomial ℤ] (o lam ⟶ o mu) := fun lam mu =>
    ((LinearEquiv.ofInjective _ (hinj lam mu)).symm : _ →ₗ[LaurentPolynomial ℤ] _).comp
      ((Γ lam mu).codRestrict _ (hΓ lam mu))
  have hγ : ∀ (lam mu : X) (x : Hom C α h lam mu),
      (1 : RatFunc ℚ) ⊗ₜ[LaurentPolynomial ℤ] γ lam mu x = Γ lam mu x := fun lam mu x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ (hinj lam mu)).apply_symm_apply
      ((Γ lam mu).codRestrict _ (hΓ lam mu) x))
  have hγdiv : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
      γ lam mu (divWord C α h w lam mu hw) = D w lam mu hw := by
    intro w lam mu hw
    apply hinj lam mu
    exact (hγ lam mu _).trans (hT w lam mu hw)
  refine ⟨γ, fun lam => ?_, fun lam mu nu x y => ?_, hγdiv⟩
  · have hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam := by simp [Udot.wtDiv]
    rw [← hnil lam hw, ← hγdiv [] lam lam hw]
    exact congrArg _ (AUdotOver.divWord_nil_eq_one C α h _ _ lam hw).symm
  · induction x using induction_on with
    | divWord u hu =>
      induction y using induction_on with
      | divWord v hv =>
        have huv : lam + Udot.wtDiv α (u ++ v) = nu := by
          rw [UdotOver.wtDiv_append, ← hu, ← hv]
          abel
        have hc : comp C α h lam mu nu (divWord C α h u mu nu hu) (divWord C α h v lam mu hv) =
            divWord C α h (u ++ v) lam nu huv :=
          AUdotOver.comp_divWord_eq C α h _ _ lam mu nu u v hu hv huv
        rw [hc, hγdiv, hγdiv, hγdiv, happ u v lam mu nu hv hu huv]
      | zero => rw [map_zero, map_zero, map_zero, Limits.zero_comp]
      | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy', Preadditive.add_comp]
      | smul c y hy => rw [map_smul, map_smul, map_smul, hy, Linear.smul_comp]
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, Limits.comp_zero]
    | add x x' hx hx' =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hx', Preadditive.comp_add]
    | smul c x hx =>
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, hx, Linear.comp_smul]

end Gamma

end AUdot

end QuantumGroup
