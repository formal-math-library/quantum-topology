import Canon.Lemmas.VonNeumann.ConjugateBimodule.Expectation
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The conjugate bimodule of an expectation

Let `X` be an `M`-`N`-bimodule with an expectation as in `IndexExpectation`.  The completion of
the formal sums of pairs of a bounded vector `ξ` of `X` and a vector `w` of `L²M`, for the inner
product `⟪w, E (ξ ∘ ζ⋆) w'⟫`, is an `N`-`M`-bimodule, conjugate-linear in `ξ`: an element `n` of
`N` sends the pair of `ξ` and `w` to that of `ξ ∘ n⋆` and `w`, and `M` acts on `w` from the right.
Each `ξ` gives a bounded vector of this bimodule.

## Main results

* `VonNeumannAlgebra.Bimodule.IndexExpectation.conjugate`: the bimodule.
* `VonNeumannAlgebra.Bimodule.IndexExpectation.conjVector`: its bounded vectors from those of `X`.
* `VonNeumannAlgebra.Bimodule.IndexExpectation.innerN_conjVector`: their inner products.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

namespace Bimodule

/-- The operation of `N` on bounded vectors by composition with `n⋆`. -/
def starAct {X : Bimodule M N} {T : StandardForm N} (n : N.toStarSubalgebra) :
    T.boundedVectors X →ₗ[ℂ] T.boundedVectors X where
  toFun ξ := ⟨ξ.1 ∘L T.rep (star n), mem_boundedVectors.2 fun y => by
    rw [ContinuousLinearMap.comp_assoc,
      show T.rep (star n) ∘L (T.right y).unop = (T.right y).unop ∘L T.rep (star n) from
        T.toBimodule.left_right_comm _ y,
      ← ContinuousLinearMap.comp_assoc, mem_boundedVectors.1 ξ.2 y,
      ContinuousLinearMap.comp_assoc]⟩
  map_add' ξ ζ := Subtype.ext (ContinuousLinearMap.add_comp ξ.1 ζ.1 _)
  map_smul' c ξ := Subtype.ext (ContinuousLinearMap.smul_comp c ξ.1 _)

/-- The underlying operator of `starAct`. -/
@[simp] theorem coe_starAct {X : Bimodule M N} {T : StandardForm N} (n : N.toStarSubalgebra)
    (ξ : T.boundedVectors X) : (starAct n ξ).1 = ξ.1 ∘L T.rep (star n) := rfl

namespace IndexExpectation

variable {X : Bimodule M N} (D : X.IndexExpectation) {T : StandardForm N}

/-- `pair` is additive in the second vector. -/
theorem pair_add_right (ξ ζ ζ' : T.boundedVectors X) :
    D.pair ξ (ζ + ζ') = D.pair ξ ζ + D.pair ξ ζ' := by
  rw [← D.star_pair (ζ + ζ') ξ, D.pair_add_left, star_add, star_pair, star_pair]

/-- `pair` is conjugate-homogeneous in the second vector. -/
theorem pair_smul_right (c : ℂ) (ξ ζ : T.boundedVectors X) :
    D.pair ξ (c • ζ) = conj c • D.pair ξ ζ := by
  rw [← D.star_pair (c • ζ) ξ, D.pair_smul_left, star_smul, star_pair]; rfl

/-- The operation of `N` is adjoint to that of its adjoint for `pair`. -/
theorem pair_starAct (n : N.toStarSubalgebra) (ξ ζ : T.boundedVectors X) :
    D.pair (starAct n ξ) ζ = D.pair ξ (starAct (star n) ζ) :=
  D.pair_balanced rfl rfl

variable (S : StandardForm M) (T)

/-- Formal sums of pairs of a bounded vector of `X` and a vector of `L²M`, set apart to carry
the seminorm of the form of `pair`. -/
def Pre (_D : X.IndexExpectation) (T : StandardForm N) (S : StandardForm M) : Type u :=
  T.boundedVectors X →₀ S.space

/-- The addition of formal sums. -/
instance : AddCommGroup (D.Pre T S) :=
  inferInstanceAs (AddCommGroup (T.boundedVectors X →₀ S.space))

/-- The scalar multiplication of formal sums. -/
instance : Module ℂ (D.Pre T S) :=
  inferInstanceAs (Module ℂ (T.boundedVectors X →₀ S.space))

/-- The formal sums, seen as `Pre`. -/
def toPre : (T.boundedVectors X →₀ S.space) ≃ₗ[ℂ] D.Pre T S := LinearEquiv.refl ℂ _

/-- The form of `pair` on formal sums. -/
def form (f g : T.boundedVectors X →₀ S.space) : ℂ :=
  f.sum fun ξ w => g.sum fun ζ w' => ⟪w, S.rep (D.pair ξ ζ) w'⟫_ℂ

/-- The form as a pre-inner product. -/
abbrev core : PreInnerProductSpace.Core ℂ (D.Pre T S) where
  inner f g := D.form T S ((D.toPre T S).symm f) ((D.toPre T S).symm g)
  conj_inner_symm f g := by
    simp only [form, Finsupp.sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ζ _ => ?_
    rw [inner_conj_symm, ← D.star_pair ξ ζ, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  re_inner_nonneg f := by
    set g := (D.toPre T S).symm f
    have h := D.re_sum_pair_nonneg S.rep (fun i : g.support => (i : T.boundedVectors X))
      fun i => g i
    refine h.trans_eq (congrArg Complex.re ?_)
    simp only [form, Finsupp.sum]
    rw [← Finset.sum_coe_sort g.support fun ξ =>
      ∑ ζ ∈ g.support, ⟪g ξ, S.rep (D.pair ξ ζ) (g ζ)⟫_ℂ]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_coe_sort g.support fun ζ => ⟪g i, S.rep (D.pair i.1 ζ) (g ζ)⟫_ℂ
  add_left f g h := by
    simp only [map_add, form]
    rw [Finsupp.sum_add_index' (fun ξ => by simp)
      (fun ξ a b => by simp only [inner_add_left, Finsupp.sum_add])]
  smul_left f g c := by
    simp only [map_smul, form]
    rw [Finsupp.sum_smul_index' (fun ξ => by simp)]
    simp only [inner_smul_left, Finsupp.sum, Finset.mul_sum]

/-- The seminorm of the form. -/
instance : SeminormedAddCommGroup (D.Pre T S) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := D.core T S)

/-- The pre-Hilbert structure of the form. -/
instance : InnerProductSpace ℂ (D.Pre T S) := InnerProductSpace.ofCore (D.core T S)

/-- The Hilbert space of the conjugate bimodule. -/
abbrev Space : Type u := UniformSpace.Completion (D.Pre T S)

/-- A formal sum as a vector of the completion. -/
def total : (T.boundedVectors X →₀ S.space) →ₗ[ℂ] D.Space T S :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := D.Pre T S)).toLinearMap ∘ₗ
    (D.toPre T S).toLinearMap

/-- The formal sums are dense. -/
theorem denseRange_total : DenseRange (D.total T S) := by
  show DenseRange ((↑) : D.Pre T S → UniformSpace.Completion (D.Pre T S))
  exact UniformSpace.Completion.denseRange_coe

variable {T}

/-- The vector of the pair of `ξ` and `w`, linear in `w`. -/
def vec (ξ : T.boundedVectors X) : S.space →ₗ[ℂ] D.Space T S :=
  D.total T S ∘ₗ Finsupp.lsingle ξ

/-- The inner product of two pairs. -/
theorem inner_vec (ξ ζ : T.boundedVectors X) (w w' : S.space) :
    ⟪D.vec S ξ w, D.vec S ζ w'⟫_ℂ = ⟪w, S.rep (D.pair ξ ζ) w'⟫_ℂ := by
  refine (UniformSpace.Completion.inner_coe (𝕜 := ℂ) _ _).trans ?_
  show D.form T S (Finsupp.single ξ w) (Finsupp.single ζ w') = _
  rw [form, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- A formal sum is the sum of its pairs. -/
theorem total_eq_sum (f : T.boundedVectors X →₀ S.space) :
    D.total T S f = ∑ ξ ∈ f.support, D.vec S ξ (f ξ) := by
  conv_lhs => rw [← Finsupp.sum_single f]
  rw [Finsupp.sum, map_sum]
  rfl

/-- The squared norm of a sum of pairs. -/
theorem norm_sum_vec_sq {ι : Type*} [Fintype ι] (ξ : ι → T.boundedVectors X) (w : ι → S.space) :
    ‖∑ i, D.vec S (ξ i) (w i)‖ ^ 2 =
      (∑ i, ∑ j, ⟪w i, S.rep (D.pair (ξ i) (ξ j)) (w j)⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  simp only [sum_inner, inner_sum, inner_vec]
  rw [Finset.sum_comm]

/-- A continuous linear map of the completion is determined by its values on pairs. -/
theorem ext_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : D.Space T S →L[ℂ] F} (h : ∀ ξ w, A (D.vec S ξ w) = B (D.vec S ξ w)) : A = B :=
  DFunLike.coe_injective <| (D.denseRange_total T S).equalizer A.continuous B.continuous <|
    funext fun f => by
      rw [Function.comp_apply, Function.comp_apply, total_eq_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun ξ _ => h ξ _

/-- A vector orthogonal to all pairs is zero. -/
theorem eq_of_inner_vec {v v' : D.Space T S}
    (h : ∀ ξ w, ⟪D.vec S ξ w, v⟫_ℂ = ⟪D.vec S ξ w, v'⟫_ℂ) : v = v' := by
  refine ext_inner_left ℂ fun z => ?_
  have h' : innerSL ℂ v = innerSL ℂ v' := D.ext_vec S fun ξ w => by
    simp only [innerSL_apply_apply]
    rw [← inner_conj_symm, h ξ w, inner_conj_symm]
  rw [← inner_conj_symm, ← innerSL_apply_apply ℂ v z, h', innerSL_apply_apply, inner_conj_symm]

/-- A family of linear maps on `L²M` that is bounded for the form extends to the completion. -/
theorem exists_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (G : T.boundedVectors X → (S.space →ₗ[ℂ] F)) {r : ℝ} (hr : 0 ≤ r)
    (hG : ∀ (s : Finset (T.boundedVectors X)) (w : T.boundedVectors X → S.space),
      ‖∑ i : s, G i.1 (w i.1)‖ ≤ r * ‖∑ i : s, D.vec S i.1 (w i.1)‖) :
    ∃ A : D.Space T S →L[ℂ] F, ‖A‖ ≤ r ∧ ∀ ξ w, A (D.vec S ξ w) = G ξ w := by
  let g : (T.boundedVectors X →₀ S.space) →ₗ[ℂ] F := Finsupp.lsum ℂ G
  have hg : ∀ f, ‖g f‖ ≤ r * ‖D.total T S f‖ := fun f => by
    rw [total_eq_sum, ← Finset.sum_coe_sort f.support fun ξ => D.vec S ξ (f ξ)]
    refine le_trans (le_of_eq ?_) (hG f.support f)
    rw [Finset.sum_coe_sort f.support fun ξ => G ξ (f ξ)]
    rfl
  refine ⟨g.extendOfNorm (D.total T S),
    LinearMap.opNorm_extendOfNorm_le (D.denseRange_total T S) hr hg, fun ξ w => ?_⟩
  refine (LinearMap.extendOfNorm_eq (D.denseRange_total T S) ⟨r, hg⟩ _).trans ?_
  exact Finsupp.lsum_single ℂ G ξ w

/-- Pairs are additive in the bounded vector. -/
theorem vec_add (ξ ζ : T.boundedVectors X) (w : S.space) :
    D.vec S (ξ + ζ) w = D.vec S ξ w + D.vec S ζ w :=
  D.eq_of_inner_vec S fun η v => by
    rw [inner_add_right, inner_vec, inner_vec, inner_vec, pair_add_right, map_add, add_apply,
      inner_add_right]

/-- Pairs are conjugate-homogeneous in the bounded vector. -/
theorem vec_smul (c : ℂ) (ξ : T.boundedVectors X) (w : S.space) :
    D.vec S (c • ξ) w = conj c • D.vec S ξ w :=
  D.eq_of_inner_vec S fun η v => by
    rw [inner_smul_right, inner_vec, inner_vec, pair_smul_right, map_smul, smul_apply,
      inner_smul_right]

/-- The action of `N` is bounded by the norm. -/
theorem exists_leftOp (n : N.toStarSubalgebra) :
    ∃ A : D.Space T S →L[ℂ] D.Space T S, ‖A‖ ≤ ‖(n : K →L[ℂ] K)‖ ∧
      ∀ ξ w, A (D.vec S ξ w) = D.vec S (starAct n ξ) w := by
  refine D.exists_map S (fun ξ => D.vec S (starAct n ξ)) (norm_nonneg _) fun s w => ?_
  have := N.isClosed_toStarSubalgebra
  let _ : CStarAlgebra N.toStarSubalgebra := StarSubalgebra.cstarAlgebra N.toStarSubalgebra
  obtain ⟨v, hv⟩ := exists_star_mul_self_eq_norm_sq_sub n
  set c : ℝ := ‖(n : K →L[ℂ] K)‖ ^ 2
  have hpair : ∀ ξ ζ : T.boundedVectors X, D.pair (starAct n ξ) (starAct n ζ) +
      D.pair (starAct v ξ) (starAct v ζ) = (c : ℂ) • D.pair ξ ζ := by
    intro ξ ζ
    rw [pair_starAct, pair_starAct, ← pair_add_right,
      ← Complex.conj_ofReal c, ← pair_smul_right]
    refine congrArg (D.pair ξ) (Subtype.ext ?_)
    show (ζ.1 ∘L T.rep (star n)) ∘L T.rep (star (star n)) +
        (ζ.1 ∘L T.rep (star v)) ∘L T.rep (star (star v)) = (c : ℂ) • ζ.1
    rw [star_star, star_star, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← map_add, hv, add_sub_cancel, Algebra.algebraMap_eq_smul_one,
      ← Complex.coe_smul, map_smul, map_one, ContinuousLinearMap.comp_smul]
    exact congrArg ((c : ℂ) • ·) (ContinuousLinearMap.comp_id ζ.1)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sum_vec_sq, norm_sum_vec_sq]
  have h := D.re_sum_pair_nonneg S.rep (fun i : s => starAct v i.1) fun i => w i
  have hsum : ∑ i : s, ∑ j : s, ⟪w i, S.rep (D.pair (starAct n i.1) (starAct n j.1)) (w j)⟫_ℂ +
      ∑ i : s, ∑ j : s, ⟪w i, S.rep (D.pair (starAct v i.1) (starAct v j.1)) (w j)⟫_ℂ =
      (c : ℂ) * ∑ i : s, ∑ j : s, ⟪w i, S.rep (D.pair i.1 j.1) (w j)⟫_ℂ := by
    simp only [← Finset.sum_add_distrib, ← inner_add_right, ← add_apply, ← map_add, hpair,
      map_smul, smul_apply, inner_smul_right, Finset.mul_sum]
  have h' := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.re_ofReal_mul] at h'
  linarith

/-- An operator on `L²M` that commutes with `M` is bounded for the form. -/
theorem exists_rightOp (B : S.space →L[ℂ] S.space) (hB : ∀ m, Commute B (S.rep m)) :
    ∃ A : D.Space T S →L[ℂ] D.Space T S, ‖A‖ ≤ ‖B‖ ∧
      ∀ ξ w, A (D.vec S ξ w) = D.vec S ξ (B w) := by
  refine D.exists_map S (fun ξ => D.vec S ξ ∘ₗ (B : S.space →ₗ[ℂ] S.space)) (norm_nonneg _)
    fun s w => ?_
  obtain ⟨C, hC, hCT⟩ := exists_complement B
  have hCm : ∀ m, Commute C (S.rep m) := by
    refine fun m => hCT _ ?_
    have h := (hB (star m)).star_star
    rw [← map_star, star_star] at h
    exact Commute.mul_left h (hB m)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [norm_sum_vec_sq, norm_sum_vec_sq]
  have h := D.re_sum_pair_nonneg S.rep (fun i : s => i.1) fun i => C (w i)
  have hsum : ∑ i : s, ∑ j : s, ⟪B (w i), S.rep (D.pair i.1 j.1) (B (w j))⟫_ℂ +
      ∑ i : s, ∑ j : s, ⟪C (w i), S.rep (D.pair i.1 j.1) (C (w j))⟫_ℂ =
      ((‖B‖ ^ 2 : ℝ) : ℂ) * ∑ i : s, ∑ j : s, ⟪w i, S.rep (D.pair i.1 j.1) (w j)⟫_ℂ := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_apply_eq_comp (S.rep _) B, ← (hB _).eq, ← mul_apply_eq_comp (S.rep _) C,
      ← (hCm _).eq]
    exact hC _ _
  have h' := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.re_ofReal_mul] at h'
  linarith

/-- The value of the left action. -/
def leftOp (n : N.toStarSubalgebra) : D.Space T S →L[ℂ] D.Space T S :=
  (D.exists_leftOp S n).choose

/-- The left action on pairs. -/
theorem leftOp_vec (n : N.toStarSubalgebra) (ξ : T.boundedVectors X) (w : S.space) :
    D.leftOp S n (D.vec S ξ w) = D.vec S (starAct n ξ) w :=
  (D.exists_leftOp S n).choose_spec.2 ξ w

/-- The value of the right action. -/
def rightOp (m : M.toStarSubalgebra) : D.Space T S →L[ℂ] D.Space T S :=
  (D.exists_rightOp S (S.right m).unop fun a =>
    (show Commute (S.rep a) (S.right m).unop from S.toBimodule.left_right_comm a m).symm).choose

/-- The right action on pairs. -/
theorem rightOp_vec (m : M.toStarSubalgebra) (ξ : T.boundedVectors X) (w : S.space) :
    D.rightOp S m (D.vec S ξ w) = D.vec S ξ ((S.right m).unop w) :=
  (D.exists_rightOp S (S.right m).unop fun a =>
    (show Commute (S.rep a) (S.right m).unop from
      S.toBimodule.left_right_comm a m).symm).choose_spec.2 ξ w

variable (T)

/-- The left action of `N` on the completion. -/
def leftRep : N.toStarSubalgebra →⋆ₐ[ℂ] (D.Space T S →L[ℂ] D.Space T S) where
  toFun := D.leftOp S
  map_one' := D.ext_vec S fun ξ w => by
    rw [leftOp_vec, one_apply_eq_self]
    congr 2
    refine Subtype.ext ?_
    show ξ.1 ∘L T.rep (star 1) = ξ.1
    simp [ContinuousLinearMap.one_def]
  map_mul' a b := D.ext_vec S fun ξ w => by
    rw [leftOp_vec, mul_apply_eq_comp, leftOp_vec, leftOp_vec]
    congr 2
    refine Subtype.ext ?_
    rw [coe_starAct, coe_starAct, coe_starAct, star_mul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  map_zero' := D.ext_vec S fun ξ w => by
    rw [leftOp_vec, zero_apply,
      show starAct 0 ξ = (0 : ℂ) • ξ from Subtype.ext (by simp), vec_smul, map_zero, zero_smul]
  map_add' a b := D.ext_vec S fun ξ w => by
    rw [leftOp_vec, add_apply, leftOp_vec, leftOp_vec, ← vec_add]
    congr 2
    refine Subtype.ext ?_
    show ξ.1 ∘L T.rep (star (a + b)) =
      ξ.1 ∘L T.rep (star a) + ξ.1 ∘L T.rep (star b)
    simp [ContinuousLinearMap.comp_add]
  commutes' c := D.ext_vec S fun ξ w => by
    rw [leftOp_vec, show starAct (algebraMap ℂ N.toStarSubalgebra c) ξ = conj c • ξ from
      Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]), vec_smul, Complex.conj_conj]
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine D.ext_vec S fun ξ w => D.eq_of_inner_vec S fun ζ v => ?_
    rw [leftOp_vec, ContinuousLinearMap.adjoint_inner_right, leftOp_vec, inner_vec, inner_vec,
      pair_starAct]

/-- The right action of `M` on the completion. -/
def rightRep : M.toStarSubalgebra →⋆ₐ[ℂ] (D.Space T S →L[ℂ] D.Space T S)ᵐᵒᵖ where
  toFun m := MulOpposite.op (D.rightOp S m)
  map_one' := congrArg MulOpposite.op <| D.ext_vec S fun ξ w => by
    rw [rightOp_vec, map_one, MulOpposite.unop_one, one_apply_eq_self, one_apply_eq_self]
  map_mul' a b := by
    rw [← MulOpposite.op_mul]
    refine congrArg MulOpposite.op <| D.ext_vec S fun ξ w => ?_
    rw [rightOp_vec, mul_apply_eq_comp, rightOp_vec, rightOp_vec, map_mul, MulOpposite.unop_mul,
      mul_apply_eq_comp]
  map_zero' := congrArg MulOpposite.op <| D.ext_vec S fun ξ w => by
    rw [rightOp_vec, map_zero, MulOpposite.unop_zero, zero_apply, map_zero, zero_apply]
  map_add' a b := by
    rw [← MulOpposite.op_add]
    refine congrArg MulOpposite.op <| D.ext_vec S fun ξ w => ?_
    rw [rightOp_vec, add_apply, rightOp_vec, rightOp_vec, map_add, MulOpposite.unop_add,
      add_apply, map_add]
  commutes' c := by
    rw [MulOpposite.algebraMap_apply]
    refine congrArg MulOpposite.op <| D.ext_vec S fun ξ w => ?_
    rw [rightOp_vec, AlgHomClass.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, smul_apply, one_apply_eq_self, map_smul]
  map_star' a := by
    rw [← MulOpposite.op_star, ContinuousLinearMap.star_eq_adjoint]
    refine congrArg MulOpposite.op <| D.ext_vec S fun ξ w => D.eq_of_inner_vec S fun ζ v => ?_
    rw [rightOp_vec, ContinuousLinearMap.adjoint_inner_right, rightOp_vec, inner_vec, inner_vec,
      show S.rep _ ((S.right (star a)).unop w) = (S.right (star a)).unop (S.rep _ w) from
        DFunLike.congr_fun (S.toBimodule.left_right_comm _ _) w,
      show (S.right (star a)).unop = ContinuousLinearMap.adjoint (S.right a).unop from
        (adjoint_right S.toBimodule a).symm, ContinuousLinearMap.adjoint_inner_right]

/-- The left action on pairs, for `leftRep`. -/
@[simp] theorem leftRep_vec (n : N.toStarSubalgebra) (ξ : T.boundedVectors X) (w : S.space) :
    D.leftRep T S n (D.vec S ξ w) = D.vec S (starAct n ξ) w :=
  D.leftOp_vec S n ξ w

/-- The right action on pairs, for `rightRep`. -/
@[simp] theorem rightRep_vec (m : M.toStarSubalgebra) (ξ : T.boundedVectors X) (w : S.space) :
    (D.rightRep T S m).unop (D.vec S ξ w) = D.vec S ξ ((S.right m).unop w) :=
  D.rightOp_vec S m ξ w

variable {T}

/-- `pair` is weakly continuous on bounded sets in the second vector. -/
theorem tendsto_inner_rep_pair {α : Type*} {l : Filter α} (ξ ζ₀ : T.boundedVectors X)
    {ζ : α → T.boundedVectors X} {r : ℝ} (hr : ∀ᶠ a in l, ‖(ζ a).1‖ ≤ r)
    (h : ∀ x u, Tendsto (fun a => ⟪u, ContinuousLinearMap.adjoint (ζ a).1 x⟫_ℂ) l
      (𝓝 ⟪u, ContinuousLinearMap.adjoint ζ₀.1 x⟫_ℂ)) (v w : S.space) :
    Tendsto (fun a => ⟪w, S.rep (D.pair ξ (ζ a)) v⟫_ℂ) l
      (𝓝 ⟪w, S.rep (D.pair ξ ζ₀) v⟫_ℂ) := by
  let Ef : X.rightCommutant.toStarSubalgebra →ₗ[ℂ] (X.space →L[ℂ] X.space) :=
    { toFun := fun b => D.toFun b
      map_add' := fun b b' => D.isExpectation.map_add b.2 b'.2
      map_smul' := fun c b => D.isExpectation.map_smul c b.2 }
  have ha : ∀ᶠ a in l, ‖(outer ξ (ζ a) : X.space →L[ℂ] X.space)‖ ≤ ‖ξ.1‖ * r :=
    hr.mono fun a ha => (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hbd : ∀ᶠ a in l, ‖(D.pair ξ (ζ a) : H →L[ℂ] H)‖ ≤ ‖ξ.1‖ * r :=
    ha.mono fun a ha => by
      rw [pair, ← D.norm_left _ (D.expect_mul_support _), left_expect]
      exact (D.isNormalMap.1 _).trans ha
  have haw : Tendsto (fun a => toWOT (outer ξ (ζ a))) l (𝓝 (toWOT (outer ξ ζ₀))) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun p q => by
      refine (Filter.Tendsto.congr (fun a => ?_)
        (h p (ContinuousLinearMap.adjoint ξ.1 q))).trans (le_of_eq (congrArg 𝓝 ?_)) <;>
      exact ContinuousLinearMap.adjoint_inner_left _ _ _
  refine IsNormalMap.tendsto S.rep S.rep_normal hbd ?_ v w
  refine D.tendsto_toWOT_of_left hbd (fun _ => D.expect_mul_support _) (D.expect_mul_support _)
    fun p q => ?_
  simp only [pair, left_expect]
  exact IsNormalMap.tendsto Ef D.isNormalMap ha haw p q

variable (T)

/-- The left action is normal. -/
theorem isNormalMap_leftRep : IsNormalMap fun n => D.leftRep T S n := by
  refine isNormalMap_of_dense _ (fun n => norm_starAlgHom_le _ n)
    (s := Set.range fun p : T.boundedVectors X × S.space => D.vec S p.1 p.2) ?_ ?_
  · refine Dense.mono ?_ (D.denseRange_total T S)
    rintro _ ⟨f, rfl⟩
    rw [SetLike.mem_coe, total_eq_sum]
    exact Submodule.sum_mem _ fun ξ _ => Submodule.subset_span ⟨(ξ, f ξ), rfl⟩
  rintro n hn _ ⟨⟨ξ, w⟩, rfl⟩ _ ⟨⟨ζ, v⟩, rfl⟩
  simp only [leftRep_vec, inner_vec]
  set l := comap toWOT (𝓝 (toWOT n)) ⊓ 𝓟 {y : N.toStarSubalgebra | ‖(y : K →L[ℂ] K)‖ ≤ 1}
  have hball : ∀ᶠ y : N.toStarSubalgebra in l, ‖(y : K →L[ℂ] K)‖ ≤ 1 :=
    mem_inf_of_right (mem_principal.2 fun y hy => hy)
  have hadj : ∀ y, ContinuousLinearMap.adjoint (starAct y ξ).1 =
      T.rep y ∘L ContinuousLinearMap.adjoint ξ.1 := fun y => by
    rw [coe_starAct, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (T.rep _), ← map_star, star_star]
  refine D.tendsto_inner_rep_pair S ζ (starAct n ξ) (r := ‖ξ.1‖) (hball.mono fun y hy => ?_)
    (fun x u => ?_) w v
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact (T.rep_normal.1 _).trans ((norm_star _).trans_le hy)
  · simp only [hadj, ContinuousLinearMap.comp_apply]
    exact IsNormalMap.tendsto T.rep T.rep_normal hball (tendsto_comap.mono_left inf_le_left) _ u

/-- The right action is normal. -/
theorem isNormalMap_rightRep : IsNormalMap fun m => (D.rightRep T S m).unop := by
  refine isNormalMap_of_dense _
    (fun m => (D.exists_rightOp S (S.right m).unop fun a =>
      (show Commute (S.rep a) (S.right m).unop from
        S.toBimodule.left_right_comm a m).symm).choose_spec.1.trans (S.right_normal.1 m))
    (s := Set.range fun p : T.boundedVectors X × S.space => D.vec S p.1 p.2) ?_ ?_
  · refine Dense.mono ?_ (D.denseRange_total T S)
    rintro _ ⟨f, rfl⟩
    rw [SetLike.mem_coe, total_eq_sum]
    exact Submodule.sum_mem _ fun ξ _ => Submodule.subset_span ⟨(ξ, f ξ), rfl⟩
  rintro m hm _ ⟨⟨ξ, w⟩, rfl⟩ _ ⟨⟨ζ, v⟩, rfl⟩
  simp only [rightRep_vec, inner_vec]
  have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (S.right_normal.2 m hm) w (ContinuousLinearMap.adjoint (S.rep (D.pair ζ ξ)) v)
  simpa only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMapWOT.coe_ofCLM] using h

/-- **The conjugate bimodule.** -/
abbrev conjugate : Bimodule N M where
  space := D.Space T S
  left := D.leftRep T S
  right := D.rightRep T S
  left_normal := D.isNormalMap_leftRep T S
  right_normal := D.isNormalMap_rightRep T S
  left_right_comm n m := D.ext_vec S fun ξ w => by
    simp only [mul_apply_eq_comp, leftRep_vec, rightRep_vec]

variable {T}

/-- The bounded vector `w ↦ (ξ, w)` of the conjugate bimodule. -/
def conjVector (ξ : T.boundedVectors X) : S.boundedVectors (D.conjugate T S) :=
  ⟨(D.vec S ξ).mkContinuous (Real.sqrt ‖S.rep (D.pair ξ ξ)‖) fun w => by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vec]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left ((S.rep _).le_opNorm w) (norm_nonneg w)).trans
      (le_of_eq ?_)
    ring,
  mem_boundedVectors.2 fun m => ContinuousLinearMap.ext fun w =>
    (D.rightRep_vec T S m ξ w).symm⟩

/-- The values of `conjVector`. -/
@[simp] theorem conjVector_apply (ξ : T.boundedVectors X) (w : S.space) :
    (D.conjVector S ξ).1 w = D.vec S ξ w := rfl

/-- The inner products of the bounded vectors `conjVector`. -/
theorem innerN_conjVector (ξ ζ : T.boundedVectors X) :
    innerN (D.conjVector S ξ) (D.conjVector S ζ) = D.pair ξ ζ :=
  S.rep_injective <| ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => by
    rw [inner_rep_innerN]
    exact D.inner_vec S ξ ζ v w

end IndexExpectation

end Bimodule

end VonNeumannAlgebra
