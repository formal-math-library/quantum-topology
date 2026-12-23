/-
Heights in the Lie algebra of a Cartan datum of finite type, and brackets on the dual group.
-/
import Canon.QuantumGroup.DualPoissonGroup
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.LinearCombination

/-!
# Heights and the brackets of the dual group

Let `C` be a Cartan datum of finite type.  An element `h` of the span of the `H i` with
`[h, E i] = D E i` for all `i`, `D = det` of the Cartan matrix, grades the Lie algebra by height, and
an invariant form pairs opposite heights only.

* `CartanMatrix.DualPoissonUnique.form_eq_zero`: an invariant form on two heights.
* `CartanMatrix.DualPoissonUnique.bracket_eq`: a Poisson bracket on the functions of the dual group
  is determined by its values on the coefficients.
-/

noncomputable section

open TensorProduct

namespace CartanMatrix

namespace DualPoissonUnique

variable {I : Type*} [Fintype I] [DecidableEq I] (C : QuantumGroup.CartanDatum I)

/-- The element with `[h, E i] = D E i`. -/
def heightElement : Matrix.ToLieAlgebra ℂ C.cartan :=
  ∑ j, ((∑ i, C.cartan.adjugate i j : ℤ) : ℂ) • serreH C.cartan j

/-- The part of height `k`. -/
def heightPart (k : ℤ) : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  Module.End.eigenspace (LieAlgebra.ad ℂ _ (heightElement C)) ((k * C.index : ℤ) : ℂ)

/-- Membership in a part of given height. -/
theorem mem_heightPart {k : ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan} :
    x ∈ heightPart C k ↔ ⁅heightElement C, x⁆ = ((k * C.index : ℤ) : ℂ) • x := by
  simp [heightPart]

/-- The sum of the parts with heights in a set. -/
def heightSum (S : Set ℤ) : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  ⨆ k : S, heightPart C k.1

/-- The column sums of the adjugate times the Cartan matrix. -/
theorem sum_adjugate_mul_cartan (i : I) :
    ∑ j, (∑ k, C.cartan.adjugate k j) * C.cartan j i = C.index := by
  have h : ∀ k, ∑ j, C.cartan.adjugate k j * C.cartan j i = if k = i then C.index else 0 :=
    fun k => by
      have e := congrFun (congrFun C.cartan.adjugate_mul k) i
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
      rw [e, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rfl
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [h]

/-- `E i` has height `1`. -/
theorem serreE_mem (i : I) : serreE C.cartan i ∈ heightPart C 1 := by
  rw [mem_heightPart, heightElement, sum_lie, one_mul, ← sum_adjugate_mul_cartan C i,
    Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_lie, serre_lie_H_E, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, Int.cast_mul]

/-- `F i` has height `-1`. -/
theorem serreF_mem (i : I) : serreF C.cartan i ∈ heightPart C (-1) := by
  rw [mem_heightPart, heightElement, sum_lie, neg_one_mul, ← sum_adjugate_mul_cartan C i,
    Int.cast_neg, Int.cast_sum, neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_lie, serre_lie_H_F, ← Int.cast_smul_eq_zsmul ℂ, smul_neg, smul_smul, Int.cast_mul]

/-- The bracket adds heights. -/
theorem lie_mem {a b : ℤ} {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ heightPart C a)
    (hy : y ∈ heightPart C b) : ⁅x, y⁆ ∈ heightPart C (a + b) := by
  rw [mem_heightPart] at hx hy ⊢
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, ← add_smul, add_mul, Int.cast_add]

/-- `H i` has height `0`. -/
theorem serreH_mem (i : I) : serreH C.cartan i ∈ heightPart C 0 := by
  have h := lie_mem C (serreE_mem C i) (serreF_mem C i)
  rwa [serre_lie_E_F, if_pos rfl] at h

/-- Brackets of two sums of parts. -/
theorem lie_mem_heightSum {S T U : Set ℤ} (h : ∀ a ∈ S, ∀ b ∈ T, a + b ∈ U)
    {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ heightSum C S) (hy : y ∈ heightSum C T) :
    ⁅x, y⁆ ∈ heightSum C U := by
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b y hy =>
      exact Submodule.mem_iSup_of_mem ⟨a.1 + b.1, h _ a.2 _ b.2⟩ (lie_mem C hx hy)
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv

/-- `𝔫₊` has positive heights. -/
theorem pos_mem {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ posNilradical C.cartan) :
    x ∈ heightSum C {k | 1 ≤ k} := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.mem_iSup_of_mem ⟨1, le_refl (1 : ℤ)⟩ (serreE_mem C i)
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu
  | lie u v _ _ hu hv =>
    exact lie_mem_heightSum C (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => show 1 ≤ a + b by omega) hu hv

/-- `𝔫₋` has negative heights. -/
theorem neg_mem_heightSum {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ negNilradical C.cartan) : x ∈ heightSum C {k | k ≤ -1} := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.mem_iSup_of_mem ⟨-1, le_refl (-1 : ℤ)⟩ (serreF_mem C i)
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu
  | lie u v _ _ hu hv =>
    exact lie_mem_heightSum C (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => show a + b ≤ -1 by omega)
      hu hv

/-- The span of the `H i` has height `0`. -/
theorem cartanSpan_le : cartanSpan C.cartan ≤ heightPart C 0 :=
  Submodule.span_le.2 (Set.range_subset_iff.2 (serreH_mem C))

/-- The parts of all heights span. -/
theorem heightSum_univ : heightSum C Set.univ = ⊤ :=
  serre_eq_top C.cartan _
    (fun i => Submodule.mem_iSup_of_mem ⟨0, trivial⟩ (serreH_mem C i))
    (fun i => Submodule.mem_iSup_of_mem ⟨1, trivial⟩ (serreE_mem C i))
    (fun i => Submodule.mem_iSup_of_mem ⟨-1, trivial⟩ (serreF_mem C i))
    fun _ hx _ hy => lie_mem_heightSum C (fun _ _ _ _ => Set.mem_univ _) hx hy

variable {C}

/-- The contraction of a tensor by a linear form in the first factor. -/
def contract (ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :
    Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
      Matrix.ToLieAlgebra ℂ C.cartan :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ ξ.rTensor _

omit [Fintype I] in
/-- The contraction of a pure tensor. -/
theorem contract_tmul (ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (x y : Matrix.ToLieAlgebra ℂ C.cartan) : contract ξ (x ⊗ₜ y) = ξ x • y := by
  simp [contract]

omit [Fintype I] in
/-- A tensor with all contractions zero is zero. -/
theorem eq_zero_of_contract
    {z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ ξ, contract ξ z = 0) : z = 0 := by
  let b := Module.Basis.ofVectorSpace ℂ (Matrix.ToLieAlgebra ℂ C.cartan)
  refine (b.tensorProduct b).ext_elem fun ij => ?_
  have key : ∀ t, (b.tensorProduct b).repr t ij = b.repr (contract (b.coord ij.1) t) ij.2 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      obtain ⟨i, j⟩ := ij
      rw [contract_tmul, map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
        Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply]
  rw [key, h, map_zero, map_zero, Finsupp.zero_apply]
  simp

omit [Fintype I] in
/-- The contraction of an invariant tensor by a form moved by `ad x`. -/
theorem contract_comp_ad
    {z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hz : ∀ x : Matrix.ToLieAlgebra ℂ C.cartan, ⁅x, z⁆ = 0)
    (ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    contract (ξ ∘ₗ LieAlgebra.ad ℂ _ x) z = -⁅x, contract ξ z⁆ := by
  have key : ∀ t, contract ξ ⁅x, t⁆ =
      contract (ξ ∘ₗ LieAlgebra.ad ℂ _ x) t + ⁅x, contract ξ t⁆ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, contract_tmul, contract_tmul,
        contract_tmul, contract_tmul, lie_smul]
      rfl
    | add p q hp hq =>
      rw [lie_add, map_add, hp, hq, map_add, map_add, lie_add]
      abel
  have h := key z
  rw [hz, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- An invariant form pairs opposite heights only. -/
theorem form_eq_zero (hC : C.IsFiniteType)
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hB : ∀ x y z : Matrix.ToLieAlgebra ℂ C.cartan, B ⁅x, y⁆ z = -B y ⁅x, z⁆) {a b : ℤ}
    {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ heightPart C a) (hy : y ∈ heightPart C b)
    (h : a + b ≠ 0) : B x y = 0 := by
  have e := hB (heightElement C) x y
  rw [(mem_heightPart C).1 hx, (mem_heightPart C).1 hy, map_smul, LinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul] at e
  have e' : (((a + b) * C.index : ℤ) : ℂ) * B x y = 0 := by
    push_cast at e ⊢
    linear_combination e
  exact (mul_eq_zero.1 e').resolve_left (Int.cast_ne_zero.2 (mul_ne_zero h (C.index_ne_zero hC)))

/-- An element of one height against a sum of heights none of which is opposite. -/
theorem form_eq_zero_heightSum (hC : C.IsFiniteType)
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hB : ∀ x y z : Matrix.ToLieAlgebra ℂ C.cartan, B ⁅x, y⁆ z = -B y ⁅x, z⁆) {a : ℤ} {S : Set ℤ}
    {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ heightPart C a) (hy : y ∈ heightSum C S)
    (h : ∀ b ∈ S, a + b ≠ 0) : B x y = 0 := by
  induction hy using Submodule.iSup_induction' with
  | mem b y hy => exact form_eq_zero hC hB hx hy (h _ b.2)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]

/-- Two Poisson brackets that agree on a generating set are equal. -/
theorem bracket_eq_of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra ℂ A]
    (P P' : PoissonAlgebra ℂ A) {s : Set A} (hs : Algebra.adjoin ℂ s = ⊤)
    (h : ∀ u ∈ s, ∀ v ∈ s, P.bracket u v = P'.bracket u v) (f g : A) :
    P.bracket f g = P'.bracket f g := by
  have hanti : ∀ (Q : PoissonAlgebra ℂ A) u v, Q.bracket u v = -Q.bracket v u := fun Q u v => by
    have h := Q.bracket_self (u + v)
    simp only [map_add, LinearMap.add_apply, Q.bracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hext : ∀ u, (∀ v ∈ s, P.bracket u v = P'.bracket u v) →
      ∀ v, P.bracket u v = P'.bracket u v := fun u hu v => by
    have hv : v ∈ Algebra.adjoin ℂ s := hs ▸ Algebra.mem_top
    induction hv using Algebra.adjoin_induction with
    | mem w hw => exact hu w hw
    | algebraMap c =>
      have h1 : ∀ Q : PoissonAlgebra ℂ A, Q.bracket u 1 = 0 := fun Q => by
        have h := Q.leibniz u 1 1
        rw [mul_one, mul_one, one_mul, left_eq_add] at h
        exact h
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, h1]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [P.leibniz, P'.leibniz, ha, hb]
  refine hext f (fun v hv => ?_) g
  rw [hanti P, hanti P', hext v (h v hv)]

/-- A Poisson bracket on the regular functions of a dual group is determined by its values on the
coefficients. -/
theorem bracket_eq {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℤ}
    {P P' : PoissonAlgebra ℂ (dualGroupFunctions A)}
    (h : ∀ s φ x s' ψ y, P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩
        ⟨_, dualGroupCoefficient_mem A s' ψ y⟩ =
      P'.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩
        ⟨_, dualGroupCoefficient_mem A s' ψ y⟩) : P.bracket = P'.bracket := by
  refine LinearMap.ext₂ (bracket_eq_of_adjoin_eq_top P P'
    (Algebra.adjoin_adjoin_coe_preimage
      (s := {f | ∃ s φ x, f = dualGroupCoefficient A s φ x})) ?_)
  rintro ⟨u, hu⟩ ⟨s, φ, x, rfl⟩ ⟨v, hv⟩ ⟨s', ψ, y, rfl⟩
  exact h s φ x s' ψ y

end DualPoissonUnique

end CartanMatrix

end
