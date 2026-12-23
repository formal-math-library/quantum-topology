import Canon.Other.Proofs.Lemmas.Algebra.Adic.SumMul
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.WeightTensorCore
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenCartanConjugation

/-!
# The square of the Cartan part in pairs of weight zero

Both `D²` and `D⁻²` are sums of combinations of pairs of elements of weight zero, and conjugation by
`D²` multiplies an element of the plain tensors of given weights of two legs by even `K`, so it
keeps them.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.weightZeroPairs`: the combinations of pairs of weight zero.

## Main results

* `Canon.FormalQuantumGroup.exists_hasAdicSum_cartanUnit_sq`: the expansions.
* `Canon.FormalQuantumGroup.IsStandardData.cartanUnit_sq_conj_pair`,
  `cartanUnit_sq_conj_mem_weightTensorCore`: the conjugations.
-/

noncomputable section

open scoped TensorProduct
open PowerSeries (X)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

variable (D d) in
/-- The combinations of pairs of elements of weight zero. -/
def weightZeroPairs : Submodule (PowerSeries ℂ) (RootPower D.a d 2) :=
  Submodule.span (PowerSeries ℂ) {z | ∃ a b : RootPower D.a d 1,
    IsRootWeight D d 0 a ∧ IsRootWeight D d 0 b ∧
    z = rootPlace D.a d (singleLeg 0) a * rootPlace D.a d (singleLeg 1) b}

omit [Fintype I] [DecidableEq I] in
/-- Combinations of pairs of weight zero multiply. -/
theorem mul_mem_weightZeroPairs {x y : RootPower D.a d 2} (hx : x ∈ weightZeroPairs D d)
    (hy : y ∈ weightZeroPairs D d) : x * y ∈ weightZeroPairs D d := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem _ _ h h' =>
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    obtain ⟨a', b', ha', hb', rfl⟩ := h'
    exact Submodule.subset_span ⟨_, _, by simpa using ha.mul ha', by simpa using hb.mul hb',
      pair_mul_pair a b a' b'⟩
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

omit [Fintype I] [DecidableEq I] in
/-- `1` is a pair of weight zero. -/
theorem one_mem_weightZeroPairs : (1 : RootPower D.a d 2) ∈ weightZeroPairs D d :=
  Submodule.subset_span ⟨1, 1, IsRootWeight.one, IsRootWeight.one, by simp⟩

omit [DecidableEq I] in
/-- An exponential of a Cartan exponent is a sum of combinations of pairs of weight zero. -/
theorem exists_hasAdicSum_cartanFactor (C : Matrix I I ℂ) :
    ∃ t : ℕ → RootPower D.a d 2, (∀ n, t n ∈ weightZeroPairs D d) ∧
      HasAdicSum (X : PowerSeries ℂ) t
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (cartanFactor C))) := by
  have hH : ∀ i, IsRootWeight D d 0 (rootLeg D.a d (0 : Fin 1) (H D.a d i)) := fun i j ↦ by
    rw [← map_mul, ← map_mul, (commute_H D.a d j i).eq, sub_self]
    simp
  have he : rootMk D.a d 2 (PowerSeries.C
      (algebraMap ℚ ℂ (1 / 2) • ∑ i, ∑ j, C i j • cartanPair i j)) ∈ weightZeroPairs D d := by
    rw [rootMk_C_cartanExponent]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul (PowerSeries ℂ)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, hH i, hH j, rfl⟩)
  refine ⟨_, fun n ↦ Submodule.smul_mem _ _ ?_, hasAdicSum_rootMk_expSeries _⟩
  induction n with
  | zero => rw [pow_zero]; exact one_mem_weightZeroPairs
  | succ n ih => rw [pow_succ]; exact mul_mem_weightZeroPairs ih he

/-- `D²` and `D⁻²` are sums of combinations of pairs of weight zero. -/
theorem exists_hasAdicSum_cartanUnit_sq {e : (RootPower D.a d 2)ˣ}
    (he : e = cartanUnit D d ^ 2 ∨ e = (cartanUnit D d ^ 2)⁻¹) :
    ∃ t : ℕ × ℕ → RootPower D.a d 2, (∀ p, t p ∈ weightZeroPairs D d) ∧
      HasAdicSum (X : PowerSeries ℂ) t (e : RootPower D.a d 2) := by
  have key : ∀ C : Matrix I I ℂ, ∃ t : ℕ × ℕ → RootPower D.a d 2,
      (∀ p, t p ∈ weightZeroPairs D d) ∧ HasAdicSum (X : PowerSeries ℂ) t
        (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (cartanFactor C)) *
          rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (cartanFactor C))) := fun C ↦ by
    obtain ⟨t, ht, hs⟩ := exists_hasAdicSum_cartanFactor (D := D) (d := d) C
    exact ⟨_, fun p ↦ mul_mem_weightZeroPairs (ht _) (ht _),
      hs.mul_prod hs hs.isAdicNull hs.isAdicNull⟩
  rcases he with rfl | rfl
  · simpa [sq, cartanUnit] using key (gramMatrix D.a d)⁻¹
  · simpa [sq, cartanUnit] using key (-(gramMatrix D.a d)⁻¹)

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

/-- Conjugation by `D²` of a pair of weight elements. -/
theorem cartanUnit_sq_conj_pair {γ δ : I →₀ ℤ} {x y : FormalQuantumGroup D.a d}
    (hx : IsRootWeight D d γ (rootLeg D.a d 0 x)) (hy : IsRootWeight D d δ (rootLeg D.a d 0 y)) :
    ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2) *
        (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 x) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 y)) *
        (↑(cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ)⁻¹ : RootPower D.a d 2) =
      rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (x * K D.a d (δ + δ))) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (γ + γ) * y)) := by
  have hx' : IsRootWeight D d γ (rootLeg D.a d 0 (x * K D.a d δ)) := by
    rw [map_mul]; simpa using hx.mul (isRootWeight_rootLeg_K δ)
  have hy' : IsRootWeight D d δ (rootLeg D.a d 0 (K D.a d γ * y)) := by
    rw [map_mul]; simpa using (isRootWeight_rootLeg_K γ).mul hy
  have e₂ := h.cartanUnit_conj_pair hx' hy'
  rw [mul_assoc x, ← mul_assoc (K D.a d γ), K_mul_K, K_mul_K] at e₂
  rw [← e₂, ← h.cartanUnit_conj_pair hx hy, sq, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

/-- Conjugation by `D²` keeps the plain tensors of given weights of the even monomials. -/
theorem cartanUnit_sq_conj_mem_weightTensorCore {ν : Fin 2 → I →₀ ℤ} {z : RootPower D.a d 2}
    (hz : z ∈ weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν) :
    ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2) * z *
        (↑(cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ)⁻¹ : RootPower D.a d 2) ∈
      weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν := by
  have hw := isRootWeight_evenMonomial h
  have hone : ∀ γ : I →₀ ℤ, rootLeg D.a d 0 (K D.a d (γ + γ)) ∈
      weightSpan (evenMonomial D d w) (pbwWeight D) 0 ∧ rootLeg D.a d 0 (K D.a d (γ + γ)) ∈
      weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) 0 := fun γ ↦
    ⟨h.K_add_self_mem_weightSpan γ, h.K_add_self_mem_weightLattice γ⟩
  let f : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2 :=
    LinearMap.mulRight (PowerSeries ℂ)
      (↑(cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ)⁻¹ : RootPower D.a d 2) ∘ₗ
      LinearMap.mulLeft (PowerSeries ℂ)
        ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2)
  have hf : ∀ J : {J : Fin 2 → PBWIndex w // pbwWeight D ∘ J = ν},
      f (legTensor D.a d 2 fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J.1 i))) =
        legTensor D.a d 2 ![rootLeg D.a d 0 (evenMonomial D d w (J.1 0)) *
            rootLeg D.a d 0 (K D.a d (ν 1 + ν 1)),
          rootLeg D.a d 0 (K D.a d (ν 0 + ν 0)) *
            rootLeg D.a d 0 (evenMonomial D d w (J.1 1))] := fun J ↦ by
    have h0 : IsRootWeight D d (ν 0) (rootLeg D.a d 0 (evenMonomial D d w (J.1 0))) :=
      congrFun J.2 0 ▸ hw _
    have h1 : IsRootWeight D d (ν 1) (rootLeg D.a d 0 (evenMonomial D d w (J.1 1))) :=
      congrFun J.2 1 ▸ hw _
    simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [legTensor_pair, legTensor_pair, h.cartanUnit_sq_conj_pair h0 h1]
    simp [map_mul]
  refine map_mem_integralPart f (fun J ↦ ?_) (fun J ↦ ?_) hz <;> rw [hf]
  · refine legTensor_mem_weight_parameterSpan fun i ↦ ?_
    fin_cases i
    · simpa using mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem
        (Submodule.subset_span ⟨⟨J.1 0, congrFun J.2 0⟩, rfl⟩) (hone (ν 1)).1
    · simpa using mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem
        (hone (ν 0)).1 (Submodule.subset_span ⟨⟨J.1 1, congrFun J.2 1⟩, rfl⟩)
  · rw [← MultilinearMap.map_smul_univ]
    refine legTensor_mem_weight_dilatation fun i ↦ ?_
    fin_cases i
    · simpa [smul_mul_assoc] using mul_mem_weightLattice_of_gen
        h.smul_rootLeg_evenMonomial_mul_mem
        (Submodule.subset_span ⟨⟨J.1 0, congrFun J.2 0⟩, rfl⟩) (hone (ν 1)).2
    · simpa [mul_smul_comm] using mul_mem_weightLattice_of_gen
        h.smul_rootLeg_evenMonomial_mul_mem
        (hone (ν 0)).2 (Submodule.subset_span ⟨⟨J.1 1, congrFun J.2 1⟩, rfl⟩)

end IsStandardData

end Canon.FormalQuantumGroup

end
