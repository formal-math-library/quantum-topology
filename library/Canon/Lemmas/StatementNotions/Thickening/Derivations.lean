/-
Derivations from an extension with square zero.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Derivations from an extension with square zero

Let `A → B` be a surjective map of algebras whose kernel has square zero, `H` a quotient of the Hopf
algebra `U`, and `U → A` an algebra map over `H → B`. Then `H` acts on `B` from the right. Let the
images of some elements `c j` of `U` be central and a basis of the kernel. Then the coordinates give
derivations from `U` to the operators on `B`, dual to the `c j`.

## Main definition

* `StatementNotions.Thickening.rightAct φ`: the action `h ▷ b = b φ(S h)`.

## Main result

* `StatementNotions.Thickening.exists_dual_derivations`
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace StatementNotions.Thickening

variable {k U H A B κ : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring H] [HopfAlgebra k H]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The action of a Hopf algebra from the right, through an algebra map and the antipode. -/
def rightAct (φ : H →ₐ[k] B) : H →ₐ[k] Module.End k B :=
  .ofLinearMap ((LinearMap.mul k B).flip ∘ₗ φ.toLinearMap ∘ₗ antipode k)
    (LinearMap.ext fun b => by simp) fun h h' => LinearMap.ext fun b => by
      simp [antipode_mul_antidistrib, mul_assoc]

theorem rightAct_apply (φ : H →ₐ[k] B) (h : H) (b : B) : rightAct φ h b = b * φ (antipode k h) :=
  rfl

/-- **The coordinates** with respect to central elements which are a basis of the kernel. -/
private theorem exists_coordinates [Fintype κ] {p : A →ₐ[k] B} {t : κ → A}
    (ht : ∀ j a, Commute (t j) a)
    (hgen : ∀ n, p n = 0 → ∃ b : κ → A, n = ∑ j, b j * t j)
    (hind : ∀ b : κ → A, ∑ j, b j * t j = 0 → ∀ j, p (b j) = 0) (ht0 : ∀ j, p (t j) = 0) :
    ∃ l : κ → A →ₗ[k] B, (∀ j n a, p n = 0 → l j (n * a) = l j n * p a) ∧
      ∀ j (b : κ → A), l j (∑ i, b i * t i) = p (b j) := by
  have h1 (b b' : κ → A) (h : ∑ j, b j * t j = ∑ j, b' j * t j) (j : κ) : p (b j) = p (b' j) := by
    refine sub_eq_zero.1 ((map_sub p _ _).symm.trans (hind (b - b') ?_ j))
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  choose b hb using fun n : LinearMap.ker p.toLinearMap => hgen n n.2
  let l₀ (j : κ) : LinearMap.ker p.toLinearMap →ₗ[k] B :=
    { toFun := fun n => p (b n j)
      map_add' := fun n m => (h1 _ (b n + b m) (by
        rw [← hb, Submodule.coe_add, hb n, hb m, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm) j).trans (map_add p _ _)
      map_smul' := fun a n => (h1 _ (a • b n) (by
        rw [← hb, Submodule.coe_smul, hb n, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => (smul_mul_assoc _ _ _).symm) j).trans
          (map_smul p _ _) }
  choose l hl using fun j => (l₀ j).exists_extend
  have h2 (j : κ) (b' : κ → A) : l j (∑ i, b' i * t i) = p (b' j) := by
    have hm : ∑ i, b' i * t i ∈ LinearMap.ker p.toLinearMap := by simp [ht0]
    exact (LinearMap.congr_fun (hl j) ⟨_, hm⟩).trans (h1 _ _ (hb _).symm j)
  refine ⟨l, fun j n a hn => ?_, h2⟩
  obtain ⟨b', rfl⟩ := hgen n hn
  have h3 (i : κ) : b' i * t i * a = b' i * a * t i := by rw [mul_assoc, (ht i a).eq, mul_assoc]
  rw [h2, Finset.sum_mul]
  simp only [h3]
  rw [h2 j fun i => b' i * a, map_mul]

variable {φ : H →ₐ[k] B} {p : A →ₐ[k] B} {Θ : U →ₐ[k] A} {s : U →ₐ[k] H}
  (hp : Function.Surjective p) (hp2 : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
  (hs : ∀ x, s (antipode k x) = antipode k (s x)) (hΘ : ∀ x, p (Θ x) = φ (s x))
include hp hp2 hs hΘ

/-- The antipode changes the sign of elements which are primitive modulo the kernel of `s`. -/
theorem map_antipode_eq_neg {c : U} (hc : s.toLinearMap.lTensor U (comul (R := k) c) = c ⊗ₜ 1)
    (hc' : s.toLinearMap.rTensor U (comul (R := k) c) = 1 ⊗ₜ c) (h0 : s c = 0)
    (hε : counit (R := k) c = 0) : Θ (antipode k c) = -Θ c := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective p.toLinearMap
    (LinearMap.range_eq_top.2 hp)
  have hσ' (b : B) : p (σ b) = b := LinearMap.congr_fun hσ b
  let n : A →ₗ[k] A := LinearMap.id - σ ∘ₗ p.toLinearMap
  have hn (a : A) : n a = a - σ (p a) := rfl
  have hpn (a : A) : p (n a) = 0 := by rw [hn, map_sub, hσ', sub_self]
  have hmul (x y : A) : x * y = n x * σ (p y) + σ (p x) * y := by
    have h1 : n x * y - n x * σ (p y) = 0 := by rw [← mul_sub]; exact hp2 _ _ (hpn x) (hpn y)
    rw [← sub_eq_zero.1 h1, hn, sub_mul, sub_add_cancel]
  have h1 : ∑ i ∈ (ℛ k c).index, Θ ((ℛ k c).left i) * Θ (antipode k ((ℛ k c).right i)) = 0 := by
    simp only [← map_mul, ← map_sum, sum_mul_antipode_eq_smul, hε, zero_smul, map_zero]
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (n ∘ₗ Θ.toLinearMap)
    (σ ∘ₗ φ.toLinearMap ∘ₗ antipode k))) hc
  have h3 := congrArg (TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (σ ∘ₗ φ.toLinearMap)
    (Θ.toLinearMap ∘ₗ antipode k))) hc'
  rw [← (ℛ k c).eq] at h2 h3
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    antipode_one, map_one] at h2 h3
  have hσ1 : p (σ 1 - 1) = 0 := by rw [map_sub, hσ', map_one, sub_self]
  have h4 : Θ c * σ 1 = Θ c := by
    have h := hp2 (Θ c) (σ 1 - 1) (by rw [hΘ, h0, map_zero]) hσ1
    rwa [mul_sub, mul_one, sub_eq_zero] at h
  have h5 : σ 1 * Θ (antipode k c) = Θ (antipode k c) := by
    have h := hp2 _ (Θ (antipode k c)) hσ1 (by rw [hΘ, hs, h0, map_zero, map_zero])
    rwa [sub_mul, one_mul, sub_eq_zero] at h
  rw [hn, hΘ, h0, map_zero, map_zero, sub_zero, h4] at h2
  rw [h5] at h3
  rw [eq_neg_iff_add_eq_zero, ← h2, ← h3, add_comm, ← Finset.sum_add_distrib, ← h1]
  exact Finset.sum_congr rfl fun i _ => ((hmul _ _).trans (by rw [hΘ, hΘ, hs])).symm

/-- **Derivations dual to the central elements.** -/
theorem exists_dual_derivations [Fintype κ] [DecidableEq κ] {c : κ → U}
    (hc : ∀ j, s.toLinearMap.lTensor U (comul (R := k) (c j)) = c j ⊗ₜ 1)
    (hc' : ∀ j, s.toLinearMap.rTensor U (comul (R := k) (c j)) = 1 ⊗ₜ c j) (h0 : ∀ j, s (c j) = 0)
    (hε : ∀ j, counit (R := k) (c j) = 0) (ht : ∀ j a, Commute (Θ (c j)) a)
    (hgen : ∀ n, p n = 0 → ∃ b : κ → A, n = ∑ j, b j * Θ (c j))
    (hind : ∀ b : κ → A, ∑ j, b j * Θ (c j) = 0 → ∀ j, p (b j) = 0) :
    ∃ δ : κ → U →ₗ[k] Module.End k B,
      (∀ i x y, δ i (x * y) = δ i x * rightAct φ (s y) + rightAct φ (s x) * δ i y) ∧
      ∀ i j, δ i (c j) = if i = j then 1 else 0 := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective p.toLinearMap
    (LinearMap.range_eq_top.2 hp)
  have hσ' (b : B) : p (σ b) = b := LinearMap.congr_fun hσ b
  obtain ⟨l, hl, hl'⟩ := exists_coordinates ht hgen hind fun j => by rw [hΘ, h0, map_zero]
  let N : U →ₗ[k] B →ₗ[k] A :=
    ((LinearMap.mul k A).compl₁₂ σ (Θ.toLinearMap ∘ₗ antipode k)).flip -
      ((rightAct φ).toLinearMap ∘ₗ s.toLinearMap).compr₂ σ
  have hN (x : U) (b : B) : N x b = σ b * Θ (antipode k x) - σ (b * φ (antipode k (s x))) := rfl
  have hpN (x : U) (b : B) : p (N x b) = 0 := by
    rw [hN, map_sub, map_mul, hσ', hσ', hΘ, hs, sub_self]
  refine ⟨fun j => -N.compr₂ (l j), fun i x y => LinearMap.ext fun b => ?_,
    fun i j => LinearMap.ext fun b => ?_⟩
  · have h1 : N (x * y) b = N y b * Θ (antipode k x) + N x (b * φ (antipode k (s y))) := by
      rw [hN, hN, hN, antipode_mul_antidistrib, map_mul Θ, map_mul s, antipode_mul_antidistrib,
        map_mul φ, sub_mul, ← mul_assoc, ← mul_assoc, sub_add_sub_cancel]
    change -l i (N (x * y) b) = -l i (N x (b * φ (antipode k (s y)))) +
      -l i (N y b) * φ (antipode k (s x))
    rw [h1, map_add, hl i _ _ (hpN _ _), hΘ, hs, neg_add_rev, neg_mul]
  · have h1 : N (c j) b = -∑ i, (if i = j then σ b else 0) * Θ (c i) := by
      rw [hN, map_antipode_eq_neg hp hp2 hs hΘ (hc j) (hc' j) (h0 j) (hε j), h0]
      simp
    change -l i (N (c j) b) = _
    rw [h1, map_neg, neg_neg, hl' i fun i => if i = j then σ b else 0]
    split
    exacts [hσ' b, map_zero p]

end StatementNotions.Thickening
