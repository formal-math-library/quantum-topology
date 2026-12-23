import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Amitsur complex of a semicosimplicial system of algebras

Let `A n` be algebras over `R` with cofaces `δ` and maps `v n : A 0 → A n` such that
`A 0 ⊗ A n → A (n + 1)`, by `v (n + 1)` and `δ 0`, is bijective and carries each coface to the
next one.  After tensoring with `A 0` the alternating complex is contracted by multiplication, so
for `A 0` faithfully flat and any module `M` the complex `A n ⊗ M` resolves `M`.  No
codegeneracies are needed.

## Main results

* `Algebra.exact_amitsur`: exactness in positive degrees.
* `Algebra.injective_and_exact_amitsur_zero`: `M` is the kernel of the first differential.
-/

open TensorProduct

namespace Algebra

variable {R : Type*} [CommRing R] {A : ℕ → Type*} [∀ n, CommRing (A n)] [∀ n, Algebra R (A n)]
  (δ : ∀ n, Fin (n + 2) → (A n →ₐ[R] A (n + 1))) (v : ∀ n, A 0 →ₐ[R] A n)
  (hδ : ∀ n (i : Fin (n + 2)) (b : A n), δ (n + 1) i.succ (δ n 0 b) = δ (n + 1) 0 (δ n i b))
  (hv : ∀ n (i : Fin (n + 2)) (a : A 0), δ (n + 1) i.succ (v (n + 1) a) = v (n + 2) a)
  (hv₀ : ∀ a : A 0, δ 0 1 a = v 1 a)
  (hbij : ∀ n, Function.Bijective (TensorProduct.productMap (v (n + 1)) (δ n 0)))
  (M : Type*) [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R (A 0)]

omit [Module.FaithfullyFlat R (A 0)] in
include hδ hv in
/-- The differential on a product. -/
theorem sum_cofaces_productMap (n : ℕ) (a : A 0) (b : A n) :
    (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • (δ (n + 1) i).toLinearMap) (v (n + 1) a * δ n 0 b) =
      δ (n + 1) 0 (v (n + 1) a * δ n 0 b) -
        v (n + 2) a *
          δ (n + 1) 0 ((∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (δ n i).toLinearMap) b) := by
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    map_sum, map_zsmul, Finset.mul_sum]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, hv, hδ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, mul_smul_comm]

omit [Module.FaithfullyFlat R (A 0)] in
include hδ hv hv₀ hbij in
/-- The differential squares to zero. -/
theorem sum_cofaces_comp (n : ℕ) :
    (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • (δ (n + 1) i).toLinearMap) ∘ₗ
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (δ n i).toLinearMap = 0 := by
  have h0 : ∀ a : A 0, (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (δ 0 i).toLinearMap) a =
      v 1 1 * δ 0 0 a - v 1 a * δ 0 0 1 := fun a => by
    simp [Fin.sum_univ_two, hv₀, sub_eq_add_neg]
  induction n with
  | zero =>
    refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, h0, map_sub, sum_cofaces_productMap δ v hδ hv,
      sum_cofaces_productMap δ v hδ hv, LinearMap.zero_apply]
    simp [hv₀]
  | succ n ih =>
    refine LinearMap.ext fun x => ?_
    obtain ⟨t, rfl⟩ := (hbij n).2 x
    induction t using _root_.TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add, LinearMap.zero_apply] at hs ht ⊢
      rw [hs, ht, add_zero]
    | tmul a b =>
      have h1 := LinearMap.congr_fun ih b
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
      rw [LinearMap.comp_apply, LinearMap.zero_apply, TensorProduct.productMap_apply_tmul,
        sum_cofaces_productMap δ v hδ hv, map_sub]
      have key : ∀ z : A (n + 1), δ (n + 1) 0 z = v (n + 2) 1 * δ (n + 1) 0 z := fun z => by simp
      rw [key, sum_cofaces_productMap δ v hδ hv, sum_cofaces_productMap δ v hδ hv,
        sum_cofaces_productMap δ v hδ hv, h1]
      simp [map_sub]

omit [∀ n, CommRing (A n)] [∀ n, Algebra R (A n)] [Module.FaithfullyFlat R (A 0)] in
/-- Tensoring a combination of maps combines their tensor products. -/
theorem sum_zsmul_rTensor {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] {ι : Type*} [Fintype ι] (c : ι → ℤ) (f : ι → P →ₗ[R] Q) :
    ∑ i, c i • (f i).rTensor M = (∑ i, c i • f i).rTensor M := by
  simp only [← LinearMap.coe_rTensorHom, map_sum, map_zsmul]

omit [∀ n, CommRing (A n)] [∀ n, Algebra R (A n)] [Module.FaithfullyFlat R (A 0)] in
/-- A pair of maps with a contraction after a faithfully flat base change stays exact after
tensoring with any module. -/
theorem exact_rTensor_of_contraction {S P Q L : Type*} [AddCommGroup S] [Module R S]
    [Module.FaithfullyFlat R S] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup L] [Module R L] (f : P →ₗ[R] Q) (g : Q →ₗ[R] L) (hgf : g ∘ₗ f = 0)
    (h : S ⊗[R] Q →ₗ[R] S ⊗[R] P) (h' : S ⊗[R] L →ₗ[R] S ⊗[R] Q)
    (hid : f.lTensor S ∘ₗ h + h' ∘ₗ g.lTensor S = LinearMap.id) :
    Function.Exact (f.rTensor M) (g.rTensor M) := by
  refine (Module.FaithfullyFlat.lTensor_exact_iff_exact R S _ _).1 fun y => ⟨fun hy => ?_, ?_⟩
  · have hf : ∀ z, (f.rTensor M).lTensor S (_root_.TensorProduct.assoc R S P M z) =
        _root_.TensorProduct.assoc R S Q M ((f.lTensor S).rTensor M z) :=
      LinearMap.congr_fun (_root_.TensorProduct.ext_threefold fun _ _ _ => rfl :
        (f.rTensor M).lTensor S ∘ₗ (_root_.TensorProduct.assoc R S P M).toLinearMap =
          (_root_.TensorProduct.assoc R S Q M).toLinearMap ∘ₗ (f.lTensor S).rTensor M)
    have hg : ∀ z, (g.rTensor M).lTensor S (_root_.TensorProduct.assoc R S Q M z) =
        _root_.TensorProduct.assoc R S L M ((g.lTensor S).rTensor M z) :=
      LinearMap.congr_fun (_root_.TensorProduct.ext_threefold fun _ _ _ => rfl :
        (g.rTensor M).lTensor S ∘ₗ (_root_.TensorProduct.assoc R S Q M).toLinearMap =
          (_root_.TensorProduct.assoc R S L M).toLinearMap ∘ₗ (g.lTensor S).rTensor M)
    obtain ⟨z, rfl⟩ := (_root_.TensorProduct.assoc R S Q M).surjective y
    rw [hg, LinearEquiv.map_eq_zero_iff] at hy
    refine ⟨_root_.TensorProduct.assoc R S P M (h.rTensor M z), (hf _).trans (congrArg _ ?_)⟩
    have hz := LinearMap.congr_fun (congrArg (LinearMap.rTensor M) hid) z
    simp only [LinearMap.rTensor_add, LinearMap.rTensor_comp, LinearMap.add_apply,
      LinearMap.comp_apply, hy, map_zero, add_zero, LinearMap.rTensor_id, LinearMap.id_apply] at hz
    exact hz
  · rintro ⟨z, rfl⟩
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.rTensor_comp, hgf, LinearMap.rTensor_zero,
      LinearMap.lTensor_zero, LinearMap.zero_apply]

omit [Module.FaithfullyFlat R (A 0)] in
include hbij in
/-- Multiplication contracts: it takes `a ⊗ v a' * δ 0 b` to `a * a' ⊗ b`. -/
theorem exists_contraction (n : ℕ) :
    ∃ h : A 0 ⊗[R] A (n + 1) →ₗ[R] A 0 ⊗[R] A n,
      ∀ a a' b, h (a ⊗ₜ (v (n + 1) a' * δ n 0 b)) = (a * a') ⊗ₜ b := by
  let e := LinearEquiv.ofBijective (TensorProduct.productMap (v (n + 1)) (δ n 0)).toLinearMap
    (hbij n)
  refine ⟨(LinearMap.mul' R (A 0)).rTensor (A n) ∘ₗ
    (_root_.TensorProduct.assoc R (A 0) (A 0) (A n)).symm.toLinearMap ∘ₗ
      e.symm.toLinearMap.lTensor (A 0),
    fun a a' b => ?_⟩
  have he : e.symm (v (n + 1) a' * δ n 0 b) = a' ⊗ₜ b :=
    e.symm_apply_eq.2 (TensorProduct.productMap_apply_tmul _ _ a' b).symm
  simp [he]

include hδ hv hv₀ hbij in
/-- **The Amitsur complex is exact in positive degrees.** -/
theorem exact_amitsur (n : ℕ) :
    Function.Exact ⇑(∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (δ n i).toLinearMap.rTensor M)
      ⇑(∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • (δ (n + 1) i).toLinearMap.rTensor M) := by
  rw [sum_zsmul_rTensor, sum_zsmul_rTensor]
  obtain ⟨h, hh⟩ := exists_contraction δ v hbij n
  obtain ⟨h', hh'⟩ := exists_contraction δ v hbij (n + 1)
  refine exact_rTensor_of_contraction M _ _ (sum_cofaces_comp δ v hδ hv hv₀ hbij n) h h' ?_
  refine _root_.TensorProduct.ext' fun a x => ?_
  obtain ⟨t, rfl⟩ := (hbij n).2 x
  induction t using _root_.TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    rw [map_add, _root_.TensorProduct.tmul_add]
    simp only [map_add] at hs ht ⊢
    rw [hs, ht]
  | tmul a' b =>
    rw [TensorProduct.productMap_apply_tmul]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, hh,
      LinearMap.id_apply]
    rw [sum_cofaces_productMap δ v hδ hv, _root_.TensorProduct.tmul_sub, map_sub, hh']
    have h1 := hh' a 1 (v (n + 1) a' * δ n 0 b)
    rw [map_one, one_mul, mul_one] at h1
    rw [h1, add_sub_cancel]

include hv₀ hbij in
/-- **The module is the kernel of the first differential.** -/
theorem injective_and_exact_amitsur_zero :
    Function.Injective (fun m : M => (1 : A 0) ⊗ₜ[R] m) ∧
      Function.Exact (fun m : M => (1 : A 0) ⊗ₜ[R] m)
        ⇑(∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (δ 0 i).toLinearMap.rTensor M) := by
  rw [sum_zsmul_rTensor]
  refine ⟨Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := A 0) M, ?_⟩
  obtain ⟨h', hh'⟩ := exists_contraction δ v hbij 0
  have hd : ∀ a : A 0, (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (δ 0 i).toLinearMap) a =
      v 1 1 * δ 0 0 a - v 1 a * δ 0 0 1 := fun a => by
    simp [Fin.sum_univ_two, hv₀, sub_eq_add_neg]
  have h := exact_rTensor_of_contraction M (Algebra.linearMap R (A 0))
    (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (δ 0 i).toLinearMap)
    (LinearMap.ext fun r => by
      have h1 : ∀ i, δ 0 i (algebraMap R (A 0) r) = algebraMap R (A 1) r := fun i =>
        (δ 0 i).commutes r
      simp [Fin.sum_univ_two, h1])
    ((_root_.TensorProduct.rid R (A 0)).symm.toLinearMap ∘ₗ LinearMap.mul' R (A 0)) h'
    (_root_.TensorProduct.ext' fun a a' => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, hd,
        _root_.TensorProduct.tmul_sub, map_sub, hh']
      simp)
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (h y).1 hy
    refine ⟨_root_.TensorProduct.lid R M z, ?_⟩
    rw [← hz]
    show (1 : A 0) ⊗ₜ[R] _root_.TensorProduct.lid R M z = (Algebra.linearMap R (A 0)).rTensor M z
    clear hz hy
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, _root_.TensorProduct.tmul_add, hs, ht, map_add]
    | tmul r m =>
      simp [_root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul',
        Algebra.algebraMap_eq_smul_one]
  · rintro ⟨m, rfl⟩
    exact (h _).2 ⟨(1 : R) ⊗ₜ m, by simp⟩

end Algebra
