/-
Hopf algebras that are separated by finitely many characters.
-/
import Canon.Hopf.Ribbon
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# R-matrices of bicharacters

Let the elements of a Hopf algebra `A` over a field be separated by finitely many characters
`χ x : A → k` that are indexed by an abelian group, with `(χ x ⊗ χ y) Δ = χ (x + y)`.  So `A` is the
Hopf algebra of functions on a finite abelian group.  A tensor `R` whose values `(χ x ⊗ χ y) R` are
those of a bicharacter `b` is a universal R-matrix, and `A` is factorizable with it if and only if
`b x y * b y x` is non-degenerate.

## Main results

* `Supplements.SmallHopf.exists_productMap_eq`: a tensor with prescribed values at the pairs of
  characters.
* `Supplements.SmallHopf.isUniversalRMatrix_of_characters`: the R-matrix of a bicharacter.
* `Supplements.SmallHopf.isFactorizable_iff_of_characters`: when it is factorizable.
-/

open TensorProduct
open Algebra.TensorProduct (productMap productMap_apply_tmul)

noncomputable section

namespace Supplements.SmallHopf

section Characters

variable {k A B ι κ : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Characters that separate the elements of two algebras separate those of the tensor product. -/
theorem eq_zero_of_forall_productMap {χ : ι → A →ₐ[k] k} {ψ : κ → B →ₐ[k] k}
    (hχ : ∀ a, (∀ i, χ i a = 0) → a = 0) (hψ : ∀ b, (∀ j, ψ j b = 0) → b = 0) {t : A ⊗[k] B}
    (ht : ∀ i j, productMap (χ i) (ψ j) t = 0) : t = 0 := by
  have h1 (j : κ) : TensorProduct.rid k A ((ψ j).toLinearMap.lTensor A t) = 0 := by
    refine hχ _ fun i => (ht i j).symm.trans ?_ |>.symm
    clear ht
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [mul_comm]
  let b := Module.Basis.ofVectorSpace k A
  classical
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun c => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine hψ _ fun j => ?_
  have h2 (x : A ⊗[k] B) : ψ j (TensorProduct.equivFinsuppOfBasisLeft b x c) =
      b.repr (TensorProduct.rid k A ((ψ j).toLinearMap.lTensor A x)) c := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul a d => simp [mul_comm]
  rw [h2, h1, map_zero, Finsupp.zero_apply]

/-- For finitely many distinct characters there are elements on which one takes the value one and
the others vanish. -/
theorem exists_forall_eq_ite [Finite ι] [DecidableEq ι] {χ : ι → A →ₐ[k] k}
    (hχ : Function.Injective χ) (i : ι) : ∃ a : A, ∀ j, χ j a = if j = i then 1 else 0 := by
  have h1 : (χ i).toLinearMap ∉ Submodule.span k (Set.range fun j : {j // j ≠ i} =>
      (χ j).toLinearMap) := by
    have h := ((linearIndependent_algHom_toLinearMap k A k).comp χ hχ).notMem_span_image
      (s := {j | j ≠ i}) (x := i) (by simp)
    rwa [Set.image_eq_range] at h
  have h2 : ¬ (⨅ j : {j // j ≠ i}, LinearMap.ker (χ j).toLinearMap) ≤
      LinearMap.ker (χ i).toLinearMap := fun h => h1 (mem_span_of_iInf_ker_le_ker h)
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 h2
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha'
  refine ⟨(χ i a)⁻¹ • a, fun j => ?_⟩
  rw [map_smul, smul_eq_mul]
  split_ifs with h
  · rw [h, inv_mul_cancel₀ ha']
  · have := (Submodule.mem_iInf _).1 ha ⟨j, h⟩
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at this
    rw [this, mul_zero]

end Characters

section HopfAlgebra

variable {k A Λ : Type*} [Field k] [Ring A]

section

variable [Algebra k A] {χ : Λ → A →ₐ[k] k}

/-- Tensors with prescribed values at the pairs of characters. -/
theorem exists_productMap_eq [Finite (Set.range χ)] {c : Λ → Λ → k} (hc : ∀ x x' y y', χ x = χ x' →
    χ y = χ y' → c x y = c x' y') : ∃ t, ∀ x y, productMap (χ x) (χ y) t = c x y := by
  classical
  have := Fintype.ofFinite (Set.range χ)
  choose e he using exists_forall_eq_ite (χ := fun i : Set.range χ => i.1) Subtype.val_injective
  refine ⟨∑ i, ∑ j, c i.2.choose j.2.choose • e i ⊗ₜ e j, fun x y => ?_⟩
  have h1 (x : Λ) (i) : χ x (e i) = if ⟨_, x, rfl⟩ = i then 1 else 0 := he i ⟨_, x, rfl⟩
  simp only [map_sum, map_smul, productMap_apply_tmul, h1, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact hc _ _ _ _ (Exists.choose_spec (⟨x, rfl⟩ : ∃ z, χ z = χ x))
    (Exists.choose_spec (⟨y, rfl⟩ : ∃ z, χ z = χ y))

/-- Tensors are determined by their values at the pairs of separating characters. -/
theorem tensor_ext (hχ : ∀ a, (∀ x, χ x a = 0) → a = 0) {t t' : A ⊗[k] A}
    (h : ∀ x y, productMap (χ x) (χ y) t = productMap (χ x) (χ y) t') : t = t' :=
  sub_eq_zero.1 (eq_zero_of_forall_productMap hχ hχ fun x y => by rw [map_sub, h, sub_self])

end

variable [HopfAlgebra k A]

/-- The product of two characters, from its values on grouplike generators. -/
theorem productMap_comul_of_adjoin {S : Set A} (hS : Algebra.adjoin k S = ⊤)
    (hΔ : ∀ a ∈ S, Coalgebra.comul (R := k) a = a ⊗ₜ a) {f g h : A →ₐ[k] k}
    (H : ∀ a ∈ S, f a * g a = h a) (a : A) :
    productMap f g (Coalgebra.comul (R := k) a) = h a :=
  DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top hS
    (φ₁ := (productMap f g).comp (Bialgebra.comulAlgHom k A)) fun a ha => by
      rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hΔ a ha, productMap_apply_tmul, H a ha]) a

variable [AddCommGroup Λ] {χ : Λ → A →ₐ[k] k} (hχ : ∀ a, (∀ x, χ x a = 0) → a = 0)
  (hΔ : ∀ x y a, productMap (χ x) (χ y) (Coalgebra.comul (R := k) a) = χ (x + y) a)
  {b : Λ → Λ → kˣ} (hb : ∀ x y z, b (x + y) z = b x z * b y z)
  (hb' : ∀ x y z, b x (y + z) = b x y * b x z) {R : A ⊗[k] A}
  (hR : ∀ x y, productMap (χ x) (χ y) R = b x y)
include hχ hΔ hb hb' hR

/-- The tensor of a bicharacter is a universal R-matrix. -/
theorem isUniversalRMatrix_of_characters [Finite (Set.range χ)] : Hopf.IsUniversalRMatrix k R := by
  have h3 {t t' : (A ⊗[k] A) ⊗[k] A} (h : ∀ x y z, productMap (productMap (χ x) (χ y)) (χ z) t =
      productMap (productMap (χ x) (χ y)) (χ z) t') : t = t' :=
    sub_eq_zero.1 (eq_zero_of_forall_productMap (χ := fun x : Λ × Λ => productMap (χ x.1) (χ x.2))
      (fun a ha => eq_zero_of_forall_productMap hχ hχ fun x y => ha (x, y)) hχ fun x z => by
        rw [map_sub, h, sub_self])
  refine ⟨?_, fun a => ?_, ?_, ?_⟩
  · obtain ⟨R', hR'⟩ := exists_productMap_eq (χ := χ) (c := fun x y => ((b x y)⁻¹ : kˣ))
      fun x x' y y' hx hy => by
        have h1 : b x y = b x' y' := Units.ext (by rw [← hR, ← hR, hx, hy])
        rw [h1]
    exact ⟨⟨R, R', tensor_ext hχ fun x y => by rw [map_mul, hR, hR', map_one, Units.mul_inv],
      tensor_ext hχ fun x y => by rw [map_mul, hR, hR', map_one, Units.inv_mul]⟩, rfl⟩
  · have h1 (x y : Λ) (t : A ⊗[k] A) : productMap (χ x) (χ y) (TensorProduct.comm k A A t) =
        productMap (χ y) (χ x) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c => simp [mul_comm]
    exact tensor_ext hχ fun x y => by rw [map_mul, map_mul, h1, hΔ, hΔ, mul_comm, add_comm]
  · refine h3 fun x y z => ?_
    have h1 (t : A ⊗[k] A) : productMap (productMap (χ x) (χ y)) (χ z)
        ((Coalgebra.comul (R := k) (A := A)).rTensor A t) = productMap (χ (x + y)) (χ z) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c => rw [LinearMap.rTensor_tmul, productMap_apply_tmul, hΔ, productMap_apply_tmul]
    have h2 (t : A ⊗[k] A) : productMap (productMap (χ x) (χ y)) (χ z) (Hopf.leg13 k t) =
        productMap (χ x) (χ z) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c => simp [Hopf.leg13]
    have h3 (t : A ⊗[k] A) : productMap (productMap (χ x) (χ y)) (χ z) (Hopf.leg23 k t) =
        productMap (χ y) (χ z) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c => simp [Hopf.leg23]
    rw [map_mul, h1, h2, h3, hR, hR, hR, hb, Units.val_mul]
  · refine h3 fun x y z => ?_
    have h1 (t : A ⊗[k] A) : productMap (productMap (χ x) (χ y)) (χ z)
        ((TensorProduct.assoc k A A A).symm ((Coalgebra.comul (R := k) (A := A)).lTensor A t)) =
        productMap (χ x) (χ (y + z)) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c =>
        rw [LinearMap.lTensor_tmul, productMap_apply_tmul, ← hΔ]
        generalize Coalgebra.comul (R := k) c = s
        induction s with
        | zero => simp
        | add s t hs ht => simp only [tmul_add, map_add, hs, ht, mul_add]
        | tmul d e => simp [mul_assoc]
    have h2 (t : A ⊗[k] A) : productMap (productMap (χ x) (χ y)) (χ z) (Hopf.leg13 k t) =
        productMap (χ x) (χ z) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c => simp [Hopf.leg13]
    have h3 (t : A ⊗[k] A) : productMap (productMap (χ x) (χ y)) (χ z) (Hopf.leg12 k t) =
        productMap (χ x) (χ y) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c => simp [Hopf.leg12]
    rw [map_mul, h1, h2, h3, hR, hR, hR, hb', Units.val_mul, mul_comm]

/-- **The R-matrix of a bicharacter is factorizable** if and only if its double braiding is
non-degenerate on the characters. -/
theorem isFactorizable_iff_of_characters [Finite (Set.range χ)] :
    Hopf.IsFactorizable k R ↔ ∀ x, (∀ y, b x y * b y x = 1) → χ x = χ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, t = TensorProduct.comm k A A R * R := ⟨_, rfl⟩
  have hβ (x y : Λ) : productMap (χ x) (χ y) t = ((b x y * b y x : kˣ) : k) := by
    have h1 (t : A ⊗[k] A) : productMap (χ x) (χ y) (TensorProduct.comm k A A t) =
        productMap (χ y) (χ x) t := by
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a c => simp [mul_comm]
    rw [ht, map_mul, h1, hR, hR, Units.val_mul, mul_comm]
  -- the contractions of the first leg against the characters
  let g (x : Λ) : A := TensorProduct.lid k A ((χ x).toLinearMap.rTensor A t)
  have hg (x y : Λ) : χ y (g x) = ((b x y * b y x : kˣ) : k) := by
    rw [← hβ]
    change χ y (TensorProduct.lid k A ((χ x).toLinearMap.rTensor A t)) = _
    generalize t = t
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a c => simp
  have hf (f : Module.Dual k A) (x : Λ) :
      χ x (TensorProduct.rid k A (f.lTensor A t)) = f (g x) := by
    change _ = f (TensorProduct.lid k A ((χ x).toLinearMap.rTensor A t))
    generalize t = t
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a c => simp [mul_comm]
  have h0 (x : Λ) : b 0 x = 1 := by simpa using hb 0 0 x
  have h0' (x : Λ) : b x 0 = 1 := by simpa using hb' x 0 0
  refine ⟨fun h x hx => AlgHom.ext fun a => ?_, fun h =>
    ⟨isUniversalRMatrix_of_characters hχ hΔ hb hb' hR, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := h.bijective.2 a
    dsimp only
    rw [← ht, hf, hf]
    refine congrArg f (sub_eq_zero.1 (hχ _ fun y => ?_))
    rw [map_sub, hg, hg, hx, h0, h0', mul_one, sub_self]
  · classical
    have := Fintype.ofFinite (Set.range χ)
    choose r hr using fun i : Set.range χ => i.2
    choose e he using exists_forall_eq_ite (χ := fun i : Set.range χ => i.1) Subtype.val_injective
    have he' (a : A) : a = ∑ i : Set.range χ, i.1 a • e i := by
      refine sub_eq_zero.1 (hχ _ fun x => ?_)
      have h1 (i) : χ x (e i) = if ⟨_, x, rfl⟩ = i then 1 else 0 := he i ⟨_, x, rfl⟩
      simp [h1]
    have : FiniteDimensional k A := .of_surjective (Fintype.linearCombination k e) fun a =>
      ⟨fun i => i.1 a, (he' a).symm⟩
    -- the double braidings with representatives of the characters are linearly independent
    let φ (i : Set.range χ) : Multiplicative Λ →* k := (Units.coeHom k).comp
      { toFun := fun x => b x.toAdd (r i) * b (r i) x.toAdd
        map_one' := by simp [h0, h0']
        map_mul' := fun x y => by simp only [toAdd_mul, hb, hb', mul_mul_mul_comm] }
    have hφ : Function.Injective φ := fun i j hij => Subtype.ext ?_
    · let T : Module.Dual k A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ
        LinearMap.applyₗ t ∘ₗ LinearMap.lTensorHom A
      have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun f hf0 => by
        have h1 : ∑ i, f (e i) • (φ i : Multiplicative Λ → k) = 0 := by
          refine funext fun x => ?_
          have h2 : f (g x.toAdd) = 0 :=
            (hf f _).symm.trans ((congrArg (χ _) hf0).trans (map_zero _))
          rw [he' (g x.toAdd), map_sum] at h2
          rw [Finset.sum_apply, Pi.zero_apply, ← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, ← hr i, hg, smul_eq_mul, mul_comm]
          rfl
        have h3 := Fintype.linearIndependent_iff.1
          ((linearIndependent_monoidHom (Multiplicative Λ) k).comp φ hφ) _ h1
        refine LinearMap.ext fun a => ?_
        rw [he' a, map_sum]
        simp [h3]
      rw [← ht]
      exact ⟨hT, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq).1 hT⟩
    · have h1 : χ (r i - r j) = χ 0 := h _ fun y => by
        have h2 : b y (r i) * b (r i) y = b y (r j) * b (r j) y :=
          Units.ext (DFunLike.congr_fun hij (Multiplicative.ofAdd y))
        rw [← sub_add_cancel (r i) (r j), hb, hb', mul_mul_mul_comm, mul_eq_right] at h2
        rw [mul_comm, h2]
      rw [← hr i, ← hr j]
      refine AlgHom.ext fun a => ?_
      rw [← sub_add_cancel (r i) (r j), ← hΔ, h1, hΔ, zero_add]

end HopfAlgebra

end Supplements.SmallHopf
