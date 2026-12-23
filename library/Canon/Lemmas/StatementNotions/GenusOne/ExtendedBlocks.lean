/-
Torsion in the twisted cocentre of an extended algebra is seen on its blocks.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TwistedBlocks
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Twisted commutators of an extended algebra with blocks

Let `S ⊗ F` be an extension of an algebra with blocks. An automorphism of `S ⊗ F` that fixes the
idempotent of a block acts on the extension of the block, and torsion in the twisted cocentre of
`S ⊗ F` is seen on the blocks of this kind.

## Main results

* `StatementNotions.GenusOne.exists_block_ringEquiv`: the automorphism of an extended block.
* `StatementNotions.GenusOne.mem_twistedCommutators_of_blocks_baseChange`
-/

open TensorProduct

namespace StatementNotions.GenusOne

variable {R S F : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring F] [Algebra R F]

/-- The kernel of an extended projection to a block. -/
theorem map_eq_zero_iff_mul {A : Type*} [Ring A] [Algebra R A] {e : F} (he : e * e = e)
    {p : F →ₐ[R] A} (hp : Function.Surjective p) (hpe : ∀ a, p a = 0 ↔ e * a = 0) (a : S ⊗[R] F) :
    Algebra.TensorProduct.map (.id S S) p a = 0 ↔ 1 ⊗ₜ e * a = 0 := by
  have h1 (a : F) : e * Function.surjInv hp (p a) = e * a := by
    rw [← sub_eq_zero, ← mul_sub, ← hpe, map_sub, Function.surjInv_eq hp, sub_self]
  let j : A →ₗ[R] F :=
    { toFun := fun x => e * Function.surjInv hp x
      map_add' := hp.forall₂.2 fun a b => by rw [← map_add, h1, h1, h1, mul_add]
      map_smul' := fun r => hp.forall.2 fun a => by
        rw [← map_smul, h1, h1, mul_smul_comm, RingHom.id_apply] }
  have h2 (a : S ⊗[R] F) :
      j.lTensor S (Algebra.TensorProduct.map (.id S S) p a) = 1 ⊗ₜ e * a := by
    induction a with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
    | tmul s a => simp [j, h1]
  refine ⟨fun h => by rw [← h2, h, map_zero], fun h => ?_⟩
  have h3 : p e = 1 := by
    rw [← sub_eq_zero, ← map_one p, ← map_sub, hpe, mul_sub, he, mul_one, sub_self]
  have h4 := congrArg (Algebra.TensorProduct.map (.id S S) p) h
  rwa [map_mul, Algebra.TensorProduct.map_tmul, h3, map_one, ← Algebra.TensorProduct.one_def,
    one_mul, map_zero] at h4

variable {θ : S ⊗[R] F ≃+* S ⊗[R] F}

/-- **The automorphism of a block** that an automorphism of an extended algebra fixes. -/
theorem exists_block_ringEquiv {A : Type*} [Ring A] [Algebra R A] {e : F} (he : e * e = e)
    {p : F →ₐ[R] A} (hp : Function.Surjective p) (hpe : ∀ a, p a = 0 ↔ e * a = 0)
    (hθ : θ (1 ⊗ₜ e) = 1 ⊗ₜ e) :
    ∃ θ' : S ⊗[R] A ≃+* S ⊗[R] A, ∀ a, θ' (Algebra.TensorProduct.map (.id S S) p a) =
      Algebra.TensorProduct.map (.id S S) p (θ a) := by
  let q : S ⊗[R] F →+* S ⊗[R] A := (Algebra.TensorProduct.map (.id S S) p).toRingHom
  have hq : Function.Surjective q :=
    Algebra.TensorProduct.map_surjective (.id S S) p Function.surjective_id hp
  have h0 (a) : q a = 0 ↔ 1 ⊗ₜ e * a = 0 := map_eq_zero_iff_mul he hp hpe a
  have h1 (a) : q (θ a) = 0 ↔ q a = 0 := by
    rw [h0, h0, ← map_eq_zero_iff θ θ.injective (x := 1 ⊗ₜ e * a), map_mul, hθ]
  have h2 (a) : q (θ.symm a) = 0 ↔ q a = 0 := by rw [← h1, θ.apply_symm_apply]
  let f := q.liftOfSurjective hq ⟨q.comp θ, fun a ha => (h1 a).2 ha⟩
  let g := q.liftOfSurjective hq ⟨q.comp θ.symm, fun a ha => (h2 a).2 ha⟩
  have hf (a) : f (q a) = q (θ a) := q.liftOfRightInverse_comp_apply _ _ _ a
  have hg (a) : g (q a) = q (θ.symm a) := q.liftOfRightInverse_comp_apply _ _ _ a
  exact ⟨.ofRingHom f g (RingHom.ext (hq.forall.2 fun a => by simp [hf, hg]))
    (RingHom.ext (hq.forall.2 fun a => by simp [hf, hg])), hf⟩

/-- **Torsion in the twisted cocentre of an extended algebra** is seen on the blocks that the
automorphism fixes. -/
theorem mem_twistedCommutators_of_blocks_baseChange {β : Type*} [Fintype β] {e : β → F}
    (he : ∀ b a, e b * a = a * e b) (he₁ : ∑ b, e b = 1)
    (he₂ : ∀ b b', e b * e b' = open Classical in if b = b' then e b else 0) {v : β → β}
    (hv : ∀ b, θ (1 ⊗ₜ e b) = 1 ⊗ₜ e (v b)) {A : β → Type*} [∀ b, Ring (A b)]
    [∀ b, Algebra R (A b)] (p : ∀ b, F →ₐ[R] A b) (hp : ∀ b, Function.Surjective (p b))
    (hpe : ∀ b a, p b a = 0 ↔ e b * a = 0) {s : S}
    (hs : ∀ b, v b = b → ∀ θ' : S ⊗[R] A b ≃+* S ⊗[R] A b,
      (∀ a, θ' (Algebra.TensorProduct.map (.id S S) (p b) a) =
        Algebra.TensorProduct.map (.id S S) (p b) (θ a)) →
      ∀ m, s • m ∈ twistedCommutators S (θ' : S ⊗[R] A b →+* S ⊗[R] A b) →
        m ∈ twistedCommutators S (θ' : S ⊗[R] A b →+* S ⊗[R] A b))
    {m : S ⊗[R] F} (hm : s • m ∈ twistedCommutators S (θ : S ⊗[R] F →+* S ⊗[R] F)) :
    m ∈ twistedCommutators S (θ : S ⊗[R] F →+* S ⊗[R] F) := by
  have he' (b) : e b * e b = e b := by rw [he₂, if_pos rfl]
  have h1 (b) : ∃ θ' : S ⊗[R] A b ≃+* S ⊗[R] A b, v b = b →
      ∀ a, θ' (Algebra.TensorProduct.map (.id S S) (p b) a) =
        Algebra.TensorProduct.map (.id S S) (p b) (θ a) := by
    by_cases hb : v b = b
    · exact (exists_block_ringEquiv (he' b) (hp b) (hpe b) (by rw [hv, hb])).imp
        fun _ h _ => h
    · exact ⟨.refl _, fun h => (hb h).elim⟩
  choose θ' hθ' using h1
  refine mem_twistedCommutators_of_blocks (e := fun b => (1 ⊗ₜ e b : S ⊗[R] F))
    (θ := (θ : S ⊗[R] F →+* S ⊗[R] F)) (fun b a => ?_) ?_ (fun b b' => ?_) hv
    (fun b => Algebra.TensorProduct.map (.id S S) (p b))
    (fun b => Algebra.TensorProduct.map_surjective (.id S S) (p b) Function.surjective_id (hp b))
    (fun b => map_eq_zero_iff_mul (he' b) (hp b) (hpe b)) (fun b => θ' b) hθ'
    (fun b hb => hs b hb (θ' b) (hθ' b hb)) hm
  · induction a with
    | zero => simp
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
    | tmul s a => simp [he]
  · rw [← TensorProduct.tmul_sum, he₁, Algebra.TensorProduct.one_def]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, he₂, one_mul]
    split_ifs <;> simp

end StatementNotions.GenusOne
