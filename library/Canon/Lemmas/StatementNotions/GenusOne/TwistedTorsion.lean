/-
Torsion in the twisted cocentre of an order.
-/
import Canon.Lemmas.StatementNotions.GenusOne.DiagonalIdeal
import Canon.Lemmas.StatementNotions.GenusOne.NoTorsion
import Canon.Lemmas.StatementNotions.GenusOne.TwoOrders

/-!
# Torsion in twisted cocentres

Let `B` be an algebra that is flat over `R`, let `S` be a regular ring over `R`, and let `η` be an
endomorphism of `S ⊗[R] B` over an endomorphism `ψ` of `S`.  If `B` has projective dimension at most
`n` as a bimodule over central elements that `η` fixes, and the fixed points of `ψ` have codimension
at least `n`, then an element of `S` that vanishes on no component of codimension `n` is no zero
divisor on the twisted cocentre.

## Main results

* `StatementNotions.GenusOne.mem_twistedCommutators_of_smul_mem`: **no torsion** in the twisted
  cocentre.
-/

universe u

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace StatementNotions.GenusOne

section Bimodule

variable {R S A B : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Ring B]
  [Algebra R B] [Algebra A B]

variable (R S) in
theorem one_tmul_algebraMap_mul (z : A) (v : S ⊗[R] B) :
    1 ⊗ₜ algebraMap A B z * v = v * 1 ⊗ₜ algebraMap A B z := by
  induction v with
  | zero => simp
  | add v w hv hw => rw [mul_add, add_mul, hv, hw]
  | tmul s b => simp [Algebra.commutes]

/-- The right action of the enveloping algebra on the extension of the algebra, twisted by an
endomorphism. -/
def twistedAction (η : S ⊗[R] B →+* S ⊗[R] B)
    (hA : ∀ z : A, η (1 ⊗ₜ algebraMap A B z) = 1 ⊗ₜ algebraMap A B z) :
    B ⊗[A] Bᵐᵒᵖ →+ S ⊗[R] B →+ S ⊗[R] B :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
      (fun v => η (1 ⊗ₜ b.unop) * v * 1 ⊗ₜ a) fun v w => by rw [mul_add, add_mul]) fun b b' => by
        ext v
        simp [TensorProduct.tmul_add, add_mul]) fun a a' => by
      ext b v
      simp [TensorProduct.tmul_add, mul_add])
    fun z a b => by
      have h₁ : (1 : S) ⊗ₜ[R] (z • a) = 1 ⊗ₜ algebraMap A B z * 1 ⊗ₜ a := by
        simp [Algebra.smul_def]
      have h₂ : (1 : S) ⊗ₜ[R] (z • b.unop) = 1 ⊗ₜ algebraMap A B z * 1 ⊗ₜ b.unop := by
        simp [Algebra.smul_def]
      ext v
      simp only [AddMonoidHom.mk'_apply, unop_smul, h₁, h₂, map_mul, hA]
      rw [← mul_assoc, ← one_tmul_algebraMap_mul]
      simp only [mul_assoc]

theorem twistedAction_tmul (η : S ⊗[R] B →+* S ⊗[R] B)
    (hA : ∀ z : A, η (1 ⊗ₜ algebraMap A B z) = 1 ⊗ₜ algebraMap A B z) (a : B) (b : Bᵐᵒᵖ)
    (v : S ⊗[R] B) : twistedAction η hA (a ⊗ₜ b) v = η (1 ⊗ₜ b.unop) * v * 1 ⊗ₜ a := rfl

theorem twistedAction_mul (η : S ⊗[R] B →+* S ⊗[R] B)
    (hA : ∀ z : A, η (1 ⊗ₜ algebraMap A B z) = 1 ⊗ₜ algebraMap A B z) (x y : B ⊗[A] Bᵐᵒᵖ)
    (v : S ⊗[R] B) :
    twistedAction η hA (x * y) v = twistedAction η hA y (twistedAction η hA x v) := by
  induction x with
  | zero => simp
  | add x x' h h' => simp only [add_mul, map_add, AddMonoidHom.add_apply, h, h']
  | tmul a b =>
    induction y with
    | zero => simp
    | add y y' h h' => simp only [mul_add, map_add, AddMonoidHom.add_apply, h, h']
    | tmul a' b' =>
      have h₁ : (1 : S) ⊗ₜ[R] (a * a') = 1 ⊗ₜ a * 1 ⊗ₜ a' := by simp
      have h₂ : (1 : S) ⊗ₜ[R] (b'.unop * b.unop) = 1 ⊗ₜ b'.unop * 1 ⊗ₜ b.unop := by simp
      rw [Algebra.TensorProduct.tmul_mul_tmul, twistedAction_tmul, twistedAction_tmul,
        twistedAction_tmul, unop_mul, h₁, h₂, map_mul]
      simp only [mul_assoc]

theorem twistedAction_smul (η : S ⊗[R] B →+* S ⊗[R] B)
    (hA : ∀ z : A, η (1 ⊗ₜ algebraMap A B z) = 1 ⊗ₜ algebraMap A B z) (x : B ⊗[A] Bᵐᵒᵖ) (s : S)
    (v : S ⊗[R] B) : twistedAction η hA x (s • v) = s • twistedAction η hA x v := by
  induction x with
  | zero => simp
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h', smul_add]
  | tmul a b => rw [twistedAction_tmul, twistedAction_tmul, mul_smul_comm, smul_mul_assoc]

theorem twistedAction_diagonal (η : S ⊗[R] B →+* S ⊗[R] B)
    (hA : ∀ z : A, η (1 ⊗ₜ algebraMap A B z) = 1 ⊗ₜ algebraMap A B z) (b : B) (v : S ⊗[R] B) :
    twistedAction η hA (b ⊗ₜ 1 - 1 ⊗ₜ op b) v = v * 1 ⊗ₜ b - η (1 ⊗ₜ b) * v := by
  rw [map_sub, AddMonoidHom.sub_apply, twistedAction_tmul, twistedAction_tmul]
  simp [← Algebra.TensorProduct.one_def]

theorem twistedAction_mem (η : S ⊗[R] B →+* S ⊗[R] B)
    (hA : ∀ z : A, η (1 ⊗ₜ algebraMap A B z) = 1 ⊗ₜ algebraMap A B z) {x : B ⊗[A] Bᵐᵒᵖ}
    (hx : x ∈ diagonalIdeal A B) (v : S ⊗[R] B) :
    twistedAction η hA x v ∈ twistedCommutators S η := by
  induction hx using Submodule.span_induction generalizing v with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [twistedAction_diagonal, ← neg_mem_iff, neg_sub]
    exact Submodule.subset_span ⟨(_, _), rfl⟩
  | zero => simp
  | add x y _ _ h h' =>
    rw [map_add, AddMonoidHom.add_apply]
    exact Submodule.add_mem _ (h v) (h' v)
  | smul e x _ h =>
    rw [smul_eq_mul, twistedAction_mul]
    exact h _

variable (A) in
theorem diagonal_mul_comm (r : R) (x : B ⊗[A] Bᵐᵒᵖ) :
    (algebraMap R B r ⊗ₜ 1 - 1 ⊗ₜ op (algebraMap R B r)) * x =
      x * (algebraMap R B r ⊗ₜ 1 - 1 ⊗ₜ op (algebraMap R B r)) := by
  induction x with
  | zero => simp
  | add x x' h h' => rw [mul_add, add_mul, h, h']
  | tmul a b =>
    have h : op (algebraMap R B r) * b = b * op (algebraMap R B r) :=
      unop_injective (Algebra.commutes r b.unop).symm
    simp [sub_mul, mul_sub, Algebra.commutes, h]

attribute [local instance] TensorProduct.Algebra.module in
/-- **No torsion in the twisted cocentre** of an algebra `B` that is flat over `R` and of projective
dimension at most `n` as a bimodule. -/
theorem mem_twistedCommutators_of_smul_mem [Module.Flat R B] [IsNoetherianRing S]
    (hS : ∀ q : Ideal S, ∀ [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q)) {n : ℕ}
    (hB : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[A] Bᵐᵒᵖ) B) (n + 1))
    (ψ : S →+* S) (η : S ⊗[R] B →+* S ⊗[R] B) (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hA : ∀ z : A, η (1 ⊗ₜ algebraMap A B z) = 1 ⊗ₜ algebraMap A B z)
    (hψ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun r => ψ (algebraMap R S r) - algebraMap R S r))
    {f : S} (hf : ∀ q : Ideal S, q.IsPrime → (∀ r, ψ (algebraMap R S r) - algebraMap R S r ∈ q) →
      n ≤ q.height ∧ (f ∈ q → (n + 1 : ℕ) ≤ q.height)) {v : S ⊗[R] B}
    (hv : f • v ∈ twistedCommutators S η) : v ∈ twistedCommutators S η := by
  let _ : Module (B ⊗[A] Bᵐᵒᵖ)ᵐᵒᵖ (S ⊗[R] B) :=
    { smul e v := twistedAction η hA e.unop v
      one_smul v := by
        change η 1 * v * 1 = v
        simp
      mul_smul e e' v := twistedAction_mul η hA e'.unop e.unop v
      smul_zero e := map_zero (twistedAction η hA e.unop)
      smul_add e := map_add (twistedAction η hA e.unop)
      add_smul e e' v := DFunLike.congr_fun (map_add (twistedAction η hA) e.unop e'.unop) v
      zero_smul v := DFunLike.congr_fun (map_zero (twistedAction η hA)) v }
  have hE : ∀ (b : B) (v : S ⊗[R] B), op (b ⊗ₜ[A] (1 : Bᵐᵒᵖ) - 1 ⊗ₜ op b) • v =
      v * 1 ⊗ₜ b - η (1 ⊗ₜ b) * v := twistedAction_diagonal η hA
  have : SMulCommClass S (B ⊗[A] Bᵐᵒᵖ)ᵐᵒᵖ (S ⊗[R] B) :=
    ⟨fun s e v => (twistedAction_smul η hA e.unop s v).symm⟩
  have : SMulCommClass (B ⊗[A] Bᵐᵒᵖ)ᵐᵒᵖ S (S ⊗[R] B) := .symm _ _ _
  let V := Submodule.span S {w : S ⊗[R] B | ∃ r ∈ diagonalIdeal A B, ∃ u : S ⊗[R] B, op r • u = w}
  have hS₁ : ∀ (s : S) (v : S ⊗[R] B), s ⊗ₜ 1 * v = s • v := fun s v => (Algebra.smul_def s v).symm
  have hS₂ : ∀ (s : S) (v : S ⊗[R] B), v * s ⊗ₜ 1 = s • v := fun s v =>
    (Algebra.commutes s v).symm.trans (hS₁ s v)
  have h₁ : ∀ (r : R) (v : S ⊗[R] B), op (algebraMap R B r ⊗ₜ[A] (1 : Bᵐᵒᵖ) -
      1 ⊗ₜ op (algebraMap R B r)) • v = (algebraMap R S r - ψ (algebraMap R S r)) • v :=
    fun r v => by
      rw [hE, ← Algebra.TensorProduct.tmul_one_eq_one_tmul, hη, hS₁, hS₂, sub_smul]
  have hV : twistedCommutators S η = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · have h₂ : ∀ t ∈ Ideal.span (Set.range fun r => ψ (algebraMap R S r) - algebraMap R S r),
          ∀ v, t • v ∈ V := fun t ht => by
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨r, rfl⟩ := ht
          intro v
          rw [← neg_mem_iff, ← neg_smul, neg_sub, ← h₁]
          exact Submodule.subset_span ⟨_, Ideal.subset_span ⟨_, rfl⟩, v, rfl⟩
        | zero => simp
        | add t t' _ _ h h' => exact fun v => add_smul t t' v ▸ V.add_mem (h v) (h' v)
        | smul s t _ h => exact fun v => smul_assoc s t v ▸ V.smul_mem s (h v)
      rintro _ ⟨⟨x, y⟩, rfl⟩
      induction x with
      | zero => simp
      | add x x' h h' =>
        have := V.add_mem h h'
        simpa only [map_add, add_mul, mul_add, add_sub_add_comm, SetLike.mem_coe] using this
      | tmul s b =>
        have h₃ : s ⊗ₜ[R] b = s ⊗ₜ 1 * 1 ⊗ₜ b := by simp
        have h₄ : η (s ⊗ₜ b) * y - y * s ⊗ₜ b = (ψ s - s) • (η (1 ⊗ₜ b) * y) -
            s • (op (b ⊗ₜ[A] (1 : Bᵐᵒᵖ) - 1 ⊗ₜ op b) • y) := by
          rw [hE, h₃, map_mul, hη, ← mul_assoc y, hS₂, smul_mul_assoc, mul_assoc, hS₁, smul_sub,
            sub_smul]
          abel
        change η (s ⊗ₜ b) * y - y * s ⊗ₜ b ∈ V
        rw [h₄]
        exact V.sub_mem (h₂ _ (hψ s) _) (V.smul_mem s
          (Submodule.subset_span ⟨_, Ideal.subset_span ⟨b, rfl⟩, y, rfl⟩))
    · rintro _ ⟨r, hr, u, rfl⟩
      exact twistedAction_mem η hA hr u
  rw [hV] at hv ⊢
  exact mem_of_smul_mem (fun r => diagonal_mul_comm A r) h₁ hS
    (hasProjectiveDimensionLT_quotient hB) (fun r => Ideal.subset_span ⟨_, rfl⟩)
    (fun q hq hq' => hf q hq fun r => by
      rw [← neg_mem_iff, neg_sub]
      exact hq' r) hv

end Bimodule

end StatementNotions.GenusOne
