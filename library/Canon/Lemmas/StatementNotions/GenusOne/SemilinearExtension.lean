/-
Semilinear automorphisms of an extension.
-/
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Semilinear automorphisms of an extension

Lemmas only.

## Main results

* `StatementNotions.GenusOne.exists_ringEquiv_forall_tmul`: automorphisms of `S` and of `K` that agree
  on `B` give one of `S ⊗ (R ⊗ K)`.
-/

open TensorProduct

namespace StatementNotions.GenusOne

variable {B R S K T : Type*} [CommRing B] [CommRing R] [CommRing S] [CommRing K] [CommRing T]
  [Algebra B R] [Algebra R S] [Algebra B K]

/-- Ring homomorphisms from `S` and from `K` that agree on `B` give one from `S ⊗ (R ⊗ K)`. -/
private theorem exists_ringHom_forall_tmul {f : S →+* T} {g : K →+* T}
    (h : ∀ b, f (algebraMap R S (algebraMap B R b)) = g (algebraMap B K b)) :
    ∃ F : S ⊗[R] (R ⊗[B] K) →+* T, ∀ s r y,
      F (s ⊗ₜ (r ⊗ₜ y)) = f (s * algebraMap R S r) * g y := by
  let _ : Algebra R T := (f.comp (algebraMap R S)).toAlgebra
  let _ : Algebra B T := (g.comp (algebraMap B K)).toAlgebra
  have : IsScalarTower B R T := .of_algebraMap_eq fun b => (h b).symm
  let f' : S →ₐ[R] T := ⟨f, fun _ => rfl⟩
  let g' : K →ₐ[B] T := ⟨g, fun _ => rfl⟩
  refine ⟨(Algebra.TensorProduct.lift f' (Algebra.TensorProduct.lift (Algebra.ofId R T) g'
    fun _ _ => .all _ _) fun _ _ => .all _ _).toRingHom, fun s r y => ?_⟩
  rw [map_mul, mul_assoc]
  rfl

/-- **Semilinear automorphisms of an extension**: automorphisms of `S` and of `K` that agree on `B`
give one of `S ⊗ (R ⊗ K)`. -/
theorem exists_ringEquiv_forall_tmul {σ : B ≃+* B} {ψ : S ≃+* S} {v : K ≃+* K}
    (hψ : ∀ b, ψ (algebraMap R S (algebraMap B R b)) = algebraMap R S (algebraMap B R (σ b)))
    (hv : ∀ b, v (algebraMap B K b) = algebraMap B K (σ b)) :
    ∃ κ : S ⊗[R] (R ⊗[B] K) ≃+* S ⊗[R] (R ⊗[B] K), ∀ s r y,
      κ (s ⊗ₜ (r ⊗ₜ y)) = ψ (s * algebraMap R S r) ⊗ₜ (1 ⊗ₜ v y) := by
  have key {σ : B ≃+* B} {ψ : S ≃+* S} {v : K ≃+* K}
      (hψ : ∀ b, ψ (algebraMap R S (algebraMap B R b)) = algebraMap R S (algebraMap B R (σ b)))
      (hv : ∀ b, v (algebraMap B K b) = algebraMap B K (σ b)) :
      ∃ κ : S ⊗[R] (R ⊗[B] K) →+* S ⊗[R] (R ⊗[B] K), ∀ s r y,
        κ (s ⊗ₜ (r ⊗ₜ y)) = ψ (s * algebraMap R S r) ⊗ₜ (1 ⊗ₜ v y) := by
    obtain ⟨F, hF⟩ := exists_ringHom_forall_tmul (B := B) (R := R) (K := K)
      (f := Algebra.TensorProduct.includeLeftRingHom.comp (ψ : S →+* S))
      (g := (Algebra.TensorProduct.includeRight : R ⊗[B] K →ₐ[R] S ⊗[R] (R ⊗[B] K)).toRingHom.comp
        ((Algebra.TensorProduct.includeRight : K →ₐ[B] R ⊗[B] K).toRingHom.comp (v : K →+* K)))
      fun b => by
        change ψ _ ⊗ₜ[R] (1 : R ⊗[B] K) = 1 ⊗ₜ[R] (1 ⊗ₜ[B] v _)
        rw [hψ, hv]
        exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap B R (σ b))).trans
          (congrArg (1 ⊗ₜ[R] ·) (Algebra.TensorProduct.tmul_one_eq_one_tmul (σ b)))
    refine ⟨F, fun s r y => (hF s r y).trans ?_⟩
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul]; rfl)
  have hext {F : S ⊗[R] (R ⊗[B] K) →+* S ⊗[R] (R ⊗[B] K)}
      (hF : ∀ s r y, F (s ⊗ₜ (r ⊗ₜ y)) = s ⊗ₜ (r ⊗ₜ y)) : F = .id _ := by
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero F
    | add x x' hx hx' => exact (map_add F x x').trans (congrArg₂ _ hx hx')
    | tmul s x =>
      induction x using TensorProduct.induction_on with
      | zero => rw [tmul_zero, map_zero, map_zero]
      | add x x' hx hx' => rw [tmul_add, map_add, hx, hx', map_add]
      | tmul r y => exact hF s r y
  obtain ⟨κ, hκ⟩ := key hψ hv
  obtain ⟨κ', hκ'⟩ := key (σ := σ.symm) (ψ := ψ.symm) (v := v.symm)
    (fun b => by rw [RingEquiv.symm_apply_eq, hψ, σ.apply_symm_apply])
    fun b => by rw [RingEquiv.symm_apply_eq, hv, σ.apply_symm_apply]
  have hone (s : S) (r : R) (y : K) : (s * algebraMap R S r) ⊗ₜ[R] (1 ⊗ₜ[B] y) = s ⊗ₜ (r ⊗ₜ y) := by
    rw [mul_comm, ← Algebra.smul_def, smul_tmul, smul_tmul', smul_eq_mul, mul_one]
  exact ⟨.ofRingHom κ κ' (hext fun s r y => by simp [hκ, hκ', hone])
    (hext fun s r y => by simp [hκ, hκ', hone]), hκ⟩

end StatementNotions.GenusOne
