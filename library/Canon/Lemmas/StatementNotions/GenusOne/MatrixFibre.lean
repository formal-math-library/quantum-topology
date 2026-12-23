/-
Endomorphisms of a module that are fractions at a generic point.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreField
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreRank
import Canon.Lemmas.StatementNotions.AzumayaFibre.GenericScalar
import Canon.Lemmas.StatementNotions.GenusOne.IndependentPoints

/-!
# Endomorphisms that are fractions at a generic point

Let an algebra `A` over `B` have a matrix algebra as its fibre at a closed point of `B`, and let `L`
be a field over `B` whose point specialises to this point.  Over `L` an endomorphism of a module
over `A` that commutes with two families of endomorphisms is a scalar, if these families are generic
functions on a torus.  So it is a fraction of elements of `B`.

## Main result

* `StatementNotions.GenusOne.exists_smul_eq_smul_of_powerInvariants`
-/

open AddMonoidAlgebra Module TensorProduct

noncomputable section

namespace StatementNotions.GenusOne

/-- **Endomorphisms that commute with generic functions on a torus** are fractions of elements of
the base, if the fibre of the algebra at a closed point is a matrix algebra. -/
theorem exists_smul_eq_smul_of_powerInvariants {k Λ X B A M L : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {l : ℕ} (hl : l ≠ 0) [AddCommGroup X] [Module.Free ℤ X]
    {p₁ p₂ : Λ →+ X} (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂)
    [CommRing B] [Algebra k B] [Ring A] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
    [Module.Finite B A] (hBA : Function.Injective (algebraMap B A)) [AddCommGroup M] [Module k M]
    [Module B M] [Module A M] [IsScalarTower k B M] [IsScalarTower B A M] [Module.Finite A M]
    {χ : B →ₐ[k] k} {n : ℕ} (hn : n ≠ 0) {θ : A →ₐ[k] Matrix (Fin n) (Fin n) k}
    (hθ : Function.Surjective θ) (hχ : ∀ b, θ (algebraMap B A b) = algebraMap k _ (χ b))
    (hker : ∀ a, θ a = 0 → a ∈ Ideal.map (algebraMap B A) (RingHom.ker χ))
    (hM : finrank k (M ⧸ (RingHom.ker χ • ⊤ : Submodule B M)) ≤ n * l ^ finrank ℤ X)
    [Field L] [Algebra k L] {j : B →ₐ[k] L} (hj : RingHom.ker j ≤ RingHom.ker χ)
    (hred : ∃ f, j f ≠ 0 ∧ ∀ a, j a = 0 → ∀ m : M, (f * a) • m = 0)
    (hne : ∀ a : B, (∀ m : M, a • m = 0) → j a = 0) {τ₁ τ₂ : AddMonoidAlgebra k Λ →ₐ[k] L}
    (hτ : ∀ x y, (∃ u, τ₁ (single x 1) * τ₂ (single y 1) = u ^ l) ↔
      (∃ a, p₁ x = l • a) ∧ ∃ b, p₂ y = l • b)
    (hW₁ : ∀ w ∈ W, (∀ x, τ₁ (single (w x) 1) = τ₁ (single x 1)) → ∃ N, N.Coprime l ∧ w ^ N = 1)
    (hW₂ : ∀ w ∈ W, (∀ x, τ₂ (single (w x) 1) = τ₂ (single x 1)) → ∃ N, N.Coprime l ∧ w ^ N = 1)
    {f₁ f₂ : torusInvariants k W →+* Module.End A M}
    (hf₁ : ∀ f : torusInvariants k W, ∃ b, j b = τ₁ f ∧ ∀ m, f₁ (powerInvariants W l f) m = b • m)
    (hf₂ : ∀ f : torusInvariants k W, ∃ b, j b = τ₂ f ∧ ∀ m, f₂ (powerInvariants W l f) m = b • m)
    {z : Module.End A M} (hz₁ : ∀ f, Commute z (f₁ f)) (hz₂ : ∀ f, Commute z (f₂ f)) :
    ∃ a b : B, j a ≠ 0 ∧ ∀ m, a • z m = b • m := by
  let _ : Algebra B L := j.toRingHom.toAlgebra
  have : Module.Finite B M := .trans A M
  obtain ⟨_, _, hA⟩ := isSimpleRing_tensorProduct_of_fibre hBA hn hθ hχ hker (L := L) hj
  have := nontrivial_tensorProduct_of_forall_smul_eq_zero (L := L) hne
  -- the module over the base change of the algebra
  let ψ₀ := (Module.End.baseChangeHom B L M).comp (Algebra.lsmul B B M : A →ₐ[B] Module.End B M)
  have hψ₀ (c : L) (a : A) : Commute (Algebra.ofId L _ c) (ψ₀ a) := Algebra.commutes _ _
  let ψ : L ⊗[B] A →ₐ[L] Module.End L (L ⊗[B] M) := Algebra.TensorProduct.lift _ ψ₀ hψ₀
  let _ : Module (L ⊗[B] A) (L ⊗[B] M) := Module.compHom _ ψ.toRingHom
  have hψ (c : L) (a : A) (d : L) (m : M) :
      (c ⊗ₜ[B] a : L ⊗[B] A) • (d ⊗ₜ[B] m : L ⊗[B] M) = (c * d) ⊗ₜ (a • m) := by
    refine (LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul _ ψ₀ hψ₀ c a) (d ⊗ₜ m)).trans ?_
    exact smul_tmul' c d (a • m)
  have : IsScalarTower L (L ⊗[B] A) (L ⊗[B] M) := ⟨fun c s x => by
    change ψ (c • s) x = c • ψ s x
    rw [map_smul, LinearMap.smul_apply]⟩
  -- its endomorphisms
  have hu (u : Module.End A M) (s : L ⊗[B] A) (x : L ⊗[B] M) :
      (u.restrictScalars B).baseChange L (s • x) = s • (u.restrictScalars B).baseChange L x := by
    induction s with
    | zero => rw [zero_smul, map_zero, zero_smul]
    | add s t hs ht => rw [add_smul, map_add, hs, ht, add_smul]
    | tmul c a =>
      induction x with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
      | tmul d m =>
        rw [hψ, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hψ]
        exact congrArg _ (map_smul u a m)
  let T : Module.End A M →+* Module.End (L ⊗[B] A) (L ⊗[B] M) :=
    { toFun u := { (u.restrictScalars B).baseChange L with map_smul' := hu u }
      map_one' := LinearMap.ext fun x => LinearMap.congr_fun LinearMap.baseChange_id x
      map_mul' u v := LinearMap.ext fun x => LinearMap.congr_fun
        (LinearMap.baseChange_comp (A := L) (v.restrictScalars B) (u.restrictScalars B)) x
      map_zero' := LinearMap.ext fun x => LinearMap.congr_fun (LinearMap.baseChange_zero (A := L)) x
      map_add' u v := LinearMap.ext fun x => LinearMap.congr_fun
        (LinearMap.baseChange_add (A := L) (u.restrictScalars B) (v.restrictScalars B)) x }
  have hf {τ : AddMonoidAlgebra k Λ →ₐ[k] L} {f' : torusInvariants k W →+* Module.End A M}
      (h : ∀ f : torusInvariants k W, ∃ b, j b = τ f ∧
        ∀ m, f' (powerInvariants W l f) m = b • m) (f) (x : L ⊗[B] M) :
      (T.comp f') (powerInvariants W l f) x = τ f • x := by
    obtain ⟨b, hb, h⟩ := h f
    induction x with
    | zero => rw [map_zero, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | tmul d m =>
      refine (congrArg (d ⊗ₜ[B] ·) (h m)).trans ?_
      rw [← smul_tmul, ← hb]
      rfl
  have hM' : finrank L (L ⊗[B] M) ^ 2 ≤ finrank L (L ⊗[B] A) * (l ^ finrank ℤ X) ^ 2 := by
    rw [hA, ← mul_pow]
    exact Nat.pow_le_pow_left ((finrank_tensorProduct_le_of_ker_le χ hj).trans hM) 2
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul_of_powerInvariants hl hp₁ hp₂ hM' hτ hW₁ hW₂
    (hf hf₁) (hf hf₂) (z := T z) (fun f => (hz₁ f).map T) fun f => (hz₂ f).map T
  exact exists_smul_eq_smul_of_lTensor hred hne (z := z.restrictScalars B) hc

end StatementNotions.GenusOne

end
