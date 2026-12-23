/-
Two-cocycles of an augmented algebra with trivial coefficients.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Two-cocycles with trivial coefficients

Let `H` be an algebra over a field `k` with an augmentation `ε`.  A bilinear map `τ` on `H` with
values in a vector space `N` is a two-cocycle if
`ε(a) τ(b, c) + τ(a, b c) = τ(a b, c) + ε(c) τ(a, b)`.

## Main results

* `StatementNotions.Thickening.exists_normalized`: a coboundary makes a cocycle vanish on a finite
  group.
* `StatementNotions.Thickening.exists_extension`: the extension of `H` by `N` that belongs to a
  cocycle.
-/

universe u v

noncomputable section

namespace StatementNotions.Thickening

variable {k : Type*} {H : Type u} {N : Type v} [Field k] [Ring H] [Algebra k H] [AddCommGroup N]
  [Module k N] {ε : H →ₐ[k] k}

/-- Changing a cocycle by a coboundary. -/
private theorem exists_add_coboundary {τ : H →ₗ[k] H →ₗ[k] N}
    (hτ : ∀ a b d, ε a • τ b d + τ a (b * d) = τ (a * b) d + ε d • τ a b) (c : H →ₗ[k] N) :
    ∃ τ' : H →ₗ[k] H →ₗ[k] N,
      (∀ a b, τ' a b = τ a b + c (a * b) - ε a • c b - ε b • c a) ∧
      ∀ a b d, ε a • τ' b d + τ' a (b * d) = τ' (a * b) d + ε d • τ' a b := by
  have h (a b) : (τ + (LinearMap.mul k H).compr₂ c - ε.toLinearMap.smulRight c -
      (ε.toLinearMap.smulRight c).flip) a b = τ a b + c (a * b) - ε a • c b - ε b • c a := rfl
  refine ⟨_, h, fun a b d => ?_⟩
  have h1 := hτ a b d
  simp only [h, map_mul, mul_assoc]
  linear_combination (norm := module) h1

/-- **Normalisation**: a coboundary makes a cocycle vanish on a finite group on which the
augmentation is one. -/
theorem exists_normalized {T : Type*} [Group T] [Fintype T] (hT : (Fintype.card T : k) ≠ 0)
    {g : T →* H} (hg : ∀ t, ε (g t) = 1) {τ : H →ₗ[k] H →ₗ[k] N}
    (hτ : ∀ a b d, ε a • τ b d + τ a (b * d) = τ (a * b) d + ε d • τ a b) :
    ∃ (c : H →ₗ[k] N) (τ' : H →ₗ[k] H →ₗ[k] N),
      (∀ a b, τ' a b = τ a b + c (a * b) - ε a • c b - ε b • c a) ∧
      (∀ a b d, ε a • τ' b d + τ' a (b * d) = τ' (a * b) d + ε d • τ' a b) ∧
      ∀ t a, τ' (g t) a = 0 ∧ τ' a (g t) = 0 := by
  -- first on the right
  let c₁ : H →ₗ[k] N := (Fintype.card T : k)⁻¹ • ∑ t, τ.flip (g t)
  have hc₁ (a) : c₁ a = (Fintype.card T : k)⁻¹ • ∑ t, τ a (g t) := by simp [c₁]
  obtain ⟨τ₁, h₁, hτ₁⟩ := exists_add_coboundary hτ c₁
  have h0 (t a) : τ₁ a (g t) = 0 := by
    have e := Finset.sum_congr rfl fun t' (_ : t' ∈ Finset.univ) => hτ a (g t) (g t')
    simp only [hg, one_smul, ← map_mul, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k] at e
    rw [Fintype.sum_equiv (Equiv.mulLeft t) (fun t' => τ a (g (t * t'))) (fun t' => τ a (g t'))
      fun _ => rfl] at e
    have e' := congrArg ((Fintype.card T : k)⁻¹ • ·) e
    simp only [smul_add, inv_smul_smul₀ hT] at e'
    rw [h₁, hg, one_smul, hc₁, hc₁, hc₁]
    linear_combination (norm := module) -e'
  -- then on the left
  let c₂ : H →ₗ[k] N := (Fintype.card T : k)⁻¹ • ∑ t, τ₁ (g t)
  have hc₂ (a) : c₂ a = (Fintype.card T : k)⁻¹ • ∑ t, τ₁ (g t) a := by simp [c₂]
  obtain ⟨τ₂, h₂, hτ₂⟩ := exists_add_coboundary hτ₁ c₂
  refine ⟨c₁ + c₂, τ₂, fun a b => ?_, hτ₂, fun t a => ⟨?_, ?_⟩⟩
  · rw [h₂, h₁]
    simp only [LinearMap.add_apply]
    module
  · have e := Finset.sum_congr rfl fun t' (_ : t' ∈ Finset.univ) => hτ₁ (g t') (g t) a
    simp only [hg, one_smul, ← map_mul, Finset.sum_add_distrib, h0, smul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k] at e
    rw [Fintype.sum_equiv (Equiv.mulRight t) (fun t' => τ₁ (g (t' * t)) a) (fun t' => τ₁ (g t') a)
      fun _ => rfl] at e
    have e' := congrArg ((Fintype.card T : k)⁻¹ • ·) e
    simp only [smul_add, inv_smul_smul₀ hT] at e'
    rw [h₂, hg, one_smul, hc₂, hc₂, hc₂]
    simp only [h0, Finset.sum_const_zero, smul_zero]
    linear_combination (norm := module) e'
  · have e (t') : τ₁ (g t') (a * g t) = τ₁ (g t') a := by
      have h := hτ₁ (g t') a (g t)
      rwa [h0, h0, smul_zero, zero_add, zero_add, hg, one_smul] at h
    rw [h₂, hg, one_smul, hc₂, hc₂, hc₂]
    simp only [h0, Finset.sum_const_zero, smul_zero, e]
    module

variable (ε) in
/-- The operators on `N × H` that belong to a cocycle. -/
private def cocycleEnd (τ : H →ₗ[k] H →ₗ[k] N) : H × N →ₗ[k] Module.End k (N × H) :=
  LinearMap.mk₂ k (fun a x => (ε a.1 • x.1 + ε x.2 • a.2 + τ a.1 x.2, a.1 * x.2))
    (fun a b x => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, add_mul, Prod.mk_add_mk]
      congr 1
      module)
    (fun c a x => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_mul_assoc,
        Prod.smul_mk, smul_eq_mul]
      congr 1
      module)
    (fun a x y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, Prod.mk_add_mk]
      congr 1
      module)
    fun c a x => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm, Prod.smul_mk, smul_eq_mul]
      congr 1
      module

private theorem cocycleEnd_apply (τ : H →ₗ[k] H →ₗ[k] N) (a : H × N) (x : N × H) :
    cocycleEnd ε τ a x = (ε a.1 • x.1 + ε x.2 • a.2 + τ a.1 x.2, a.1 * x.2) :=
  rfl

/-- **The extension of `H` by `N`** that belongs to a cocycle. -/
theorem exists_extension {τ : H →ₗ[k] H →ₗ[k] N}
    (hτ : ∀ a b d, ε a • τ b d + τ a (b * d) = τ (a * b) d + ε d • τ a b) :
    ∃ (E : Type (max u v)) (_ : Ring E) (_ : Algebra k E) (p : E →ₐ[k] H) (e : (H × N) ≃ₗ[k] E),
      (∀ a, p (e a) = a.1) ∧ ∀ a b, e a * e b =
        e (a.1 * b.1, ε a.1 • b.2 + ε b.1 • a.2 + τ a.1 b.1) := by
  have hmul (a b : H × N) : cocycleEnd ε τ a * cocycleEnd ε τ b =
      cocycleEnd ε τ (a.1 * b.1, ε a.1 • b.2 + ε b.1 • a.2 + τ a.1 b.1) := by
    refine LinearMap.ext fun x => ?_
    have h := hτ a.1 b.1 x.2
    simp only [Module.End.mul_apply, cocycleEnd_apply, map_mul, mul_assoc]
    refine Prod.ext ?_ rfl
    linear_combination (norm := module) h
  let E : Subalgebra k (Module.End k (N × H) × H) :=
    { carrier := Set.range fun a : H × N => (cocycleEnd ε τ a, a.1)
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨_, Prod.ext (hmul a b).symm rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, Prod.ext (map_add _ a b) rfl⟩
      algebraMap_mem' := fun r => by
        refine ⟨(r • 1, -(r • τ 1 1)), Prod.ext (LinearMap.ext fun x => ?_)
          (Algebra.algebraMap_eq_smul_one r).symm⟩
        have h := hτ 1 1 x.2
        rw [map_one, one_smul, one_mul, one_mul, add_right_inj] at h
        rw [cocycleEnd_apply, Prod.algebraMap_apply, Module.algebraMap_end_apply]
        simp only [map_smul, map_one, LinearMap.smul_apply, smul_mul_assoc, one_mul, h, smul_eq_mul]
        refine Prod.ext ?_ rfl
        rw [Prod.smul_fst]
        module }
  let e : (H × N) →ₗ[k] E :=
    { toFun := fun a => ⟨(cocycleEnd ε τ a, a.1), a, rfl⟩
      map_add' := fun a b => Subtype.ext (Prod.ext (map_add _ a b) rfl)
      map_smul' := fun c a => Subtype.ext (Prod.ext (map_smul _ c a) rfl) }
  have he : Function.Bijective e := by
    refine ⟨fun a b h => ?_, ?_⟩
    · have h1 := congrArg Subtype.val h
      have h2 : a.1 = b.1 := congrArg Prod.snd h1
      have h3 : cocycleEnd ε τ a (0, 1) = cocycleEnd ε τ b (0, 1) :=
        congrArg (fun x => x.1 (0, 1)) h1
      rw [cocycleEnd_apply, cocycleEnd_apply, h2] at h3
      have h4 := congrArg Prod.fst h3
      simp only [add_left_inj, map_one, one_smul, add_right_inj] at h4
      exact Prod.ext h2 h4
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩
  exact ⟨E, inferInstance, inferInstance, (AlgHom.snd k _ H).comp E.val,
    LinearEquiv.ofBijective e he, fun _ => rfl,
    fun a b => Subtype.ext (Prod.ext (hmul a b) rfl)⟩

end StatementNotions.Thickening
