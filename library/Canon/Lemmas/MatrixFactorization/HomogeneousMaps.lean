/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Weight

/-!
# Homogeneous fields are the homogeneous maps of cochains

A field of operators acts on cochains, linearly over the scalar forms.  When the parity of the
source is an involution, the field is homogeneous of degree `p` if and only if its action has
parity `p` and weight `t ^ p`, and every map of cochains with these properties that is linear over
the scalar forms is the action of exactly one such field.

## Main results

* `MatrixFactorization.BorelSpace.isHomogeneous_iff_forall_cochains`: the condition on a field, read
  off its action.
* `MatrixFactorization.BorelSpace.existsUnique_isHomogeneous`: the field of a map of cochains.
-/

noncomputable section

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

variable (S W) in
/-- The constant cochains. -/
private def constant : W →ₗ[ℂ] S.cochains W where
  toFun w := ⟨Forms.single ∅ fun _ => w, const_mem_cochains w⟩
  map_add' v w := by
    ext T z
    by_cases h : T = ∅ <;> simp [Forms.single, h]
  map_smul' c w := by
    ext T z
    by_cases h : T = ∅ <;> simp [Forms.single, h]

private theorem act_constant (f : S.Field W W') (w : W) (T : Finset (Root n ℓ)) (z : S.Point) :
    S.act σ σ' f (constant S W w) T z = f T z w :=
  act_single_const w T z

private theorem totalSign_constant (w : W) :
    Forms.totalSign σ (constant S W w).1 = constant S W (σ w) := by
  ext T z
  by_cases h : T = ∅ <;> simp [constant, Forms.totalSign, Forms.single, h]

/-- The parity of a field is that of its action on the constants. -/
private theorem parity_of_constant {f : S.Field W W'}
    (h : ∀ w, Forms.totalSign σ' (S.act σ σ' f (constant S W w)) =
      (-1 : ℂ) ^ p • S.act σ σ' f (constant S W (σ w)))
    (T : Finset (Root n ℓ)) (z : S.Point) (w : W) :
    σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w) := by
  have e := congrFun₂ (h w) T z
  rw [Pi.smul_apply, Pi.smul_apply, act_constant, Forms.totalSign, act_constant] at e
  rw [add_comm, zpow_add₀ (by norm_num), mul_smul, ← e, zpow_natCast, smul_smul, ← mul_pow]
  simp

/-- **A field is homogeneous of degree `p` exactly when it takes cochains to cochains with parity
`p` and weight `t ^ p`**, for a parity of the source that is an involution. -/
theorem isHomogeneous_iff_forall_cochains (hσ : Function.Involutive σ) (f : S.Field W W') :
    S.IsHomogeneous ρ σ ρ' σ' p f ↔ ∀ m ∈ S.cochains W,
      S.act σ σ' f m ∈ S.cochains W' ∧
      Forms.totalSign σ' (S.act σ σ' f m) = (-1 : ℂ) ^ p • S.act σ σ' f (Forms.totalSign σ m) ∧
      ∀ s : StrongGroup G n ℓ, S.act σ σ' f (S.formRep ρ s m) =
        (s.2.2.2 : ℂ) ^ p • S.formRep ρ' s (S.act σ σ' f m) := by
  refine ⟨fun h m hm => ⟨act_mem_cochains h.regular hm, totalSign_act hσ h.parity m,
    fun s => act_formRep s hσ h m⟩, fun h => ?_⟩
  have hc (w : W) := h _ (constant S W w).2
  refine ⟨fun T w => ?_, parity_of_constant fun w => ?_, fun s T z w => ?_⟩
  · simpa only [funext (act_constant f w T)] using (hc w).1 T
  · rw [(hc w).2.1, totalSign_constant]
  · have hrep : S.formRep ρ s (constant S W w) = constant S W (ρ (strongIncl G n ℓ s) w) := by
      ext T z
      by_cases hT : T = ∅ <;> simp [constant, formRep, Forms.single, hT]
    have e := congrFun₂ ((hc w).2.2 s) T (strongIncl G n ℓ s • z)
    rw [hrep, act_constant] at e
    simp [e, formRep, act_constant, smul_smul, mul_comm]

/-- **A map of cochains of parity `p` and weight `t ^ p` that is linear over the scalar forms is the
action of exactly one field that is homogeneous of degree `p`.**  Past an odd form a map of odd
parity changes its sign. -/
theorem existsUnique_isHomogeneous (hσ : Function.Involutive σ)
    (Φ : S.cochains W →ₗ[ℂ] S.cochains W')
    (hlin : ∀ α ∈ S.cochains ℂ, ∀ m m' : S.cochains W, m'.1 = Forms.scalarMul α m →
      (Φ m').1 = Forms.scalarMul (Forms.parityTwist p α) (Φ m))
    (hpar : ∀ m m' : S.cochains W, m'.1 = Forms.totalSign σ m →
      Forms.totalSign σ' (Φ m) = (-1 : ℂ) ^ p • (Φ m').1)
    (hwt : ∀ (s : StrongGroup G n ℓ) (m m' : S.cochains W), m'.1 = S.formRep ρ s m →
      (Φ m').1 = (s.2.2.2 : ℂ) ^ p • S.formRep ρ' s (Φ m)) :
    ∃! f : S.Field W W', S.IsHomogeneous ρ σ ρ' σ' p f ∧
      ∀ m : S.cochains W, S.act σ σ' f m = Φ m := by
  let f : S.Field W W' := fun T z =>
    LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ (S.cochains W').subtype ∘ₗ Φ ∘ₗ constant S W
  have hf (w : W) : S.act σ σ' f (constant S W w) = Φ (constant S W w) :=
    funext₂ fun T z => act_constant f w T z
  have hodd : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w) :=
    parity_of_constant fun w => by rw [hf, hf, hpar _ _ (totalSign_constant w).symm]
  have hact (m : S.cochains W) : S.act σ σ' f m = Φ m := by
    obtain ⟨m, hm⟩ := m
    refine cochains_induction (P := fun m => ∀ hm, S.act σ σ' f m = Φ ⟨m, hm⟩) hm (fun _ => ?_)
      (fun x y hx hy ex ey _ => ?_) (fun α hα w h => ?_) hm
    · rw [act_zero]
      exact congrArg Subtype.val (map_zero Φ).symm
    · rw [act_add, ex hx, ey hy]
      exact congrArg Subtype.val (map_add Φ ⟨x, hx⟩ ⟨y, hy⟩).symm
    · rw [hlin α hα (constant S W w) ⟨_, h⟩ rfl, ← hf, ← act_scalarMul hσ hodd]
      rfl
  refine ⟨f, ⟨(isHomogeneous_iff_forall_cochains hσ f).2 fun m hm => ?_, hact⟩, fun g hg => ?_⟩
  · have h := hact ⟨m, hm⟩
    exact ⟨h ▸ (Φ _).2, by
      rw [h, hpar ⟨m, hm⟩ ⟨_, totalSign_mem_cochains σ hm⟩ rfl, ← hact], fun s => by
      rw [h, ← hwt s ⟨m, hm⟩ ⟨_, formRep_mem_cochains s hm⟩ rfl, ← hact]⟩
  · exact field_ext_of_const (σ := σ) (σ' := σ') fun w => (hg.2 (constant S W w)).trans (hf w).symm

end MatrixFactorization.BorelSpace
