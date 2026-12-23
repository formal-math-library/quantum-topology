import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Projection
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Adding and contracting one tensor factor

`extendFirst Z` is `1 ⊗ Z` and `partialTrace` contracts the first factor; they are adjoint for the
trace form and preserve the spans of the permutations. So does every composite with multiplications
by permutations, and such maps commute with the projection onto the spans.
-/

open Matrix Equiv

namespace Canon.CharacterVariety.GroupSkein

variable {n m : ℕ}

/-- The operator `1 ⊗ Z` on one more factor, the new factor being the first. -/
def extendFirst :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ where
  toFun Z := Matrix.of fun y x => if y 0 = x 0 then Z (Fin.tail y) (Fin.tail x) else 0
  map_add' Z W := by
    ext y x
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Z := by
    ext y x
    simp

/-- The partial trace over the first factor. -/
def partialTrace :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ where
  toFun W := Matrix.of fun y x => ∑ i, W (Fin.cons i y) (Fin.cons i x)
  map_add' Z W := by
    ext y x
    simp [Finset.sum_add_distrib]
  map_smul' c Z := by
    ext y x
    simp [mul_add]

theorem extendFirst_apply (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (y x : Fin (n + 1) → Fin 2) :
    extendFirst Z y x = if y 0 = x 0 then Z (Fin.tail y) (Fin.tail x) else 0 :=
  rfl

theorem extendFirst_cons (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (j i : Fin 2)
    (y x : Fin n → Fin 2) :
    extendFirst Z (Fin.cons j y) (Fin.cons i x) = if j = i then Z y x else 0 := by
  simp [extendFirst_apply]

theorem partialTrace_apply (W : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ)
    (y x : Fin n → Fin 2) :
    partialTrace W y x = ∑ i, W (Fin.cons i y) (Fin.cons i x) :=
  rfl

/-- The partial trace is adjoint to `extendFirst`. -/
theorem trace_extendFirst_mul (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (W : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ) :
    (extendFirst Z * W).trace = (Z * partialTrace W).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTrace_apply, Finset.mul_sum]
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin 2)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [extendFirst_cons, Fin.consEquiv]
  · intro i _ hi
    simp [extendFirst_cons, Fin.consEquiv, Ne.symm hi]
  · simp

theorem trace_partialTrace_mul (Z : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ)
    (W : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (partialTrace Z * W).trace = (Z * extendFirst W).trace := by
  rw [trace_mul_comm, ← trace_extendFirst_mul, trace_mul_comm]

theorem extendFirst_permMatrix (σ : Perm (Fin n)) :
    extendFirst (permMatrix σ) = permMatrix (Perm.decomposeFin.symm (0, σ)) := by
  ext y x
  induction y using Fin.consCases with | _ j y => ?_
  induction x using Fin.consCases with | _ i x => ?_
  have : Fin.cons j y = Fin.cons i x ∘ Perm.decomposeFin.symm (0, σ) ↔ j = i ∧ y = x ∘ σ := by
    rw [funext_iff, Fin.forall_fin_succ, funext_iff]
    simp
  simp only [extendFirst_cons, permMatrix_apply, this]
  split_ifs <;> simp_all

theorem partialTrace_permMatrix_zero (σ : Perm (Fin n)) :
    partialTrace (permMatrix (Perm.decomposeFin.symm (0, σ))) = (2 : ℂ) • permMatrix σ := by
  rw [← extendFirst_permMatrix]
  ext y x
  simp [partialTrace_apply, extendFirst_cons]

theorem partialTrace_permMatrix_succ (q : Fin n) (σ : Perm (Fin n)) :
    partialTrace (permMatrix (Perm.decomposeFin.symm (q.succ, σ))) = permMatrix σ := by
  ext y x
  have hpt : ∀ i, ((Fin.cons i y : Fin (n + 1) → Fin 2) =
      (Fin.cons i x : Fin (n + 1) → Fin 2) ∘ Perm.decomposeFin.symm (q.succ, σ)) ↔
      i = x q ∧ y = x ∘ σ := by
    intro i
    rw [funext_iff, Fin.forall_fin_succ, funext_iff]
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
      Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
    refine ⟨fun ⟨hi, h⟩ => ⟨hi, fun k => ?_⟩, fun ⟨hi, h⟩ => ⟨hi, fun k => ?_⟩⟩
    all_goals
      specialize h k
      rcases eq_or_ne (σ k) q with hk | hk
      · simp [hk, hi] at h ⊢
        exact h
      · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using hk)] at *
        simp at h ⊢
        exact h
  simp only [partialTrace_apply, permMatrix_apply, hpt]
  by_cases h : y = x ∘ σ <;> simp [h]

theorem extendFirst_mem_permSpan {b : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hb : b ∈ permSpan n) : extendFirst b ∈ permSpan (n + 1) := by
  refine (Submodule.span_le (p := (permSpan (n + 1)).comap extendFirst)).2 ?_ hb
  rintro _ ⟨σ, rfl⟩
  simpa [extendFirst_permMatrix] using permMatrix_mem_permSpan _

theorem partialTrace_mem_permSpan {b : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ}
    (hb : b ∈ permSpan (n + 1)) : partialTrace b ∈ permSpan n := by
  refine (Submodule.span_le (p := (permSpan n).comap partialTrace)).2 ?_ hb
  rintro _ ⟨σ, rfl⟩
  obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  rw [SetLike.mem_coe, Submodule.mem_comap]
  induction p using Fin.cases with
  | zero =>
    rw [partialTrace_permMatrix_zero]
    exact Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)
  | succ q =>
    rw [partialTrace_permMatrix_succ]
    exact permMatrix_mem_permSpan _

theorem mul_permMatrix_mem_permSpan {b : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hb : b ∈ permSpan n) (σ : Perm (Fin n)) : b * permMatrix σ ∈ permSpan n := by
  refine (Submodule.span_le (p := (permSpan n).comap (LinearMap.mulRight ℂ (permMatrix σ)))).2
    ?_ hb
  rintro _ ⟨τ, rfl⟩
  simpa [permMatrix_mul] using permMatrix_mem_permSpan _

/-- A map that has an adjoint for the trace form, both preserving the spans of the permutations,
commutes with the projections onto these spans. -/
theorem projection_map
    (F : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (F' : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hF : ∀ b ∈ permSpan n, F b ∈ permSpan m) (hF' : ∀ b ∈ permSpan m, F' b ∈ permSpan n)
    (hadj : ∀ Z W, (F Z * W).trace = (Z * F' W).trace)
    (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    projection m (F Z) = ⟨_, hF _ (projection n Z).2⟩ :=
  projection_eq fun σ => by
    rw [hadj, hadj,
      trace_projection_mul Z ⟨_, hF' _ (permMatrix_mem_permSpan σ)⟩]

end Canon.CharacterVariety.GroupSkein
