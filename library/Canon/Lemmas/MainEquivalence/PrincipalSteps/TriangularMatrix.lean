import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Triangular matrices and graded subspaces

Let two subspaces of tuples be graded by weights of the coordinates.  Moving one of them by an
invertible triangular matrix does not make their intersection larger if the block diagonal part of
the matrix keeps the other.

## Main results

* `MainEquivalence.finrank_quotient_vecMul_le`
-/

open Submodule

namespace MainEquivalence

/-- An injective endomorphism that keeps a subspace keeps the other vectors, too. -/
theorem mem_of_apply_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : V →ₗ[K] V} (hf : Function.Injective f) {F : Submodule K V}
    (h : ∀ v ∈ F, f v ∈ F) {v : V} (hv : f v ∈ F) : v ∈ F := by
  have h := eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 h)
    (equivMapOfInjective f hf F).finrank_eq.symm
  obtain ⟨w, hw, hwv⟩ := h.ge hv
  exact hf hwv ▸ hw

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B] {n : ℕ} (a : Fin n → ℤ)

variable (K B) in
/-- The part of given weight of a tuple. -/
def weightPart (α : ℤ) : (Fin n → B) →ₗ[K] Fin n → B where
  toFun v i := if a i = α then v i else 0
  map_add' v w := funext fun i => by
    by_cases h : a i = α <;> simp [h]
  map_smul' r v := funext fun i => by
    by_cases h : a i = α <;> simp [h]

variable [FiniteDimensional K B]

/-- The dimension of a subspace with leading parts in a graded subspace. -/
theorem finrank_le_of_leading {L G : Submodule K (Fin n → B)}
    (hG : ∀ v ∈ G, ∀ α, weightPart K B a α v ∈ G)
    (hL : ∀ v ∈ L, ∀ α, (∀ i, α < a i → v i = 0) → weightPart K B a α v ∈ G) :
    Module.finrank K L ≤ Module.finrank K G := by
  classical
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective G.subtype G.ker_subtype
  let r : (Fin n → B) →ₗ[K] Fin n → B := ∑ α ∈ Finset.univ.image a,
    weightPart K B a α ∘ₗ G.subtype ∘ₗ ρ ∘ₗ weightPart K B a α
  have hr (v) : r v ∈ G := by
    rw [LinearMap.sum_apply]
    exact sum_mem fun α _ => hG _ (ρ _).2 α
  have hr' (v i) : r v i = (ρ (weightPart K B a (a i) v)).1 i := by
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine (Finset.sum_ite_eq _ (a i) fun α => (ρ (weightPart K B a α v)).1 i).trans (if_pos ?_)
    exact Finset.mem_image_of_mem a (Finset.mem_univ i)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (r.domRestrict L).codRestrict G fun v => hr v)
    ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  by_contra h
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => v.1 i ≠ 0) a (by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h' => h (Subtype.ext h')
    exact ⟨i, by simpa using hi⟩)
  have hv' := hL v v.2 (a i) fun j hj => by
    by_contra h'
    exact (hmax j (by simpa using h')).not_gt hj
  have h₁ : r v.1 i = 0 := congrFun (congrArg Subtype.val hv) i
  rw [hr', show ρ (weightPart K B a (a i) v) = ⟨_, hv'⟩ from LinearMap.congr_fun hρ ⟨_, hv'⟩] at h₁
  exact (Finset.mem_filter.1 hi).2 ((if_pos rfl).symm.trans h₁)

/-- **Triangular matrices and graded subspaces.** -/
theorem finrank_quotient_vecMul_le (P : Matrix (Fin n) (Fin n) B)
    (hP : ∀ i j, a i < a j → P i j = 0) (hu : IsUnit P) (Γ M : Submodule K (Fin n → B))
    (hΓ : ∀ v ∈ Γ, ∀ α, (fun i ↦ if a i = α then v i else 0) ∈ Γ)
    (hM : ∀ v ∈ M, ∀ α, (fun i ↦ if a i = α then v i else 0) ∈ M)
    (hMP : ∀ v ∈ M, (fun j ↦ ∑ i, if a i = a j then v i * P i j else 0) ∈ M) :
    (Disjoint Γ M → Disjoint (Γ.map (P.vecMulLinear.restrictScalars K)) M) ∧
      Module.finrank K ((Fin n → B) ⧸ Γ.map (P.vecMulLinear.restrictScalars K) ⊔ M) ≤
        Module.finrank K ((Fin n → B) ⧸ Γ ⊔ M) := by
  let f : (Fin n → B) →ₗ[K] Fin n → B := P.vecMulLinear.restrictScalars K
  let q : (Fin n → B) →ₗ[K] Fin n → B := (Matrix.of fun i j =>
    if a i = a j then P i j else 0).vecMulLinear.restrictScalars K
  have hf : Function.Injective f := by
    obtain ⟨Q, hQ⟩ := hu.exists_right_inv
    refine Function.LeftInverse.injective (g := (Matrix.vecMul · Q)) fun v => ?_
    exact (Matrix.vecMul_vecMul v P Q).trans (by rw [hQ, Matrix.vecMul_one])
  have hfa (v j) : f v j = ∑ i, v i * P i j := rfl
  have hqa (v j) : q v j = ∑ i, if a i = a j then v i * P i j else 0 := by
    change ∑ i, v i * (if a i = a j then P i j else 0) = _
    simp only [mul_ite, mul_zero]
  have hfq {v : Fin n → B} {j : Fin n} (hv : ∀ i, a j < a i → v i = 0) : f v j = q v j := by
    rw [hfa, hqa]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain h | h | h := lt_trichotomy (a i) (a j)
    · simp [hP i j h, h.ne]
    · simp [h]
    · simp [hv i h]
  have hqα (v α) : q (weightPart K B a α v) = weightPart K B a α (q v) := by
    refine funext fun j => ?_
    by_cases h : a j = α
    · obtain rfl := h
      refine Eq.trans ?_ (if_pos rfl).symm
      rw [hqa, hqa]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : a i = a j <;> simp [weightPart, hi]
    · refine Eq.trans ?_ (if_neg h).symm
      rw [hqa]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : a i = a j <;> simp [weightPart, hi, h]
  have hq : Function.Injective q := by
    refine (injective_iff_map_eq_zero q).2 fun v hv => funext fun i => ?_
    let F : Submodule K (Fin n → B) :=
      { carrier := {u | ∀ j, a i ≤ a j → u j = 0}
        add_mem' := fun hu hw j hj => by simp [hu j hj, hw j hj]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun r u hu j hj => by simp [hu j hj] }
    have hF : weightPart K B a (a i) v ∈ F := by
      refine mem_of_apply_mem (F := F) hf (fun u hu j hj => ?_) fun j hj => ?_
      · rw [hfq fun l hl => hu l (hj.trans hl.le), hqa]
        exact Finset.sum_eq_zero fun l _ => by
          split_ifs with h
          · rw [hu l (hj.trans h.ge), zero_mul]
          · rfl
      · rw [hfq (v := weightPart K B a (a i) v) fun l hl => if_neg (hj.trans_lt hl).ne', hqα, hv,
          map_zero]
        rfl
    exact (if_pos rfl).symm.trans (hF i le_rfl)
  have key : Module.finrank K ↥(Γ.map f ⊓ M) ≤ Module.finrank K ↥(Γ ⊓ M) := by
    have h : Γ.map f ⊓ M ≤ (Γ ⊓ M.comap f).map f := by
      rintro _ ⟨⟨v, hv, rfl⟩, hM⟩
      exact ⟨v, ⟨hv, hM⟩, rfl⟩
    refine (finrank_mono h).trans ((finrank_map_le f _).trans (finrank_le_of_leading a
      (fun v hv α => ⟨hΓ v hv.1 α, hM v hv.2 α⟩) fun v hv α hα => ⟨hΓ v hv.1 α, ?_⟩))
    refine mem_of_apply_mem hq (fun u hu => ?_) ?_
    · rw [show q u = _ from funext (hqa u)]
      exact hMP u hu
    · have : q (weightPart K B a α v) = weightPart K B a α (f v) := by
        rw [hqα]
        refine funext fun j => ?_
        by_cases h : a j = α
        · exact (if_pos h).trans ((hfq fun i hi => hα i (h ▸ hi)).symm.trans (if_pos h).symm)
        · exact (if_neg h).trans (if_neg h).symm
      rw [this]
      exact hM _ hv.2 α
  have h₁ := finrank_quotient_add_finrank (Γ.map f ⊔ M)
  have h₂ := finrank_quotient_add_finrank (Γ ⊔ M)
  have h₃ := finrank_sup_add_finrank_inf_eq (Γ.map f) M
  have h₄ := finrank_sup_add_finrank_inf_eq Γ M
  have h₅ := (equivMapOfInjective f hf Γ).finrank_eq
  change (_ → Disjoint (Γ.map f) M) ∧ Module.finrank K (_ ⧸ Γ.map f ⊔ M) ≤ _
  refine ⟨fun h => ?_, by omega⟩
  rw [disjoint_iff, ← finrank_eq_zero (R := K)] at h ⊢
  omega

end MainEquivalence
