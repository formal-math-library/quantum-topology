/-
Derivations of a torsor from endomorphisms of a bundle that kill the invariant forms.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.GenericTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.AdjointRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Derivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.RowForms

/-!
# Endomorphisms that kill the invariant forms

Let invariant forms of a faithful representation determine the Lie algebra of the group.  An
endomorphism of the associated bundle of a torsor that kills these forms is the action of exactly
one equivariant derivation of the torsor over its base.  It is enough that the forms are killed on
the bundle over a larger base.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.existsUnique_verticalDerivation`
* `SatakeTheory.CoarseFunctor.Lambda.exists_verticalDerivation_of_hom`
-/

noncomputable section

open scoped Matrix
open TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

/-- A multilinear map that is zero on tuples from a spanning set is zero. -/
theorem multilinearMap_eq_zero_of_span {R M N κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype κ] {f : MultilinearMap R (fun _ : κ ↦ M) N} {S : Set M}
    (hS : Submodule.span R S = ⊤) (h : ∀ v, (∀ s, v s ∈ S) → f v = 0) : f = 0 := by
  classical
  have key (t : Finset κ) : ∀ v, (∀ s ∉ t, v s ∈ S) → f v = 0 := by
    induction t using Finset.induction_on with
    | empty => exact fun v hv ↦ h v fun s ↦ hv s (Finset.notMem_empty s)
    | insert a t ha ih =>
      intro v hv
      have h1 : f.toLinearMap v a = 0 := by
        refine LinearMap.ext_on hS fun w hw ↦ ih _ fun s hs ↦ ?_
        by_cases hsa : s = a
        · subst hsa
          simpa using hw
        · rw [Function.update_of_ne hsa]
          exact hv s (by simp [hsa, hs])
      simpa using LinearMap.congr_fun h1 (v a)
  exact MultilinearMap.ext fun v ↦ key Finset.univ v fun s hs ↦ (hs (Finset.mem_univ s)).elim

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H}

/-- An endomorphism of rows that kills a form has a matrix that kills it. -/
theorem formDeriv_rowMatrix_eq_zero (hc : FDComod.IsComatrix (k := k) c)
    {X : P.rows c →ₗ[B] P.rows c} {M : Matrix (Fin n) (Fin n) P}
    (hM : ∀ v : P.rows c, (v : Fin n → P) ᵥ* M = X v) {p : ℕ} {β : (Fin p → Fin n) → k}
    (hβ : IsInvariantForm c β)
    (h : ∀ v : Fin p → P.rows c, ∑ s, P.rowForm hβ (Function.update v s (X (v s))) = 0) :
    formDeriv (fun i j ↦ M i j) β = 0 := by
  let f : MultilinearMap P (fun _ : Fin p ↦ Fin n → P) P :=
    ∑ s, ∑ I : Fin p → Fin n, algebraMap k P (β I) •
      (MultilinearMap.mkPiAlgebra P (Fin p) P).compLinearMap fun l ↦
        LinearMap.proj (I l) ∘ₗ (if l = s then M.vecMulLinear else LinearMap.id)
  have hf (w : Fin p → Fin n → P) : f w =
      ∑ s, ∑ I, β I • ∏ l, (if l = s then w l ᵥ* M else w l) (I l) := by
    simp only [f, sum_apply, smul_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, algebraMap_smul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
    congr 1
    exact Finset.prod_congr rfl fun l _ ↦ by split_ifs <;> simp
  have hf0 : f = 0 := by
    refine multilinearMap_eq_zero_of_span (P.span_rows hc) fun w hw ↦ ?_
    have h1 := congrArg (algebraMap B P) (h fun l ↦ ⟨w l, hw l⟩)
    rw [map_sum, map_zero] at h1
    rw [hf, ← h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [P.algebraMap_rowForm]
    refine Finset.sum_congr rfl fun I _ ↦ congrArg _ (Finset.prod_congr rfl fun l _ ↦ ?_)
    by_cases hl : l = s
    · subst hl
      simp [← hM]
    · simp [hl]
  funext J
  have h1 := (hf fun l ↦ Pi.single (J l) 1).symm.trans (by rw [hf0, zero_apply])
  refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) h1
  refine Fintype.sum_of_injective (fun i ↦ Function.update J s i) (Function.update_injective J s)
    _ _ (fun I hI ↦ ?_) fun i ↦ ?_
  · obtain ⟨l, hl, hIl⟩ : ∃ l ≠ s, I l ≠ J l := by
      by_contra! hcon
      exact hI ⟨I s, funext fun l ↦ by
        by_cases hl : l = s
        · subst hl
          simp
        · simp [hl, hcon l hl]⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl, hIl]), smul_zero]
  · rw [Finset.prod_eq_single s (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp

variable {α : Type*} {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k}

/-- **An endomorphism of rows that kills the invariant forms** is the action of exactly one
derivation of the torsor over its base. -/
theorem existsUnique_verticalDerivation (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤)
    (hβ : ∀ l, IsInvariantForm c (β l))
    (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
      ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
    {X : P.rows c →ₗ[B] P.rows c}
    (hX : ∀ l (v : Fin (p l) → P.rows c),
      ∑ s, P.rowForm (hβ l) (Function.update v s (X (v s))) = 0) :
    ∃! δ : P →ₗ[k] P, δ ∈ verticalDerivations P ∧ ∀ v : P.rows c, δ ∘ (v : Fin n → P) = X v := by
  obtain ⟨M, hM, -⟩ := existsUnique_rowMatrix hc X
  obtain ⟨ξ, hξ, h⟩ := exists_linearMap_of_formDeriv_eq_zero hL fun l ↦
    formDeriv_rowMatrix_eq_zero hc hM (hβ l) (hX l)
  refine existsUnique_isTorsorDerivation hc htop hξ fun v ↦ ?_
  rw [← hM v]
  congr 1
  exact Matrix.ext h

/-- **An endomorphism over a larger base that kills the invariant forms and keeps the rows** is the
action of a derivation of the torsor over its base. -/
theorem exists_verticalDerivation_of_hom {F : Type u} [CommRing F] [Algebra k F] {φ : B →ₐ[k] F}
    (hφ : Function.Injective φ) {Q : AffineTorsor k H F} (g : AffineTorsor.Hom φ P Q)
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤)
    (hβ : ∀ l, IsInvariantForm c (β l))
    (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
      ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
    {X : Q.rows c →ₗ[F] Q.rows c}
    (hX : ∀ l (v : Fin (p l) → Q.rows c),
      ∑ s, Q.rowForm (hβ l) (Function.update v s (X (v s))) = 0)
    (hreg : ∀ v : P.rows c, ∃ w, g.mapRows w = X (g.mapRows v)) :
    ∃ δ : verticalDerivations P, ∀ v : P.rows c, g.mapRows (δ.2.mapRows v) = X (g.mapRows v) := by
  have hg := g.mapRows_injective hc hφ
  choose Y hY using hreg
  let Y' : P.rows c →ₗ[B] P.rows c :=
    { toFun := Y
      map_add' := fun v w ↦ hg (by simp only [hY, map_add])
      map_smul' := fun b v ↦ hg (by
        simp only [hY, g.mapRows_smul, map_smul, RingHom.id_apply]) }
  obtain ⟨δ, ⟨hδ, h⟩, -⟩ := existsUnique_verticalDerivation hc htop hβ hL (X := Y') fun l v ↦ hφ (by
    rw [map_sum, map_zero, ← hX l fun s ↦ g.mapRows (v s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← g.rowForm_mapRows]
    congr 1
    funext i
    by_cases hi : i = s
    · subst hi
      simp [Y', hY]
    · simp [hi])
  exact ⟨⟨δ, hδ⟩, fun v ↦ by
    rw [← hY v]
    exact congrArg _ (Subtype.ext (h v))⟩

end SatakeTheory.CoarseFunctor.Lambda
