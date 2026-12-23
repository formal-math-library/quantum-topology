/-
The endomorphisms of an associated bundle that come from the adjoint bundle of a torsor.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.FormDerivations

/-!
# The action of the adjoint bundle on an associated bundle

The sections of the adjoint bundle of a torsor act on each associated bundle by derivations of the
torsor over its base.  For a faithful comatrix the endomorphisms that arise in this way are those
that kill the invariant forms.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.adjointAction_eq`: the action by derivations.
* `SatakeTheory.CoarseFunctor.Lambda.adjointAction_mapRows`: commutators.
* `SatakeTheory.CoarseFunctor.Lambda.exists_adjointAction_eq`,
  `SatakeTheory.CoarseFunctor.Lambda.exists_adjointAction_mapRows_eq`: the endomorphisms that kill the
  forms.
-/

noncomputable section

open TensorProduct HopfAlgebra

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H} [Algebra.FiniteType k H] {r : ℕ}
  (e : Module.Basis (Fin r) k (PointDerivation k H)) (hc : FDComod.IsComatrix (k := k) c)

/-- The adjoint coaction in coordinates. -/
theorem adjointCoact_basis (j : Fin r) :
    adjointCoact k H (e j) = ∑ i, e i ⊗ₜ FDComod.coeff (adjointComodule k H) e i j :=
  FDComod.coact_basis (adjointComodule k H) e j

/-- **The adjoint bundle acts by derivations** of the torsor over its base. -/
theorem adjointAction_eq (w : P.rows (adjointCoeff (k := k) e)) (v : P.rows c) (j : Fin n) :
    (P.adjointAction e hc w v : Fin n → P) j =
      (adjointDerivation P (adjointCoact_basis e) w).1 ((v : Fin n → P) j) := by
  rw [adjointDerivation_apply, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2,
    map_sum]
  refine (P.adjointAction_apply _ hc w v j).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [RightComodule.formOfRow_apply, Finset.mul_sum, mul_comm]
  rfl

/-- **Equivariant derivations** act on the adjoint bundle by commutators. -/
theorem adjointAction_mapRows {D : B →ₗ[k] B} {δ : P →ₗ[k] P}
    (h : IsTorsorDerivation (AffineTorsor.Hom.id P) D δ) (w : P.rows (adjointCoeff (k := k) e))
    (v : P.rows c) : P.adjointAction e hc (h.mapRows w) v =
      h.mapRows (P.adjointAction e hc w v) - P.adjointAction e hc w (h.mapRows v) := by
  refine Subtype.ext (funext fun j ↦ (adjointAction_eq e hc _ v j).trans ?_)
  refine (LinearMap.congr_fun (adjointDerivation_mapRows (adjointCoact_basis e) h w) _).trans ?_
  exact congrArg₂ (· - ·) (congrArg δ (adjointAction_eq e hc w v j).symm)
    (adjointAction_eq e hc w (h.mapRows v) j).symm

/-- **The adjoint bundle kills the invariant forms.** -/
theorem sum_rowForm_update_adjointAction {p : ℕ} {β : (Fin p → Fin n) → k}
    (hβ : IsInvariantForm c β) (w : P.rows (adjointCoeff (k := k) e)) (v : Fin p → P.rows c) :
    ∑ s, P.rowForm hβ (Function.update v s (P.adjointAction e hc w (v s))) = 0 := by
  refine P.algebraMap_injective ?_
  let δ := adjointDerivation P (adjointCoact_basis e) w
  have h := δ.2.apply_algebraMap (P.rowForm hβ v)
  rw [LinearMap.zero_apply, map_zero] at h
  have hδ (I : Fin p → Fin n) : δ.1 (∏ s, (v s : Fin n → P) (I s)) = ∑ s, ∏ l,
      (Function.update v s (P.adjointAction e hc w (v s)) l : Fin n → P) (I l) := by
    refine (derivation_prod (Derivation.mk' δ.1 δ.2.leibniz) _ _).trans
      (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), Function.update_self, smul_eq_mul,
      adjointAction_eq]
    congr 1
    exact Finset.prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [map_zero, ← h, P.algebraMap_rowForm, map_sum, map_sum]
  simp only [P.algebraMap_rowForm, map_smul, hδ, Finset.smul_sum]
  exact Finset.sum_comm

variable (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤)
  {α : Type*} {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k} (hβ : ∀ l, IsInvariantForm c (β l))
  (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
    ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
include htop hL

/-- **The endomorphisms that kill the invariant forms** are the actions of the adjoint bundle. -/
theorem exists_adjointAction_eq {X : P.rows c →ₗ[B] P.rows c}
    (hX : ∀ l (v : Fin (p l) → P.rows c),
      ∑ s, P.rowForm (hβ l) (Function.update v s (X (v s))) = 0) :
    ∃ w, P.adjointAction e hc w = X := by
  obtain ⟨δ, ⟨hδ, h⟩, -⟩ := existsUnique_verticalDerivation hc htop hβ hL hX
  obtain ⟨w, hw⟩ := (adjointDerivation P (adjointCoact_basis e)).surjective ⟨δ, hδ⟩
  refine ⟨w, LinearMap.ext fun v ↦ Subtype.ext (Eq.trans (funext fun j ↦ ?_) (h v))⟩
  rw [adjointAction_eq, hw]
  rfl

/-- **An endomorphism over a larger base that kills the invariant forms and keeps the rows** is the
action of a section of the adjoint bundle. -/
theorem exists_adjointAction_mapRows_eq {F : Type u} [CommRing F] [Algebra k F] {φ : B →ₐ[k] F}
    (hφ : Function.Injective φ) {Q : AffineTorsor k H F} (g : AffineTorsor.Hom φ P Q)
    {X : Q.rows c →ₗ[F] Q.rows c}
    (hX : ∀ l (v : Fin (p l) → Q.rows c),
      ∑ s, Q.rowForm (hβ l) (Function.update v s (X (v s))) = 0)
    (hreg : ∀ v : P.rows c, ∃ w, g.mapRows w = X (g.mapRows v)) :
    ∃ w, Q.adjointAction e hc (g.mapRows w) = X := by
  obtain ⟨δ, hδ⟩ := exists_verticalDerivation_of_hom hφ g hc htop hβ hL hX hreg
  obtain ⟨w, hw⟩ := (adjointDerivation P (adjointCoact_basis e)).surjective δ
  refine ⟨w, LinearMap.ext_on_range (g.span_range_mapRows hc) fun v ↦ ?_⟩
  refine (g.mapRows_adjointAction _ hc w v).symm.trans (Eq.trans (congrArg _ ?_) (hδ v))
  refine Subtype.ext (funext fun j ↦ (adjointAction_eq e hc w v j).trans ?_)
  rw [hw]
  rfl

end SatakeTheory.CoarseFunctor.Lambda
