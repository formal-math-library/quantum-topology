/-
Points of a torus over a domain with the same invariants.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusPoints
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Invariant.Basic

/-!
# Points of a torus over a domain with the same invariants

A finite group `W` acts on the characters of a torus. Two points over a domain at which all
invariant functions have the same values are conjugate under `W`.

## Main results

* `StatementNotions.GenusOne.exists_forall_apply_eq_of_torusInvariants`
* `StatementNotions.GenusOne.eq_of_torusInvariants`: a criterion for the points to be equal.
-/

open AddMonoidAlgebra Multiplicative

namespace StatementNotions.GenusOne

variable {k Λ A : Type*} [Field k] [Infinite k] [AddCommGroup Λ] [CommRing A] [IsDomain A]
  [Algebra k A] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {τ t : Multiplicative Λ →* A}

/-- **Points over a domain that the invariants do not separate are conjugate.** -/
theorem exists_forall_apply_eq_of_torusInvariants
    (h : ∀ f ∈ torusInvariants k W, lift k A Λ τ f = lift k A Λ t f) :
    ∃ w ∈ W, ∀ x, τ (ofAdd x) = t (ofAdd (w x)) := by
  let _ := torusAction k W
  have := Fintype.ofFinite W
  have h1 (f : AddMonoidAlgebra k Λ) : ∃ w : W, lift k A Λ τ f = lift k A Λ t (w • f) := by
    have h2 : (MulSemiringAction.charpoly W f).map (lift k A Λ τ).toRingHom =
        (MulSemiringAction.charpoly W f).map (lift k A Λ t).toRingHom := by
      ext n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact h _ fun w hw => MulSemiringAction.smul_coeff_charpoly (G := W) f n ⟨w, hw⟩
    have h3 : ((MulSemiringAction.charpoly W f).map (lift k A Λ t).toRingHom).eval
        (lift k A Λ τ f) = 0 := by
      rw [← h2]
      exact (Polynomial.eval_map_apply (lift k A Λ τ).toRingHom f).trans
        ((congrArg _ (MulSemiringAction.eval_charpoly W f)).trans (map_zero _))
    rw [MulSemiringAction.charpoly, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h3
    obtain ⟨w, -, hw⟩ := h3
    exact ⟨w, by simpa [sub_eq_zero] using hw⟩
  let V (w : W) : Subspace k (AddMonoidAlgebra k Λ) := LinearMap.ker
    ((lift k A Λ τ).toLinearMap - (lift k A Λ t).toLinearMap ∘ₗ
      (domCongr k k w.1.toAddEquiv).toLinearMap)
  have hV {w : W} {f : AddMonoidAlgebra k Λ} :
      f ∈ V w ↔ lift k A Λ τ f = lift k A Λ t (w • f) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  obtain ⟨w, hw⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := V)
    (Set.eq_univ_of_forall fun f => Set.mem_iUnion.2 ((h1 f).imp fun w => hV.2))
  refine ⟨w, w.2, fun x => ?_⟩
  have h2 := hV.1 (hw ▸ Submodule.mem_top : (single x 1 : AddMonoidAlgebra k Λ) ∈ V w)
  change lift k A Λ τ (single x 1) = lift k A Λ t (domCongr k k w.1.toAddEquiv (single x 1)) at h2
  simpa using h2

/-- **Points with the same invariants are equal** if they are congruent and agree on a weight `μ`
that no element of the stabiliser fixes. -/
theorem eq_of_torusInvariants (h : ∀ f ∈ torusInvariants k W, lift k A Λ τ f = lift k A Λ t f)
    (ht : Function.Injective t) {B : Type*} [Semiring B] {ψ : A →+* B}
    (hψ : ∀ x, ψ (τ x) = ψ (t x)) {μ : Λ} (hμ : τ (ofAdd μ) = t (ofAdd μ))
    (hW : ∀ w ∈ W, (∀ x, ψ (t (ofAdd (w x))) = ψ (t (ofAdd x))) → w μ = μ → w = 1) : τ = t := by
  obtain ⟨w, hw, hwt⟩ := exists_forall_apply_eq_of_torusInvariants h
  rw [hW w hw (fun x => by rw [← hwt, hψ]) (ofAdd.injective (ht (by rw [← hwt, hμ])))] at hwt
  exact MonoidHom.ext hwt

end StatementNotions.GenusOne
