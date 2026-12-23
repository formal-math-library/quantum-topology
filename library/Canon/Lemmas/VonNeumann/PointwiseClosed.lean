/-
Von Neumann algebras are the algebras of operators closed for pointwise convergence.
-/
import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Lemmas.VonNeumann.Bicommutant
import Mathlib.Analysis.LocallyConvex.PointwiseConvergence

/-!
# The double commutant theorem, for pointwise convergence

A unital `*`-subalgebra of the bounded operators on a Hilbert space is a von Neumann algebra, that
is equal to its double commutant, exactly when it is closed in the topology of pointwise
convergence.  The factors are those among them whose centre consists of the scalars.

## Main results

* `VonNeumannAlgebra.exists_toStarSubalgebra_eq_iff`
* `VonNeumannAlgebra.exists_isFactor_iff`
-/

open ContinuousLinearMap

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The double commutant theorem.**  A unital `*`-subalgebra of the bounded operators is a von
Neumann algebra exactly when it is closed for pointwise convergence. -/
theorem exists_toStarSubalgebra_eq_iff (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (∃ M : VonNeumannAlgebra H, M.toStarSubalgebra = S) ↔
      IsClosed (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' (S : Set (H →L[ℂ] H))) := by
  constructor
  · rintro ⟨M, rfl⟩
    have h : toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' (M : Set (H →L[ℂ] H)) =
        ⋂ t ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ⋂ ξ : H,
          {x : H →Lₚₜ[ℂ] H | t (x ξ) = x (t ξ)} := by
      ext x
      simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩ t ht ξ
        exact (DFunLike.congr_fun (ht y hy) ξ).symm
      · intro hx
        refine ⟨x, ?_, rfl⟩
        rw [← M.centralizer_centralizer]
        exact fun t ht => ContinuousLinearMap.ext fun ξ => hx t ht ξ
    change IsClosed (_ '' (M : Set (H →L[ℂ] H)))
    rw [h]
    exact isClosed_biInter fun t _ => isClosed_iInter fun ξ => isClosed_eq
      (t.continuous.comp (continuous_eval_const ξ)) (continuous_eval_const (t ξ))
  · intro h
    refine ⟨⟨S, (Set.subset_centralizer_centralizer.antisymm fun x hx => ?_).symm⟩, rfl⟩
    suffices hc : toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H x ∈
        closure (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' (S : Set (H →L[ℂ] H))) by
      obtain ⟨y, hy, rfl⟩ := h.closure_subset hc
      exact hy
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨s, r, hr, hs⟩ := (PointwiseConvergenceCLM.withSeminorms.mem_nhds_iff _ U).1 hU
    obtain ⟨a, ha, hlt⟩ := Bicommutant.exists_forall_norm_apply_sub_lt s S hx (fun ξ => ξ) hr
    refine ⟨toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H a, hs ?_, a, ha, rfl⟩
    refine (Seminorm.mem_ball _).2 (Seminorm.finset_sup_apply_lt hr fun ξ hξ => ?_)
    exact (norm_sub_rev _ _).trans_lt (hlt ⟨ξ, hξ⟩)

/-- **The factors** are the unital `*`-subalgebras that are closed for pointwise convergence and
have trivial centre. -/
theorem exists_isFactor_iff (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (∃ M : VonNeumannAlgebra H, M.IsFactor ∧ M.toStarSubalgebra = S) ↔
      IsClosed (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' (S : Set (H →L[ℂ] H))) ∧
        (S : Set (H →L[ℂ] H)) ∩ Set.centralizer (S : Set (H →L[ℂ] H)) =
          Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  rw [← exists_toStarSubalgebra_eq_iff]
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨⟨M, rfl⟩, M.coe_commutant ▸ hM.inter_commutant⟩
  · rintro ⟨⟨M, rfl⟩, h⟩
    exact ⟨M, ⟨M.coe_commutant.symm ▸ h⟩, rfl⟩

end VonNeumannAlgebra
