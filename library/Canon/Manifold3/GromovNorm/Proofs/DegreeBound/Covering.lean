/-
Fibres and local generators of a complete hyperbolic manifold.
-/
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Manifold3.GromovNorm.Proofs.DegreeBound.LiftCount
import Canon.Manifold3.GromovNorm.Proofs.DegreeBound.StraightChart

/-!
# Fibres and local generators of a complete hyperbolic manifold

The fibres of `H³ → X ≃ H³/Γ` are closed and discrete, and an integral generator of the local
homology of `X` is not killed by real coefficients.

## Main results

* `Manifold3.GromovThurston.countable_group`: the group of a complete structure is countable.
* `Manifold3.GromovThurston.finite_fibre_inter`: a fibre meets a compact set finitely often.
* `Manifold3.GromovThurston.changeCoeff_generator_ne_zero`: an integral generator of the local
  homology is not killed by passing to real coefficients.
-/

noncomputable section

open CategoryTheory Set Topology AlgebraicTopology Hyperbolic Hyperbolic.UpperHalfSpace Module
open Manifold3.Straighten

universe u v

namespace Manifold3.GromovThurston

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)

/-- The group of a complete structure is countable: each element moves the base point by at most
some integer. -/
theorem countable_group : Countable S.Γ := by
  have hset : ((S.Γ : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace))).Countable := by
    let c : UpperHalfSpace := mk 0 1 one_pos
    refine (countable_iUnion fun n : ℕ => (S.properlyDiscontinuous c n).countable).mono ?_
    intro g hg
    refine mem_iUnion.2
      ⟨⌈dist (g c) c⌉₊, hg, g c, ⟨c, ?_, rfl⟩, Metric.mem_closedBall.2 (Nat.le_ceil _)⟩
    exact Metric.mem_closedBall_self (Nat.cast_nonneg _)
  exact hset.to_subtype

/-- The projection of a complete structure, as a local homeomorphism of a space in the universe of
the manifold. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph S.proj :=
  S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph

/-- The part of a fibre outside a compact set is closed. -/
theorem isClosed_fibre_diff (p : X) (C : Set UpperHalfSpace) :
    IsClosed (S.proj ⁻¹' {p} \ C) := by
  have := S.t2Space_and_secondCountableTopology.1
  have hfib : IsClosed (S.proj ⁻¹' {p}) :=
    isClosed_singleton.preimage (isLocalHomeomorph_proj S).continuous
  refine isClosed_of_closure_subset fun q hq => ?_
  have hqp : q ∈ S.proj ⁻¹' {p} := hfib.closure_subset_iff.2 sdiff_subset hq
  obtain ⟨e, hqe, he⟩ := isLocalHomeomorph_proj S q
  obtain ⟨q', hq'e, hq'p, hq'C⟩ := mem_closure_iff.1 hq e.source e.open_source hqe
  have : q' = q := e.injOn hq'e hqe (by rw [← he]; exact hq'p.trans hqp.symm)
  exact ⟨hqp, this ▸ hq'C⟩

/-- A fibre meets a compact set in finitely many points. -/
theorem finite_fibre_inter (p : X) {C : Set UpperHalfSpace} (hC : IsCompact C) :
    (C ∩ S.proj ⁻¹' {p}).Finite := by
  have := S.t2Space_and_secondCountableTopology.1
  refine (hC.inter_right (isClosed_singleton.preimage
    (isLocalHomeomorph_proj S).continuous)).finite ⟨?_⟩
  refine discreteTopology_iff_isOpen_singleton.2 fun q => ?_
  obtain ⟨e, hqe, he⟩ := isLocalHomeomorph_proj S q
  convert e.open_source.preimage continuous_subtype_val using 1
  ext q'
  refine ⟨fun h => mem_singleton_iff.1 h ▸ hqe, fun h => Subtype.ext (e.injOn h hqe ?_)⟩
  rw [← he]
  exact q'.2.2.trans q.2.2.symm

include S in
/-- An integral generator of the local homology of `X` has a non-zero real image. -/
theorem changeCoeff_generator_ne_zero (p : X)
    (κ : relativeHomology ℤ (univ : Set X) ({p}ᶜ : Set X) (subset_univ _) 3)
    (hκ : Function.Surjective fun r : ℤ => r • κ) :
    relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {p}ᶜ (subset_univ _) 3 κ ≠ 0 := by
  have := S.t2Space_and_secondCountableTopology.1
  obtain ⟨q, rfl⟩ := S.proj_isQuotientCoveringMap.surjective p
  obtain ⟨e, hqe, he⟩ := isLocalHomeomorph_proj S q
  let U : Set (ULift.{u} UpperHalfSpace) := ULift.down ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage continuous_uliftDown
  let eH : ULift.{u} UpperHalfSpace ≃ₜ UpperHalfSpace := Homeomorph.ulift
  let eE : ULift.{u} (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := Homeomorph.ulift
  let j : C(↥U, ULift.{u} (Fin 3 → ℝ)) :=
    ⟨fun x => eE.symm (kleinMap (eH x.1)), by fun_prop⟩
  have hj : IsOpenEmbedding j :=
    eE.symm.isOpenEmbedding.comp (isOpenEmbedding_kleinMap.comp
      (eH.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal))
  let g : C(↥U, X) := ⟨fun x => S.proj (eH x.1),
    (isLocalHomeomorph_proj S).continuous.comp (eH.continuous.comp continuous_subtype_val)⟩
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap g.continuous (fun x y h => ?_)
      ((isLocalHomeomorph_proj S).isOpenMap.comp (eH.isOpenMap.comp hU.isOpenMap_subtype_val))
    have h' : e (eH x.1) = e (eH y.1) := by rw [← he]; exact h
    exact Subtype.ext (eH.injective (e.injOn x.2 y.2 h'))
  obtain ⟨τ, -, hτface, hτgen⟩ := exists_simplex_generator.{u, 0}
    (d := 2) (by simp) j hj isOpen_univ (w := (⟨eH.symm q, hqe⟩ : ↥U)) trivial
  have hwq : g ⟨eH.symm q, hqe⟩ = S.proj q := congrArg S.proj (eH.apply_symm_apply q)
  have hR := (bijective_smul_ofSimplex_comp_iff ℝ g hg hwq τ hτface).2 (hτgen ℝ)
  obtain ⟨k, hk⟩ := hκ (relativeHomology.ofSimplex ℤ univ {S.proj q}ᶜ (subset_univ _) 3
    (g.comp τ))
  intro h0
  have hzero : relativeHomology.ofSimplex ℝ univ {S.proj q}ᶜ (subset_univ _) 3 (g.comp τ) = 0 := by
    rw [← relativeHomology.changeCoeff_ofSimplex (Int.castRingHom ℝ) (subset_univ _)
      Int.cast_injective, ← hk, map_zsmul, h0, zsmul_zero]
  exact one_ne_zero (hR.1 (a₁ := (1 : ℝ)) (a₂ := 0) (by simp [hzero]))

end Manifold3.GromovThurston

end
