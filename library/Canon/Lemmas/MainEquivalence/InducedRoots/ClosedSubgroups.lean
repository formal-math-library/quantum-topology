import Canon.Lemmas.MainEquivalence.ParabolicComodules.StableLines
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# Closed subgroups and characters

The tangent vectors of a closed subgroup are those that kill its ideal.  A representation of
dimension one is given by a character, and the restriction of the character to a torus is given by
its weight.

## Main results

* `MainEquivalence.mem_idealLie_iff_of_ker_eq`: the tangent vectors.
* `MainEquivalence.exists_coact_eq_of_finrank_eq_one`, `MainEquivalence.torus_eq_single`: the
  character and its weight.
-/

noncomputable section

universe u

open HopfAlgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

section Subgroups

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} (hπ : Function.Surjective π)

include hπ

/-- A tangent vector of a closed subgroup is determined by its image. -/
theorem injective_map_of_surjective : Function.Injective (PointDerivation.map π) :=
  fun ξ η h => PointDerivation.ext fun a => by
    obtain ⟨a, rfl⟩ := hπ a
    exact congrArg (PointDerivation.toForm k H · a) h

/-- The tangent vectors of a closed subgroup are those that kill its ideal. -/
theorem mem_idealLie_iff_of_ker_eq {J : Ideal H} [J.IsHopfIdeal k] (hJ : RingHom.ker π = J)
    (ξ : PointDerivation k H) : ξ ∈ idealLie k J ↔ ∃ η, PointDerivation.map π η = ξ := by
  constructor
  · intro hξ
    obtain ⟨s, hs⟩ := (π.toCoalgHom.toLinearMap).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hπ)
    have h (a : H) : PointDerivation.toForm k H ξ (s (π a)) = PointDerivation.toForm k H ξ a := by
      refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hξ _ (hJ ▸ ?_)))
      exact (map_sub π _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun hs (π a)))
    refine ⟨PointDerivation.mk (PointDerivation.toForm k H ξ ∘ₗ s) fun a b => ?_,
      PointDerivation.ext fun a => h a⟩
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b, rfl⟩ := hπ b
    rw [← map_mul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, h, h,
      PointDerivation.toForm_mul, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
  · rintro ⟨η, rfl⟩ a ha
    rw [PointDerivation.toForm_map]
    exact (congrArg _ (hJ.symm ▸ ha : a ∈ RingHom.ker π)).trans (map_zero _)

end Subgroups

section Characters

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1)

include hW

/-- A group acts on a line by a character. -/
theorem exists_coact_eq_of_finrank_eq_one :
    ∃ x, IsGroupLikeElem k x ∧ ∀ w : W, W.coact w = w ⊗ₜ[k] x := by
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.1 hW
  have hs : ∀ t : W ⊗[k] H, ∃ x, t = v ⊗ₜ[k] x := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul w a =>
      obtain ⟨c, rfl⟩ := h w
      exact ⟨c • a, TensorProduct.smul_tmul _ _ _⟩
    | add x y hx hy =>
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hx, hy
      exact ⟨a + b, (TensorProduct.tmul_add _ _ _).symm⟩
  obtain ⟨x, hx⟩ := hs (W.coact v)
  refine ⟨x, isGroupLikeElem_of_coact_eq hv hx, fun w => ?_⟩
  obtain ⟨c, rfl⟩ := h w
  rw [map_smul, hx, TensorProduct.smul_tmul']

/-- The weight of a character. -/
theorem torus_eq_single {τ : H →ₐc[k] AddMonoidAlgebra k X} {χ : X}
    (h : FDComod.weightSpace τ W χ = ⊤) {x : H} (hx : ∀ w : W, W.coact w = w ⊗ₜ[k] x) :
    τ x = .single χ 1 := by
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 hW
  have h' := FDComod.mem_weightSpace.1 (h.ge (Submodule.mem_top (x := v)))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  have h₁ := congrArg (fun t => TensorProduct.lid k _ (f.rTensor _ t)) h'
  have h₂ : τ.toCoalgHom x = .single χ 1 := by simpa [hx, hf] using h₁
  exact h₂

end Characters

end MainEquivalence

end
