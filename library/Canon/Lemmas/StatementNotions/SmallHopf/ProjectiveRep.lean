/-
Projective representations of a Hopf algebra by averages.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Average
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective representations by averages

Let `t` be a right integral in a finite-dimensional Hopf algebra. A representation is projective if
the average under `t` of some linear endomorphism is the identity.

* `StatementNotions.SmallHopf.projective_of_conjMap_eq_one`
-/

open CategoryTheory Coalgebra ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

universe u

/-- The average of a linear map between two representations is a map of representations. -/
theorem exists_repHom {k H V W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) {t : H} (ht : Hopf.IsRightIntegral k t) (y : V →ₗ[k] W) :
    ∃ z : V →ₗ[k] W, (∀ h, z ∘ₗ ρ h = σ h ∘ₗ z) ∧ ∀ v, z v = ∑ i ∈ (ℛ k t).index,
      σ (HopfAlgebra.antipode k ((ℛ k t).left i)) (y (ρ ((ℛ k t).right i) v)) := by
  let τ : H →ₐ[k] Module.End k (V × W) := (LinearMap.prodMapAlgHom k V W).comp (ρ.prod σ)
  let Y : Module.End k (V × W) := LinearMap.inr k V W ∘ₗ y ∘ₗ LinearMap.fst k V W
  refine ⟨LinearMap.snd k V W ∘ₗ conjMap τ t Y ∘ₗ LinearMap.inl k V W, fun h => ?_, fun v => ?_⟩
  · refine LinearMap.ext fun v => ?_
    have e := LinearMap.congr_fun (commute_conjMap τ ht Y h) (v, 0)
    have e' : τ h (v, 0) = (ρ h v, 0) := Prod.ext rfl (map_zero (σ h))
    rw [Module.End.mul_apply, e'] at e
    exact congrArg Prod.snd e
  · rw [conjMap_apply τ _ _ _ (ℛ k t).eq]
    simp [τ, Y, Prod.snd_sum]

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- **A representation is projective** if the average of some endomorphism is the identity. -/
theorem projective_of_conjMap_eq_one {X : BialgebraRep k H} {t : H} (ht : Hopf.IsRightIntegral k t)
    {f : Module.End k X} (hf : conjMap X.ρ t f = 1) : Projective X where
  factors {E Z} g e _ := by
    have := BialgebraRep.forget_preservesColimits H k
    have he : Function.Surjective e.toLinearMap :=
      (ModuleCat.epi_iff_surjective ((BialgebraRep.forget k H).map e)).1 inferInstance
    obtain ⟨s, hs⟩ := e.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 he)
    obtain ⟨z, hz, hz'⟩ := exists_repHom X.ρ E.ρ ht (s ∘ₗ g.toLinearMap ∘ₗ f)
    refine ⟨⟨z, hz⟩, BialgebraRep.Hom.ext (LinearMap.ext fun v => ?_)⟩
    have h₁ (a : H) (w : E) : e.toLinearMap (E.ρ a w) = Z.ρ a (e.toLinearMap w) :=
      LinearMap.congr_fun (e.comm a) w
    have h₂ (a : H) (w : X) : g.toLinearMap (X.ρ a w) = Z.ρ a (g.toLinearMap w) :=
      LinearMap.congr_fun (g.comm a) w
    have h₃ (w : Z) : e.toLinearMap (s w) = w := LinearMap.congr_fun hs w
    have h₄ := LinearMap.congr_fun hf v
    rw [conjMap_apply X.ρ _ _ _ (ℛ k t).eq, LinearMap.sum_apply] at h₄
    change e.toLinearMap (z v) = g.toLinearMap v
    simp only [hz', map_sum, h₁, LinearMap.comp_apply, h₃, ← h₂]
    exact (map_sum g.toLinearMap _ _).symm.trans (congrArg g.toLinearMap h₄)

end StatementNotions.SmallHopf

end
