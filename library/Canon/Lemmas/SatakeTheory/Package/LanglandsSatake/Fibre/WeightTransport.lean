import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Pieces carried along a family

Classes of a family with values in `L` which a class `c` into a local object detects are detected
on the open part. If the classes of the open part are the images of a space `H` and those of the
family are read bijectively at a fibre as `H`, they are the same classes; so when the classes of a
piece of `H` on the open part are read in that piece at the fibre, the classes of the family read
in the piece are on the open part images of that piece.

## Main results

* `LanglandsSatake.exists_mem_of_transport`: a piece is read back on the open part.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace

namespace SatakePackage.LanglandsSatake

/-- **A piece of the open part is read back on the open part**: when the classes of the family
are on the open part images by `G` and read bijectively at a fibre as those of `H`, and those
which are there images of `U` are read in `U`. -/
theorem exists_mem_of_transport {K : Type*} [Field K] {Γ E H E₁ : Type*} [AddCommGroup Γ]
    [Module K Γ] [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [AddCommGroup E₁] [Module K E₁] (res : Γ →ₗ[K] E)
    (hres : Function.Injective res) (G : H →ₗ[K] E) (hG : ∀ ξ, res ξ ∈ LinearMap.range G)
    (f : Γ →ₗ[K] E₁) (hf : Function.Bijective f) (e : H →ₗ[K] E₁) (he : Function.Bijective e)
    {U : Submodule K H} (hU : ∀ h ∈ U, ∀ ξ, res ξ = G h → f ξ ∈ U.map e) {ξ : Γ}
    (hξ : f ξ ∈ U.map e) : ∃ h ∈ U, res ξ = G h := by
  let ef := (LinearEquiv.ofBijective e he).trans (LinearEquiv.ofBijective f hf).symm
  have : Module.Finite K Γ := Module.Finite.equiv ef
  let r := res.codRestrict (LinearMap.range G) hG
  have hr : Function.Injective r := fun a b h => hres (congrArg Subtype.val h)
  have hG' : Function.Surjective G.rangeRestrict := G.surjective_rangeRestrict
  have hdim : Module.finrank K (LinearMap.range G) ≤ Module.finrank K Γ :=
    (LinearMap.finrank_le_finrank_of_surjective hG').trans ef.finrank_eq.le
  have hbij : Function.Bijective r := ⟨hr, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hr) hdim)).1 hr⟩
  have hGbij : Function.Bijective G.rangeRestrict :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (ef.finrank_eq.trans (LinearEquiv.ofBijective r hbij).finrank_eq)).2 hG', hG'⟩
  let ψ : H →ₗ[K] E₁ := f ∘ₗ (LinearEquiv.ofBijective r hbij).symm.toLinearMap ∘ₗ G.rangeRestrict
  have hψ : Function.Injective ψ :=
    hf.1.comp ((LinearEquiv.ofBijective r hbij).symm.injective.comp hGbij.1)
  have hle : U.map ψ ≤ U.map e := by
    rintro _ ⟨h, hh, rfl⟩
    exact hU h hh _ (congrArg Subtype.val
      ((LinearEquiv.ofBijective r hbij).apply_symm_apply (G.rangeRestrict h)))
  have heq : U.map ψ = U.map e := Submodule.eq_of_le_of_finrank_le hle
    (((U.equivMapOfInjective e he.1).finrank_eq).symm.trans
      (U.equivMapOfInjective ψ hψ).finrank_eq).le
  obtain ⟨h, hh, hψξ⟩ := heq ▸ hξ
  refine ⟨h, hh, ?_⟩
  have h1 : (LinearEquiv.ofBijective r hbij).symm (G.rangeRestrict h) = ξ := hf.1 hψξ
  rw [← h1]
  exact congrArg Subtype.val
    ((LinearEquiv.ofBijective r hbij).apply_symm_apply (G.rangeRestrict h))

end SatakePackage.LanglandsSatake

end
