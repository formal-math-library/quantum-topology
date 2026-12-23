/-
Surjective local diffeomorphisms with the same fibres.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Surjective local diffeomorphisms with the same fibres

A surjective local diffeomorphism determines the smooth structure of its target.  So two such
maps out of one manifold whose fibres are the same differ by a diffeomorphism of the targets.

## Main results

* `IsLocalDiffeomorph.contMDiff_of_comp`: a map out of the target of a surjective local
  diffeomorphism is smooth as soon as its composite with it is.
* `IsLocalDiffeomorph.exists_diffeomorph_comp_eq`: surjective local diffeomorphisms with the same
  fibres differ by a diffeomorphism of their targets.
-/

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {G' : Type*} [TopologicalSpace G']
  {K : ModelWithCorners 𝕜 F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
  {n : WithTop ℕ∞}

/-- A map out of the target of a surjective local diffeomorphism is of class `C^n` as soon as its
composite with the local diffeomorphism is. -/
theorem IsLocalDiffeomorph.contMDiff_of_comp {π : M → N} (hπ : IsLocalDiffeomorph I J n π)
    (hsurj : Function.Surjective π) {f : N → P} (hf : ContMDiff I K n (f ∘ π)) :
    ContMDiff J K n f := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  refine ((hf _).comp (π x) (hπ x).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hπ x).localInverse_eventuallyEq_right] with z hz
  exact (congrArg f hz).symm

/-- Two surjective local diffeomorphisms out of one manifold with the same fibres differ by a
diffeomorphism of their targets. -/
theorem IsLocalDiffeomorph.exists_diffeomorph_comp_eq {π : M → N} {π' : M → P}
    (hπ : IsLocalDiffeomorph I J n π) (hπ' : IsLocalDiffeomorph I K n π')
    (hsurj : Function.Surjective π) (hsurj' : Function.Surjective π')
    (h : ∀ p q, π p = π q ↔ π' p = π' q) :
    ∃ e : N ≃ₘ^n⟮J, K⟯ P, ∀ p, e (π p) = π' p := by
  have hto : π' ∘ Function.surjInv hsurj ∘ π = π' :=
    funext fun p => (h _ _).1 (Function.surjInv_eq hsurj _)
  have hinv : π ∘ Function.surjInv hsurj' ∘ π' = π :=
    funext fun p => (h _ _).2 (Function.surjInv_eq hsurj' _)
  refine ⟨{
    toFun := π' ∘ Function.surjInv hsurj
    invFun := π ∘ Function.surjInv hsurj'
    left_inv := fun y => ?_
    right_inv := fun z => ?_
    contMDiff_toFun := hπ.contMDiff_of_comp hsurj
      (hto.symm ▸ hπ'.contMDiff : ContMDiff I K n (π' ∘ Function.surjInv hsurj ∘ π))
    contMDiff_invFun := hπ'.contMDiff_of_comp hsurj'
      (hinv.symm ▸ hπ.contMDiff : ContMDiff I J n (π ∘ Function.surjInv hsurj' ∘ π')) },
    fun p => congrFun hto p⟩
  · obtain ⟨p, rfl⟩ := hsurj y
    exact (congrArg (π ∘ Function.surjInv hsurj') (congrFun hto p)).trans (congrFun hinv p)
  · obtain ⟨p, rfl⟩ := hsurj' z
    exact (congrArg (π' ∘ Function.surjInv hsurj) (congrFun hinv p)).trans (congrFun hto p)
