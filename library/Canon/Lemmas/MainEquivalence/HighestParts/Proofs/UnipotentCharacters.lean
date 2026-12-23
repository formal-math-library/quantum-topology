import Canon.Lemmas.MainEquivalence.HighestParts.ExtremalWeights
import Canon.Lemmas.MainEquivalence.InducedRoots.ClosedSubgroups
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalSources
import Canon.Lemmas.MainEquivalence.Parabolic.IntegralUnipotent
import Canon.Lemmas.MainEquivalence.Parabolic.IsomorphicLevi
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations

/-!
# The character of the roots of the unipotent part of a parabolic subgroup

Let `M` be a Levi subgroup of a parabolic subgroup of `G`. The sum of the roots of the unipotent
part is the highest weight of an irreducible representation of `G`. Its highest line is that of the
character of `M` with the same weight.

## Main results

* `MainEquivalence.eq_of_torus_eq_single`: characters of a connected reductive group.
* `MainEquivalence.exists_unipotentCharacter`: the character of the Levi subgroup.
* `MainEquivalence.exists_simple_coact_eq`: the representation, with coordinates of its highest
  line.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

/-- **Characters of a connected reductive group** that agree on the maximal torus are equal. -/
theorem eq_of_torus_eq_single {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H) {P : BorelTorus k H Λ} {x y : H}
    (hx : IsGroupLikeElem k x) (hy : IsGroupLikeElem k y) {μ : Λ} (h : P.torus x = .single μ 1)
    (h' : P.torus y = .single μ 1) : x = y := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hH
  have := simple_characterComodule hx
  have := simple_characterComodule hy
  obtain ⟨i⟩ := (BorelTorus.nonempty_iso_iff F (isHighestWeight_characterComodule hx h)
    (isHighestWeight_characterComodule hy h')).2 rfl
  let f : k →ₗ[k] k := FDComod.Hom.toLinearMap i.hom
  have hf : f 1 ≠ 0 := fun h₀ => by
    have h₁ : FDComod.Hom.toLinearMap i.inv (f 1) = (1 : k) :=
      LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap i.hom_inv_id) 1
    rw [h₀, map_zero] at h₁
    exact zero_ne_one h₁
  have h₁ := LinearMap.congr_fun ((FDComod.mem_homSubmodule (M := characterComodule x hx)
    (N := characterComodule y hy) f).1 (FDComod.Hom.comm i.hom)) (1 : k)
  have h₂ : f 1 ⊗ₜ[k] y = f 1 ⊗ₜ[k] x := h₁
  exact (smul_right_injective H hf (congrArg (TensorProduct.lid k H) h₂)).symm

variable {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
  (hH' : IsReductive k H') {P : BorelTorus k H Λ} {P' : BorelTorus k H' Λ} {l : Λ →+ ℤ}
  (hl : P.IsDominant l) {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
  (hker : RingHom.ker π = fixedIdeal (innerAction P.torus) l) (hP : P'.torus.comp π = P.torus)
  (hpos : P'.positiveRoots = {α ∈ P.positiveRoots | l α = 0})

include hH hl hπ hker hP hpos

/-- **The sum of the roots of the unipotent part** is the highest weight of an irreducible
representation, and the function of its highest line is a character of the Levi subgroup. -/
theorem exists_simple_isGroupLikeElem : ∃ (V : FDComod.{u, u} k H) (v : V) (ξ : V →ₗ[k] k),
    Simple V ∧ P.IsHighestWeight V (P.twoRho - P'.twoRho) ∧
    FDComod.weightSpace P.torus V (P.twoRho - P'.twoRho) = k ∙ v ∧ ξ v = 1 ∧
    (∀ ν, ν ≠ P.twoRho - P'.twoRho → ∀ x ∈ FDComod.weightSpace P.torus V ν, ξ x = 0) ∧
    (∀ ν, ν ≠ P.twoRho - P'.twoRho → FDComod.weightSpace P.torus V ν ≠ ⊥ →
      l ν < l (P.twoRho - P'.twoRho)) ∧
    IsGroupLikeElem k (π (FDComod.coeffMap V ξ v)) ∧
    P'.torus (π (FDComod.coeffMap V ξ v)) = .single (P.twoRho - P'.twoRho) 1 := by
  have hρ (α) (hα : α ∈ P.positiveRoots) (c) (h : P.IsCoroot α c) :=
    apply_twoRho_sub (T' := P') hpos hH hl hα h
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hH
  obtain ⟨V, _, hV⟩ := BorelTorus.exists_simple_isHighestWeight F
    (μ := P.twoRho - P'.twoRho) fun c ⟨α, hα, h⟩ => (hρ α hα c h).1
  obtain ⟨v, ξ, hv, hξv, hξ, hlt⟩ := exists_highestCoordinate hH P hl
    (fun α hα c h => (hρ α hα c h).2.symm) hV
  refine ⟨V, v, ξ, inferInstance, hV, hv, hξv, hξ, hlt, ?_, (DFunLike.congr_fun hP _).trans
    (map_coeffMap_eq (hv ▸ Submodule.mem_span_singleton_self v) hξv)⟩
  obtain ⟨σ, hσ⟩ := exists_bialgEquiv_quotient hπ hker
  have h := (isGroupLikeElem_highestCoefficient (φ := P.torus) hv hξv hξ hlt).map σ.symm
  rwa [← hσ, σ.symm_apply_apply] at h

/-- **The character of the roots of the unipotent part**, as a representation of the Levi
subgroup. -/
theorem exists_unipotentCharacter : ∃ W : FDComod.{u, u} k H', Module.finrank k W = 1 ∧
    FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤ := by
  obtain ⟨V, v, ξ, -, -, -, -, -, -, hg, hτ⟩ :=
    exists_simple_isGroupLikeElem hH hl hπ hker hP hpos
  exact ⟨characterComodule _ hg, Module.finrank_self k,
    Submodule.eq_top_iff'.2 fun (c : k) => congrArg (c ⊗ₜ[k] ·) hτ⟩

variable [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {W : FDComod.{u, u} k H'}
  (hW : Module.finrank k W = 1)
  (hW' : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)

include hH' hW hW'

/-- **The sum of the roots of the unipotent part** is the highest weight of an irreducible
representation, and its highest line is a character of the Levi subgroup. -/
theorem exists_simple_coact_eq : ∃ (V : FDComod.{u, u} k H) (v : V) (ξ : V →ₗ[k] k), Simple V ∧
    P.IsHighestWeight V (P.twoRho - P'.twoRho) ∧
    FDComod.weightSpace P.torus V (P.twoRho - P'.twoRho) = k ∙ v ∧ ξ v = 1 ∧
    (∀ ν, ν ≠ P.twoRho - P'.twoRho → ∀ x ∈ FDComod.weightSpace P.torus V ν, ξ x = 0) ∧
    (∀ ν, ν ≠ P.twoRho - P'.twoRho → FDComod.weightSpace P.torus V ν ≠ ⊥ →
      l ν < l (P.twoRho - P'.twoRho)) ∧
    ∀ w : W, W.coact w = w ⊗ₜ[k] π (FDComod.coeffMap V ξ v) := by
  obtain ⟨V, v, ξ, hV, hV', hv, hξv, hξ, hlt, hg, hτ⟩ :=
    exists_simple_isGroupLikeElem hH hl hπ hker hP hpos
  obtain ⟨x, hx, hxW⟩ := exists_coact_eq_of_finrank_eq_one hW
  obtain rfl := eq_of_torus_eq_single hH' hx hg (torus_eq_single hW hW' hxW) hτ
  exact ⟨V, v, ξ, hV, hV', hv, hξv, hξ, hlt, hxW⟩

end MainEquivalence
