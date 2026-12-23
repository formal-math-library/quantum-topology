/-
Parabolic elements of the kept groups of realised children are cuspidal.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.FullRank
import Canon.Lemmas.Kleinian.Jordan.ComponentStabiliser
import Canon.Lemmas.Manifold3.Pattern.Cuspidal
import Canon.Lemmas.Manifold3.Pattern.RealisationGroup

/-!
# Parabolic elements are cuspidal

Every parabolic fixed point of the group of a realisation is a cusp of full rank.  So an element
with parabolic image has its square in a free abelian subgroup of rank two of the reflection
group, and in a child of a tree of pieces it is cuspidal.  This is the converse of
`Manifold3.Pattern.TreeOfPieces.IsCuspidal.not_isLoxodromic`.

## Main results

* `Manifold3.Pattern.Realisation.exists_free_abelian_of_isParabolic`
* `Manifold3.Pattern.TreeOfPieces.isCuspidal_of_isParabolic`
-/

open Function Hyperbolic
open scoped MatrixGroups

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Manifold3.Pattern

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType}

/-- The square of an element with parabolic image lies in a free abelian subgroup of rank two. -/
theorem Realisation.exists_free_abelian_of_isParabolic (R : Realisation G D σ)
    (hD : CoxeterExtension.IsInvariant G D) {z : CoxeterExtension.Ext hD} {A : SL(2, ℂ)}
    (hA : moebius A = R.extHom hD z) (hpar : (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    ∃ f : Multiplicative (ℤ × ℤ) →* CoxeterExtension.Ext hD, Injective f ∧ z ^ 2 ∈ f.range := by
  have hgroup : matrixGroup R.φ R.wall = R.group.comap moebius := rfl
  have hmem : A ∈ R.group.comap moebius := by
    rw [Subgroup.mem_comap, hA, ← R.range_extHom hD]
    exact ⟨z, rfl⟩
  have := R.discreteTopology_comap (le_refl R.group)
  obtain ⟨x, hx, -⟩ := Kleinian.Jordan.exists_fixed_of_isParabolic hpar
  have hb := R.conical_or_cusp x
  rw [hgroup] at hb
  replace hb := hb.resolve_left (Kleinian.not_isRadialPoint_of_isParabolic hmem hpar hx)
  obtain ⟨f, hle, hsq, hinj⟩ := Kleinian.exists_free_abelian_pair hmem hpar hx hb
  let e := (MonoidHom.ofInjective (R.extHom_injective hD)).symm.toMonoidHom.comp
    ((moebius.comp f).codRestrict (R.extHom hD).range fun q =>
      (R.range_extHom hD).ge (hle ⟨q, rfl⟩))
  have he : ∀ q, R.extHom hD (e q) = moebius (f q) := fun q =>
    MonoidHom.apply_ofInjective_symm (R.extHom_injective hD) _
  refine ⟨e, fun a b hab => hinj ?_, ?_⟩
  · simp only [MonoidHom.comp_apply, ← he, hab]
  · obtain ⟨q, hq⟩ := hsq
    exact ⟨q, R.extHom_injective hD (by rw [he, hq, map_mul, hA, ← map_mul, pow_two])⟩

namespace TreeOfPieces

variable {V K N : Type} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) (hD : CoxeterExtension.IsInvariant G D)

/-- An element of the group of the kept faces with parabolic image in a realisation of the child
is cuspidal. -/
theorem isCuspidal_of_isParabolic {x : V}
    (R : Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
    {z : CoxeterExtension.Ext (𝒯.isInvariant_keptGraph x)} {A : SL(2, ℂ)}
    (hA : moebius A = R.extHom (𝒯.isInvariant_childGraph x) (𝒯.keptToChild x z))
    (hpar : (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) :
    𝒯.IsCuspidal hD x (𝒯.keptToParent hD x z) := by
  obtain ⟨f, hf, hz⟩ := R.exists_free_abelian_of_isParabolic _ hA hpar
  exact 𝒯.isCuspidal_of_keptToChild_pow_mem hD z hf two_ne_zero hz

end TreeOfPieces

end Manifold3.Pattern
