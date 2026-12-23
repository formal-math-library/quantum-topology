import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.IteratedColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointCocone

/-!
# Colimits over weakly contractible indices

A constant cylinder over a weakly contractible simplicial set is a colimit cylinder, and so a
colimit cylinder stays one over the product of its index with such a simplicial set.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.10.

## Main results

* `SSet.isColimitCylinder_const_of_isWeakEquivalence`
* `SSet.IsColimitCylinder.fst_whiskerRight`
* `SSet.IsColimitCylinder.snd_whiskerRight`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {X : SSet.{u}} [Quasicategory X]

/-- A weakly contractible simplicial set and the point both include into one simplicial set by
right anodyne maps. -/
theorem exists_rightAnodyne_point {A : SSet.{0}}
    (hA : Canon.IsWeakEquivalence (terminal.from A)) :
    ∃ (Z : SSet.{0}) (i : A ⟶ Z) (s : (Δ[0] : SSet.{0}) ⟶ Z),
      rightAnodyne i ∧ rightAnodyne s := by
  obtain ⟨Z, i, p, -, hi, hp, -⟩ :=
    exists_rightAnodyne_comp_isRightFibration (stdSimplex.isTerminalObj₀.from A)
  have hZ : Canon.IsWeakEquivalence (terminal.from Z) :=
    (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_anodyne
      (anodyneExtensions_of_rightAnodyne hi))).1 (by rw [terminal.comp_from]; exact hA)
  obtain ⟨s, -, hs, -⟩ := exists_rightAnodyne_section
    (hp.rlp_of_isWeakEquivalence_vertexFibre fun σ ↦ by
      have : IsIso (vertexFibre p σ).ι := by
        have : ∀ m, IsIso ((vertexFibre p σ).ι.app m) := fun m ↦ (isIso_iff_bijective _).2
          ⟨fun a b h ↦ Subtype.ext h, fun z ↦
            ⟨⟨z, ⟨stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
              eq_of_stdSimplex_zero _ _⟩⟩, rfl⟩⟩
        exact NatIso.isIso_of_isIso_app _
      rw [← terminal.comp_from (vertexFibre p σ).ι]
      exact (Canon.IsWeakEquivalence.of_isIso _).comp hZ)
  exact ⟨Z, i, s, hi, hs⟩

/-- A constant cylinder over a weakly contractible simplicial set is a colimit cylinder. -/
theorem isColimitCylinder_const_of_isWeakEquivalence {A : SSet.{0}}
    (hA : Canon.IsWeakEquivalence (terminal.from A)) (x : X _⦋0⦌) :
    IsColimitCylinder (const x : uliftFunctor.{u, 0}.obj A ⊗ Δ[1] ⟶ X) x := by
  obtain ⟨Z, i, s, hi, hs⟩ := exists_rightAnodyne_point hA
  let U := uliftFunctor.{u, 0}
  have hi' := rightAnodyne_uliftFunctor_map.{u} hi
  have hs' := rightAnodyne_uliftFunctor_map.{u} hs
  have : Mono (U.map i) := rightAnodyne_le_monomorphisms _ hi'
  have : Mono (U.map s) := rightAnodyne_le_monomorphisms _ hs'
  have hk : ι₁ ≫ (const x : U.obj Z ⊗ Δ[1] ⟶ X) = const x := comp_const _ _
  have hpt : IsColimitCylinder (const x : U.obj Δ[0] ⊗ Δ[1] ⟶ X) x := by
    let H : Homotopy (const x : U.obj Δ[0] ⟶ X) (const x) :=
      Homotopy.ofCylinder (const x) (comp_const _ _) (comp_const _ _)
    refine ⟨const x, H, rfl, isColimitCocone_ofHomotopy_of_isTerminal
      (stdSimplex.isTerminalObj₀.ofIso (stdSimplexUliftIso.{u} 0).symm) H
      ((stdSimplexUliftIso.{u} 0).inv.app _ (stdSimplex.objEquiv.symm (𝟙 _))) ?_⟩
    exact isEquivalenceEdge_of_edge_eq (e := Edge.id x)
      (congrArg (fun a ↦ X.map (Quiver.Hom.op a) x) (Subsingleton.elim _ _))
      ⟨{ inv := Edge.id x, homInvId := Edge.CompStruct.idComp _,
         invHomId := Edge.CompStruct.idComp _ }⟩
  have h := (IsColimitCylinder.precomp_iff_rightAnodyne hk (U.map s) hs').1
    (by rw [comp_const]; exact hpt)
  have h' := (IsColimitCylinder.precomp_iff_rightAnodyne hk (U.map i) hi').2 h
  rwa [comp_const] at h'

variable {K L : SSet.{u}} {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}

/-- A colimit cylinder stays one on the product of its index with an index over which constant
cylinders are colimits. -/
theorem IsColimitCylinder.fst_whiskerRight (hk : IsColimitCylinder k z)
    (hL : ∀ x : X _⦋0⦌, IsColimitCylinder (const x : L ⊗ Δ[1] ⟶ X) x) :
    IsColimitCylinder (fst K L ▷ Δ[1] ≫ k) z := by
  obtain ⟨H, hH, -⟩ := hk.exists_homotopy
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have e := isColimitCylinder_pairCylinder (k₀ := k) (k₁ := (const pt : L ⊗ Δ[1] ⟶ Δ[0]))
    (z₀ := z) (z₁ := pt) (fst X Δ[0]) (by rw [← hH]; exact H.h₁) (comp_const _ _)
    (by rw [CartesianMonoidalCategory.lift_fst, Category.comp_id]; exact hk)
    fun a ↦ by
      rw [CartesianMonoidalCategory.lift_fst, comp_const]
      exact hL _
  rwa [pairCylinder, CartesianMonoidalCategory.lift_fst] at e

/-- A colimit cylinder stays one on the product with its index of an index over which constant
cylinders are colimits. -/
theorem IsColimitCylinder.snd_whiskerRight (hk : IsColimitCylinder k z)
    (hL : ∀ x : X _⦋0⦌, IsColimitCylinder (const x : L ⊗ Δ[1] ⟶ X) x) :
    IsColimitCylinder (snd L K ▷ Δ[1] ≫ k) z := by
  obtain ⟨H, hH, -⟩ := hk.exists_homotopy
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have e := isColimitCylinder_pairCylinder (k₀ := (const pt : L ⊗ Δ[1] ⟶ Δ[0])) (k₁ := k)
    (z₀ := pt) (z₁ := z) (snd Δ[0] X) (comp_const _ _) (by rw [← hH]; exact H.h₁)
    (by rw [CartesianMonoidalCategory.lift_snd, comp_const]; exact hL _)
    fun a ↦ by
      rw [CartesianMonoidalCategory.lift_snd, Category.comp_id]
      exact hk
  rwa [pairCylinder, CartesianMonoidalCategory.lift_snd] at e

end SSet
