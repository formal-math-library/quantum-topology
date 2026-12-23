/-
Finite generation of the homology of compact manifolds with boundary.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.FinProd

/-!
# Finitely generated homology

The homology of a compact topological manifold with boundary is finitely generated, and so is
that of its interior, into which a collar pushes it.

## Main results

* `FarTopology.CG.exists_homotopyEquiv_boundary_compl`, `FarTopology.CG.finite_homology`,
  `FarTopology.CG.finite_homology_interior`, `FarTopology.CG.bijective_homologyMap_interior`.
-/

open Set AlgebraicTopology CategoryTheory TopManifold
open scoped unitInterval

noncomputable section

namespace FarTopology.CG

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The homology of a compact manifold with boundary is finitely generated. -/
theorem finite_homology (hX : IsTopologicalManifold n X) (k : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :=
  hX.exists_isHomologyFinite.choose_spec.1 k

/-- **The inclusion of the interior is a homotopy equivalence.** -/
theorem exists_homotopyEquiv_boundary_compl (hX : IsTopologicalManifold n X) :
    ∃ h : ContinuousMap.HomotopyEquiv ↥(boundary n X)ᶜ X,
      h.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := by
  obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary hX
  let j : C(↥(boundary n X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(X, ↥(boundary n X)ᶜ) :=
    ⟨fun x => ⟨G (x, 1), hG1 x⟩, (by fun_prop : Continuous fun x => G (x, 1)).subtype_mk _⟩
  have h₁ : (ContinuousMap.id ↥(boundary n X)ᶜ).Homotopic (g.comp j) :=
    ⟨{ toFun := fun p => ⟨G (p.2.1, p.1), hG p.2.1 p.2.2 p.1⟩
       continuous_toFun :=
         (by fun_prop : Continuous fun p : I × ↥(boundary n X)ᶜ => G (p.2.1, p.1)).subtype_mk _
       map_zero_left := fun x => Subtype.ext (hG0 x.1)
       map_one_left := fun _ => rfl }⟩
  have h₂ : (ContinuousMap.id X).Homotopic (j.comp g) :=
    ⟨{ toFun := fun p => G (p.2, p.1)
       continuous_toFun := G.continuous.comp (by fun_prop)
       map_zero_left := hG0
       map_one_left := fun _ => rfl }⟩
  exact ⟨⟨j, g, h₁.symm, h₂.symm⟩, rfl⟩

/-- The homology of the interior of a compact manifold is finitely generated. -/
theorem finite_homology_interior (hX : IsTopologicalManifold n X) (k : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(boundary n X)ᶜ)) :=
  (hX.exists_isHomologyFinite.choose_spec.of_homotopyEquiv
    (exists_homotopyEquiv_boundary_compl hX).choose).1 k

/-- The inclusion of the interior is bijective on homology. -/
theorem bijective_homologyMap_interior (hX : IsTopologicalManifold n X) (A : ModuleCat.{0} ℤ)
    (k : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj A).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary n X)ᶜ, X)))).hom := by
  obtain ⟨h, hh⟩ := exists_homotopyEquiv_boundary_compl hX
  rw [← hh]
  exact (singularHomologyLinearEquivOfHomotopyEquiv A k h).bijective

end FarTopology.CG
