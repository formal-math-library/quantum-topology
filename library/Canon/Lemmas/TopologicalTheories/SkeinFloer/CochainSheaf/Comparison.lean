/-
The cohomology of the global sections of the cochain sheaves.
-/
import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Acyclic.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Resolution

/-!
# The cochain sheaves compute singular cohomology

On a Hausdorff space all of whose open sets are paracompact the cochain sheaves are flasque and
the cohomology of their global sections is the singular cohomology.

## Main results

* `FarTopology.CochainSheaf.isFlasque_cochainComplex_X`.
* `FarTopology.CochainSheaf.nonempty_homology_globalSections_equiv`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial Set

noncomputable section

namespace FarTopology.CochainSheaf

variable (k : Type u) [CommRing k] (X : TopCat.{u})

variable {k X} [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V)

omit [T2Space X] in
/-- The open set of all points is homeomorphic to the space. -/
theorem nonempty_equiv_singularCohomology_top (n : ℕ) :
    Nonempty (singularCohomologyB k (⊤ : Opens X) k n ≃ₗ[k] singularCohomologyB k X k n) :=
  ⟨(singularCohomologyB.equivOfHomotopyEquiv k k n (Homeomorph.Set.univ X).toHomotopyEquiv).symm⟩

include hX

/-- Every term of the complex of cochain sheaves is flasque. -/
theorem isFlasque_cochainComplex_X (i : ℤ) : ((cochainComplex k X).X i).IsFlasque := by
  match i with
  | Int.ofNat n => exact isFlasque_cochainSheaf hX n
  | Int.negSucc n =>
    exact (ClassicalLanglands.isAcyclicClass_isFlasque (k := k) (X := X)).of_isZero
      (isZero_cochainComplex_X k X (Int.negSucc_lt_zero n))

/-- The cohomology of the global sections of the cochain sheaves is singular cohomology. -/
theorem nonempty_homology_globalSections_equiv (n : ℕ) :
    Nonempty ((((ClassicalLanglands.globalSections k X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cochainComplex k X)).homology (n : ℤ) ≃ₗ[k]
      singularCohomologyB k X k n) := by
  have := hX ⊤
  let C := ((ClassicalLanglands.globalSections k X).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (cochainComplex k X)
  let S := C.sc' ((n : ℤ) - 1) (n : ℤ) ((n + 1 : ℕ) : ℤ)
  have hmem : ∀ φ : singularCocyclesB k (⊤ : Opens X) k n,
      S.g.hom (toSection k ⊤ φ.1) = 0 := fun φ => by
    refine (diff_toSection k X φ.1).trans ?_
    rw [mem_singularCocycles_iff.1 φ.2, map_zero]
    rfl
  let f : singularCocyclesB k (⊤ : Opens X) k n →ₗ[k] LinearMap.ker S.g.hom :=
    LinearMap.codRestrict _ ((toSection k ⊤).comp (Submodule.subtype _))
      fun φ => LinearMap.mem_ker.2 (hmem φ)
  let F : singularCocyclesB k (⊤ : Opens X) k n →ₗ[k]
      LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles :=
    (Submodule.mkQ (LinearMap.range S.moduleCatToCycles)).comp f
  have hsurj : Function.Surjective F := by
    intro a
    obtain ⟨⟨s, hs⟩, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨φ, hφ⟩ := exists_cocycle_of_diff_eq_zero (U := (⊤ : Opens X)) (n := n) s hs
    exact ⟨φ, congrArg (Submodule.mkQ _) (Subtype.ext hφ)⟩
  have hker : LinearMap.ker F = (singularCoboundariesB k (⊤ : Opens X) k n).submoduleOf
      (singularCocyclesB k (⊤ : Opens X) k n) := by
    ext φ
    refine ((Submodule.Quotient.mk_eq_zero _).trans LinearMap.mem_range).trans
      (Iff.trans ?_ (exists_diff_eq_toSection_iff φ))
    exact ⟨fun ⟨b, hb⟩ => ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ => ⟨b, Subtype.ext hb⟩⟩
  obtain ⟨e⟩ := nonempty_equiv_singularCohomology_top (k := k) (X := X) n
  exact ⟨((C.homologyIsoSc' ((n : ℤ) - 1) (n : ℤ) ((n + 1 : ℕ) : ℤ) (by simp) (by simp)) ≪≫
      S.moduleCatHomologyIso).toLinearEquiv.trans
    (((Submodule.quotEquivOfEq _ _ hker).symm.trans
      (F.quotKerEquivOfSurjective hsurj)).symm.trans e)⟩

end FarTopology.CochainSheaf
