/-
The dimension of the space of simplicial cocycles of degree two of a triangulated space.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.CellularBases
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Counting simplicial 2-cocycles

Over a field the simplicial 2-cocycles of a triangulation with `nᵢ` simplices of dimension `i`
of a space with Betti numbers `bᵢ` form a space of dimension `n₁ - n₀ + b₀ - b₁ + b₂`: the
simplicial chains compute singular homology.

## Main results

* `ChainComplex.finrank_homology_succ_add`, `ChainComplex.finrank_homology_zero_add`: the
  dimension of one homology of a complex of finite-dimensional spaces.
* `TriangulationB.finrank_simplicialCocycles_two_add`: the dimension of the 2-cocycles.
-/

open CategoryTheory AlgebraicTopology Module Set Topology.RelCWComplex

universe u

namespace ChainComplex

variable {k : Type u} [Field k] (K : ChainComplex (ModuleCat.{u} k) ℕ)

/-- The dimensions of the homology and of the two images add up to that of the chains. -/
theorem finrank_homology_succ_add (j : ℕ) [Module.Finite k (K.X (j + 1))] :
    finrank k (K.homology (j + 1)) + finrank k (LinearMap.range (K.d (j + 1) j).hom) +
        finrank k (LinearMap.range (K.d (j + 1 + 1) (j + 1)).hom) =
      finrank k (K.X (j + 1)) := by
  set S := K.sc' (j + 1 + 1) (j + 1) j
  have : Module.Finite k S.X₂ := inferInstanceAs (Module.Finite k (K.X (j + 1)))
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have h2 := LinearMap.finrank_range_add_finrank_ker (K.d (j + 1) j).hom
  have h3 : finrank k (LinearMap.range S.moduleCatToCycles) =
      finrank k (LinearMap.range (K.d (j + 1 + 1) (j + 1)).hom) := by
    have e : LinearMap.range (K.d (j + 1 + 1) (j + 1)).hom =
        (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype := by
      rw [← LinearMap.range_comp]
      rfl
    rw [e]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  have h0 : finrank k (K.homology (j + 1)) =
      finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    (K.homologyIsoSc' (j + 1 + 1) (j + 1) j (by simp) (by simp) ≪≫
      S.moduleCatHomologyIso).toLinearEquiv.finrank_eq
  have h4 : finrank k (LinearMap.ker S.g.hom) = finrank k (LinearMap.ker (K.d (j + 1) j).hom) :=
    rfl
  omega

/-- The dimensions of the homology and of the image add up to that of the chains in degree
zero. -/
theorem finrank_homology_zero_add [Module.Finite k (K.X 0)] :
    finrank k (K.homology 0) + finrank k (LinearMap.range (K.d 1 0).hom) =
      finrank k (K.X 0) := by
  set S := K.sc' 1 0 0
  have : Module.Finite k S.X₂ := inferInstanceAs (Module.Finite k (K.X 0))
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have h3 : finrank k (LinearMap.range S.moduleCatToCycles) =
      finrank k (LinearMap.range (K.d 1 0).hom) := by
    have e : LinearMap.range (K.d 1 0).hom =
        (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype := by
      rw [← LinearMap.range_comp]
      rfl
    rw [e]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  have h0 : finrank k (K.homology 0) =
      finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    (K.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      S.moduleCatHomologyIso).toLinearEquiv.finrank_eq
  have h4 : LinearMap.ker S.g.hom = ⊤ := by
    have : S.g = 0 := K.shape 0 0 (by simp)
    rw [this, ModuleCat.hom_zero, LinearMap.ker_zero]
  have h5 : finrank k (LinearMap.ker S.g.hom) = finrank k (K.X 0) := by
    rw [h4]
    exact finrank_top k _
  omega

end ChainComplex

namespace TriangulationB

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X]

/-- The coboundary of simplicial cochains of degree two. -/
noncomputable def simplicialCoboundaryTwo (T : TriangulationB X) :
    (T.Simplex 2 → k) →ₗ[k] (T.Simplex 3 → k) :=
  LinearMap.pi fun s => ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • LinearMap.proj (s.face i)

/-- The value of the coboundary of a simplicial 2-cochain on a tetrahedron. -/
theorem simplicialCoboundaryTwo_apply (T : TriangulationB X) (a : T.Simplex 2 → k)
    (s : T.Simplex 3) :
    simplicialCoboundaryTwo k T a s = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • a (s.face i) := by
  simp [simplicialCoboundaryTwo]

/-- **The dimension of the simplicial 2-cocycles.**  For a triangulation with `nᵢ` simplices of
dimension `i` of a space with Betti numbers `bᵢ` over a field, the 2-cocycles form a space of
dimension `n₁ - n₀ + b₀ - b₁ + b₂`. -/
theorem finrank_simplicialCocycles_two_add (T : TriangulationB X) :
    finrank k (LinearMap.ker (simplicialCoboundaryTwo k T)) + Nat.card (T.Simplex 0) +
        finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
          (TopCat.of X)) =
      Nat.card (T.Simplex 1) +
        finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
          (TopCat.of X)) +
        finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
          (TopCat.of X)) := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  have := T.finite_cwComplex
  obtain ⟨b, hb⟩ := T.exists_bases_cellularChainComplexB_d k
  let K := cellularChainComplexB k (id : X → X) (univ : Set X)
  have hfin : ∀ n, Module.Finite k (K.X n) := fun n => Module.Finite.of_basis (b n)
  have hH : ∀ n, finrank k (K.homology n) = finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) := fun n => by
    obtain ⟨e, -⟩ := exists_linearEquiv_isCellularRepresentative_id k (X := X) n
    exact ((singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of k k)
      (B := ModuleCat.of k (ULift.{0} k)) ULift.moduleEquiv.symm n X).trans e.symm).finrank_eq.symm
  let Φ : (T.Simplex 2 → k) ≃ₗ[k] Module.Dual k (K.X 2) := (b 2).constr k
  let Ψ : (T.Simplex 3 → k) ≃ₗ[k] Module.Dual k (K.X 3) := (b 3).constr k
  have hδ : Ψ.toLinearMap ∘ₗ simplicialCoboundaryTwo k T =
      (K.d 3 2).hom.dualMap ∘ₗ Φ.toLinearMap := by
    refine LinearMap.ext fun a => (b 3).ext fun s => ?_
    simp [Φ, Ψ, K, hb, simplicialCoboundaryTwo_apply]
  have hker : finrank k (LinearMap.ker (simplicialCoboundaryTwo k T)) =
      finrank k (LinearMap.ker (K.d 3 2).hom.dualMap) := by
    have e : LinearMap.ker (K.d 3 2).hom.dualMap =
        (LinearMap.ker (simplicialCoboundaryTwo k T)).map Φ.toLinearMap := by
      rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp]
      have : (K.d 3 2).hom.dualMap =
          (Ψ.toLinearMap ∘ₗ simplicialCoboundaryTwo k T) ∘ₗ Φ.symm.toLinearMap := by
        rw [hδ]
        ext
        simp
      conv_lhs => rw [this, LinearMap.comp_assoc, LinearEquiv.ker_comp]
    rw [e]
    exact (LinearEquiv.finrank_map_eq Φ _).symm
  have hrank := LinearMap.finrank_range_add_finrank_ker (K.d 3 2).hom.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at hrank
  have h0 := K.finrank_homology_zero_add
  have h1 := K.finrank_homology_succ_add 0
  have h2 := K.finrank_homology_succ_add 1
  have hcard : ∀ n, finrank k (K.X n) = Nat.card (T.Simplex n) := fun n => by
    rw [finrank_eq_nat_card_basis (b n)]
  simp only [hH, hcard, Nat.reduceAdd] at h0 h1 h2 hrank ⊢
  omega

end TriangulationB
