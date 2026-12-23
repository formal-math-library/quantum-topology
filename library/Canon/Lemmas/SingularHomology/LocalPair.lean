import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Lemmas.SingularHomology.MayerVietoris

/-!
# The homology of the quotient of singular chains by the chains of a subspace

Facts on the cokernel of the map of singular chain complexes induced by a continuous map, with
coefficients in any object of an abelian category with coproducts.  Nothing here mentions a
definition of relative or local homology.

## Main results

* `AlgebraicTopology.homologyCokernelIsoOfIsEmpty`: dividing by the chains of an empty space
  gives the singular homology of the target.
* `AlgebraicTopology.isZero_homology_cokernel_map_of_isIso`: dividing by the chains of a
  homeomorphic space leaves no homology.
* `AlgebraicTopology.nonempty_homology_cokernel_iso_of_closure_subset_interior`: **excision** for
  the pair `(X, X − A)` and a subset `U` whose interior contains the closure of `A`.
-/

universe w v u t

open CategoryTheory Limits

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- The quotient of the singular chains of `X` by the chains of an empty space has the singular
homology of `X`. -/
noncomputable def homologyCokernelIsoOfIsEmpty {Y X : TopCat.{w}} (f : Y ⟶ X) [IsEmpty Y]
    (n : ℕ) :
    (cokernel (((singularChainComplexFunctor C).obj R).map f)).homology n ≅
      ((singularHomologyFunctor C n).obj R).obj X :=
  have := HomologicalComplex.isIso_homologyMap_cokernel_π_of_isZero_X
    (((singularChainComplexFunctor C).obj R).map f)
    (fun i => isZero_singularChainComplexFunctor_X_of_isEmpty R Y i) n
  (asIso (HomologicalComplex.homologyMap
    (cokernel.π (((singularChainComplexFunctor C).obj R).map f)) n)).symm

/-- The quotient of the singular chains of `X` by the chains of a space mapped isomorphically
onto `X` has no homology. -/
theorem isZero_homology_cokernel_map_of_isIso {Y X : TopCat.{w}} (f : Y ⟶ X) [IsIso f] (n : ℕ) :
    IsZero ((cokernel (((singularChainComplexFunctor C).obj R).map f)).homology n) :=
  HomologicalComplex.isZero_homology_cokernel_of_epi _ n

/-- **Excision for the complement of a subset.**  Let `A` and `U` be subsets of a space `X` such
that the closure of `A` lies in the interior of `U`.  Then the quotient of the singular chains
of `U` by the chains of `U − A` and the quotient of the singular chains of `X` by the chains of
`X − A` have isomorphic homology in every degree. -/
theorem nonempty_homology_cokernel_iso_of_closure_subset_interior {X : Type w}
    [TopologicalSpace X] (A U : Set X) (h : closure A ⊆ interior U) (k : ℕ) :
    Nonempty ((cokernel (((singularChainComplexFunctor C).obj R).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(Subtype.val ⁻¹' A : Set U)ᶜ, U))))).homology k ≅
      (cokernel (((singularChainComplexFunctor C).obj R).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Aᶜ, X))))).homology k) := by
  let a : TopCat.of ↥(Subtype.val ⁻¹' A : Set U)ᶜ ⟶ TopCat.of U :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let b : TopCat.of ↥(Subtype.val ⁻¹' A : Set U)ᶜ ⟶ TopCat.of ↥Aᶜ :=
    TopCat.ofHom ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩
  let ja : TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let jb : TopCat.of ↥Aᶜ ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hq := SingularHomology.quasiIso_cokernel_map_singularChainComplexFunctor R a b ja jb rfl
    Topology.IsEmbedding.subtypeVal Topology.IsEmbedding.subtypeVal
    Topology.IsEmbedding.subtypeVal
    (fun x y hxy => ⟨⟨x, fun hx => y.2 (by rw [← show (x : X) = y from hxy]; exact hx)⟩, rfl,
      Subtype.ext hxy⟩)
    (by
      rw [Set.eq_univ_iff_forall]
      intro x
      by_cases hx : x ∈ closure A
      · refine Or.inl ?_
        have : Set.range ja.hom = U := Subtype.range_val
        rw [this]
        exact h hx
      · refine Or.inr ?_
        have : Set.range jb.hom = Aᶜ := Subtype.range_val
        rw [this, interior_compl]
        exact hx)
  have hk := (quasiIsoAt_iff_isIso_homologyMap _ k).1 (hq.quasiIsoAt k)
  exact ⟨@asIso _ _ _ _ _ hk⟩

end AlgebraicTopology

namespace AlgebraicTopology

variable {R : Type v} [Ring R]

/-- The quotient of the singular chains of a path-connected space by the chains of an empty
space has zeroth homology the coefficient module. -/
noncomputable def homologyCokernelZeroLinearEquivOfIsEmpty (M : ModuleCat.{max w t} R)
    {Y : TopCat.{w}} {X : Type w} [TopologicalSpace X] [PathConnectedSpace X]
    (f : Y ⟶ TopCat.of X) [IsEmpty Y] :
    (cokernel (((singularChainComplexFunctor (ModuleCat.{max w t} R)).obj M).map f)).homology 0
      ≃ₗ[R] M :=
  (homologyCokernelIsoOfIsEmpty M f 0).toLinearEquiv.trans
    (singularHomologyZeroLinearEquivOfPathConnected M X)

end AlgebraicTopology
